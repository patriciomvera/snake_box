import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s10674 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 53331750412365) (lf 107213927677996) (lf 77978150488493595035746308)) (node (lf 97317584773257) (lf 614427) (lf 7822194185559232315408) (lf 97317584773257)) (node (lf 1368227) (lf 15503777959) (lf 102265185058846) (lf 1368227)) (node (lf 1107989974220062870) (lf 9445881521099734106334) (lf 14966833312) (lf 1107989974220062870))) (node (node (lf 9597689991) (lf 696403) (lf 13087522846) (lf 9597689991)) (node (lf 810731505810817156) (lf 6510321741) (lf 11543969836) (lf 810731505810817156)) (node (lf 1417261) (lf 17114718415) (lf 13825900622) (lf 1417261)) (node (lf 12819292319) (lf 3522847) (lf 1153035863212032012) (lf 12819292319))) (node (node (lf 1155085) (lf 581655) (lf 13826023502) (lf 1155085)) (node (lf 972865490711134344) (lf 2089183) (lf 918836588766134330) (lf 972865490711134344)) (node (lf 12819194023) (lf 16443662517) (lf 123158993305676) (lf 12819194023)) (node (lf 5302198343) (lf 3424599) (lf 5302198343) (lf 5302198343))) (node (node (lf 17043571204107) (lf 6510288981) (lf 123158390030432) (lf 17043571204107)) (node (lf 88521357615247) (lf 1892547) (lf 14227767324) (lf 88521357615247)) (node (lf 100617462112403) (lf 2056427) (lf 1008908583326974010) (lf 100617462112403)) (node (lf 100344237589254090412032012) (lf 3424633) (lf 100344237589254090412032012) (lf 100344237589254090412032012)))) (node (node (node (lf 1597575) (lf 53331750395977) (lf 139651064201342) (lf 1597575)) (node (lf 7674638256168252850312) (lf 1810635) (lf 954863186225037328) (lf 7674638256168252850312)) (node (lf 99517413499013) (lf 7047258185) (lf 12081004588) (lf 99517413499013)) (node (lf 1126004372998078634) (lf 2105599) (lf 122607359016998) (lf 1126004372998078634))) (node (node (lf 84122371432583) (lf 1728659) (lf 1474723) (lf 84122371432583)) (node (lf 10268893331) (lf 15101305045) (lf 13423018056) (lf 10268893331)) (node (lf 3020201997) (lf 17248886993) (lf 12483739706) (lf 3020201997)) (node (lf 1614019) (lf 3162411) (lf 114361021759568) (lf 1614019))) (node (node (lf 95117487743115) (lf 1827033) (lf 15033983072) (lf 95117487743115)) (node (lf 3959660571) (lf 1585320401457348696) (lf 1144016570135068730) (lf 3959660571)) (node (lf 16040583335) (lf 1040503) (lf 123159530176596) (lf 16040583335)) (node (lf 57729796874249) (lf 3408225) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 13892722831) (lf 794713) (lf 927851487487967304) (lf 13892722831)) (node (lf 88521357598865) (lf 7315693605) (lf 109963242962972) (lf 88521357598865)) (node (lf 99517816152213) (lf 17249034485) (lf 9371864826031473524794) (lf 99517816152213)) (node (lf 990904631520952460) (lf 3416479) (lf 990904631520952460) (lf 990904631520952460)))) (node (node (node (lf 4630618117) (lf 114912724066449) (lf 1597468) (lf 4630618117)) (node (lf 1220629) (lf 2056415) (lf 12080840732) (lf 1220629)) (node (lf 1324114368157466630) (lf 1126030764498567338) (lf 112161729380396) (lf 1324114368157466630)) (node (lf 483373) (lf 3293443) (lf 14966833328) (lf 483373))) (node (node (lf 110510650499205) (lf 9003002018649834406084) (lf 12483584058) (lf 110510650499205)) (node (lf 10671546515) (lf 1810645) (lf 12215287960) (lf 10671546515)) (node (lf 96768634470564) (lf 130857454665904) (lf 15033876576) (lf 96768634470564)) (node (lf 46734412161093) (lf 3547567) (lf 97867273175090) (lf 46734412161093))) (node (node (lf 112711552835717) (lf 2023635) (lf 954870334929666092) (lf 112711552835717)) (node (lf 12550660251) (lf 8302034753247350751392) (lf 927828389891653660) (lf 12550660251)) (node (lf 11879686289) (lf 958569) (lf 102266796671034) (lf 11879686289)) (node (lf 99135754527527676485861384) (lf 3162467) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 1187857) (lf 14564368537) (lf 711647907975233552) (lf 1187857)) (node (lf 88521290481808) (lf 16443547813) (lf 139650191573020) (lf 88521290481808)) (node (lf 99517749035156) (lf 17181917404) (lf 122607358803980) (lf 99517749035156)) (node (lf 100948774286038799349235726) (lf 3441023) (lf 100948774286038799349235726) (lf 100948774286038799349235726)))) (node (node (node (lf 11074117765) (lf 123709085524113) (lf 109964249595932) (lf 11074117765)) (node (lf 117110136283283) (lf 2056347) (lf 112160387203100) (lf 117110136283283)) (node (lf 10994736873683535806474) (lf 17114718443) (lf 1491124) (lf 10994736873683535806474)) (node (lf 105015911309471) (lf 3391773) (lf 17181696176) (lf 105015911309471))) (node (node (lf 2885804043) (lf 974937) (lf 13423370312) (lf 2885804043)) (node (lf 720660063086346376) (lf 1040479) (lf 102266796441658) (lf 720660063086346376)) (node (lf 12819243175) (lf 9224480056519836713138) (lf 113262180548666) (lf 12819243175)) (node (lf 8412634141899923931268) (lf 3359055) (lf 140753058922600) (lf 8412634141899923931268))) (node (node (lf 918828891648401546) (lf 2023623) (lf 123158390014048) (lf 918828891648401546)) (node (lf 1302559) (lf 876645) (lf 1490972) (lf 1302559)) (node (lf 1378133375235407890) (lf 8523833451) (lf 1008908583192756282) (lf 1378133375235407890)) (node (lf 5302231115) (lf 3178861) (lf 5302231115) (lf 5302231115))) (node (node (lf 88520417992841) (lf 1007709) (lf 927820693310242832) (lf 88520417992841)) (node (lf 303139) (lf 16040927463) (lf 1144024264971190300) (lf 303139)) (node (lf 855784546461073558) (lf 14093884496544902529118) (lf 122606553661476) (lf 855784546461073558)) (node (lf 8781650092566125297806) (lf 107214464483344) (lf 8781650092566125297806) (lf 8781650092566125297806))))) (node (node (node (node (lf 1138821) (lf 44535523155985) (lf 13087719576) (lf 1138821)) (node (lf 114909770817673) (lf 1007643) (lf 837768496401563664) (lf 114909770817673)) (node (lf 1400995) (lf 9076870068535266164902) (lf 113260301500446) (lf 1400995)) (node (lf 1531963) (lf 9445881521099733975230) (lf 14966587500) (lf 1531963))) (node (node (lf 11208302727) (lf 1745107) (lf 11544059948) (lf 11208302727)) (node (lf 1237015) (lf 6510321693) (lf 1474712) (lf 1237015)) (node (lf 3020251173) (lf 2089199) (lf 14228553812) (lf 3020251173)) (node (lf 17114325175) (lf 3178789) (lf 97868347342898) (lf 17114325175))) (node (node (lf 15944059559941) (lf 974871) (lf 14227767331) (lf 15944059559941)) (node (lf 972865490711117960) (lf 1826975) (lf 927843788020891706) (lf 972865490711117960)) (node (lf 12819193999) (lf 16443547861) (lf 139651667968076) (lf 12819193999)) (node (lf 13490512007) (lf 3391835) (lf 13490512007) (lf 13490512007))) (node (node (lf 43432789811215) (lf 5973385289) (lf 139651064447102) (lf 43432789811215)) (node (lf 8191210140627843104918) (lf 1990851) (lf 15033171996) (lf 8191210140627843104918)) (node (lf 133602945179827) (lf 2056379) (lf 1144016572148334650) (lf 133602945179827)) (node (lf 990906280989769924) (lf 3449251) (lf 990906280989769924) (lf 990906280989769924)))) (node (node (node (lf 1597579) (lf 44535388905489) (lf 286748) (lf 1597579)) (node (lf 7674638256168252833928) (lf 2056413) (lf 7822257235954015617040) (lf 7674638256168252833928)) (node (lf 125906229502117) (lf 128108541542600) (lf 12215222316) (lf 125906229502117)) (node (lf 1126004372998078618) (lf 17249067233) (lf 122607359049770) (lf 1126004372998078618))) (node (node (lf 110510650499207) (lf 102762974726248130400632900) (lf 1474627) (lf 110510650499207)) (node (lf 10671562903) (lf 15101305037) (lf 15033630816) (lf 10671562903)) (node (lf 7315234853) (lf 17248886961) (lf 13423263816) (lf 7315234853)) (node (lf 1630403) (lf 3195179) (lf 127555161292904) (lf 1630403))) (node (node (lf 95117487743109) (lf 1777863) (lf 107214464712748) (lf 95117487743109)) (node (lf 2080595987) (lf 1585320401457348688) (lf 10603446300) (lf 2080595987)) (node (lf 1071953479747289230) (lf 16577880247) (lf 139652204838996) (lf 1071953479747289230)) (node (lf 99135754527527676485877828) (lf 3440993) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 10671480971) (lf 729161) (lf 927853686511222860) (lf 10671480971)) (node (lf 123705863954585) (lf 15638241477) (lf 102266795671580) (lf 123705863954585)) (node (lf 134702322573477) (lf 17248985309) (lf 9371873833230728282170) (lf 134702322573477)) (node (lf 990906280989720716) (lf 3359103) (lf 990906280989720716) (lf 990906280989720716)))) (node (node (node (lf 9463472261) (lf 15101206733) (lf 13087703068) (lf 9463472261)) (node (lf 46731190509573) (lf 1826971) (lf 12215058460) (lf 46731190509573)) (node (lf 12282290311) (lf 1639370194860933196) (lf 116559775957036) (lf 12282290311)) (node (lf 483357) (lf 3326211) (lf 122609506582608) (lf 483357))) (node (node (lf 110511187435657) (lf 8117540287063797563540) (lf 12482797626) (lf 110511187435657)) (node (lf 12282159251) (lf 1810637) (lf 102266662223930) (lf 12282159251)) (node (lf 96768634470540) (lf 140753461969072) (lf 17047142526) (lf 96768634470540)) (node (lf 117111747322053) (lf 3424585) (lf 140749435043890) (lf 117111747322053))) (node (node (lf 774698310208405636) (lf 1827015) (lf 1008913530458210348) (lf 774698310208405636)) (node (lf 12550627475) (lf 9445746397716005191840) (lf 954849988058529820) (lf 12550627475)) (node (lf 1450157) (lf 1693418338862825560) (lf 900822192135667770) (lf 1450157)) (node (lf 128106595131529) (lf 3260771) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 1225023080250851340) (lf 15101272265) (lf 98965710405648) (lf 1225023080250851340)) (node (lf 123156108132504) (lf 15369543845) (lf 954865381221548060) (lf 123156108132504)) (node (lf 134152566751396) (lf 16779215068) (lf 122608298328076) (lf 134152566751396)) (node (lf 100949364644900102929465358) (lf 3506559) (lf 100949364644900102929465358) (lf 100949364644900102929465358)))) (node (node (node (lf 13221601413) (lf 14027399313) (lf 116561319460892) (lf 13221601413)) (node (lf 99516071190661) (lf 9224371956932425629850) (lf 113259898847260) (lf 99516071190661)) (node (lf 12550774955) (lf 1958123) (lf 12483723322) (lf 12550774955)) (node (lf 140200551866551) (lf 3359007) (lf 17181696108) (lf 140200551866551))) (node (node (lf 9597722763) (lf 729111) (lf 13690830883) (lf 9597722763)) (node (lf 7969714099905612644488) (lf 778271) (lf 116560447602772) (lf 7969714099905612644488)) (node (lf 16040468647) (lf 2007157) (lf 116560715481146) (lf 16040468647)) (node (lf 8412670170696942895236) (lf 3539279) (lf 140753864228980) (lf 8412670170696942895236))) (node (node (lf 918828891447050372) (lf 1630359) (lf 109964250497096) (lf 918828891447050372)) (node (lf 1288081172555055126) (lf 876647) (lf 12482723868) (lf 1288081172555055126)) (node (lf 1378164162030886946) (lf 8523833403) (lf 1144026467618766924) (lf 1378164162030886946)) (node (lf 13893214411) (lf 3342701) (lf 13893214411) (lf 13893214411))) (node (node (lf 88520417976457) (lf 761883) (lf 954842291477118992) (lf 88520417976457)) (node (lf 319523) (lf 16577798375) (lf 1144026463994478620) (lf 319523)) (node (lf 1107989974220161190) (lf 1720444884832141406) (lf 122606687879206) (lf 1107989974220161190)) (node (lf 8781650092566125265038) (lf 107214598701072) (lf 8781650092566125265038) (lf 8781650092566125265038))))) (node (node (node (node (lf 1597573) (lf 53331750412361) (lf 107214867202106) (lf 1597573)) (node (lf 7674638247921714299016) (lf 104576584825608356753915930) (lf 954862086713409552) (lf 7674638247921714299016)) (node (lf 1466531) (lf 1908841) (lf 139648580960286) (lf 1466531)) (node (lf 105015911276715) (lf 9445881521099197104318) (lf 122607359000612) (lf 105015911276715))) (node (node (lf 7305658333200028598407) (lf 1728707) (lf 13087637548) (lf 7305658333200028598407)) (node (lf 2080563219) (lf 6241820749) (lf 1491096) (lf 2080563219)) (node (lf 24741897609229) (lf 1958095) (lf 15033860192) (lf 24741897609229)) (node (lf 17114325151) (lf 3162407) (lf 12752126112) (lf 17114325151))) (node (node (lf 24740957921293) (lf 103367511432038938879508502) (lf 14227767363) (lf 24740957921293)) (node (lf 1269787) (lf 1843297) (lf 954865385785163834) (lf 1269787)) (node (lf 16040583339) (lf 16443547829) (lf 123159127523406) (lf 16040583339)) (node (lf 1646665) (lf 3318163) (lf 1646665) (lf 1646665))) (node (node (lf 9731956871) (lf 729173) (lf 1008913531397734458) (lf 9731956871)) (node (lf 8191210140627843072142) (lf 8929278100447367282850) (lf 17046683676) (lf 8191210140627843072142)) (node (lf 102816485367955) (lf 17114816699) (lf 1144026467752984652) (lf 102816485367955)) (node (lf 936861435992506508) (lf 3187075) (lf 936861435992506508) (lf 936861435992506508)))) (node (node (node (lf 1597587) (lf 15101206735) (lf 1335324) (lf 1597587)) (node (lf 3422740499) (lf 1810587) (lf 9371783738148436525072) (lf 3422740499)) (node (lf 1026915284114751620) (lf 7449976939) (lf 102266124582956) (lf 1026915284114751620)) (node (lf 1126004372998013082) (lf 2105569) (lf 122606955888682) (lf 1126004372998013082))) (node (node (lf 110511187370119) (lf 102762089264516544363790356) (lf 1597620) (lf 110511187370119)) (node (lf 10268893319) (lf 1843421) (lf 17046896766) (lf 10268893319)) (node (lf 7315234829) (lf 17248690353) (lf 13691699276) (lf 7315234829)) (node (lf 1663171) (lf 3277107) (lf 11812470892) (lf 1663171))) (node (node (lf 112709673787525) (lf 2023641) (lf 107214598930476) (lf 112709673787525)) (node (lf 3959676955) (lf 1585320401457315920) (lf 900806791724777500) (lf 3959676955)) (node (lf 1071961176731369614) (lf 17114783927) (lf 1008905284121002028) (lf 1071961176731369614)) (node (lf 99135164195684672269221896) (lf 3514795) (lf 99135164195684672269221896) (lf 99135164195684672269221896))) (node (node (lf 10671480967) (lf 15101272277) (lf 83572547616784) (lf 10671480967)) (node (lf 123705863954577) (lf 15638241445) (lf 116560447045660) (lf 123705863954577)) (node (lf 134702322573461) (lf 140754267570396) (lf 9371900854828492554298) (lf 134702322573461)) (node (lf 61028331806735) (lf 3383707) (lf 61028331806735) (lf 61028331806735)))) (node (node (node (lf 11074084997) (lf 14027432081) (lf 12215148572) (lf 11074084997)) (node (lf 99516071190675) (lf 1728667) (lf 102264782405660) (lf 99516071190675)) (node (lf 15503646887) (lf 1639370194860933164) (lf 123156845821996) (lf 15503646887)) (node (lf 368669) (lf 3350935) (lf 14966718572) (lf 368669))) (node (node (lf 900799099506311300) (lf 9003002018649834406036) (lf 13087752250) (lf 900799099506311300)) (node (lf 12282224791) (lf 794719) (lf 116560313385044) (lf 12282224791)) (node (lf 96768634421388) (lf 140753059315888) (lf 109963645616186) (lf 96768634421388)) (node (lf 8412670172896167502018) (lf 3391821) (lf 140750643003460) (lf 8412670172896167502018))) (node (node (lf 918813498284261508) (lf 2023647) (lf 1144021519279570988) (lf 918813498284261508)) (node (lf 12550627467) (lf 9445746397716005126304) (lf 11543085084) (lf 12550627467)) (node (lf 1450129) (lf 2056315) (lf 918836590645182522) (lf 1450129)) (node (lf 7969930299079227113608) (lf 3309923) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 79724190736521) (lf 15101272217) (lf 837748699420655632) (lf 79724190736521)) (node (lf 123156108132496) (lf 7449944167) (lf 954873077803057180) (lf 123156108132496)) (node (lf 134152566751380) (lf 17181868252) (lf 122606285078542) (lf 134152566751380)) (node (lf 100949364644900102929432590) (lf 107212047613968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)))) (node (node (node (lf 13221798021) (lf 15101206673) (lf 123158389325852) (lf 13221798021)) (node (lf 117110136316053) (lf 1810525) (lf 116558433779740) (lf 117110136316053)) (node (lf 15772000427) (lf 17114718439) (lf 13423247432) (lf 15772000427)) (node (lf 12819325087) (lf 3408159) (lf 140748226887688) (lf 12819325087))) (node (node (lf 13624270987) (lf 778263) (lf 13690830915) (lf 13624270987)) (node (lf 972865490711134356) (lf 1843423) (lf 139650191786110) (lf 972865490711134356)) (node (lf 12819243151) (lf 7852564565) (lf 123157785346106) (lf 12819243151)) (node (lf 8412670172895966150788) (lf 3391829) (lf 140750643134532) (lf 8412670172895966150788))) (node (node (lf 918828891648401540) (lf 2023575) (lf 112163273752652) (lf 918828891648401540)) (node (lf 1288081172555055118) (lf 106994141370981130044981282) (lf 13690830876) (lf 1288081172555055118)) (node (lf 11289920815357025861650) (lf 2089211) (lf 918836590779400250) (lf 11289920815357025861650)) (node (lf 13758980235) (lf 3482023) (lf 13758980235) (lf 13758980235))) (node (node (lf 97317584773261) (lf 1007699) (lf 94567664025616) (lf 97317584773261)) (node (lf 417827) (lf 15638257863) (lf 94568603549726) (lf 417827)) (node (lf 1107989974220161174) (lf 1720444884832075870) (lf 122606956314666) (lf 1107989974220161174)) (node (lf 1712209) (lf 900827137522073616) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1138823) (lf 53331750412305) (lf 139648916717694) (lf 1138823)) (node (lf 7674638256168252850316) (lf 1827037) (lf 837769595913191440) (lf 7674638256168252850316)) (node (lf 1315106069726666786) (lf 7047274569) (lf 837768497341087774) (lf 1315106069726666786)) (node (lf 855786745484361882) (lf 9408965512754617893054) (lf 122606553235492) (lf 855786745484361882))) (node (node (lf 1122313) (lf 1990867) (lf 1474595) (lf 1122313)) (node (lf 2080563207) (lf 6241820701) (lf 12483493946) (lf 2080563207)) (node (lf 7315234859) (lf 16040927441) (lf 17047126142) (lf 7315234859)) (node (lf 1144019321196298398) (lf 3211559) (lf 107763951992900) (lf 1144019321196298398))) (node (node (lf 42333143965709) (lf 1777875) (lf 15033720928) (lf 42333143965709)) (node (lf 2080612379) (lf 12986944728738600517712) (lf 1008908581313708090) (lf 2080612379)) (node (lf 12819161231) (lf 16443416757) (lf 139651802185806) (lf 12819161231)) (node (lf 57729796874309) (lf 3375457) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 10671497359) (lf 6510288969) (lf 918844288233209928) (lf 10671497359)) (node (lf 8191210140077751713934) (lf 7315726437) (lf 12215287836) (lf 8191210140077751713934)) (node (lf 133603213615283) (lf 16846315707) (lf 9371846811632964010042) (lf 133603213615283)) (node (lf 990906280989769868) (lf 3219847) (lf 990906280989769868) (lf 990906280989769868)))) (node (node (node (lf 7158066364012550996100) (lf 14027448465) (lf 548892) (lf 7158066364012550996100)) (node (lf 7748434236364146507923) (lf 1827019) (lf 1245212) (lf 7748434236364146507923)) (node (lf 1026919682161262724) (lf 15772246187) (lf 109962706092076) (lf 1026919682161262724)) (node (lf 1126002723126591642) (lf 3285391) (lf 140752455024682) (lf 1126002723126591642))) (node (node (lf 84122371432581) (lf 102762974726248130400632852) (lf 12482723875) (lf 84122371432581)) (node (lf 12282175639) (lf 14832804045) (lf 954857689203769388) (lf 12282175639)) (node (lf 97318390243469) (lf 140753462165680) (lf 14228570196) (lf 97318390243469)) (node (lf 1613893) (lf 3326259) (lf 936846589766008882) (lf 1613893))) (node (node (lf 112711552868493) (lf 1777815) (lf 900827139401121836) (lf 112711552868493)) (node (lf 10671579283) (lf 9445746397716005191888) (lf 918821190502694940) (lf 10671579283)) (node (lf 1071961176731336846) (lf 1144050111280365750) (lf 9371864818334892130348) (lf 1071961176731336846)) (node (lf 99135754527527676485877768) (lf 3539297) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 13892837519) (lf 14564368585) (lf 837753103238774800) (lf 13892837519)) (node (lf 123705863905425) (lf 16443547845) (lf 123157516910620) (lf 123705863905425)) (node (lf 134702322458773) (lf 17181917428) (lf 122606285062156) (lf 134702322458773)) (node (lf 100949364644900102929465414) (lf 3408255) (lf 100949364644900102929465414) (lf 100949364644900102929465414)))) (node (node (node (lf 13221568645) (lf 15101206729) (lf 13087719452) (lf 13221568645)) (node (lf 117108257235091) (lf 2056395) (lf 109961363914780) (lf 117108257235091)) (node (lf 15503515783) (lf 1957999) (lf 139649520484396) (lf 15503515783)) (node (lf 12819325111) (lf 3522833) (lf 130856850423918) (lf 12819325111))) (node (node (lf 1138699) (lf 729159) (lf 13423108168) (lf 1138699)) (node (lf 12282159239) (lf 778319) (lf 139650057568382) (lf 12282159239)) (node (lf 12819243179) (lf 8255332403) (lf 112162668904506) (lf 12819243179)) (node (lf 7822338331541218279556) (lf 3457357) (lf 140751448309840) (lf 7822338331541218279556))) (node (node (lf 7527046280383705464964) (lf 1826967) (lf 112163273736268) (lf 7527046280383705464964)) (node (lf 10478164980977407000588) (lf 843877) (lf 1474588) (lf 10478164980977407000588)) (node (lf 11879686289) (lf 8523833459) (lf 927843789899939898) (lf 11879686289)) (node (lf 8560262138234951729288) (lf 3342691) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 88520417992845) (lf 14564270233) (lf 918813493921284112) (lf 88520417992845)) (node (lf 123156108083344) (lf 7449927719) (lf 1008916274136809500) (lf 123156108083344)) (node (lf 134152566636692) (lf 2089087) (lf 122607358820366) (lf 134152566636692)) (node (lf 8191291231262545068174) (lf 878296495001272336) (lf 8191291231262545068174) (lf 8191291231262545068174)))) (node (node (node (lf 2617368583) (lf 8265082710607389065360) (lf 139651063988252) (lf 2617368583)) (node (lf 117110136283269) (lf 6510321749) (lf 139648178307100) (lf 117110136283269)) (node (lf 15772115115) (lf 1958119) (lf 13691682892) (lf 15772115115)) (node (lf 17114325179) (lf 3490079) (lf 140748226920460) (lf 17114325179))) (node (node (lf 13624500363) (lf 974919) (lf 13691805772) (lf 13624500363)) (node (lf 972861642219094152) (lf 1827023) (lf 900822190256619578) (lf 972861642219094152)) (node (lf 16040583345) (lf 16443662549) (lf 139650460008506) (lf 16040583345)) (node (lf 1630279) (lf 3473749) (lf 1153035866970128452) (lf 1630279))) (node (node (lf 1171471) (lf 9076798002143725928598) (lf 116561320263764) (lf 1171471)) (node (lf 1288081172555022350) (lf 1876131) (lf 13825064988) (lf 1288081172555022350)) (node (lf 102816619602099) (lf 2056435) (lf 954865387798429754) (lf 102816619602099)) (node (lf 8634004080183119200394) (lf 3375481) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 114909770817677) (lf 1007691) (lf 102264245534736) (lf 114909770817677)) (node (lf 1351843) (lf 16577781927) (lf 12215107614) (lf 1351843)) (node (lf 1107986125593821334) (lf 1720444884563640414) (lf 14966718624) (lf 1107986125593821334)) (node (lf 44535523156041) (lf 13087473692) (lf 44535523156041) (lf 44535523156041))))))
set_option maxRecDepth 524288 in
private def p10674 : Prog := (q (q (ReplayFast.packedGroup 6 0x6ea1e0c06301b90bce14f8261041206c41e0406d81ce01ae035806d001d06f617981bc83df08040f741d7835e075a1c8c1d5035e08b21c1c35d07120e0a1bcc29703ce078c00d81ba86970d2c0b1822684ff09fc1bc438b87160d741c1c34d03460e0a1bdc26d06f502ce059839087a70d6c1e8c34905710f160e081f0878701a40fc43bf8b9608aa1d2c3a505910dfe1bf83be878308b42e483b7879209ba1c8c161011d0a0614081f0816302c404742af87220aba1dac2d1078e05620f7c1d903dd08c60af817883731754118809f03710e4e033830086f70aa4119409784e2025a15ac2b50b8d0b3606683c482bb0afc2ee415b856a179a06ec2bb01b9056615a82cc81fb03f40ae411181fa056a083c0fd02b103ee07d811081f303e408341f1856e07c2117c221045d08ae110822a85970ad416542b985720dea06fc2bb01bd0df615c837c86f30ae41bc41f5856e07d20f7c2b703dd07ce15b81f286ff0f741db424587c6091219cc3e307c10a161f4828485bb0fa41da42c787ca0b1a16ac3d305b90b1e1e882dc855f0f5416e428587860a12122c3c1048900061c9800081b70aec06d426f856a0b1a0c4c26f055e0622114c2b906fd03b61c680ec821f03fc08741b5835206d20ddc1a90375089e1138338811f08a404742d3857a0b52167c2bd05a508ce15e82ce8447088c11941df835a077a0dbc1a9036d06e60d481b883ef0afc0fb41f9857e07e20fdc2bf03f50e1e160838687030b041c040e585860392071c2c301c50e0e16083828603066418040e78586039a19fc343067e0c6204bc0bd0182025c13942ab857a0aaa164c2b505910ece075809c84770f8c1d9418b855a062a076c2ad01d906961c4835d047505ee1ae81a502f50fae1f682b907d60dea1f3c2bd0bc50eae1c683bc84770b041f340c985460d6c0648239875608ec11c810c81db0af407685e486430b04190838104b201a42ee43c584d20d6c1d5411984e20462116c22104590ef616182ad04ea03ac16943b983a20d4a1d8c2bd05a60b3c1d3c21d01e10e4600083c50721067e1b1819e8337057c0cb81b301a603540cd4119868e04621ccc2bb073102260aa821b01110e6612180da833f067c0bd405d858201721cbc19703650e1615e85e4863b0ec41cb423587da0ee20d9c3630639062e1c6821682f70b040bd4189844606ca0bdc3890709047e19d83890515046611182b10469043615c810c80b301640c4850c80b314240bd84a10a16057c0bc8363031603540698295030e016415e8423084a02bc13a817d02320d2c08f811305ca003c1a2809b02e90c0616180b501a2039a0e8c33b051506260c984d480b313541d38363031201642858423084a14240af818b01a6035406880f501e6066e057817902fa09341398113017e026c00741898a1606240d185168313145415a834902f614341ad837b07d60fb41e385e709a905ee0cb850a82f305e412e817a821b062406d40b9815e09c405e409d85860c0202ec19b00b90166250809d057a016413a85e0813b128426a851500b2142c057809d01721424285842303261434086815f002a05c204ec2b50bce0f241f483bd054609a404e410d82be05d40b883450219027604881930a1a0d8c284809d0a260884117833b06e5016615684a103a2135428a82b50bce0f241f483990a1602bc2ed84fd018e11f426a829d0a160acc2888059008e167c06b819306d6024428685df0a11074625084d50a2a0ad42f3850b015e0f2c1f183b307920fa41de8269053a0acc15885110a2608842f58091017a030c13b80270a1e08240d881d106a208aa2f5c2210a1602bc15a85e707920fa41de8269045a06c428785cd806617322edc28d050e176c2854273805e00a40074217857a085c13982ce8bd3024419d8174870b0c8c1c245e784d20a8c16445e5843a0b522f1c2ad05a508d604e82348bc30e3416945df82be05d22eec20f03f5176e0d080e285570aac10982ce81ef019c07b45d9851a0a641b943db84460f6a1d0c3b10741170e0cb817c85b70fb416d43cd858606742e1439b879a0e6a2ebc223055e08d2118c223046906ce0d982308bab088c11843e786460e0218ec15f03150c6618c831d05c90eae15c83aa879b0fb41e342db85720b6a1d5c2c9078e0fb416dc39b07d60b6a1d3c1930a190e961e3839f87da0faa1b2c2b306e10c060cc80b50b850bfe15d80cd01b50b6e06d824306f50b6605780bc85af0f341cf41eb87d20e6208cc30105fe097a02ec365069a0e0a02cc0590006017201cc01f01f2046408882d705b6041c0f58038823303e41d283a707ca0f9c1d183ab020e0b6401cc03902310f6e154823483d707ac1d143758a36064c26b436f8386003a186c0d501a6003a17ac30d05ea0c5416e83d907ca0f42145c36f05160dd20dec1a903790e561ca83da87af0f941d243ad85ba0e541eb438f871e0eb22e8c2f101fe17422e9c0ff0219174600c810c875306a400e82f3037107ae1f283a883cb07ac14481e485a30fb41cd4219857a09cc10c82d08b9f09dc05f45cd84ee03022e5c3c90b930fa41de45c78546035c163839907d20f220f0c1d903c108f6121823d06f506361b1811b031917161b1837283130dec1cf83cd07e5030e061824f0171061e0c48299030d170e06880e28b830ad4130829f0591) (q (ReplayFast.packedGroup 6 0x129c0c983d3093d06261ae80b6830309a40ad85c1059212741508347031212620bec17d03260e0c249417d870612e209dc3d10506036a05bc34d034605f40c0813b0b49019601580b700c907b60af819707da058e0ca8058822312fc0c98496820f064c27b40ad815e030c0568162811f034c047408d820e023408841e9819a0f020ebc19707d906fe0df81d683b306c40f441bd83b206f20f4c265054a08aa08bc345022d072e13582a5036208ac1a881ca83bf0e34106837a834f018c1d081a683870c3c0ef41bd840607c20d3c20b03b209120c7c26d07b506160d5836e82ff0e341b8417d869a068c1c3413783b204da02ec38900b905c61ae838906e1043e00c810e81530b84171834f0151007600e81bc82df06c4262416d879e06d20b5c24d049e05f20b4c3490a650596124829a82c704f4139414784021092087c2f1021d051610783250785050e0848134823b08240d883bf04dd045608e811505c9050607f8170827f0b441cf80dd05060f4209cc197046102a60d5822504bd012e024804b001d019603281130271023e0b280a9011d02b612683dc804b02b4012413d820a04040bf41398386009209bc221054a0a12096c417082a003a095c0af0181039605a81a101c904a6152822c824f0e341b240238202008a092c19906fd00e6136803882470344161836305660a6a01dc1d90075043613682a90ba903e614c837080b7086c03c4053800a002c029805b0197085403e408386c60a6a040c08104020824234408188d60814233407d835206b41f14079835206ac019827703a901de0d481ad056607a202bc11b026205ac0c340398552088a00fc31f06360b9200ac039002a007c08685d100b2160c095857880730af416180f5003e005403f807d0b2601dc2bb80390b2e07b415f8059032a137a01cc07d0b2200e400f8129030a043402c816b0b0a048c095858c8073020402b857f05860b0403c81a7002a095412b817f01f205242bb859705ea01fc01c81ed0b25020602b857f05ea0b0c02b857f002a0af412b824900f604340b6847c80af007c02c8079026e015c195808080af095403c82c3058204e4129813f0606069c0658163020a04dc00a801f05220a3c1438311021a0dc41a282e502aa0cb400580050352078c02b40818b1e049c2cd407d80fa005203cc59100f2005203ec07d05e901e60a0807d0b01005600a80810aee02040a3813d002a16441498291024a01e4041816901f2050c0c741258ae2161409285770286162a00ac0150b320206040814681f711242238272817f09ac16e4015828e0204130805f0029020e15e82570586092423e40158ae202fc17a801f0106005417a825505820af412b82c3049204340b5816f02fe069c079812901f5020e17a801f057a095c1618249002a052419880830942043200ac32905da021400a85d2817f007c05f805882530a441498145031d02061308293052202040658137031d02fe094812c81030bd404082bd058603cc1488257050e092405f816d06e5032e12a82c104ae0b0c06542618ae6164417a813d01020af412b82c3049204a408684a1025b04b42c341478ade04f40968582827b007c02c411786820b9203cc07905e9008e1708117001d00860118021029502ce04a80b281f70cc404180be80730afc16082bd0586151428185390896151a00fc0fb0242007c0a882f50b0215e409e8137027215d42be80390af5007e07d801f008204d20a0c2f50b0103ee07d8293052204340b583e8821b0a44143837281f7095412b82c301f604340a08193099609840b4817c828303ec0a081470326098615e82c10492138c27282cd05420a7c26e84e1068e175a0a3c2c3028d050600f8041021a095412b816902fe050409c8132828f064c265412f853e0b32086c0fb0326136207dc52909b60afc29c82c30a020af429e801f00820a4412a8257050e031c25381190a76098403a847f02a204cc1b9816b02fa05040bf40f984aa0b0412b82c3034e051c0bf40cb834e04e40bf401f82a604bc098859105d604842ca82e901f20e8c1eb8143028205142bb85890b2e007c07d408d866e0234065810c85d704bc0a9858481f70bdc07d42cf818e0a8c06b412f825e0bac16782bd058603d40408570894305bc23ec0bf01e50bae09782eb059d112e06484de876b018c29c42f5857a0b0c07a42cf825e0af416180f30522095c1438249059e02fa175c2bd058601ec07a42cf82de0dca097c56f025e15fa0e9c275059d01d60318207076a037201dc1c1040a07c2009c01300ea00ea00bc1d305d6005c0dd426784ce0562173c2e705e90e6e11b824104de0e6c06d43cf85de0a2a16ec20905b905ce1a28172863b0c741e7436d8896104c02283f886870aa413682ce85630ac41a1836c884b0a84137403b807601521dbc11b02610b760d8829f03c2033e16e83b68163033c0584423823604ca1f6c11b030d0fae191832e85fb0a9411742fb85fa0bec12f43e587ca09ba116c1b104590fa608d818e86f30d14145436583160ab4109837906c90f961f583c687c70acc0f143e1855a0d741b843c5851208ca1ddc1ad05350dfe06881b2848b018c1e241cf854a07841bf822a836f08ec12281cf014606da1d0c3bb074203720dbc027018102ee126825d0175006e00d81b687bb097405e43d585de) (ReplayFast.packedGroup 6 0xc0402f8199013a0344162802d04ee03a4060804507f9001606882c5000a00340058009025a06740c683cd01ce001c22680e900be01141fd40c181a203042274073823a067c220829d00e6105c094c1250825049e0ca845080e701cc08fc457024a1172039c0d10402047c0cc8301024a017c0c6839306da01cc1fc411f81a20b0c05480ab033a06340ca8400823b06b4112812281070af40d68225055a020a06ec0c701b9043601985ce8143013c0434039835200140068039021a0d1c05040ef83261042040c215009e0792033c0e900cd01de13a80ef07cd014e0298076809b0d8c16180d1009901e60fe8079010103e614680f882270ab41194107871a0ab41d8824d034904161c682aa81ef0d0407b410386860e9c1bd410189f6156c2b281950326153c069856881fb03bc00840fb87de0e741ad823d05fd019e03380e481ef0d7c1a5404585460114039c0730595038e082810102f10326064848881bf034406040c988f6064c0ca848b090a034c24040c1833a063205cc269074a0f4a03ec213071a0ab41b8828b024e0a5c03e402d816a001e07180f701cd000e00380030069003e13b8185001e00b40ea4073863a01ca05bc3470515025e11a839f012d02b60a9801f065d025e0fa81f3047e09fa046c2630251018e10382cb00c60f1a045c2d1073e0df411482830731021e08d8151026501f617781e280c708d4168806301be03741208280809b08941dd403d822604e201bc105028100be0aa83ea8053064c2ac402785661712008c02f016e00a4081804d002214c4292811902be023c01382b3042a065402c8157009e021c04581e7007a03ea013c1030a9207142a081b1004e065402c81570b4d009e1d4817303690046026802f018e02dc014826b0546056c1e383c907960b442e483390476067c00881690a32046406d852f0482017429682b3042a17140ca833b00b20d4c1158157038e16a2008c029016e00bc026815b078e0f242e4819f054609ac008821500fa009c09f805f0119009e15985270232023c2e2854b067608ac11781af0122078c0ee80ac802302dc0578029005e031c026815b078e0b441e485c9079608ec0cf82a304d60aec06483490472036c13e835906ae090405380a501fa10a4213842b085a147c10481cb0a4609c405c8097018206dc0488037004e0c2418382b5055e00440e640fd805e031c0ad83c705a200a413580b7009a0a8c1e485c9079608ec0cf80c901b60294120813f00be08e41ab83590692060c08c815f020e0c24183811d087a10ec16382d507b20e3c18980fd0b61047610481cb0886111416a838f01fa16cc2d7832d0b45032629385430232057c2a582f30bd20472026c103005e02240178193009a00a4017815b079608ec1e485c9078e0b4406380b70a3614fc08c813f0a76036c02f824100ba14dc10a808d832a01640ab804f010d017610481ca809b00bc1c181930a5100be26c8029016e040c135802f030601741a484e3009a099c1e383c907960e7c2e4833904760f44141827906b20d5c1cd840f0816135c08c815f09c2072c26e82b3042a17142d7833b011a0d4c1d78309060e0eb2026c363038a07f4102820909ae137c26e811903b60acc0f381e306e601341ea402f816e040c01784e509c6136c26b82cd02320a7c27040bb878e0e7c27283d309b500be05b80af020600a41ae8389069a0c841c08317017616e41a8813d0b7600bc2db82150192148428f85250382099c1e3823503dd03261a2834108220c62017c389038a07240e3859d0b6a00bc0d482ef067e06ea05dc389064e16dc271820509bd017602e84e4816f040c24780b7095612b406484a701761292083c15b07960ce41e481eb0546031c014826b06a60cec0ba809101ae0654020805902ae0a2c2d58329010d02ee0f684a2816f040c251848f016e07b425240b7891e129425384ab02b60f1c16882ff01460622044c1930a7900ae0b784c08053040c0158029011200cc13b812b0a61023e04a808e811300a40158089016e02ec08384e6817709dc01981190256173427884ed014617041e382d1073e04ea044c02b0052022405bc15b078e0b4406385cd0146036a044c08900ba1362014c52b0a3a022401580b7005e00a421b8439061a0e5a05bc52b0a3a00ac05780890256057c12685c2811300ac05b80890176041c0c984ee817709dc019812b0ac1022601580b7017602240c98107023e0a7c276811902fd047e16684f08113041c275815b00660f1c2b1813f00be022205dc02b0176047c097817f8326139a097c1190b9a028c17f82d1078e056c2e084ec823f041c01540bb8056041c13482770066154408c80bb0aba084408f83c90b92157c14f85cd0186096c0488390823f056c2e084f2817700ac01980bb020e154408c826905420b242af83c90b92024408f82fc817702ec0d24107806609dc09540b7816e154c0c984e8816f00ac08c80b70a6a041c0c984f9025e13d205bc35d0a5602bc05b4103855a0e341c2402b8056040c0bec36302230ab40bf4103855a086408840d5868e063a069c15f03ad00ae01584aa80630654229402b894605f42548181078e0b4425281550436057c0cb81b3030e0fb406280d301aa040c06e805f0112021c015803100a6003a0bec4a902fa12cc0c9849082fb06041e3839f02fa))) (q (ReplayFast.packedGroup 6 0xc3200dc001099d00660008410802b000420640138232004600084d6801f00e403e400d80021362005c00108e1001e00084cc800b0514034832502ba0a2412583b08007133c26681b109a500060ca805900060004009802a8007064c006800501ea000400d8003015e0622001c0030a5100060b18121002a056c1e382d1001e000c06e805f018e036c05380a504860904051801b005604641e5823b07921724151800502a6004405c82db011602fc21884350a760d641ab83170002002c29b805d0a6a019410d8033021a01cc0424001800610cc21780c7002a056c1e58339079207ac134800d000a03d423f85ad000e0184173800106a60e5419e83148023000c01b400f80060054151800d0a0a02e4280400382c600ac08d801b011e00540ad83c903d60f1c168800d000a054c01680c701b60374051805f0232108c1db8041003203fc08582cf0122000c00880a10086012403f807b003a012c00780210046052c012831f0636007c12c81170075008e011814906160cc2010c0570051000e07a8153076e042c07f84230032046c06180bd04ee000c01a80550042009c1a0801e805b00ac069800d09fd00ae0c9851b0a32065c0b1811b0052054c04340298bb2063200ac005002a064c0ca80590a62034c29e4015800a1492009c15105820e2419181a506f20ccc126825d04a200fc017400d8036011c014805b054602e4294800d00b60a8c05c806708fd0036009819500b6056c1e58339078e0a8c0028059001a0a8c05c85288027016c1ba400d81ee01340d080b9086210d4038823504d20d24016805f00de01ac29c8109011a081c19d8345012e0d4c18b830502a602b402881310662169409a836b06d214dc006821f018a01040098015009d00a60ca800500a600a4092808880530014015802880a70654002806303261582026c09502c202c2023c19502f6018c01bc1930a7d00b605581a101c603dc16180e501ce0a5414c85d901f20d1400f806c80570014054401b832a0164016802b00360a8c05c84a6805700ac016c4a501be065c00280f302a6169200dc01b01260e0c03a402b800a01e200dc19f097a034c25b400582c600b400d800501fa014c015826506920e3410e815706660cd418b830501160f7c1dc402b82c600ac00d800501fa0ab41c6821d02e204440ab828b0812101c1b0804c8057006c00280fd01b2041c25b400582c6020c016804701920a9c00d802b01b2020407b826506920e34018811106f20a2c002835506760f441f783f10b920ce4117835301220c1401b80ac810305f40238080810702dc023c17d0326006c01580d9006204441aa83d107e60b5c1da80dc80630e34106800880570264015817d016500ae015838b02fa006c06c802d032615b41c6818b00fa099414580090ace040419d81fd041a011c0d881cf0ad500ae04c817d0139006e00d817d0326140200dc3ab0036064c0c5817d097d006e0c980ed0062062c1c6802d00a609940be846f098200ac023820b0036083426181d1039d006e2df801b0b4100c603e802d806204640be809f005a03f4041409f805a031c0be8031023200e40c982a90aaa0e3410b81df0aa6069c2ab402d82fa00c408c82a90326141c1c6802c807309b40824031807209b4154838d042e0aac05a809f0062128a05bc17d0105027e1c680b7096100ee1b3803a81330e241f0400b82ae002a018c2a904da0d1c06a81b9013e026416f82b1053200c205ac38d020502ce0c9848c80db054c0d080b5018a030407380b300da01bc0848051001a04c2060c1a1016a031405980c0818b068407b828d01c20dcc0a7814d068a0452060c29b00da0dac04640bf8a520b3429840a981be153204ec1930ac5024e0c984c8811b026c0848176810f04c408781328107064c24140818326121a03cc193098d01d60c984b880a712ec0c98053098901ce04a804a80c7037c02c405180a2050a02dc0df02c5014e25a80d3032a12ba027c1bd009e08dc067404f837a06fc0f04043835a010a026c11706660be419a40438356010c002401f864a001400f4045856e04da01fc21b007d010e10781f6807f0bec185403b82ce089a018c0b5034201b2016c0eb03a5005e26580eb09c500561238164801b00fc0e1400b809e08540408331002e0212003c2a70086024c06b4005800e05f40024009855a0b4c089827501e100160038363000a11040d6822500160034134842d002a00b41a48009018a09ec14180c70536018c1f283ff07ea0acc03c400988820014003800d085a09a403a803b00120fd40ca83f68013001c2208005001a10b41348075006200ec004815f01b20044079811900b601e40ac83c90b9210fc022804d024e106a026c08d0bd20762022c419032a113a004c009082d00ee0038005088209a403a803100760fec201845d010e046402d804108be02fc22d403b81a6001a018c0cb00a6034c1fd402d883e118c0ca80d308a9003620e846108b2034c018400b833e001a004c1950899001600480ef080a0014005800d0841002e21080d10105002621082c301560024005802d04ea0ecc054402d800a1084004800d883a037c018400b82f61082004c421000a03bc1d58464800b1084002800781de10d2002c04d035a08940918073023e093c13484410402051c1e38235000a0c0402f803b0252) (q (ReplayFast.packedGroup 3 0xd2415c83f305ae005a002c1d30686001200bc1e9002e123a007c00100061392005c00109c5002600084da800f0024106806f004100160c5838d0002003c0be80050932125c24a81b102da064400f85bc800b000424e4003804a002c1c6821d06f601dc000800f01da062c0b6801b000e000c2df81ff000a1342005c025071a000400583bd08d9009601280d900020e3410e837b00ee12740078499031605b424b81b10b7e07fc002849a804b0364000846d02fa11d41ad80cd01f611cc007800108ee046401880c9008a11e2010c3250041008e000848e804307ec0fc824b0789007e0a98058803300640cd401d8032) (ReplayFast.packedGroup 2 0xc0008007000a02ea001c0010046000c00585c100261382002c00d0002123c0cb8003002a0014008815f036600640b5803d003a03d404d82d8800b0004002400787060032001c001071a000a002c12509ad000e001809909c9000e002800300e20834003400586ee003c156800509be0b140be800906b6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10674 : (runProg 5 (evenMask 217) (s10674,get4 s10674 0) p10674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h16 h28 h30 h32 h60 h64 h78 h84 h87 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u32 (R u28 Z1420 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1426 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1431 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1432 28) 32) 60)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u31 := (R u32 (R u30 (R u28 Z1626 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1636 28) 30) 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s10674 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2051,(R Z4064 u12 12),(R u1 Z18 1)⟩,⟨Z396,(R u45 Z2310 45),Z4807,Z396⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2617 113),(R (R Z5197 u20 20) u84 84),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1411 u92 92),Z3258,(R (R Z6264 u16 16) u31 31),(R Z1411 u92 92)⟩⟩,⟨⟨(R u65 Z115 65),(R u45 (R u43 Z2103 43) 45),(R (R Z4192 u20 20) u84 84),(R u65 Z115 65)⟩,⟨(R Z506 u78 78),(R u45 Z2331 45),(R (R (R Z4937 u12 12) u20 20) u84 84),(R Z506 u78 78)⟩,⟨Z1095,(R u120 Z2821 120),(R (R (R Z5345 u20 20) u26 26) u84 84),Z1095⟩,⟨(R u87 Z1615 87),Z3467,(R Z7026 u64 64),(R u87 Z1615 87)⟩⟩,⟨⟨Z247,(R u43 Z2223 43),(R (R Z4288 u20 20) u84 84),Z247⟩,⟨(R Z616 u92 92),(R u109 (R u107 Z2420 107) 109),(R Z5004 u12 12),(R Z616 u92 92)⟩,⟨(R u87 Z1185 87),(R u126 Z2979 126),(R (R Z5392 u20 20) u84 84),(R u87 Z1185 87)⟩,⟨(R u43 Z1789 43),Z3719,(R u43 Z1789 43),(R u43 Z1789 43)⟩⟩,⟨⟨Z302,(R u43 Z2243 43),(R Z4496 u27 27),Z302⟩,⟨Z752,(R u113 Z2513 113),(R (R (R Z5082 u20 20) u78 78) u84 84),Z752⟩,⟨Z1283,(R u126 (R u109 Z3139 109) 126),(R Z5658 u27 27),Z1283⟩,⟨Z1965,Z3860,Z1965,Z1965⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2060,(R Z4120 u12 12),(R u65 Z27 65)⟩,⟨Z404,(R u109 Z2315 109),(R Z4843 u27 27),Z404⟩,⟨Z926,(R u60 Z2642 60),(R (R (R Z5314 u20 20) u26 26) u84 84),Z926⟩,⟨(R Z1514 u94 94),(R u126 (R u120 Z3292 120) 126),(R Z6356 u24 24),(R Z1514 u94 94)⟩⟩,⟨⟨Z172,(R u109 (R u107 Z2141 107) 109),(R (R (R Z4262 u20 20) u26 26) u84 84),Z172⟩,⟨(R u107 Z542 107),(R u109 Z2356 109),(R (R (R Z4943 u12 12) u20 20) u84 84),(R u107 Z542 107)⟩,⟨(R u30 Z1112 30),(R u120 Z2883 120),(R (R (R Z5352 u20 20) u27 27) u84 84),(R u30 Z1112 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3517,(R (R Z7337 u16 16) u24 24),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨Z276,(R u107 Z2227 107),(R (R Z4296 u20 20) u84 84),Z276⟩,⟨(R u45 Z628 45),(R (R Z2458 u16 16) u64 64),(R Z5011 u12 12),(R u45 Z628 45)⟩,⟨(R u87 Z1192 87),(R u60 (R u43 Z3005 43) 60),(R (R Z5403 u20 20) u84 84),(R u87 Z1192 87)⟩,⟨Z1856,Z3759,Z1856,Z1856⟩⟩,⟨⟨(R u87 Z336 87),(R u60 (R u43 Z2248 43) 60),Z4596,(R u87 Z336 87)⟩,⟨Z808,(R u49 Z2529 49),(R (R Z5118 u26 26) u78 78),Z808⟩,⟨Z1341,(R u126 Z3185 126),Z5731,Z1341⟩,⟨(R Z1994 u118 118),Z3875,(R Z1994 u118 118),(R Z1994 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2088,(R (R (R Z4128 u20 20) u78 78) u84 84),(R u1 Z42 1)⟩,⟨Z459,(R u109 Z2320 109),(R (R (R Z4908 u12 12) u26 26) u78 78),Z459⟩,⟨(R (R Z959 u20 20) u23 23),(R Z2731 u118 118),(R (R Z5319 u20 20) u84 84),(R (R Z959 u20 20) u23 23)⟩,⟨(R u32 (R u30 Z1521 30) 32),Z3325,(R (R Z6464 u24 24) u31 31),(R u32 (R u30 Z1521 30) 32)⟩⟩,⟨⟨Z180,Z2202,(R (R Z4270 u20 20) u84 84),Z180⟩,⟨(R u107 Z551 107),(R u126 (R u109 Z2361 109) 126),(R (R (R Z4979 u12 12) u26 26) u27 27),(R u107 Z551 107)⟩,⟨(R (R Z1143 u94 94) u118 118),(R u120 (R Z2889 u118 118) 120),(R (R (R Z5358 u20 20) u27 27) u84 84),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1742,Z3620,(R (R Z7349 u16 16) u118 118),Z1742⟩⟩,⟨⟨Z292,(R u107 Z2233 107),Z4348,Z292⟩,⟨(R u109 Z660 109),Z2483,(R Z5066 u78 78),(R u109 Z660 109)⟩,⟨(R u87 Z1230 87),(R u60 (R u28 Z3067 28) 60),(R (R Z5587 u26 26) u27 27),(R u87 Z1230 87)⟩,⟨Z1863,Z3765,Z1863,Z1863⟩⟩,⟨⟨Z353,(R u107 Z2272 107),(R Z4751 u78 78),Z353⟩,⟨(R (R Z824 u78 78) u96 96),(R u113 Z2557 113),(R (R Z5137 u27 27) u78 78),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1354 u92 92) u94 94),(R u126 (R (R Z3208 u94 94) u118 118) 126),(R Z6056 u24 24),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2018,Z3883,Z2018,Z2018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2093,(R Z4156 u78 78),(R u65 Z67 65)⟩,⟨Z495,(R u109 Z2327 109),(R (R Z4913 u12 12) u78 78),Z495⟩,⟨(R Z1065 u23 23),(R u120 Z2815 120),(R (R (R (R Z5340 u20 20) u26 26) u27 27) u84 84),(R Z1065 u23 23)⟩,⟨Z1610,Z3452,(R (R Z6492 u24 24) u64 64),Z1610⟩⟩,⟨⟨(R u1 Z206 1),(R u43 Z2213 43),(R (R Z4280 u20 20) u84 84),(R u1 Z206 1)⟩,⟨(R Z612 u92 92),(R u45 (R u43 Z2394 43) 45),(R (R Z4991 u12 12) u27 27),(R Z612 u92 92)⟩,⟨(R u87 Z1179 87),Z2942,(R (R Z5366 u20 20) u84 84),(R u87 Z1179 87)⟩,⟨Z1780,Z3680,(R (R Z7391 u16 16) u64 64),Z1780⟩⟩,⟨⟨(R Z297 u78 78),(R u107 Z2238 107),(R Z4452 u26 26),(R Z297 u78 78)⟩,⟨Z724,(R u49 Z2491 49),(R (R (R (R Z5076 u20 20) u27 27) u78 78) u84 84),Z724⟩,⟨(R (R Z1275 u26 26) u27 27),(R u45 Z3119 45),(R Z5603 u26 26),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u45 Z1892 45),Z3810,(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z384,(R u45 Z2300 45),(R Z4761 u78 78),Z384⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2602 113),(R Z5164 u78 78),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1407 u92 92),(R Z3232 u64 64),(R Z6236 u16 16),(R Z1407 u92 92)⟩,⟨Z2046,(R Z4000 u26 26),Z2046,Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2053,(R (R Z4076 u12 12) u27 27),(R u65 Z20 65)⟩,⟨Z397,(R u45 Z2311 45),(R Z4827 u26 26),Z397⟩,⟨(R u113 (R u65 Z875 65) 113),Z2626,(R (R Z5201 u20 20) u84 84),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1466,Z3260,(R (R Z6280 u16 16) u118 118),Z1466⟩⟩,⟨⟨(R u65 Z117 65),(R u109 (R u107 Z2129 107) 109),(R (R Z4254 u20 20) u84 84),(R u65 Z117 65)⟩,⟨Z512,(R u45 Z2333 45),(R (R (R (R Z4939 u12 12) u20 20) u26 26) u84 84),Z512⟩,⟨(R u30 Z1100 30),(R u120 (R u87 Z2822 87) 120),(R (R (R Z5346 u20 20) u26 26) u84 84),(R u30 Z1100 30)⟩,⟨(R u87 Z1616 87),Z3488,(R (R Z7332 u16 16) u24 24),(R u87 Z1616 87)⟩⟩,⟨⟨Z258,(R u43 Z2224 43),(R (R Z4289 u20 20) u84 84),Z258⟩,⟨(R Z617 u92 92),(R u109 (R u107 Z2421 107) 109),(R Z5005 u12 12),(R Z617 u92 92)⟩,⟨(R u87 Z1188 87),(R u126 Z2989 126),(R (R Z5396 u20 20) u84 84),(R u87 Z1188 87)⟩,⟨(R u107 Z1819 107),Z3735,(R u107 Z1819 107),(R u107 Z1819 107)⟩⟩,⟨⟨Z309,(R u43 Z2244 43),(R Z4512 u27 27),Z309⟩,⟨Z773,(R u113 Z2518 113),(R (R (R Z5083 u20 20) u78 78) u84 84),Z773⟩,⟨Z1284,(R u126 (R u109 Z3141 109) 126),(R Z5662 u27 27),Z1284⟩,⟨(R Z1990 u118 118),Z3861,(R Z1990 u118 118),(R Z1990 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2062,(R (R (R Z4125 u20 20) u78 78) u84 84),(R u65 Z30 65)⟩,⟨Z405,(R u109 Z2316 109),Z4853,Z405⟩,⟨Z927,(R (R Z2678 u84 84) u124 124),(R (R (R Z5315 u20 20) u27 27) u84 84),Z927⟩,⟨(R Z1515 u94 94),(R u126 Z3293 126),(R Z6404 u24 24),(R Z1515 u94 94)⟩⟩,⟨⟨Z174,Z2176,(R (R (R Z4263 u20 20) u26 26) u84 84),Z174⟩,⟨(R u107 Z545 107),(R u109 Z2357 109),(R (R (R Z4947 u12 12) u20 20) u84 84),(R u107 Z545 107)⟩,⟨(R u30 Z1113 30),(R u120 Z2884 120),(R (R (R Z5354 u20 20) u27 27) u84 84),(R u30 Z1113 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3519,(R (R Z7338 u16 16) u24 24),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨Z285,(R u107 Z2228 107),(R Z4320 u26 26),Z285⟩,⟨(R u45 Z631 45),(R (R Z2459 u16 16) u64 64),(R (R (R Z5057 u20 20) u78 78) u84 84),(R u45 Z631 45)⟩,⟨(R u87 Z1197 87),(R u107 Z3041 107),(R (R Z5407 u20 20) u84 84),(R u87 Z1197 87)⟩,⟨Z1858,Z3760,Z1858,Z1858⟩⟩,⟨⟨(R u87 Z340 87),(R u60 (R u43 Z2250 43) 60),Z4624,(R u87 Z340 87)⟩,⟨Z810,(R u113 Z2551 113),(R (R Z5127 u27 27) u78 78),Z810⟩,⟨Z1342,(R u126 Z3196 126),Z5737,Z1342⟩,⟨(R Z1995 u118 118),Z3880,(R Z1995 u118 118),(R Z1995 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z2089 120),(R (R Z4140 u26 26) u78 78),(R u65 Z62 65)⟩,⟨Z477,(R u109 Z2321 109),(R (R (R Z4909 u12 12) u27 27) u78 78),Z477⟩,⟨(R u87 Z979 87),(R (R Z2755 u56 56) u62 62),(R (R Z5321 u20 20) u84 84),(R u87 Z979 87)⟩,⟨(R u32 (R u30 Z1522 30) 32),Z3327,(R Z6472 u24 24),(R u32 (R u30 Z1522 30) 32)⟩⟩,⟨⟨Z185,Z2203,(R (R Z4271 u20 20) u84 84),Z185⟩,⟨(R u107 Z554 107),(R u126 (R u109 Z2363 109) 126),(R (R Z4980 u12 12) u26 26),(R u107 Z554 107)⟩,⟨(R (R Z1145 u94 94) u118 118),(R u120 (R Z2890 u118 118) 120),(R (R (R Z5362 u20 20) u27 27) u84 84),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1768,Z3654,(R (R Z7352 u16 16) u64 64),Z1768⟩⟩,⟨⟨(R Z294 u78 78),(R u107 Z2235 107),Z4352,(R Z294 u78 78)⟩,⟨(R u109 Z663 109),Z2484,(R Z5067 u78 78),(R u109 Z663 109)⟩,⟨(R u120 (R u87 Z1231 87) 120),(R (R u60 Z3073 60) u64 64),(R Z5599 u26 26),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z1879,Z3771,Z1879,Z1879⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R u107 Z2273 107),(R (R Z4755 u26 26) u78 78),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z826 u78 78) u96 96),(R u113 Z2558 113),(R Z5142 u78 78),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R Z6072 u31 31),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2020,Z3885,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z2094 120),(R Z4168 u78 78),(R u65 Z68 65)⟩,⟨Z499,(R u109 Z2328 109),(R (R Z4914 u12 12) u78 78),Z499⟩,⟨(R u87 Z1070 87),(R u120 (R u87 Z2817 87) 120),(R (R (R Z5341 u20 20) u26 26) u84 84),(R u87 Z1070 87)⟩,⟨Z1611,Z3460,(R (R Z6700 u64 64) u118 118),Z1611⟩⟩,⟨⟨(R u65 Z221 65),(R u43 Z2214 43),(R (R Z4281 u20 20) u84 84),(R u65 Z221 65)⟩,⟨Z613,(R u45 (R u43 Z2395 43) 45),(R (R Z4996 u12 12) u27 27),Z613⟩,⟨(R u87 Z1181 87),Z2946,(R (R Z5367 u20 20) u84 84),(R u87 Z1181 87)⟩,⟨Z1781,Z3688,(R (R Z7397 u16 16) u64 64),Z1781⟩⟩,⟨⟨(R Z298 u78 78),(R u107 Z2239 107),(R Z4480 u27 27),(R Z298 u78 78)⟩,⟨(R (R Z747 u16 16) u31 31),(R u49 Z2495 49),(R (R (R Z5077 u20 20) u78 78) u84 84),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1276 u26 26) u27 27),(R u45 Z3121 45),(R Z5631 u26 26),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u109 Z1918 109),Z3817,(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z390,(R u45 Z2301 45),(R Z4762 u78 78),Z390⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2603 113),(R Z5171 u78 78),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1408 u92 92),(R (R Z3234 u31 31) u64 64),(R Z6240 u16 16),(R Z1408 u92 92)⟩,⟨Z2047,(R Z4004 u27 27),Z2047,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2054,(R Z4080 u12 12),(R u65 Z23 65)⟩,⟨Z402,(R u45 Z2312 45),(R Z4832 u26 26),Z402⟩,⟨(R u113 (R u65 Z876 65) 113),Z2628,(R (R Z5207 u20 20) u84 84),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1503,Z3261,(R Z6304 u24 24),Z1503⟩⟩,⟨⟨Z139,(R u109 (R u107 Z2139 107) 109),(R (R Z4256 u20 20) u84 84),Z139⟩,⟨(R u43 Z525 43),(R u45 Z2334 45),(R (R (R (R Z4940 u12 12) u20 20) u27 27) u84 84),(R u43 Z525 43)⟩,⟨Z1101,(R u120 (R u87 Z2823 87) 120),(R (R (R Z5347 u20 20) u26 26) u84 84),Z1101⟩,⟨(R u87 Z1618 87),Z3498,(R (R (R Z7335 u16 16) u24 24) u31 31),(R u87 Z1618 87)⟩⟩,⟨⟨Z261,(R u43 Z2225 43),(R (R Z4291 u20 20) u84 84),Z261⟩,⟨Z618,Z2435,(R Z5006 u12 12),Z618⟩,⟨(R u87 Z1189 87),(R u126 Z2990 126),(R (R Z5398 u20 20) u84 84),(R u87 Z1189 87)⟩,⟨Z1837,Z3756,Z1837,Z1837⟩⟩,⟨⟨(R u87 Z332 87),(R u60 (R u43 Z2245 43) 60),Z4536,(R u87 Z332 87)⟩,⟨Z775,(R u113 Z2521 113),(R (R (R Z5087 u20 20) u78 78) u84 84),Z775⟩,⟨Z1286,(R u109 Z3147 109),(R Z5686 u27 27),Z1286⟩,⟨(R Z1992 u118 118),Z3866,(R Z1992 u118 118),(R Z1992 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2083 120),(R (R (R Z4126 u20 20) u78 78) u84 84),(R u65 Z32 65)⟩,⟨(R u1 Z420 1),(R u109 Z2317 109),Z4858,(R u1 Z420 1)⟩,⟨(R Z932 u84 84),(R u49 Z2682 49),(R (R Z5316 u20 20) u84 84),(R Z932 u84 84)⟩,⟨(R Z1516 u94 94),(R u126 (R u120 Z3304 120) 126),(R Z6436 u118 118),(R Z1516 u94 94)⟩⟩,⟨⟨Z176,Z2177,(R (R (R Z4264 u20 20) u26 26) u84 84),Z176⟩,⟨(R u107 Z547 107),(R u126 (R u109 Z2358 109) 126),(R (R (R Z4951 u12 12) u20 20) u84 84),(R u107 Z547 107)⟩,⟨(R u30 Z1115 30),(R u120 Z2886 120),(R (R (R Z5355 u20 20) u27 27) u84 84),(R u30 Z1115 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3559,(R (R (R Z7339 u16 16) u24 24) u118 118),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨Z286,(R u107 Z2229 107),(R Z4324 u27 27),Z286⟩,⟨(R u45 Z634 45),(R (R Z2460 u16 16) u64 64),(R Z5064 u78 78),(R u45 Z634 45)⟩,⟨(R u87 Z1198 87),(R u107 Z3044 107),(R Z5438 u26 26),(R u87 Z1198 87)⟩,⟨Z1859,Z3763,Z1859,Z1859⟩⟩,⟨⟨(R u87 Z343 87),(R u107 Z2269 107),(R (R Z4733 u12 12) u78 78),(R u87 Z343 87)⟩,⟨Z812,(R u113 Z2552 113),(R (R Z5132 u27 27) u78 78),Z812⟩,⟨Z1343,(R u126 (R Z3205 u118 118) 126),Z5742,Z1343⟩,⟨Z2006,Z3881,Z2006,Z2006⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z2091 120),(R (R Z4142 u27 27) u78 78),(R u65 Z64 65)⟩,⟨Z488,(R u109 Z2324 109),(R (R Z4910 u12 12) u78 78),Z488⟩,⟨(R u87 Z980 87),(R (R Z2756 u56 56) u62 62),(R (R Z5322 u20 20) u84 84),(R u87 Z980 87)⟩,⟨(R u32 (R u30 Z1533 30) 32),Z3328,(R (R Z6480 u24 24) u118 118),(R u32 (R u30 Z1533 30) 32)⟩⟩,⟨⟨(R Z190 u84 84),Z2204,(R (R Z4272 u20 20) u84 84),(R Z190 u84 84)⟩,⟨(R u107 Z557 107),(R u45 (R u43 Z2383 43) 45),(R (R Z4985 u12 12) u26 26),(R u107 Z557 107)⟩,⟨(R (R Z1147 u94 94) u118 118),(R u120 (R Z2892 u118 118) 120),(R (R Z5364 u20 20) u84 84),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1778,Z3672,(R (R Z7382 u16 16) u64 64),Z1778⟩⟩,⟨⟨(R Z295 u78 78),(R u107 Z2236 107),Z4368,(R Z295 u78 78)⟩,⟨(R u109 Z664 109),Z2485,(R (R (R Z5073 u20 20) u78 78) u84 84),(R u109 Z664 109)⟩,⟨(R u120 (R u87 Z1237 87) 120),Z3105,(R Z5600 u26 26),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z1885,Z3773,Z1885,Z1885⟩⟩,⟨⟨Z380,(R u107 Z2275 107),(R Z4757 u78 78),Z380⟩,⟨(R (R Z827 u78 78) u96 96),(R u49 Z2576 49),(R Z5159 u78 78),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R Z1356 u92 92) u94 94),(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z6108 u16 16),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2021,(R Z3980 u78 78),Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z2095 120),(R Z4172 u78 78),(R u65 Z71 65)⟩,⟨Z501,Z2329,(R (R Z4915 u12 12) u78 78),Z501⟩,⟨(R u87 Z1072 87),(R u120 Z2818 120),(R (R (R Z5343 u20 20) u26 26) u84 84),(R u87 Z1072 87)⟩,⟨(R u87 Z1612 87),Z3462,(R (R Z6778 u16 16) u64 64),(R u87 Z1612 87)⟩⟩,⟨⟨(R u65 Z233 65),(R u43 Z2221 43),(R (R Z4283 u20 20) u84 84),(R u65 Z233 65)⟩,⟨(R Z614 u92 92),(R u109 (R u107 Z2409 107) 109),(R (R Z5001 u12 12) u27 27),(R Z614 u92 92)⟩,⟨(R u87 Z1182 87),(R u60 Z2960 60),(R (R Z5368 u20 20) u84 84),(R u87 Z1182 87)⟩,⟨Z1782,Z3708,(R (R Z7672 u24 24) u64 64),Z1782⟩⟩,⟨⟨(R Z299 u78 78),(R u107 Z2240 107),(R Z4484 u27 27),(R Z299 u78 78)⟩,⟨(R (R Z748 u16 16) u31 31),(R u49 Z2505 49),(R (R (R Z5080 u20 20) u78 78) u84 84),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1280 u27 27),(R u126 (R u109 Z3134 109) 126),(R Z5655 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 Z1925 109),Z3830,(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩,⟨⟨Z393,(R u45 Z2307 45),(R (R Z4784 u20 20) u84 84),Z393⟩,⟨(R u49 (R u1 Z850 1) 49),(R u113 Z2604 113),(R (R Z5193 u20 20) u84 84),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1409 u92 92),(R (R Z3235 u31 31) u64 64),(R Z6244 u16 16),(R Z1409 u92 92)⟩,⟨Z2049,Z4016,Z2049,Z2049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2058,(R Z4118 u12 12),(R u65 Z24 65)⟩,⟨Z403,(R u109 Z2313 109),(R Z4838 u27 27),Z403⟩,⟨(R (R Z905 u20 20) u26 26),(R u60 Z2636 60),(R Z5236 u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1513 u94 94),Z3263,(R Z6336 u118 118),(R Z1513 u94 94)⟩⟩,⟨⟨Z141,(R u109 (R u107 Z2140 107) 109),(R (R (R Z4261 u20 20) u26 26) u84 84),Z141⟩,⟨(R u43 Z530 43),(R u45 Z2336 45),(R (R (R Z4941 u12 12) u20 20) u84 84),(R u43 Z530 43)⟩,⟨(R u30 Z1104 30),(R u120 Z2872 120),(R (R (R Z5351 u20 20) u26 26) u84 84),(R u30 Z1104 30)⟩,⟨(R Z1621 u96 96),Z3500,(R (R Z7336 u16 16) u24 24),(R Z1621 u96 96)⟩⟩,⟨⟨Z262,(R u107 Z2226 107),(R (R Z4294 u20 20) u84 84),Z262⟩,⟨(R u45 Z622 45),(R Z2457 u16 16),(R Z5007 u12 12),(R u45 Z622 45)⟩,⟨(R u87 Z1191 87),(R u126 Z2991 126),(R (R Z5402 u20 20) u84 84),(R u87 Z1191 87)⟩,⟨Z1849,Z3758,Z1849,Z1849⟩⟩,⟨⟨(R u87 Z334 87),(R u43 Z2247 43),Z4592,(R u87 Z334 87)⟩,⟨Z776,(R u49 Z2523 49),(R (R (R Z5115 u26 26) u27 27) u78 78),Z776⟩,⟨Z1287,(R u109 Z3150 109),Z5724,Z1287⟩,⟨(R Z1993 u118 118),Z3868,(R Z1993 u118 118),(R Z1993 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z2085 120),(R (R (R Z4127 u20 20) u78 78) u84 84),(R u65 Z34 65)⟩,⟨Z455,(R u109 Z2319 109),(R (R (R (R Z4905 u12 12) u20 20) u78 78) u84 84),Z455⟩,⟨(R Z933 u84 84),(R u113 Z2726 113),(R (R Z5318 u20 20) u84 84),(R Z933 u84 84)⟩,⟨(R Z1517 u94 94),Z3324,(R Z6448 u64 64),(R Z1517 u94 94)⟩⟩,⟨⟨Z178,Z2178,(R (R Z4269 u20 20) u84 84),Z178⟩,⟨(R u107 Z548 107),(R u109 Z2360 109),(R Z4960 u12 12),(R u107 Z548 107)⟩,⟨Z1133,(R u120 (R Z2888 u118 118) 120),(R (R (R Z5357 u20 20) u27 27) u84 84),Z1133⟩,⟨Z1731,Z3561,(R Z7347 u16 16),Z1731⟩⟩,⟨⟨Z289,(R u107 Z2230 107),Z4336,Z289⟩,⟨(R u109 Z657 109),Z2482,(R Z5065 u78 78),(R u109 Z657 109)⟩,⟨(R u87 Z1199 87),(R Z3047 u124 124),Z5487,(R u87 Z1199 87)⟩,⟨Z1862,Z3764,Z1862,Z1862⟩⟩,⟨⟨(R u87 Z346 87),(R u107 Z2270 107),(R Z4740 u12 12),(R u87 Z346 87)⟩,⟨Z821,(R u113 Z2556 113),(R (R Z5133 u27 27) u78 78),Z821⟩,⟨Z1353,(R u126 (R (R Z3206 u94 94) u118 118) 126),(R Z6040 u16 16),Z1353⟩,⟨Z2017,Z3882,Z2017,Z2017⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z2092 120),(R (R Z4144 u27 27) u78 78),(R u65 Z65 65)⟩,⟨Z489,(R u109 Z2325 109),(R (R Z4912 u12 12) u78 78),Z489⟩,⟨(R u87 Z981 87),Z2787,(R (R Z5326 u20 20) u84 84),(R u87 Z981 87)⟩,⟨(R u87 Z1609 87),Z3399,(R Z6484 u24 24),(R u87 Z1609 87)⟩⟩,⟨⟨Z194,(R u43 Z2212 43),(R (R Z4278 u20 20) u84 84),Z194⟩,⟨(R u107 Z558 107),(R u45 (R u43 Z2393 43) 45),(R (R Z4990 u12 12) u26 26),(R u107 Z558 107)⟩,⟨(R u87 Z1176 87),(R u49 Z2911 49),(R (R Z5365 u20 20) u84 84),(R u87 Z1176 87)⟩,⟨Z1779,Z3675,(R (R Z7387 u16 16) u64 64),Z1779⟩⟩,⟨⟨Z296,(R u107 Z2237 107),(R Z4440 u26 26),Z296⟩,⟨(R Z693 u16 16),(R u49 Z2490 49),(R (R (R (R Z5075 u20 20) u26 26) u78 78) u84 84),(R Z693 u16 16)⟩,⟨(R u120 Z1243 120),(R u45 Z3117 45),(R Z5601 u26 26),(R u120 Z1243 120)⟩,⟨Z1887,Z3774,Z1887,Z1887⟩⟩,⟨⟨Z381,(R u107 Z2277 107),(R Z4760 u78 78),Z381⟩,⟨(R (R Z829 u78 78) u96 96),(R u49 Z2588 49),(R Z5160 u78 78),(R (R Z829 u78 78) u96 96)⟩,⟨(R (R Z1359 u92 92) u94 94),Z3211,(R Z6124 u24 24),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2044,Z3992,Z2044,Z2044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2097,(R Z4188 u78 78),(R u1 Z100 1)⟩,⟨Z505,(R u45 Z2330 45),(R (R Z4920 u12 12) u78 78),Z505⟩,⟨(R u87 Z1083 87),(R u120 (R u87 Z2820 87) 120),(R (R (R Z5344 u20 20) u26 26) u84 84),(R u87 Z1083 87)⟩,⟨(R u87 Z1613 87),Z3465,(R (R Z6931 u16 16) u64 64),(R u87 Z1613 87)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z2222 43),(R (R Z4284 u20 20) u84 84),(R u65 Z239 65)⟩,⟨(R Z615 u92 92),(R u109 (R u107 Z2419 107) 109),(R Z5003 u12 12),(R Z615 u92 92)⟩,⟨(R u87 Z1183 87),(R u126 Z2978 126),(R (R Z5372 u20 20) u84 84),(R u87 Z1183 87)⟩,⟨Z1784,Z3712,(R Z7822 u64 64),Z1784⟩⟩,⟨⟨Z300,(R u107 Z2241 107),(R Z4492 u27 27),Z300⟩,⟨(R (R Z749 u16 16) u31 31),(R u113 Z2510 113),(R (R (R Z5081 u20 20) u78 78) u84 84),(R (R Z749 u16 16) u31 31)⟩,⟨Z1281,(R u126 (R u109 Z3137 109) 126),(R Z5657 u27 27),Z1281⟩,⟨Z1939,Z3858,Z1939,Z1939⟩⟩,⟨⟨Z394,(R u45 Z2309 45),(R (R Z4788 u20 20) u84 84),Z394⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2616 113),(R (R (R Z5196 u20 20) u27 27) u84 84),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1410 u92 92),(R (R Z3236 u31 31) u64 64),(R (R Z6248 u16 16) u24 24),(R Z1410 u92 92)⟩,⟨Z2050,(R (R Z4052 u12 12) u78 78),Z2050,Z2050⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10674 ok10674)
