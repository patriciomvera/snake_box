import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s36430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315707) (lf 12349489202) (lf 57349)) (node (lf 8633913990596238000266) (lf 1144026468625399884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 14966620196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272273) (lf 6936741461720796839950) (lf 15101272273) (lf 15101272273))) (node (node (lf 92368171745412) (lf 3326251) (lf 9003074065242245660740) (lf 92368171745412)) (node (lf 61027123585039) (lf 116560715481146) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114947140) (lf 7674476113383164837896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 828760197903564820) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 9371846803936382615596) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 8560136001704948105224) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218401956012) (lf 103365099356196) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88858040197222780681601030) (lf 14228414548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575917) (lf 8855365009061525962828) (lf 4362575917) (lf 4362575917)) (node (lf 5973385289) (lf 9002776796880513089548) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 7010609518202224869418) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 936853188446388286) (lf 1335443)) (node (lf 33538393350157) (lf 100066832859176) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259986953) (lf 950373882396278832) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 7231925395697705566222) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3506497) (lf 130857722298476) (lf 11476787339)) (node (lf 7583703081) (lf 123158724870216) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323533) (lf 8707502788712033533960) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 130851816718356) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1261056275651919880) (lf 3482023) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076653868811560468630) (lf 1080969471201902638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 8781713103371979554824) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735759) (lf 6494019617145101828134) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 57727112241189) (lf 837761900606865448) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148527) (lf 1004399483054063624) (lf 34638576148527) (lf 34638576148527)) (node (lf 761939) (lf 97865930522636) (lf 761939) (lf 761939)) (node (lf 1117027414004498644) (lf 114360618450986) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 16376070260) (lf 11074084997)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 129757338861676) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 8707800029585975410702) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3490125) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 131955623329876) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 6272640657369000624136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 9002776810074652622884) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12684845197) (lf 3416479) (lf 12684845197) (lf 12684845197)) (node (lf 94902964506261946789871642) (lf 9150449853951027707962) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 119311307415701) (lf 828743704692031500) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695761) (lf 7674692302657953431590) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 128104984289447) (lf 918841538581725238) (lf 128104984289447) (lf 128104984289447)) (node (lf 175926223028284) (lf 950362884863918092) (lf 175926223028284) (lf 175926223028284)) (node (lf 1728715) (lf 8707718963693170966540) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 12349472816) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 129754989428796) (lf 10134560903)) (node (lf 61026184060971) (lf 16643981358) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302231115) (lf 14966980688) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 8560027921910960783380) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435924489) (lf 3359067) (lf 5435924489) (lf 5435924489)) (node (lf 7852040213) (lf 7600896320263237877800) (lf 7852040213) (lf 7852040213)) (node (lf 44535523156041) (lf 7010555456314998652936) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 8707664933691781955620) (lf 1941613) (lf 1941613))) (node (node (lf 417827) (lf 12214255651) (lf 417827) (lf 417827)) (node (lf 138001528610987) (lf 8855365002464456196160) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 6272640659568023879692) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 7674638261661448142890) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8560081976655523119240) (lf 1008911880586788928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 122607895691278) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 6936642382528994508814) (lf 14832804045) (lf 14832804045)) (node (lf 136904835801273) (lf 8707800048277673082928) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1106053) (lf 7852630077) (lf 103366038880306) (lf 1106053)) (node (lf 33538393350187) (lf 1117009268907638868) (lf 33538393350187) (lf 33538393350187)) (node (lf 6912811079) (lf 1004399485335765034) (lf 6912811079) (lf 6912811079)) (node (lf 876647) (lf 8781415869095107444750) (lf 876647) (lf 876647))) (node (node (lf 109962438189190) (lf 3506485) (lf 8707908152260916215888) (lf 109962438189190)) (node (lf 3288719405) (lf 139650460008506) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 9002641686692668473352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 97866467393556) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 172037) (lf 3178861) (lf 172037) (lf 172037)) (node (lf 101717107859607) (lf 9371873825534146887724) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 7231979435594699227144) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 8560172045895129923620) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100616656707719) (lf 15033172035) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115557187757) (lf 8855446073854818779212) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120967257) (lf 6936768482219049484300) (lf 8120967257) (lf 8120967257)) (node (lf 66528306159701) (lf 8707709972986590625834) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 872488965) (lf 1148555360443678942) (lf 1044949475108126800) (lf 872488965)) (node (lf 59927477723173) (lf 112161460944936) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 1062965522348212272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 936849887092932622) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 113263388508236) (lf 132503030833321) (lf 132503030833321)) (node (lf 130306960629901) (lf 6567707497755597504520) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 6567788577942053109796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 153937533632520) (lf 3252619) (lf 153937533632520) (lf 153937533632520)) (node (lf 136902151184553) (lf 1117004865827602478) (lf 136902151184553) (lf 136902151184553)) (node (lf 942163) (lf 6272532573176966791180) (lf 942163) (lf 942163)) (node (lf 1144046262788374758) (lf 7010555472807673069606) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26940786647049) (lf 918841537910636588) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405495) (lf 1062965519663857672) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 1062950676525318156) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 129753781469226) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 8560172059089269456956) (lf 13221601413)) (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 1062972120223285308) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 8781695092272004923406) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597698182) (lf 3440975) (lf 9597698182) (lf 9597698182)) (node (lf 1089973376620322978) (lf 136354475212896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967751) (lf 7010510420318724866056) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960491) (lf 6936768495413189017636) (lf 7449960491) (lf 7449960491))) (node (node (lf 1548429) (lf 3539325) (lf 1548429) (lf 1548429)) (node (lf 94905178115550791936065562) (lf 8265096210403906191418) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003002018649834406084) (lf 6125057699778824273932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 103365233573926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101716705222821) (lf 864793393975787578) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421881) (lf 950367282910494732) (lf 106115691421881) (lf 106115691421881)) (node (lf 1663131) (lf 9002893890470824935436) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 8560136023695180660784) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8560172060188781084734) (lf 11208351879)) (node (lf 34637904994319) (lf 109963377180726) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980235) (lf 1099008065611399276) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 90169885884436) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457404407816) (lf 3408225) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 8707655911099364409352) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315497005) (lf 855785095276511268) (lf 7315497005) (lf 7315497005))) (node (node (lf 1466531) (lf 12483584058) (lf 1466531) (lf 1466531)) (node (lf 9224227824150620029098) (lf 9150539929242110165056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728711) (lf 8560036924712169029644) (lf 1728711) (lf 1728711)) (node (lf 8892402629997261095088) (lf 9002803834970951778346) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1400875) (lf 918844280247222307) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 950362885400789012) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 6567779558648170446862) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 8781695110963702595632) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597573) (lf 1711434935858593852) (lf 8781695112063214223410) (lf 1597573)) (node (lf 24741897609229) (lf 1117015863829921888) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 14966669354) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 7010555459613533536270) (lf 1990885) (lf 1990885))) (node (node (lf 1812045835) (lf 3359035) (lf 129756331606096) (lf 1812045835)) (node (lf 62126769446959) (lf 116561118134336) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886871749) (lf 6124958618387998687240) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751456828358694338600) (lf 1062950677062189076) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 116558232961156) (lf 3342701) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322675) (lf 9150666019036560490540) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595529) (lf 9002893888271801679880) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438094895) (lf 8707800041680603316260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 819747502366670982) (lf 16107044931) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105565801365676) (lf 9372062995410194464846) (lf 105565801365676) (lf 105565801365676)) (node (lf 991321) (lf 8560081960708442816524) (lf 991321) (lf 991321)) (node (lf 991349) (lf 8707718980185845383210) (lf 991349) (lf 991349)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 13960151120) (lf 1409392645)) (node (lf 97318390292621) (lf 131952670539816) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877768) (lf 14161412144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 7231970431693979353102) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121270128132100) (lf 3162439) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131953275011240) (lf 136353133035596) (lf 131953275011240) (lf 131953275011240)) (node (lf 8707854109071898132620) (lf 6272631650169745866760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803241) (lf 6494019616045590200356) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 136351858475176) (lf 7822257256844736544822) (lf 136351858475176) (lf 136351858475176)) (node (lf 1728659) (lf 7010402336126691033100) (lf 1728659) (lf 1728659)) (node (lf 1144045712696983758) (lf 9002803832771928522790) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10920688686960707141640) (lf 105564055535662) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 105565935583414) (lf 950349690724188172) (lf 105565935583414) (lf 105565935583414)) (node (lf 1827037) (lf 7010609501709550452748) (lf 1827037) (lf 1827037)) (node (lf 8523800679) (lf 8560090987698906873904) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7231862348606289805445) (lf 3490065) (lf 8707800054874742849596) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 12482723886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 12617244732) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 130851414065166) (lf 16443547845) (lf 16443547845))) (node (node (lf 13825597574) (lf 3375445) (lf 13825597574) (lf 13825597574)) (node (lf 4094058517) (lf 139654620758136) (lf 4094058517) (lf 4094058517)) (node (lf 131405532717199) (lf 6936741458422261956616) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 8707655926492527198244) (lf 15906726091) (lf 15906726091))) (node (node (lf 14832607381) (lf 3441023) (lf 14832607381) (lf 14832607381)) (node (lf 138001528627387) (lf 7600959383852160712768) (lf 138001528627387) (lf 138001528627387)) (node (lf 729159) (lf 828752500785184780) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 127554489745446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 128105521160357) (lf 1008908582051905594) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575601) (lf 14161117196) (lf 12953575601) (lf 12953575601)) (node (lf 6510321741) (lf 8781587004781436207116) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264484952) (lf 103365904662576) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 127556100358206) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 123157516910646) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 15973736558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 828755799856988180) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 9371846801737359360040) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510223439) (lf 8560090965708674318344) (lf 6510223439) (lf 6510223439)) (node (lf 130307900154029) (lf 1098979475154960420) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95119098552453) (lf 13422362659) (lf 95119098552453) (lf 95119098552453)) (node (lf 9224227823600260169882) (lf 7600977402648716738632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 828755799320117260) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 8707664936990316838954) (lf 1990771) (lf 1990771))) (node (node (lf 90068884532267570048622626) (lf 1008916280780783688) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111747322053) (lf 1004399484933111844) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 8707601871202370748430) (lf 2089183) (lf 2089183)) (node (lf 1040507) (lf 129754184122416) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 1062952878501363772) (lf 1597575)) (node (lf 59926403964941) (lf 1144046259834699888) (lf 59926403964941) (lf 59926403964941)) (node (lf 8486430125394151096454) (lf 1004406082808283184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 8707655914397899292686) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3375425) (lf 9003074085033454960744) (lf 10403029131)) (node (lf 62126769446957) (lf 139650862661696) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323589) (lf 6936615357632695353352) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 103364025614356) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12282159251) (lf 3375473) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1080966172666970158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353741) (lf 8707908112678497615880) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 9003074047650059616292) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1035927981061849222) (lf 17046986878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 69823350956091) (lf 950336496316022792) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 96766418878476) (lf 15101272265) (lf 15101272265)) (node (lf 136905641205973) (lf 8707746001783609655338) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 1071986466035187820) (lf 4630683653)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 1062965522482430002) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 104463134605326) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3457353) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 131955220676686) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 7231862342004387381256) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063144) (lf 7010528450110397169700) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269909) (lf 3187075) (lf 1269909) (lf 1269909)) (node (lf 34638710399027) (lf 9150449851752004452406) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762089264516544363790356) (lf 78074720927756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 846777896155971622) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 92919941079177) (lf 123158389325870) (lf 92919941079177) (lf 92919941079177)) (node (lf 139650796044470) (lf 1004399483322499084) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810587) (lf 8707709956493916209164) (lf 1810587) (lf 1810587)) (node (lf 16712130791) (lf 1044936280431722544) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 8781695117560772362300) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 13825065006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 1062965523690389572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 3288457225) (lf 3490133) (lf 3288457225) (lf 3288457225)) (node (lf 7852154901) (lf 918826688060964904) (lf 7852154901) (lf 7852154901)) (node (lf 8781650092566125297806) (lf 8560054936911655288840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 828760198977306660) (lf 16040943787) (lf 16040943787))) (node (node (lf 1835200) (lf 11544059948) (lf 1835200) (lf 1835200)) (node (lf 105015911276715) (lf 9150503900445091135552) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 7674584201973245181964) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 828759099868315690) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 128104984289417) (lf 900827140743299136) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953526449) (lf 1004399483456716814) (lf 12953526449) (lf 12953526449)) (node (lf 761933) (lf 9003074034455920082956) (lf 761933) (lf 761933)) (node (lf 136905775456441) (lf 8560172052492199690288) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4899282953) (lf 3162411) (lf 9002947964452679057476) (lf 4899282953)) (node (lf 61026049810447) (lf 105565599039546) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 828739306377019400) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 828759098391920660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 837764092583591980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5436448841) (lf 1071957875511640072) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 8560136017098110894116) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8412490009117514285188) (lf 13691543628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575931) (lf 9371873840927309676616) (lf 4362575931) (lf 4362575931)) (node (lf 2023575) (lf 7674611223571009454092) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 936849888971980842) (lf 16846332147) (lf 16846332147))) (node (node (lf 129205167038635) (lf 1008918477656555596) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 1004406082002976804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 7674593210272011567118) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833403) (lf 936849889508851762) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 90117) (lf 16846250171) (lf 7010609522600271380530) (lf 90117)) (node (lf 1053944578863022218) (lf 1008922875703066708) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670172895966150788) (lf 122607895887910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 7674611224670521081870) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 109960357789828) (lf 3178801) (lf 129755526299716) (lf 109960357789828)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 8559919828922833928200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 6936777493816350752788) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 172051) (lf 3228009) (lf 172051) (lf 172051)) (node (lf 105015777091751) (lf 7822338316140471222316) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 8707709954294892953608) (lf 6510223433) (lf 6510223433)) (node (lf 1067481769849749676) (lf 8707718976887310499876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88859811120685952419553314) (lf 14228676692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 532541) (lf 9150512914241415659596) (lf 532541) (lf 532541)) (node (lf 8120901717) (lf 93467883945996) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056519836713138) (lf 7231970447087142141994) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 140204578889919) (lf 1098982775032021054) (lf 1597587)) (node (lf 59927477755949) (lf 102265856147496) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 1004417077924724784) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 8560090969007209201678) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3522881) (lf 134156257230956) (lf 13624270987)) (node (lf 7583834161) (lf 131954818023496) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629957) (lf 8781289765007005958152) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803301) (lf 134150351650836) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 153937533648916) (lf 3506545) (lf 153937533648916) (lf 153937533648916)) (node (lf 106115288719529) (lf 1144019866924613678) (lf 106115288719529) (lf 106115288719529)) (node (lf 1080987069898670280) (lf 129751499767816) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 6567806593440074252326) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26940786663433) (lf 900827139132686376) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705591) (lf 950357387037261832) (lf 69823216705591) (lf 69823216705591)) (node (lf 761931) (lf 846777894411141132) (lf 761931) (lf 761931)) (node (lf 134706416615636) (lf 8707908131370195288106) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221568645) (lf 3178765) (lf 8707718990081450033212) (lf 13221568645)) (node (lf 130304007577765) (lf 113261241024556) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1728696) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 8781587005880947834894) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301723147) (lf 3539277) (lf 5301723147) (lf 5301723147)) (node (lf 133602945163411) (lf 136353669906516) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300615) (lf 6494001586253917896712) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227))) (node (node (lf 1220749) (lf 3441021) (lf 1220749) (lf 1220749)) (node (lf 94905178124558541550665770) (lf 9371810782835944980538) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704738771093) (lf 6936642381429482881036) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 8560136018197622521894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101716168335497) (lf 954870335600754742) (lf 101716168335497) (lf 101716168335497)) (node (lf 1441187619047702576) (lf 1004406080392364044) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056403) (lf 104463000387596) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 7010609521500759752752) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 130854501072956) (lf 11208302727)) (node (lf 34637904994343) (lf 17046683694) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996939) (lf 1062977069569114216) (lf 5167996939) (lf 5167996939)) (node (lf 7986798631) (lf 8707601874500905631764) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436219405) (lf 3490139) (lf 5436219405) (lf 5436219405)) (node (lf 1387172460931465252) (lf 7379562412976084877352) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 53331750412365) (lf 7231916385199915925512) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194637) (lf 9002812838871671652388) (lf 7584194637) (lf 7584194637))) (node (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 102816351084699) (lf 9371873836529263165504) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 6494001588452941152268) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 8560081977201117233194) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8560118005452542083208) (lf 1008913531800387648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630403) (lf 950362884998135822) (lf 1630403) (lf 1630403)) (node (lf 1810645) (lf 81373390077966) (lf 1810645) (lf 1810645)) (node (lf 1121531563521933528) (lf 8781587024572645507120) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138821) (lf 1711434936395595868) (lf 104465550524466) (lf 1138821)) (node (lf 26941055131661) (lf 1144030864524427348) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 950362886877184042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 93468018163726) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109962438189188) (lf 3359031) (lf 8781695128555888640080) (lf 109962438189188)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082885) (lf 76974940848136) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820872) (lf 846777894948012052) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 696341) (lf 3195245) (lf 696341) (lf 696341)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 8560145008904202862600) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574767) (lf 9002893903664964468772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559227) (lf 9150666036628746534988) (lf 12953559227) (lf 12953559227)) (node (lf 794713) (lf 7010555458514021908492) (lf 794713) (lf 794713)) (node (lf 8121131123) (lf 8781496949281563050026) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1409359877) (lf 1148555360443547838) (lf 1062963873617641552) (lf 1409359877)) (node (lf 59926403915789) (lf 113260972589096) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 1062972119417978928) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1071957875914293262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 116561923440716) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 6936642379230459625480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899561) (lf 828753601907441700) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (node (lf 105565532897448) (lf 1008919572671741998) (lf 105565532897448) (lf 105565532897448)) (node (lf 1745107) (lf 6493893502061884063756) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 8560081975002093977638) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 57727649128485) (lf 1080971124496269356) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117051) (lf 14161084424) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 1071957875780075532) (lf 614427) (lf 614427)) (node (lf 8121147447) (lf 134151828045866) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 9002893916859104002108) (lf 11074183301)) (node (lf 130304812884133) (lf 136350985551916) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 1071972722408276028) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 127552879132686) (lf 16443613413) (lf 16443613413))) (node (node (lf 113259295359110) (lf 3457359) (lf 113259295359110) (lf 113259295359110)) (node (lf 1089971177395601554) (lf 139653010145376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 8560036922513145774088) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 7010555471708161441828) (lf 7181262891) (lf 7181262891))) (node (node (lf 1810573) (lf 3359103) (lf 1810573) (lf 1810573)) (node (lf 105016045559987) (lf 8855446063959214129210) (lf 105016045559987) (lf 105016045559987)) (node (lf 8117540287063797563540) (lf 6272631652368769122316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 107763280150566) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 97318121808009) (lf 900827140340645946) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575613) (lf 1044951121422778380) (lf 12953575613) (lf 12953575613)) (node (lf 2056347) (lf 107761535320076) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 8707709976285125509168) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 107764890763326) (lf 13355835527)) (node (lf 61027123601455) (lf 112162400469046) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772278987) (lf 15839420524) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 6567788569145960087572) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023082331226124) (lf 3440993) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 34638307680295) (lf 7527172394363048755240) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843434569) (lf 8781442887394336833544) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 936849888569327652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1351717) (lf 13087752250) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029082) (lf 9371900858127027437632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023635) (lf 91268860657676) (lf 2023635) (lf 2023635)) (node (lf 1085498367919390896) (lf 96768432144426) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 25841543503883) (lf 918844288233209928) (lf 25841543503883) (lf 25841543503883)) (node (lf 97926681079912863791333380) (lf 1062965520469164052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 6936714440123032567822) (lf 1040479) (lf 1040479)) (node (lf 1121531562716496056) (lf 127555160834096) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1138823) (lf 14020074998952721350716) (lf 127555295051826) (lf 1138823)) (node (lf 59926403964965) (lf 1117015865977405536) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503843527) (lf 116010826203184) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 7231916388498450808846) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3391803) (lf 130855843250256) (lf 2885787659)) (node (lf 7583703087) (lf 123158187999296) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 6272532570977943535624) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487591464) (lf 1098979474081218580) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1237015) (lf 3162479) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9372026947921477763116) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353743) (lf 107761266884616) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567834702) (lf 114360215797796) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1035927981128999074) (lf 16107724912) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 8707655913298387664908) (lf 15101272277) (lf 15101272277)) (node (lf 8121131093) (lf 104465013653546) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 1062977067757174888) (lf 2483134469)) (node (lf 130304007577771) (lf 136350717116456) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 11811938352) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 7674692289463813898254) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3375433) (lf 11610988683) (lf 11610988683)) (node (lf 131954281685164) (lf 139651667968076) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854107422429315212) (lf 6493992579054663139336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789159081) (lf 6567806592340562624548) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1532059) (lf 3473785) (lf 1532059) (lf 1532059)) (node (lf 1116998273120780456) (lf 8264979114614571089974) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1744981) (lf 7674485122781442850828) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 96768163708966) (lf 1974385) (lf 1974385))) (node (node (lf 10920940892388331929608) (lf 107215269134382) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1144019871287689398) (lf 1004392886252634124) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1810643) (lf 7231970430594467725324) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 8707664940288851722288) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1105927) (lf 3522833) (lf 8781587031169715273788) (lf 1105927)) (node (lf 8707655931444491223180) (lf 12885426222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 14966816828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 134149948997646) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739465) (lf 3391829) (lf 1006739465) (lf 1006739465)) (node (lf 7852236851) (lf 837761893560336424) (lf 7852236851) (lf 7852236851)) (node (lf 131405532684431) (lf 7010528434717234380808) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 8781442902787499622436) (lf 15906726059) (lf 15906726059))) (node (node (lf 14832607373) (lf 3473791) (lf 14832607373) (lf 14832607373)) (node (lf 103916399648939) (lf 8855337980866691924032) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 6936714439023520940044) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 8781713119864653971494) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 128104447385737) (lf 1080966176089964602) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171377) (lf 14966423564) (lf 106115557171377) (lf 106115557171377)) (node (lf 794717) (lf 114358605185036) (lf 794717) (lf 794717)) (node (lf 1693419988130267224) (lf 8707718983484380266544) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1122313) (lf 3326247) (lf 129755123646526) (lf 1122313)) (node (lf 61026049810471) (lf 131953610063926) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 5239505895649074839560) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 6936741465019331723284) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3539297) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 8855355982071061905448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7583965263) (lf 97865662087176) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823949) (lf 12349374500) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 125905692598437) (lf 13423108168) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 8265060189303468556360) (lf 1548349) (lf 1548349)) (node (lf 1826967) (lf 6936741460621285212172) (lf 1826967) (lf 1826967)) (node (lf 7852679219) (lf 97867943788586) (lf 7852679219) (lf 7852679219))) (node (node (lf 90068884478223274941366282) (lf 1080973874818842696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713432342661) (lf 116010826104868) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 8781388847497343172622) (lf 1843297) (lf 1843297)) (node (lf 1007723) (lf 130853695766576) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 1071960077756121148) (lf 1204363)) (node (lf 33538393350181) (lf 1144050657881211000) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 950363986791481392) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 8781442890692871716878) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3408193) (lf 129757942218856) (lf 11476770955)) (node (lf 7583703085) (lf 112163608428616) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 7010402333927667777544) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404841) (lf 104463537258516) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282159239) (lf 3408241) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 918839882200645678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 8781695088973470040072) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 129753378816036) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1384489) (lf 17047249022) (lf 1384489) (lf 1384489)) (node (lf 35738356211759) (lf 1004379691844468744) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711950553) (lf 828760197366693900) (lf 16711950553) (lf 16711950553)) (node (lf 1117027414004498644) (lf 107763548586026) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1099008063799459948) (lf 4630814725)) (node (lf 130304812884139) (lf 102266124582956) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455614601) (lf 116011094704188) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 7674728318260832927758) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3490121) (lf 13758472325) (lf 13758472325)) (node (lf 3959873587) (lf 136353267253326) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 7674611236765148987428) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1269901) (lf 3219847) (lf 1269901) (lf 1269901)) (node (lf 34638710399019) (lf 9371810780636921724982) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632852) (lf 6051198665889813790732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 936849888703545382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 128104447402149) (lf 131954482479150) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581121) (lf 950357387305697292) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 8781496932788888633356) (lf 1827019) (lf 1827019)) (node (lf 16712130743) (lf 1062950678941237296) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2617434119) (lf 3473689) (lf 127555966140476) (lf 2617434119)) (node (lf 26941189349415) (lf 14227767342) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 14161576004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 6567779561946705330196) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940873) (lf 3359063) (lf 5435940873) (lf 5435940873)) (node (lf 4093943829) (lf 1080956277062221864) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092566125265038) (lf 93467615510536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 6936777502612443775012) (lf 16846250155) (lf 16846250155))) (node (node (lf 303139) (lf 13087637548) (lf 303139) (lf 303139)) (node (lf 105015911276699) (lf 9371864829330008408128) (lf 105015911276699) (lf 105015911276699)) (node (lf 974871) (lf 8707601870102859120652) (lf 974871) (lf 974871)) (node (lf 132507191877809) (lf 6936768498711723900970) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 128105521160329) (lf 918841539252813888) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194305118384) (lf 950357387439915022) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305045) (lf 129751768203276) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 8707746005082144538672) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4899282953) (lf 3195179) (lf 114362363281476) (lf 4899282953)) (node (lf 34637770711055) (lf 109963645616186) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 6936606350433440595976) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 6936768486617095995412) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 918828887084220460) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 12349145096) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 8707709969688055742500) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1026913085091496068) (lf 13691805772) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4094124077) (lf 8265096218100487585864) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002143725928598) (lf 8560054939110678544396) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 1062950678538584106) (lf 16443662515) (lf 16443662515))) (node (node (lf 837764100167843978) (lf 1008918479804039244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670172896167502018) (lf 1062965521542905892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 8560036925811680657422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816755) (lf 1062950679075455026) (lf 17114816755) (lf 17114816755)))))) (node (node (node (node (node (lf 90119) (lf 1144052310303654074) (lf 8781496953679609561138) (lf 90119)) (node (lf 1417261) (lf 1008922877850550356) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 950362886608748582) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8560054940210190172174) (lf 843877) (lf 843877))) (node (node (lf 900812293645844612) (lf 3326257) (lf 130855037943876) (lf 900812293645844612)) (node (lf 26941189365801) (lf 131953878499386) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827885064449117683724) (lf 8707493781512778776584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642281) (lf 8781451901190661357588) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5704425491) (lf 3309929) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091735) (lf 8855355984270085161004) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965257) (lf 8781496930589865377800) (lf 7583965257) (lf 7583965257)) (node (lf 1080994217999302828) (lf 104464611000356) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 88859811084653856798556166) (lf 15033172003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575917) (lf 9150539935839179931724) (lf 4362575917) (lf 4362575917)) (node (lf 729173) (lf 6567833600744187363340) (lf 729173) (lf 729173)) (node (lf 2007157) (lf 7674692304856976687146) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 140204578824383) (lf 12752191550) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 105564391079976) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1044951123838697520) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 97866064740366) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3547567) (lf 134156391448686) (lf 11476885643)) (node (lf 91882494649641645491191848) (lf 136352864600136) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121509793800333) (lf 78074452492296) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 6272640672762163413028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1261056275651919880) (lf 3539313) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136902151184567) (lf 1117002666804314158) (lf 136902151184567) (lf 136902151184567)) (node (lf 1080987069898653896) (lf 130851011411976) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773452495) (lf 6567833615037838524454) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 57727649128487) (lf 1008898686447255592) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705583) (lf 950362884595482632) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007709) (lf 855785093665898508) (lf 1007709) (lf 1007709)) (node (lf 136355885383892) (lf 127554758180906) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 104466221613116) (lf 10000375941)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906181) (lf 950373883201585212) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301723143) (lf 3359055) (lf 5301723143) (lf 5301723143)) (node (lf 133603213598867) (lf 139652204838996) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967755) (lf 828753600028393480) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976939) (lf 6567833613938326896676) (lf 7449976939) (lf 7449976939))) (node (node (lf 1548437) (lf 3473789) (lf 1548437) (lf 1548437)) (node (lf 94905178124558541550665754) (lf 7822320309438543102010) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705007206549) (lf 8707529812508821061644) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 8707709970787567370278) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 128105521160359) (lf 1008906383028650038) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223028272) (lf 950363984375562252) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728667) (lf 7674728317161321299980) (lf 1728667) (lf 1728667)) (node (lf 16577781943) (lf 7231970450385677025328) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 134153036005436) (lf 13355786375)) (node (lf 26941189316623) (lf 102266795671606) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 15570985064) (lf 13893214411) (lf 13893214411)) (node (lf 6912794663) (lf 8781388850795878055956) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219401) (lf 3318163) (lf 5436219401) (lf 5436219401)) (node (lf 1387172460931465236) (lf 7527136365566029725736) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 62127843434573) (lf 7674638242969750470664) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194605) (lf 97867541135396) (lf 7584194605) (lf 7584194605))) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 138001260109995) (lf 8265096213702441074752) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 6936723446222775697420) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587536) (lf 8707655929791062081578) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8560118009301034123400) (lf 1080971125838446656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663171) (lf 1004417075643023374) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 6272631653468280750094) (lf 1810637) (lf 1810637)) (node (lf 1121531563521933496) (lf 114361021104176) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204357) (lf 1711434936395595836) (lf 9002893911361545863218) (lf 1204357)) (node (lf 59926672416811) (lf 1144030866671910996) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893181639) (lf 1004406082405629994) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 828759097989267470) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3408183) (lf 127557308317776) (lf 1138699)) (node (lf 3288719401) (lf 112163071557696) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 5460875831733246869512) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205487820840) (lf 855785094202769428) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14295408787) (lf 3244397) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 104462731952136) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856700463) (lf 107763145932836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 127004935774343) (lf 16107044899) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685107373) (lf 9372062994310682837068) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 7231916387398939181068) (lf 8120901705) (lf 8120901705)) (node (lf 7852679253) (lf 9002857878166480322602) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483101701) (lf 1148555359906676926) (lf 1071971072872398928) (lf 2483101701)) (node (lf 59927477723149) (lf 116559507521576) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877828) (lf 1071979318672736304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 12349194254) (lf 1876069) (lf 1876069))) (node (node (lf 5167489035) (lf 3293509) (lf 5167489035) (lf 5167489035)) (node (lf 132504104607913) (lf 123158993305676) (lf 132504104607913) (lf 132504104607913)) (node (lf 8117504253868195217548) (lf 81372987424776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 8560036937906308562980) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1270046982567772170) (lf 3408249) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1116998273120780456) (lf 1080980466318344238) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728707) (lf 828740406157099020) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374734) (lf 8707655927592038826022) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 57727112224777) (lf 100066497314862) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117047) (lf 14966390792) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 1098979473544347660) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 828760199782613040) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 107764756545596) (lf 13221666949)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 12617146428) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 8781713106670514438158) (lf 15906676933) (lf 15906676933))) (node (node (lf 113259295359110) (lf 3490127) (lf 113259295359110) (lf 113259295359110)) (node (lf 1089973376418857106) (lf 136355548954736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405666967695) (lf 91268592222216) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 7674638258362913259556) (lf 16040960235) (lf 16040960235))) (node (node (lf 1810621) (lf 3383707) (lf 1810621) (lf 1810621)) (node (lf 105016045559979) (lf 9372062984415078187066) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002018649834406036) (lf 6493992581253686394892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488242360368) (lf 114360350015526) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 128104984289445) (lf 918841538850160698) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 1062972117002059788) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956932425629850) (lf 8560226075896518934540) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 8781496952580097933360) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8560226103384309628990) (lf 11208417415)) (node (lf 61026184060943) (lf 113261912113206) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 15839518828) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 91269397528596) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023082331226120) (lf 3473761) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 30239992635415) (lf 7822320299542938452008) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 96766150443016) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873101) (lf 1062950678135930916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3020234789) (lf 12886237248) (lf 3020234789) (lf 3020234789)) (node (lf 9224227824150619963546) (lf 9371954901322555981888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728663) (lf 6494019602851450667020) (lf 1728663) (lf 1728663)) (node (lf 1085498367650955440) (lf 828760199379959850) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 58827026571307) (lf 954873085252239432) (lf 58827026571307) (lf 58827026571307)) (node (lf 97926681115941660810297348) (lf 1004396186398179364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 7231862345302922264590) (lf 1843423) (lf 1843423)) (node (lf 1121530463204868280) (lf 8781713125362212110384) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1204359) (lf 1711431637323710524) (lf 134152364916786) (lf 1204359)) (node (lf 33538124898317) (lf 1144037461594194016) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165191) (lf 122607895969840) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 7674638246268285353998) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3440955) (lf 134154378182736) (lf 2885804043)) (node (lf 3288703017) (lf 131954281152576) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871693) (lf 6493893499862860808200) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205353373736) (lf 12349243412) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 450583) (lf 3244399) (lf 450583) (lf 450583)) (node (lf 135802505322663) (lf 9372062976718496792620) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 8707800026287440527368) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361578709332567834670) (lf 8707908128071660404772) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1035920284480454790) (lf 16644333688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244535) (lf 9150666041026793046100) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 8781442889593360089100) (lf 14564368585) (lf 14564368585)) (node (lf 958549) (lf 7674728333653995716650) (lf 958549) (lf 958549)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 1071984267011932264) (lf 4630618117)) (node (lf 103915460059301) (lf 139649252048936) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147973) (lf 14966718512) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 8707709957593427836942) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472331) (lf 3408201) (lf 13758472331) (lf 13758472331)) (node (lf 131954281685160) (lf 116562057658446) (lf 131954281685160) (lf 131954281685160)) (node (lf 8707854109071898083468) (lf 6567779555349635563528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835670185) (lf 828755800930730020) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12550627475) (lf 3506553) (lf 12550627475) (lf 12550627475)) (node (lf 136352328261800) (lf 7527136373262611120182) (lf 136352328261800) (lf 136352328261800)) (node (lf 64327135043605) (lf 8559928838321111941132) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 6936777503711955402790) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97318121824421) (lf 116561319460910) (lf 97318121824421) (lf 97318121824421)) (node (lf 139650863194298) (lf 950350790235832332) (lf 139650863194298) (lf 139650863194298)) (node (lf 1810635) (lf 7674692288364302270476) (lf 1810635) (lf 1810635)) (node (lf 16712130803) (lf 846777896827060272) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 114361826410556) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 13422362670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 12751364158) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 6125057704176870785044) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457229) (lf 3424597) (lf 3288457229) (lf 3288457229)) (node (lf 3422855189) (lf 864783491727212584) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092566125297862) (lf 7231889363602151653384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 9002803831672416895012) (lf 16846282987) (lf 16846282987))) (node (node (lf 990895282450497676) (lf 3506559) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 103916399648923) (lf 8265060184905422045248) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 7010501415318493364236) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 134151559610406) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101716705222793) (lf 1080971125435793466) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953559225) (lf 950349690858405902) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 8707908114877520871436) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554793) (lf 104465416306736) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 335881) (lf 3424553) (lf 130854635290686) (lf 335881)) (node (lf 34637770743823) (lf 136351656640566) (lf 34637770743823) (lf 34637770743823)) (node (lf 42336231399437) (lf 6272523563778688778248) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 8707628896098669903892) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812127763) (lf 3162467) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 9371864816135868874792) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750395977) (lf 855785093397463048) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 7010609514903689986084) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774711505958748292) (lf 13422362691) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362575931) (lf 8855355999663247949896) (lf 4362575931) (lf 4362575931)) (node (lf 2023623) (lf 7010528436916257636364) (lf 2023623) (lf 2023623)) (node (lf 111830139851395719213236274) (lf 846777896424407082) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 90068884532266470469812234) (lf 1117002671837872200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 122607895871524) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 90169483231246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007675) (lf 134152230699056) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 1098981675520393276) (lf 1335435)) (node (lf 26941055082509) (lf 94569274638376) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1004407182319927344) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 96766553096206) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3440961) (lf 130857453863016) (lf 13624254603)) (node (lf 4362477609) (lf 113263120072776) (lf 4362477609) (lf 4362477609)) (node (lf 130306960662733) (lf 7674485120582419595272) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915977) (lf 127553281785876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 100065692762246) (lf 3441009) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 927847081589604398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 9003056017858387312648) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735783) (lf 130852890460196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26940786663461) (lf 92369915854888) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956087) (lf 950349690455752712) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885001) (lf 6936777489418304241676) (lf 16711885001) (lf 16711885001)) (node (lf 136355885498596) (lf 8560226092389193351210) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 15839199340) (lf 9463472261)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 116012436881488) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 107761669537806) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734477) (lf 3375437) (lf 13758734477) (lf 13758734477)) (node (lf 7717969971) (lf 139651802185806) (lf 7717969971) (lf 7717969971)) (node (lf 100948774286038799349235726) (lf 8707601867903835865096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 8560054952304818077732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1548443) (lf 3375485) (lf 1548443) (lf 1548443)) (node (lf 33539064487979) (lf 9371900852629469298742) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007239381) (lf 6272559594774731063308) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856913457) (lf 1044936279760633894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101716705222823) (lf 136352529055790) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047702576) (lf 116010825908236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056415) (lf 9002857861673805905932) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 1071957878195994672) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 8781713131959281877052) (lf 4765048839)) (node (lf 34637904994347) (lf 15033172014) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443753096) (lf 14966882372) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986815079) (lf 828752501322055700) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436219407) (lf 3424599) (lf 5436219407) (lf 5436219407)) (node (lf 7852236837) (lf 7379535391378320605224) (lf 7852236837) (lf 7852236837)) (node (lf 8781650092016033906830) (lf 828759097586614280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 7231925407792333471780) (lf 15772246187) (lf 15772246187))) (node (node (lf 319523) (lf 1335342) (lf 319523) (lf 319523)) (node (lf 138001528610995) (lf 7822347334334842257472) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038938879508502) (lf 9002749775282748817420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856721) (lf 7010555475006696325162) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6789194545579406164104) (lf 954868679756505152) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 101164599894030) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 130851279847436) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 107763951239216) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 110512261111943) (lf 3244331) (lf 8707908145663846449220) (lf 110512261111943)) (node (lf 61027123585063) (lf 112162668904506) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162573) (lf 7010393326728413020168) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642343) (lf 8707655917696434176020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 3342691) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 9371783753541599313964) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 7231970428395444469768) (lf 6510223437) (lf 6510223437)) (node (lf 1080994218402152620) (lf 8781496945983028166692) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1026915284114751620) (lf 13826023502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 499771) (lf 9150539933640156676168) (lf 499771) (lf 499771)) (node (lf 1777753) (lf 8707628891700623392780) (lf 1777753) (lf 1777753)) (node (lf 16846348531) (lf 1098979475557613610) (lf 16846348531) (lf 16846348531))) (node (node (lf 1053944578930204834) (lf 1080976073842098252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7822338331541218279556) (lf 1062972118612672548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 8707610878401625505806) (lf 15101305049) (lf 15101305049)) (node (lf 17114816747) (lf 1071957878330212402) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8255348845) (lf 9002857882564526833714) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1080980471888609364) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 1062965521677123622) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 8707628892800135020558) (lf 876645) (lf 876645))) (node (node (lf 900812293645844612) (lf 3391797) (lf 134153572876356) (lf 900812293645844612)) (node (lf 35737416622125) (lf 136351925076026) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 8781280757807751200776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129453998121) (lf 9002812830075578630164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5704425491) (lf 3342697) (lf 5704425491) (lf 5704425491)) (node (lf 135802505339063) (lf 9150512896649229615148) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096337) (lf 103363220307976) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 7674728330355460833316) (lf 1957999) (lf 1957999))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 499757) (lf 9371900864724097204300) (lf 499757) (lf 499757)) (node (lf 6510288969) (lf 828759097855049740) (lf 6510288969) (lf 6510288969)) (node (lf 8121131123) (lf 8560136020396645777450) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1089541) (lf 140204310388927) (lf 13154844740) (lf 1089541)) (node (lf 33538124849165) (lf 109962437656616) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745221) (lf 1044957720908464176) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 846777894545358862) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3178821) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766697) (lf 139651399532616) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886822541) (lf 6051198663690790535176) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 6494001601647080685604) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 153937533648904) (lf 3359091) (lf 153937533648904) (lf 153937533648904)) (node (lf 136901614297257) (lf 927853678659469358) (lf 136901614297257) (lf 136901614297257)) (node (lf 696403) (lf 134149546344456) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 828759099599880230) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 57727112241161) (lf 1080971124227833896) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 1004417075240370184) (lf 69823216672815) (lf 69823216672815)) (node (lf 761883) (lf 936849886958714892) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 9003074050948594499626) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 7674728343549600366652) (lf 11074117765)) (node (lf 130304812916909) (lf 123156845821996) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502109321) (lf 1062965523153518652) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 8707908115977032499214) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301985295) (lf 3408207) (lf 5301985295) (lf 5301985295)) (node (lf 837769598262853778) (lf 131956428636256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300559) (lf 6936723444023752441864) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 828759099465662500) (lf 7315742763) (lf 7315742763))) (node (node (lf 1810581) (lf 3506557) (lf 1810581) (lf 1810581)) (node (lf 94905178124558541550600218) (lf 8855355991966666555450) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134704470204565) (lf 81373255860236) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 8781496947082539794470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 128104447402121) (lf 1116992774085738550) (lf 128104447402121) (lf 128104447402121)) (node (lf 175926223011888) (lf 1004407179904008204) (lf 175926223011888) (lf 175926223011888)) (node (lf 2056395) (lf 8707745985290935238668) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 7674692308155511570480) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 7674728344649111994430) (lf 10134610055)) (node (lf 61026184060967) (lf 105565330604086) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 15571083368) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 9002749779680795328532) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080049508360) (lf 3375457) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1387172460931350548) (lf 7822284270745919422504) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 5436465229) (lf 8560081958509419560968) (lf 5436465229) (lf 5436465229)) (node (lf 62129722466349) (lf 846777896021753892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 7010609527555859234970) (lf 8855392024062220468288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777815) (lf 7674593209172499939340) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587504) (lf 8781442906086034505770) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8560118009301034107016) (lf 1116999922857476160) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1613893) (lf 14161133582) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 6493992582353198022670) (lf 794719) (lf 794719)) (node (lf 1121531563521802424) (lf 8707908134668730171440) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1335429) (lf 1711434936395464764) (lf 114361155321906) (lf 1335429)) (node (lf 33538124898341) (lf 1080987068958376032) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503794375) (lf 14161362986) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 6936768483318561112078) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3522871) (lf 8781713142954398154832) (lf 1006739467)) (node (lf 4362477615) (lf 113262583201856) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082829) (lf 6051171642093026263048) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 936849887495585812) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14295408773) (lf 3309933) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 9371900847131911159852) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573321) (lf 8707745983091911983112) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438324271) (lf 8560226089090658467876) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 127005875298439) (lf 16107462768) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559213) (lf 8265096221399022469198) (lf 12953559213) (lf 12953559213)) (node (lf 729161) (lf 7674638245168773726220) (lf 729161) (lf 729161)) (node (lf 8121131093) (lf 103365502009386) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630585349) (lf 1148553160883421374) (lf 1098992670636671056) (lf 4630585349)) (node (lf 97318390292645) (lf 123156577386536) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 11811840048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 7010609502809062080526) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167751181) (lf 3342661) (lf 5167751181) (lf 5167751181)) (node (lf 105564995944616) (lf 131955086458956) (lf 105564995944616) (lf 105564995944616)) (node (lf 8707800064226900869260) (lf 6125057697579801018376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803273) (lf 91270471270436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1269907) (lf 3424633) (lf 1269907) (lf 1269907)) (node (lf 136352328261814) (lf 1117009263874179118) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990867) (lf 6936615359831718608908) (lf 1990867) (lf 1990867)) (node (lf 1144046262788341966) (lf 8781442903887011250214) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 57727649128457) (lf 102265520603182) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551866551) (lf 950340894631034892) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 12349177868) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986896951) (lf 7010564485504485965872) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 8560226102284798001212) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 12214255662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 14161510460) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 129751902421006) (lf 15906676901) (lf 15906676901))) (node (node (lf 13825597578) (lf 3539279) (lf 13825597578) (lf 13825597578)) (node (lf 4094058533) (lf 139654083887216) (lf 4094058533) (lf 4094058533)) (node (lf 113813078204559) (lf 6494019600652427411464) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 8560081973902582349860) (lf 16846266603) (lf 16846266603))) (node (node (lf 12684796045) (lf 3408255) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559963) (lf 7527172407557188288576) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002017000365523092) (lf 6567779557548658819084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 8707908129171172032550) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101716168319113) (lf 954870335869190202) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575609) (lf 1098994316951322636) (lf 12953575609) (lf 12953575609)) (node (lf 6510321749) (lf 8707800028486463782924) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264583256) (lf 9002857881465015205936) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 114361960628286) (lf 13356032135)) (node (lf 34637770743847) (lf 116560447045686) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772246155) (lf 15973638254) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 6494019607249497178132) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023082331209736) (lf 3490145) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 34638307581975) (lf 8855337967672552390696) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192783) (lf 6936777487219280986120) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 1071957877390688292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224218816401005428890) (lf 9150666030031676768320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827015) (lf 6567806579146423091212) (lf 1827015) (lf 1827015)) (node (lf 1085497268139327664) (lf 7010564482205951082538) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 90067113590792198824411146) (lf 1008916278633300040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943859833552900) (lf 950356289404665892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 8560027918612425900046) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 9003074054247129382960) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 936852088934760508) (lf 1335431)) (node (lf 59927477723179) (lf 1117024662070427760) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503777927) (lf 950362887279837232) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 8560081961807954444302) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3350935) (lf 8781713156148537688168) (lf 9597722763)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301381) (lf 6567680476157833232392) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803303) (lf 9002857866071852417044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3691175955) (lf 3342703) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 1008908577555300398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 114358336749576) (lf 132505178579145) (lf 132505178579145)) (node (lf 110620845065368920025317422) (lf 127554355527716) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8486322021408760414342) (lf 16644595832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244527) (lf 9372063014101892137072) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885013) (lf 9002803818478277361676) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 8560172049193664806954) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 15570763880) (lf 2483200005)) (node (lf 95119232770189) (lf 11543101484) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 950362887414054962) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 103363622961166) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3424585) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080969475564863656) (lf 123159127523406) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1695823) (lf 6936714436824497684488) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 6936741473815424745508) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12550627467) (lf 3539321) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 8781289767206029213708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 7010564480006927826982) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101716168335525) (lf 123156241842222) (lf 101716168335525) (lf 101716168335525)) (node (lf 139650863194294) (lf 950356287794053132) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056413) (lf 8560136003903971360780) (lf 2056413) (lf 2056413)) (node (lf 17114800375) (lf 936849889374634032) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 8707908141265799938108) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 13690830894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 14966833214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 6272631656766815633428) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435940877) (lf 3473749) (lf 5435940877) (lf 5435940877)) (node (lf 7852154917) (lf 900812289283047464) (lf 7852154917) (lf 7852154917)) (node (lf 8191291231262545068174) (lf 7674611221371986198536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 96768029491236) (lf 16040943819) (lf 16040943819))) (node (node (lf 1843393) (lf 3539327) (lf 1843393) (lf 1843393)) (node (lf 138001394393259) (lf 8855355995265201438784) (lf 138001394393259) (lf 138001394393259)) (node (lf 974919) (lf 7231862344203410636812) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 6567833617236861780010) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 128105521225897) (lf 1116999922454822970) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953559217) (lf 950356287928270862) (lf 12953559217) (lf 12953559217)) (node (lf 761941) (lf 127552744914956) (lf 761941) (lf 761941)) (node (lf 136905775554745) (lf 7674728336952530599984) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 598025) (lf 3457321) (lf 134153170223166) (lf 598025)) (node (lf 61027123585067) (lf 139650191573046) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551710733) (lf 6493884492663606050824) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 93468420816916) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 8855392010868080934952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 62127843418185) (lf 1044936277747367944) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 7674692301558441803812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1026915284316102818) (lf 13423370312) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222026797) (lf 8855365006862502707272) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 7231889365801174908940) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 855785095679164458) (lf 16577896691) (lf 16577896691))) (node (node (lf 102815948431499) (lf 1144024269602144328) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 950362886474530852) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 6494001589552452780046) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 846777896961278002) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1597579) (lf 14093884494345342271550) (lf 12617973820) (lf 1597579)) (node (lf 59926672416805) (lf 11274666024) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 950367285326413872) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 6936777490517815869454) (lf 1990891) (lf 1990891))) (node (node (lf 10403045515) (lf 3473729) (lf 134155988795496) (lf 10403045515)) (node (lf 62126769446953) (lf 116561655005256) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510062301325) (lf 8559928836122088685576) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915945) (lf 129752305074196) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 153933104447496) (lf 3457393) (lf 153933104447496) (lf 153933104447496)) (node (lf 9076653869361651826838) (lf 954868679756480558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080978823360118984) (lf 127552476479496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192058063) (lf 134151425392676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 22542605918217) (lf 819747502097350696) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956079) (lf 950356287525617672) (lf 69823350956079) (lf 69823350956079)) (node (lf 778333) (lf 8707664920497642422284) (lf 778333) (lf 778333)) (node (lf 136355885498580) (lf 8707800044979138199594) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 15973417070) (lf 10000343173)) (node (lf 103915728511141) (lf 109962706092076) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 129756533555308) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 8560226076996030562318) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3391821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619585683) (lf 123159530176596) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 8707628904894762926116) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12684845205) (lf 3391869) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115755) (lf 9371954895824997842998) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704738771141) (lf 6493920523659648335884) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856716849) (lf 12349390886) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 97318121824393) (lf 900827140072210486) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047702576) (lf 122607895674892) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826971) (lf 103363488743436) (lf 1826971) (lf 1826971)) (node (lf 16577880247) (lf 1098979475960266800) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 9003074060844199149628) (lf 9597689991)) (node (lf 26941189349391) (lf 16107044910) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 1098992666073096272) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 6936714443421567451156) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288440841) (lf 3473751) (lf 3288440841) (lf 3288440841)) (node (lf 7852236821) (lf 7527109343968265453608) (lf 7852236821) (lf 7852236821)) (node (lf 1712209) (lf 6936768480020026228744) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 8560090981101837107236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 352291) (lf 1597486) (lf 352291) (lf 352291)) (node (lf 105015911211163) (lf 8265069192104676802624) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 90169349013516) (lf 1777875) (lf 1777875)) (node (lf 132507057856689) (lf 7231916403891613597738) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8560118009301034123428) (lf 954870336271843392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 116010825924622) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 134149814779916) (lf 1843421) (lf 1843421)) (node (lf 136905641107641) (lf 8560226095687728234544) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 110512261111941) (lf 3309867) (lf 9003056050843736145988) (lf 110512261111941)) (node (lf 61026049777679) (lf 113262180548666) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 7231754255613330292744) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454243913) (lf 96766955749396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 7527172396562072010796) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965261) (lf 7674692286165279014920) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 9002857874867945439268) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30239724216359) (lf 14227767331) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094124077) (lf 9372062992111659581512) (lf 4094124077) (lf 4094124077)) (node (lf 6510288981) (lf 8781415867995595816972) (lf 6510288981) (lf 6510288981)) (node (lf 16577880243) (lf 12349423658) (lf 16577880243) (lf 16577880243))) (node (node (lf 1053936882281627786) (lf 1117004870861127756) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412634141899923931268) (lf 14161313828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 6494019603950962294798) (lf 15101305041) (lf 15101305041)) (node (lf 17114816699) (lf 1098979476094484530) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p36430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc47888a0a40f0e0c8e652058b3a1abc3f5520391ce48064a6894aa3ff1abc3b751fd8bd61ecc1ce881aa3f71a743f551f98b1617e28fbc81b23eb252c4a68899078147863d9839d23c147ce206845aa3e3436440751ef928224fa8f6c5850a4e175c08591dea3c7161429385cf0216478a8f5c2bb05c947a646c88f1128e203a469c8d3116b250445a51e7901e436485948d5926223528f2c5270afe478e29d90db216547862f587f1239a206c49f8941129d477e29d812310af234c4a08856a3bb1ffc3db85f1075620aa8edc6671051476640785f921b3436449f51d78f6e17c434b862b0ffa1c6441451d58a561e6436a862aa3a71f3c8e8c8ef11e224d28e7c94d113147363f8880ea397165c3f3416f807605ba8e4c5950bc6152a8e3c5e107e2152a8e2c591024d433e23690cea387026c88546778cee19d42bd51c18db21ca28cbc7ff0f8620aa871c1650cee438a494c16512520c2c2bd8677232d24a60b28193065a1ee449451bf8c3e188c07e82cca37b188c30b8063032946ee49a885d91e221728dcc6430d7146de05285cca36b199c0f151b38b3a15ea895c6730db244ac0cc51b18d9e462a8d7c6d303f946b630f86fca3571d7c321866d03821ae28d4c169061a19b40e08192922305a448851a78d9a095a8d2c6c904f202540f951a38cda07048a951a180ce15ea41fc5630aca20fa8cfc6670e51467604a827103e5466e3dd91998b3a1ad43f4519780de06528cac0a103fd464e43c8862a32305a43bd82caa31f05a43c082ca915b2394456518d90da218a8c5c495095217328c4c40f08b5461e32f8690a30b08c404d81faa30719a43155181879a0ad28bfc093016107be12f809503dd42ae36490aa83df056c10381eea2fb1ccc37d517b8e661ae28bcc5950af545de32286baa2eb1d4435d50e380de065a494c6770af51fb602690e28fcb1f942b287ec920724a448151738d9a1bf209ac137026a00928b8c8250e5145be43e883701a145b630f8728906720cc0034835906a001a8b5c64f0df945a632d873d0d19459e36d85cca2cb24a4486440387c2129c201463d87ba18f429a83eea15b058c8565163894612442e6485f824e2106420885ea2c3171c258417b82c619240bd515f8c9e45760b1817aa2b701ac2bd515987c2100a8abc06f0af5455633386baa2a701a40ca51518ca605de0b18176a21f058c887491181f2446241dc83b122121b649c886c9703024c23f8b8103e9453e0b1804f0caa05ea438c9090dd520de41b887091fb182c41d88fca29b0f8c03584d30ce210628a5c6c703e1452637d91478d9e1b442e6415182a217328a2c62b004a063c31580250f8a450e08d831e82fb058c329877b02fa003416551418ef61e7289fc86f10f724ec43d512d836a058c89f81790c1a183c896513f8012002c0ca861703fd44f636981fea277058c005817ca27304cc1b5513782c605f289ac879108544ce1f0804f0caa0ffa898c3e1009e1954200512f82c619240bb4879927221e2896c1952257004c0ff44b58ace0c7a257c4b50b6a12ba894c3e1080600942f284690961449e00a8110a24b43740aa51238162243c423c8e5108d44862ca911f8bc6153288ec845223724a445551198ef60b3288bc093043202c20bac16302e944560b1804f0caa05e2889c90d10cf24a443351118dba029c100510f8ca61dec166800d02f9443642180b091f320dc47c860aa2171b640ff4b818dd61c1643c893912111c06380860f0e0903460af805904e20612067c0cf002603425bbc77b0f412dc65c08b7116ea139c5bb4b7189fe13cc5b8510982d204bc09982cc9703141427c84ed1701334e669909ea20f015c32f818499a7428c39a90a4999333246608ccf04c6334a664d10719920974661510784de096c67051058d6e07343218256a20704c4880c0a70b9943fe3bd86450f3543f62b0855f013e43ee05185cca1f302843698202a1ef1b3439850f5878a22e64978931113920fe2f686011052171c26a46c18d82289c5528685154520f64998935107a20fc45c885d0862156409250f3924222e2360c6c114661a0c51846c18d0e1a2456646bf8d82183435f50f18bda14ac2c9857aa1df06940ce8cbaa1db17b4285846509ad43462f790d0978f1b643954bc5978a2f1c2bd50eb8db607fa874d0e90e8e1d1481950e99f721d047dd50e78daa1c9a872c36f08bb200c400862a88af11742b18456a1c70f842a38651080543860b1865502f91b5636b86d50b99437e23585cd0daa137286ec12f0262009286dc8e90d2b250446946938d2a181434950d9928223a2241c4610905435e0b1816503c5208e2f8857b10461732466c83f119943562cc85ed0a1e433c2da8602a1a717bc20684650a12135a868c40d09b5433e20685ed0a1e135a866c7ff1059432e2f685150bba180a864c4650955431e3ff878105991cbe36c82028e5b1cbc30b872ca18b1f0c1da50c383f607fc09986db06d31b742e6436786d2172c1b350c18cb61b2438b50bf8c8a1ada85ec375078142ee1ca90b985760bd285bc5910f9d42d639d873720ad42ce2f3857f0b9e17e2858c5e70a0e162c2fd50af8ba2179c27e809d8b1617d204cc099013a1732856c04b02f942ae0af8277067607c2854c0f90595429e0ad816e9aaf355c019802d18fd355e6ab80291971) (ReplayFast.packedGroup 6 0x155c21651d588c212ea8d7c04d07fd467638583a7103d452e24685cca257191c1fd4087810e44a601f80430a95441e08d910580ca15ea877c3f92431437e2ed8602a18704640124b81890212ec46288bc929b013489449418f2e475249dd1050d7d24e631c8b809263174c8f3483d8b1e20f2497c16721850be63d982f8924f173c8f249218bde437a48bc04721c1244e16f927c91b3144446c416f8c8205ba485c167235d241e0ae919c91f7059c89548f7834643ba478c1a7220d17ee0af914a830305740c045e78bce17ea0c2c15d0309060e0ae818283e7057c0f941f582be07d20f8c15f03e10fae1ee83ea87db0f741f643ef87ba0fba25ec5e9097914ee293853a8a6f149c29b481b8bd6206a40ec5eb103920662f58818904317ac41044c18bd2130225dc5e9097512fe2f484be8b5f23c42d7485191e2214245dc8f11175237649d88dc906b24ec41a48a9927622a2432c93b10c923d649d890a909f24844274877924221da430c93110c121d6498887491cb24c449748bf928222fa443c941110d1dd64a68774916325344584891929a224244bc897122d238e44b8906915f225c457412d91ca04b2305c9390c15102e49c840a906724e441948e19272244a3bac9270ee9182e47a860a91bf23ec30548dd91ee182a2d7c8e30b5d22c647085ae8abb237c2ae486191ba1572205c8b1081504b6430812ca58b197c0c3c15d030d17d62f385f4a587162c2fbc5e70bed4b0600d82cca57f1dec07d82ff059515262ca85e10a91207e2f5881ea42f1eac85b51db8be2476a8e4c169242d18f629591c8807300e431e51a582be46928cac1672329466e193919aa2a705948a951c382ce470a87cc16721f12dde3298b76a23305a488c52bd8ce62f1a875c16721d543362f890cca18f05a4863472f82ce1cba1fdc3e107f510061f084008f0714bc3c140ff8a6203fa0bcc16302f1065e0b28196833305940cc41fb82ce07ea301c5ed0c0506560b28194832705940c9419182ca06422a7c52b0a9d152e295854a88e30f9423843fd87c20ff21ffc3e107fd135e2f784d688330f8c20c420382ce080a0fec16703f908060b3820083ff059c0ff44d98bde136226ac5ef09a9136e2f784da89bb17bc26e48318be220c2414c5f1105120b62f8882c859b05a416642cb82d20b2a163c169058d0b260b482c8a15305a4854482b8be220aa417c5f1105d48863de9220a34705948d1511182ce4442896c22f2259432e2cc90caa577177c92852b980be020495bc00b01954ad6207857aa5670fa421752b1822a02762c585e7024e48bc04e52af88ca12c242fc85f11e54ab603a811ea55749543e752a9807a02028edc7c123b54a0e0859282a4fb0b847735165887a15ea455d165115522de93e88b6a54f251c460c8f111814a964528946a46f17b491b48b5880e120c21788b5117d4a8e32486baa50305fc7a4407b8b2201ec34492808bf3179c2fc52a18632203a94fc5dd0a1612aa94ec8b9077d4a6e42c8126a533473c1e252978202487a94ac931116d4a4e917811ea52349d4093528f8aa647da940d281024d498e2f587f924c5252e4a685eb1296206a946d1d10fa14a2e3fc85eb07461ecc40d52898a6215ea943c7ab0fa14a1646288b28a73149c29c52838f26477a940c55b0fa149fe203843090972314425527d9262247241cc7b70fcd001e00388e51071442e0b3910aa44f01d409348d9881a489a42dd0f310b5229647888d890a72294429513d80ea33b2462c94d118904a60b3913c823f04a42aa811e85f30e9c17c527ba402246293cc88b113149de091927590b222722a4c52b0a91471e29591c69e5f228c1e3491f9242247a790c7b90d2e1f8a6fbcf211bee09e479742f982fe0be2939c51121a124fe3e78319863224fa938d0bd24ce49be8f7889a91271644449525da4ba1f3a8fbc5eb23ed465e2f89196a4db11942e6526b86f249a63fa879123b149162f385d30fe2491218cc94112590c5e18b85790631499e3fa8791241548ee91d87caa4cb16dc2dc836aa32f0ebc8cb52638f520e648fb5261899a033a92fd1cf0785497634a892ca3b3179c2c485d323b1448629591209127048c8dd90b6911b0bd41a2888d1282224a92dc52707d214da92cc03d017d222e4a6888aa4af24b43e75255a40224aa46dc94d11b61572929c7bd0f8218aa88fc52b223d49462f6851b0b32180a451c8a51145493e3c987cea49b0a3c1e2524b92a6232e49088caa49301dc09352478f221f3a85cc7ab2171491640d92030bf1490e2c686830fa117d62c385010be9490629785cca47f19b435d523d8a6214ac088523b8aae10c291cc7bb0fcd48de2ee85190c0548d603b8120a4670b747725231824648be475885992622162916c6e3214548ae3dc87b50c5548a62ef921ea3eb0e748fa91fca39f473c4a552278e421352912c4cd0e55488e3fe87fb0c55488629787fb0f05153629585e10a99478e3ca91e2a43f14ac2a6454987e215228fcc5e723f1487632186fca437040409152198a561522477c8f111dd485e07c82c6811710442bd40898112002404552158ffe0e428ebc6a323ad45d6333864322e9484e15d9008a4230a441e2520f8fea0de440750038576400a906c7190e3a18aa8f3c38323cd482e1be880ea3bf161429391de911f229444752098782)) (q (ReplayFast.packedGroup 6 0x51a65c991df8216477aa33d3a707d551960ab8323157e1e4c8f6811514e14c1e2c893070245518e8e985f8a8c308741158e7ca8bf1334290545d88c212faa2dc11514e9516603b811ea8af13e484a54038dc2500a92ec78f24b9515637187f51021497692e8536a82f042ca0b5453825e11c42e654518f221fd41be91d88b5f16bc4a351e9a3d214ea444c7fd10610b9629d888905c9513e0fd9442a89b219c422544b8b0a175c3ca933d11aa250c90554498dd220428f5c88923d550363c8940ca887510ca2594491eb6089c6b6544b840e087410d8d72a893083c1088d88a887510c7648d4d042a3ac2a21d4431a96088475b5447840e087c10d8f88a88b083c1098fcaa887082c1048d52a883081c10e8d80a87f03dc08e543d9f9e365c10a8f68a24f0024893543b809650e63299136a86f293c1d28a64a86b50d41d18a50a86b0e841d38a88a867002c00d8110a86301348ac5203a40617daa17c44b087215eaa16c66b0cd215eaa15c58b172550a628484aca84f057c103816ea827083c10d8f6aa467504ca1392332011509e16982d71e01504e78f941320c9252e4a585f6a84b193c1269136a847045409152ab8f2617549af453987d214e240dc7910fe24aac40d4b3d8f521eac59e54218f9e47442fb4b3f8f521eac59f541f8efe20aa9dbc591276d50763bf90a8a8371dec854541986d643ac1b351df8bae477c53a54178bae477aa0ac23d0251504e167901492af07e4315488f911e255aa08c115112522264528888a81f23f443550b9874642e28f5c37d23d5503649f9266a8171034288845aa81304cc9d953b78ba61e449db85f887ef0fdc087863ca80f158c30153e5a7ca114aa02c83b0dd5500e3838766a8030c943dd92049297252c47353e187524f829ffc59d0d5e114a8efc1150f2a477a9fec2c10f454fee0058082a7f30c9491c53f785261c2c3a653f587520f6a8b5c6d322d54fce3b08602a7e316d430153ef8ff20e9440d53ed813607fa9f5c88b10a94aa603192a8a7d313f42818afea7cf42a416581550036003405f53e5808645629f1c3e50b994f8619182ad07b54f7e2e9809d8a0602729eec3e709594f6e479885301d94f662e785f6a7af1c8426a53d5947a2c2e0ab8b0aa7a71e3c98453d18f2a482a9e7c66724454f3603b8683250d4f2e19293c9905620bc41c87eb0ffa1fec33386450c55027603b809ca78f0e9499653c5a44620a29e1c6dd014e07fa9e0c047226d4efe3d487cea77b183c0ff53bb8d421ab431553b98d9a18aa9dbd1d1242d2c2e5858a44a16701d404e4b0b961642ca905c7f5241542ce8598a46a76b237c45683eaa75f002c9d753b38ffe0daa9d8c85d024d4ebe2f280b522494eb634287d2a757023c058510d906644329d4c6b50fd54d462f285cca363119c2f284ad095604ec8d84b0b8b0a162c58550b3a6a242ca958c07525614e9e457886aa74b1ac43f253a38e4a1c8c31553a18c9a0ffa9cfc4190af523064608954a73b017c066539b90c2254285fc645217e4e6630c879ca72f19441fd539588d212ca9c9c8ef0bf14e463bc879ca71f1ffc418538d8aea116a9c5c40d09a94e262d48486a70f251c9c2c8ef25854e0e3da8782a70301241fe537f8b9212c29bec40723a94dee200864d09614de60348198a193143486448718c1621c29bbc7b70fd54dd63db8828a6e70b043c153718f664b729b7c6ab0c554db632a9158a6d7232c476536989c647529b3c6cd0dfd4d9603181dea6c70f9c3c29218a6c3199c395535fa4ba14ea9aec04907fd4d6e3c090a8a6b314dc952d2a510154d5e04b80bea6ab4a542185353890e16a4405535191d21a5499ec5d726794d3e1f381010a954d36080811ea697163c3c2854f26930f9c980d301085d4d1e2e384b2a68b062c3e28678a6871eec3f553418086020a99fc5950f320fd490c533d82161e5429d533b8d6a1aac1ff533980be020a99bc7f10f524c9299ac7ff10554cce4a8811510c14b8609987ff25c14cc629983e925d6420a045c06701154b462c5810b25a14cbe16e8f1aa65b1c2c40e532b8fe22062994c123264f156c3e753258e122062991c043007a12ba42bc857023d4c862d48818a63f026405f531d8c564c6e235871b09a923d6362862f0d1e1bac47a8900a633232c25f5317a5d641ea98ac7f10f522062989c3650b994a1e97891bb250d4c4601f8082a1bf164c86f530f8ffe1732420c84112ad4c3601e84aca5e702d4979530b8142442a984d2f1260f46ec90b530582b24c0e2ef92e4a603156409352ff8ab210ba97ec03d017e004c04152fb8dc21d2a97cc7f925ef1ea440d52978f0a4a5a97ac6d509a211c2979c46909594bc608a8126a5df101c25e52ed8d1a237646e8900a5d7010c1fe523b8d0648ea974c64b0df94b9e23385cca187046c86152e58b36180a86dd0db0a6d4b8e90185f8a5c320a426285cc919b233449152df8f524b763f8881aa5b71b8c3a552d98b16179a96bc65107fd1e9623284d48f3f1e94308879ea5ab16143c785d724af14ec8ef86950ab6495a20fc7ab0b0a149c3c785d7242e24ac49688db0d2a107c29b52d388c212f2968c5cf0f1e4b3e2fb90db0a754b363398198a5971b5439552c9800e237a963c7c3105549f632383fea3cf1cd425d51438312450a8f2d1e50f95438602790e0a3cb) (q (ReplayFast.packedGroup 6 0x1732aaed5491ef6087c7ac5549840e084c7dd53ffa9ae0942795cd871b5208346b84ecf995e339c767819f1e554f261f083e327fd4dbe0e69558a5b7165c952c5e30a9549fe2cb854a9ffb08cc37f4eef823a15ea624cffd1dde0b3c80d4c1993b60fa44ef48b7940227dc1f48a0c89d713ac93f88b70e9d3036a7486fb0d9e20a2604c5d7254a14ea5fcc4ff25b516b62ed854a8687151c2004341868616b41a04bf18d3e4dba40ac59b0f6e4f22406c29b17e1169640685a510292fc6372874a97db2fc45fc8c0d04362fb25fcc20917f12fc660c8bf1041e3022615c009002602fa5fecc4917fa086c1148c2a97fb2fc41118bfc880701243268402979b07ec0fe800b2ab92f0eaa48bc3176608a45e64c6d98da314c1148c00aac705a40b3836ea82b026ca0a47838f0618aa478c15d11e15586a32868caabf059c100862100492fe61038bf89893312460c821f17f152ee02394baaabb183c0bc555b813607eaaacc649008e05e2aabcc15044a3102aaac66d0325554e3368303032555461158c6caa9f17b40ac4c11986a2f4c1058c10aa9b19240e9804102f155160e39544aa93552411582271891552e1cc8a7caa932fe41168bfcaa8f113c0424c0395220fa45454bf5982a300c0ce8bf4aa8b19b40318196aa871b1c0f95541aa3e55041d28a78aa8317c454c47058e0a4692a9fc673032554ee0348190aa3f547ca9d553d8d8a1baaa9dca510be20e64531553989724302a9bc063032954d60318190aa67018ca98c66d032954be51a83a7144154b61ce839914c954ae1d18a78aa53015ca8755278c1e080aa92c1bf2a47018c339819484eb09d404a81f2aa4317c41da551f8be20e7c1cb8a88830f015c0c3551d8942517aa8dc5ef0be21cb25f2c5ef01ca2f92a8cc6c903e5545e39e95158cb61a3aa89c05904fe543aa88c2732a1f19840c2550d8e6653a2a85c6f10c555426068913f2349541e050872e97cb033c5f253d98afe4f62a82c4f10bcd540e347950191c621caa7fc5ef0be253f6399872c85e719cc8a942f185e6156c17854fb805a429aa7cc6d304664652889c63b29ee444c37554718cb618d4a3894f6a44b1b343398753244953de01990a6a9eb44cc1ff804303cd53ce2219132a9e3181430486eaa9df024c12d81f29d0353bc74082db1db153be16882cf1cb953b6388881ca9d7101c27484bc9ff315e4414882b0ce60c4c0cc4e8f9d1e3bac16a8ff8a9d31b3437d54e78e3e104c26a54e58bc2119428686f307f212aaa71c4050e0e1372a70c4490c8e010c20054df8c86192c3f154dd8b0e179a9e3c7f9278d536e2f280bd02a915464a98955119623bc25d85510bed53666c48ec904563f2aa6bc1fd0406026c12c54d58086191c22483fea05340ac7db87432051534e369864f04721bfa92ac7a924a95346101824e9edf247c476425d82ce05940b4825d1ede3c8c1318f569f5f106c35b4cc38286152a657ccc3035606940d78cae99873ebc0d681a11985533e8e194cba996533c7e84faf9f5e32caa67ced7044e3662a66ced5044e365aa65d4cb1e0208746df54cb843608846af54c9a9923e1c77c82071f915326a64820904363af2a64cecf041e3d8aa63c7210a3a1dbaa5ad4b51d86360c1138f8ea96b52d410a820f1abd52d6a5a8f00a963531ca588d730426354aa58c2192961531e6dc8efb04223e22a62d4c5042a089c75f54c59afa083c6ad54c384de07c2a60c21920a152fe2c484fb284146e63a891b8813f027c06454bd94261a0c4f854bb8c9e05e27c9c33d1f254b3e2bf92cea9730b5473954b78a16180aa5acdbf04223e3aa59cef71b6a08747e354b184563adaa57cb3106613c66103820d04163b647fd94251b353b067608f19041a3b52a56cd5d1e32089476a54ab85ae3a8aa35ced71abe089478d528d8db207f27d7c1a71d4d3cde2c48685251a17e2792c1cb02e93b86a358a749d8b3c947628fb3040e3b82762c20d04263b12792cf711eae087c759425d9e6e09741378f249e6f3ebc12d8f36a953193c85654a79ffe3a041708ed89a9f529c6a782071b09529e108820b1d8952966b78f57043a3acaa51c64f02ed4de63399378a94320b441787c12445527e2e885f6a93b174427d85f6a937162c28180770bce48bc978549991d642baa4bc51d292b1dbc2668766a927012c2a754918096013c2a5548f8c1e1caaa08c5e324314a5e4728859252d471e2ca8549238e1e140809410a8171654a05548d8b22048a9e6c59127994a5e2c89297242d522e2d484baa52f4a5c09148c188c21c2424388c1103150463d59410a913192c3ce541f85921e04a0f54878f3a19442a554858b6e16e41b654838fe249563e79255103152062368024a8ff16548e340ff81fe0092a3ec1ff0db21b4c3b5547b808a01242a5535b86da4d6c1b35479a4a620baa12c047284951de3fa880ea8eb025c0665389901602bc9c454739fca037c6e954718d1e5196471886aa4af171c25551df8c6a429c8c681849663477ca32859116621e4c2e7810b24ad51be30f87a096630f3c59850b9a516223c85c4b3186521e7c8ef859128ca0c8c1ea8b30967b01dc68b4b318f22174c2fc906511d60df447287cf0f4e1eac59e882b0ffe2cc28efc32923be2b0aa36c7b32489477e194832323bd51ae15d8a86a8cb055c194832328ca) (ReplayFast.packedGroup 6 0x180a8ddc59100ee1a0c09391bb0f9959c6359876893fb042c4fe566f840e3c025a1c7f10fea2d0a880d101125d59b632186b6acc316dcb30566b8f1e203ab34c5c902a9599e3d585911132227444588e510b20bd490b82d902455996397963302621732b31c6150c4e1e72b30c5cb02a9597e02395eca73318349cc5631a18658c2740ce811dce3fdc16a8e8aacbb184c312879cacb7184c30d86b8ac371834b0d54bd8c4a18841f294bcacb3184c30d86b69d9f186c1f1862107ca3b3a809c2d120254d7e2c1935eacaf025c0649655801202fab29c0972c9959461198700ac9f0904792564d80be03229b6c04f26d9592e3a98828ac93012c8ae5647812e0322b22c60f0c222012b21c0f905995906a1d963fa266559ab1ec191032601b433b563b8b2648a496b85acac730654036831aac6f110c89483feac6b1ce48165633814e080ab18c41122f158be10d8f1aac5b1b4c100514582c6059c1274489859e3bc215fc169057e4512242c4850b461222b15c2d1200158a6341908ca50f01d43429286ac4f588432685cd10061bea93ec44124f9589609987ff06d9588e7dd90390e7e40aab10c64d0da21beab0fc7fb0b99587636986faac37185c37d56198da6080ab0bc04b02215856404909a96271ba458955d78ace159418e958b2bad584e208807d08b15846307861f0f39583eafc9488ac1b1de4402860f2721582e02f8080ac13090c3805607a03a0b6c7784119862e0c7c08c82cca0673eec819873d207106660ef819903cd581611895f2ac0719440249158abc757e4af1430f86220c3c2bd56018f8620baaffc2490e0157f62b085ccabf7192c326854eabf3184430f86fa96f7160c2c68b7aabef1eaca0644e389c6527aafac64f226d57ce04d80beabe307dc1b655ef8dd20e1c2d255ed8ca6457240dc7a9103557ae2c887ab103657a61d38a5cabcf0e8452e55e58bc656be89095aeabc7192c3cd55e19f1e3dac10d8ec2abbf178c2e655dd9e4a3c02aedc5e3290f521c88f55d981b638daaebc189004957561d590cca6cb4d940f355d3a1b2482a8e9c7a923a557461d683daab9f0e944a555cd8dde18aa25ac56509694d969b28082a98f531c3b355cb8dd202bc24355c987560f6aae3c1010f22570e2c485f911d6239442c9328ab831eac3e750db87d241ea27ac4f507d2436c2fb54638bb22b1c2c895c114e61e44ae18acf0f52518aae2c6530f39570e2c885d90bf223a48f79267232e2a12ae0d3b7158d56fe3258889a9d2222437d55bd8be21ffc880836cab771e449df55b98bb2499aadbc07715dd56d63d59246ab670eac99a419980c606629c4d1ef117e17643749388ab634e443ce82c106d556be899854eab5b247c44f552d86ea498a889d52d22262a22ad5d1ef2b530e0c3c8880ea5570e7c94c92dea5074aac2ad9282919b13fc38695a9119a2fe2ad4c70d28b9569e93783c2ab4b002400580c8a3e7166428791f2ab470a7414b8a1ca4f30f1493c82f4ab4349bc1e3559f87020a5c1e352838baa4a0aacec10d021e0092acdc7912b331b8c2d247d18b221f42acbc69b0d4e488a71aced128563d926f8ce351be2083c70355958402183c89b559387c614b42bd5453803614c4a294f699fd61d747f8405183a211040284ec19d823da410f82071f4d3da67f782131ed156466cb85351a7d3e66ac8822504163e62ac8cfdb04323d7aac7c60f0c2e1af2ac6c13108da02a269dcd451a76087c69f558b82d2059418e4fc58ad614bc166831c9cf73f147e785351cf5562622d84552b0f191c8ac558580be493e01e8084867b3e84807833d20a92f862c1924e97bf2f845ef857a8f9b1f342a987d2a497207c4b3d24b28b9258e4b18967004951be307946eab071f0c3de82caaa831b8c3748a48aa5717641f4925ca557164408592aa8a73175429c5113872a0e6453b50e98456444a814d0e92051520e3d49482a3db1e548f654558bb25152a77c591244d4c262c89308a75b16449d652878b224a1a97ac5b525e924c63ca89309ffb1b4c7fe4be581b22f92a22c39d2a5550deaa08a52a86b082ca77519d8f664672967c5cf259d50ae10394448eeb1644a154529a86e205ca1a440b8a521dd21efc3df08150d0e3288342ab031fc48fe557f837e4aa2aa7c3d92a9d46e633391b8a96f1774a5b4ff980da3fe2792c0411e4955f605081faa5e71794979557b8b3620e299ec585267923662f888d882df056c0b7518582ce4612abcc233121555de3bf861f0c321cac3c088308b5b164c2d6514da1e2437c265914d0ce255d628d872aa9171c24a45881ca903136c26c8415290155ce2fa850111da247c3a755718f821ef4911920d105945e62959178aadf173497ac0a325e924fe3d4893f23992e062308b80a97f0f8431286130bc652faa75c46129d555b61bc9454aad73e7c7f0820920a147a681d901905ba3bb24fec79523d126ae2cb9410935326a437186e9135526a64fe86e513514ece1c5813307564eca84cc6b7195e4262ab4c6e30f1e428a460c4e511814a7e1f083e5253d559e2c985db243155963c7909e9b8f0fa43748dc6a97f1e7490c54bd900a1732845c5810b1a2822844d0891fbe1ce48454ecf8e521372756c1cb02f1332e2e894be995f52f450748f7995e3b3c47b8ead0352332a0b5c16b296208a4a62435f86be)))) (q (q (ReplayFast.packedGroup 6 0x49fc3ce5595846a0d4cbd082cd00365652bdbc04102f55ed60d594f6af67016413281849cbb397416c8ef0a9b35ecca6c821b043a36e2a6cd7b31b26089ca6c57b3845208ac10f8d88aee75eccbb98d4d045a5362bb9c2232ee55ece7688d5b04423bea9cfc677273d5ec636d81fcaf5f14ac29787a2a643140cb88521187364842418c7c3106112fe26084bf0aae4c82bd6d1970f86080c36d8828af57190c35e57a98ffe20a2bd3c7dd0c8a4e6435e57a582160fb2bd1c3dd10de22a441a80ad07d55e86006800b06a608d4100861f05995e7e014862f08fe5e7621483eaaf370d64397519d847257d24aac95523393a2e7458e9305ba397285ec39521795e663699194ac730c5c30c87bf2c715e5e09980b5017a5062bcac6a90d3a488ab98c017003a0322b71c5d32dc543be3cc859721dd52bea57832ea5eb172497a56218afe5cc29b9c7bf26e52dee2c48b7aaa3f1244b1045398b0214e2a1bd51f286d58ce36e9632a7cf44249f352e18bde4b82998c41b26614ca62c89328883f045420f53d38b064f4a45ac4e1116924e60af8938aadb1764ab656e9add212b2ae9c5d32ba65082bc9c77b0f455e466e98fe504163e82a82c58b2a095c4e2f89712af1f19cc8e0578d81425b3abc5c383189d5e2637b84b2af0f140ca6e57858a1a12b2bc1c133071a536a967c10b259d5e062f281550936152aabbd57721515dfe35887eaaefb0eec0ac577b8ca61e8abbcc7f1070647d2bbbc25522be093abbac3e713555dce1128d52aee31ee43f5576f81f2585abb6c07715d95dae32490acaed3192c3d1576781a636fabb2c07715e15d8e1f283e109650afe16082beaec31fc44084e159a66037c70a575f8a6214bc165575d8be21ffc9f184b1095a1934920575b903e155ca45575991de50829c2c6af08ad25569c28954aeaf006400f83e30192135abaac58b284144860809120aea7011cb54575181a63432ba7d6612c955d3614680ecae971ba4243574788d202a21bbc3772e8d2c66151828f16314f8e29693e2ae9308547b55747850e0f0aba2c6f709615d0e08096a4ae8319c4395573f896612bc2328522ae7b174c8e6573b82660552b9cc46509b15cde28385e6ad4b04ccb52573586fe1b943fa85d328425cce86c8810ae63173c29b572f85663fd2b71c7f50dca5b8ab96c5f302b15cae3598452a9cb14ac2f784650a1a539ca72526d8bde49b2ae4c2ab2b915ca62098678ae1b1194284970c8c7b448431e86512b612446a3f89110a915c9e82a880921215c96250849509a95c8e2f285c9027612cab90c57500e15c7e4548900a47701dc91d52fb88ca1424b8a84b10e0e4beab8ec5e5017a1be412c865509655c6e2c485e72e3323a48f797178ba6499ab8ac4650a124e2ab89c4650e4a4902b88c07701d95a662f794e724815396a729698a48318ac22e9240ae1f1f0c1d6882eae1b17941f8947f028612b2b85c8e725854f5e232850d27ad59a6b3484acaae71a0cab957098e222c82b83c4130af55c1633d8748aae355c441557038b9e042c3c995c2ae0319348ac56ff8266558a1a1c04d068506260c48070adfb225c43956fb8a964b5c90f5393a72622827b7c04b02e91d367b7874cadf31e1491456f7834654a2b7ad59d22415bce0b4816706cd5bc602595ecaddf0a0c1e356ed880e138421756eb8c9a192c90c56e98c9a1bf29eec6170df9229647788a50bee14dc26f93dcadcf188c37e56e58dc23cac10c82251eb15b461c396d0adc70dfc40849fd8bae27f28d0c06b23415b8602f802491af1e3c46b552b8b1a54aab6fc9430b494dee9bd84acadbb126c9c056db8bae1e3c90756d9851e03b2589c6e316255b5e15183c2adab0e1414b83c2ada7026423856d18dca1692b67c06901915b36240967510155a06b4087210a2616d42db84d50aea20a29bec4e126f95b2e2c49420ad93449c98856c78b1a206ab62c8372a1d4a7694e87ccad870fc4a3f92f32c615b062eb920eab4f0de43fa95a7101d5afe09985ccac630fdcb18959cad731e7c2e385b727220fe4b5c56bd87225aee37b80bd09615ae632584aaab5316a42d195a8a843174c2fc53ad912e21aa797c58928410a7e9d6829f126f3cbc49b56b782164b52993c555264d5ad62ec88110b521202b4bc5552d2d10b6341858d11ca10b42ab924291af13dc46b56b38e424e3ab57c3e92d5d235e2ea83e90d06235ab49c4612d255ac61c1959aad5f160c2ea8536ad5b5a7c2e656ab9b3233b40698e1cad5308dcaf956a7840a4c7ab52c38d02a94e3e3e183af271d5a8e32683fa91af163446b54498bb20e14a2456a18bb2483a74dd00b1d360b5478256738f0a43d28f2c5992ce5230e45188c291af14dc46b869521e624b48f250f5a1ea1f3ab4fc7ff2b7a0db4b4ec6dd08e15a6e15183c6ad3311742e6569791ca4c9a955c28f25555a561c185a4ad27139c25e569185fe15ea914c59324515a3e2cc840d0a1e115214cc29907020f1a9a9c8bf23de4d4a242c3e709095a361979040ad17164ca3d963aad1302bc0a48dda927f176449f53e58b264d8e0a2911e8fa7143c206859927ca47ca216c8e5252a1f4c9b1842cad0f22741e256858166430ab41d5ab12595a0639085132cff20fc301567d8dc6202ab3dd20d105159e63e18828acef177cb39567587ce1e14ab356738a1e) (q (ReplayFast.packedGroup 6 0x4e7ac5ec44f0a490da61b48370b177025cbdd58b9838e54ca29dc5d70a7562de3dc86970fd53bae7db8f3b033a3baa17cc11505f10c6e166831aaf3b00bcbce58b58032008c08e9592a3d71e5408591eb2679212e2cb87ea898301dc20380c709da03b442584c0a4eb49d492458b38f6e1674bca87ea8a77160429d53cf8f6e5ffc9e7882a916b0fa445a58b1807e0442c57c04d07f962b642883bcb15704549244539821614e2c54c58b244f045491354e58bc25392c53c51127156296322879b3147186435e52b189fa4ac2801c3952005628628d90deb13f22741de589d8c861d4437e434f869e0d448c5589b8d9a1d5437f5899af76033ac4bc49b24f96256323935c9067197c41958938cb61a3c47f886d04e623c2a80c65f034e20ce347950101a101560af809500aa20cac48c8e10e2d540e0d3865f085200bc31c97c911e21b9ca81588f808e62361028174b117081487054938bc2524ac44c6492781621e102804102e962161028f24b1070184040523f838248fabd2d7a512013ab60208eacb103010c9d0587f8aea1f8ac3ec7e30f761ed4165587b8c3e1e8ac3cd6110e0561de0e487e4b0eb193c85695e4b0e7187c381453fa15a50e43d197b90a7e5242c38c41b010561be3c082ccb0db0754044566780ee141434183c5113a4a5442c8fff9ffe49223c5c1152ccd102e3d5878b057a102ac35c58513f94a5e08a9296a4eb49d41de58698b32143c9f8938ab0cf16743dd83272751619632083ed274f4e9c0b7586380d20332a49c04f2925572e23095cab0c31edc99a531386c64c4a9a6c7e30fce2fc419548218e2220829a5d34d2695617e2ad92dcb0bb50b435d5687aaee536a36bc6d708e1228642c968690a32144450585b8c8e1f8ac2cc60d0cce1e8c3f15857899a1cb2c2aca23074a28d2c29c16902ca0c5abcec6332f39001633086c904e60012483c86d10f203443048906b0a315bc2b185770ad250b40ec843d0d7538ee71d8e3ea10b349484e84292109207e3d4881e9c7732742148e3a9f2b3e542148cd69e0f10a4783584f8c861beac26d0631f1e09cc7a4584b86f2602ac24c7f1070a497c97b5847aebe42a43c085cc86ef0e5c1bb5293a52617e29afc79326bd4ca63c89328b08b0e4c99a983eae971b1c8b756978a5e0b32af7d5ef015e4a9cba548958526294a446c7ab068a2234b4b8894852b568c51e829505362ba2c21c795170960de3c89836b0831e443ca8ac2b07f60fc5328397149d60fe1ca839b14a1306660c89d8a23b4474058583dada61732c1dc2191d614f7630693dca5d351bc97458398f221e545b458378f2a28225cac7910f2a2e52ba0c57b0daa5d02c1ac6d5098a11c2b0ac7a917c150ae0998361220146ce2c79422a16b465cbd8928d10511ae635d86b90f7646ca77dcefb216a413c39a90509df7414c82c874120b93b26764944728563d6a764cec91df6083475b560786fa407a092c0750249484e1be92129d17585484f49139d16244cb03583385ba3b62c18c2d3091160be77382d71fed60b60e6912eb057009409a95f0b01b1d5cc06402b805618c4214853507da5c7c3485829805a061c8c690a682ef07240bb5827847e3c92c12c03f03aa582a494c9292c79608e1a982ccb04318ec11594f6b03f099c38b581d8e1213cc3f88bf91232606e462920123aa155c40c5819864a1eec18d58178b164912bacd759128d60569538812a93f4364a4f532d8fe24cb2904c5d30b1648242fc581386f20e5c1e052e7a5ce18aac08c06f0329603e0e38084b01b475c3fd9374a727174c2c593932179602e14883970785602629793a2b00f1ea48fb5805a0c23c041098f8e81ef03dc08858038bb644a4b1d58018c861f929dac3dd276945be8b78906afff1edc41755fbabf6153c90f84a70b2a4d72bf8c66d22a55db603a976ca1c7191c20042758d8e09d2803c479084a0faa0cbc5670612065a494c309125105de11f81769dc71b1c0fa4edb88a245920cbd0e3032e01b42bd4e9788925fc2743c4dd0a3d399e009800b0109397e72f90071d060b741678e869cbf397c7338eff05b23b6a733c2d105be3b8a72fce5b1cbe0b4c7334e83a00e3a0c16b8e96a00f0b8416d82d5200d5316009800b010152c6a5894c5045a085c6a557fd8e7254f2bfdc7372a795fe61859544afef1144044444b8fc2112c35f57f590e62204002c185000a07cabf9c72124a64f12bf8c6470d795fbe2cc8602a493163c924485791ce48049e3453990ae14e2bf6c10b10ae4cf2bf5c2fb058d5fa674a82d520015f9e0cf81a91e655f96bf297e71cd20b4477257e785b60b3c74457e59e023a6416a9008afc7341c214904cafc3103c22c57df803e004405f57dd8ca24d723eac6450faa1e72bedc46b09b92c8614e82a116415f6600a801b01995f5e39e874321415f5600580a12eed5f4e8a7915d0c921162be8d15f04aa05d2477c94711de4f62be7d7cf1fd61cec7f257cf8e7e1cf484657cd8ef60b22b5dc5e508ca1434b5d57cb8c5e197c21587410d1d5f2631988f12f8f0facbe2c8a910dd5f0e0ea8080af4b190445497a4aee7028410154d9a9b25dcabe0c7ff0be25ab27ffc5550ab210c2244cfff0912407225fc8c5240212fa9e5c3ad0f86165c9e557bf8bbe180abdec6d30d9e0db2bddc4d509b2105406457b98f46) (ReplayFast.packedGroup 6 0x139cae54f53a5a23d4c1368dfca5a3099c1328e4ca4d7358c6ca827f1a5549567968fed04fe3862769cea71da609fc6f351d988361062855c635041e06b4855919329f527b61cf932c937b42348488735212525f629694bc92ef1e3ca4145e78f56045446d45518f1e27b21bbc5e712fa15441bb896b1316174c2c484f10bee23ac472925512f6239c46291d902661f1c1f2852d297e178c2b085950b9a25dc3ff89bd26f949562c484e92b76266a8ecd2d11305179e2a887c7296215441bb896b12fa260c3c7858331f61fbc3ff899b23b249522a8c55102ae0ddc4b5855112fa265c310936b24d6186c393899b13261c2400f80190196179c728536ba72625dcac9897b12de0f840088019010601dc68983e9130616b40a293518706341a935c9970c42186c3db872b2f5115462a8898aa4d302bc6e744bf897e5c2a4ded1d9133515464de899706ee25f42f385510e0e25f4278897b28ba4daca8245518aa225ac4cd920f8f6e5ea22a8c7f109e225ec2a891d98e22257a2a8c5d108c21544c0d881911ce154c2fb4ef18c664bb268ec59d08b12dee147839b078926f64cb89bd00220064041801f019625f44bb80770bce32924decb7b09d2162c4be84f1137a266c4c997370e12239c2f384be9a231c243d9881896f70ddc4b549bd8a2e4f224dcc5e124fd13a63ff85f107ca14b4099935086ef0ddc27449b58f1e28124d3c7a90b121fe4ae749a393461a0c34489a6934727cc34289a292c71e3c50644ef8f1e281a1bbc4ef06ee258c4da895b06fe49a40ab898a936b529c4bd89b513165c6485749b587c2004431286130032148ca5889770106260c3cd83e900ee1e3c68845e99f0a3d8410d8eba89df0ddc0ab84ee8bcf031c4af44ef92fa262c4c984ef2e350dde1bb85e70bd213a44b190cb12f6264c31086250c2652c43cd86fb2ad2260a2f3c5e71315214615183c48bd30ddc29181588bcf13a4935896e8a470f8400883e3003216649d4851b2f1113a64b1899686ef179c4b1837712de25f429184e90bd2284c50484ef11dd17a631286130bce258c4b783770a461e6cb2c85e9195e559450245e992fa258c4b783770bce148c27484ef16f60de42e985f711d223cc8f788a3241e1e3c4da44e993e6285c5078a0709d24f643c78ef111d1148e4b1897d0a4627cc50b8a0f09d21fd42e994dd2b5623a2291c96312fa0f841f285e9142627d427794dd0fea0de42e988e923de55b440889ff0dc2178429184aa8bd3258c3fa83792cb21e44b2e909f23b232ba2d7c7f50bd211842d745e792ee0ddc00880190106258cb2c86250c2652c43cd89971326260c03b86830f1e34721bbc96306ee25dc312861329621e6c4cb80110032020c4c180770f1e349a271c0771a0d0dde4b7837713e2258c93589f486ef21441bb897d12c6161c27188e7118a53ac47491ef2e2e031c4de437790a2258c1bb978711d247bc2e989b886ef21444be84e90b0e25bca53895b0bce23cc451837712bd641e7c78fd1041a41824dcd26713fd21464be896f09da01dc4dc8397051e031cb6c885107895e260408454ae9b1e3c4ef572b8b5a50ecab354b18b2652faa53c5e507c20f9405e9788a7530f841f185990a365caa961c0c72e993a4e2ce8329275113d62bf84f492c725f4749896313153a4e1f084f10ba64b0c47491ef11de482c4c187851355397674994a705ae39720b5c16b29612d8e5b18ecb1d72082c6aa5833891260ccc174151827e0542c05ced91f5a081c7b6496392c6055c4b753938a364f224b1c96312fa266cc0587f50732262c2c593932841641603a8d06b01714b419b89630bda177ca5e859b07c2602c4c181390a95564e2cd9236a727239c90094ed12bd258e3db896306f20f84008801f00324e4c4c595930226032c8f689830b5a050c0a28dbf203e38dc19398833207034c68353938fea0f842e9858b284223a48f7920f0f0a26ac4fe898292c70044011801f00320474ac989632726262ac80c3e107ca63fe2f284aab0171fd44fe49b5b01626d2918d231284163f63ff98fb8bda177c09993e293fb16141c189fcb1f3202424056c197c21e3c4968ef1a3de5b02498c7f112613a4ea538e9305aa3bc2ac9c5ed0b36564abdbc1d32f6d35d61d3946c8b7b170c2de857a96c72d8c10e82111eb92d8e6c582071ae92c8e5b1870d164563de11f9150b1eb177430155cd8dea5732c79c6450d7163c68a3921cb1df166c3f158ed8ca65e4ac75c22f1d5963a60e795eca86b1b1ca1a58e781aa38da477c5d311de4f42c72c2433059638eaf687e2acab361c6a882071ae14a1604b965528e912f620383e908c25bb494284bcb1c301d403b8ad6b1bf154c96e58dda3925f3488f58db872651b2a0cd41903fe187c16558d98e12606ac6bc291317d63564a988cb26f9634e08a88a0ab5b56b43a548a180ee163c4508126b1a3441c8948080a1e701dc3418505248624cc49a90f310ba3ffa29cc0770a71633e2e6848f263d63363dd83272efd632e3dd86b1064e1faac64c15714795dfe2cd977eaeb74804462870909e65d6ac63c597223d631627286e30fe25d84384981b127916be2d79454b1870a3c51b58c18cb65422c5fd25f103946368c694faa6334c543858a3691834cdc2308709118260744a980d5263148d62c79234a73f5244a1c5157a2ae))) (q (ReplayFast.packedGroup 6 0xf4415a81cd03ae0acc2f783b1076a209ca838c3b104a095cac585cd0c8660220f8c3d11816157c2d985c302b207c41d881f5076907c61e88c0b0abe05642b585b318920edc0f897a89893302c2e185c507a20acc2d9815504620dbc15a81d70a56073462486ab27fa244a624c52b1891302e1e8815907a20ad40eb82b32346569406785df180a03240338c0b0aca18042cd85991a0a0ec41da831d107e5e6c268866719a224ea682cc0b0b26166c30095a50bbe30141e882b5039a075c15980cf02665a948b882310b8e0dbc624d0ff1225302ead285df180a0324033806b0032005c1e882b5039a0acc06785ef0af650b441381332d4a08c441183b7061e43943228e5e9047208c2638602980b004c00e801f012e44922fec5c303eb59e40f8d2610c05061e60281f1019e07d40c398bb1891061e2fe8c0507a2061c19b83b503e2033c2f78667104a34142e645fd981630142fe83d1056a0734159814b0bca095ca748c489a0b0f4415a80cf03ea17f40e682b30276095c982966d2b9e056261dc5672f7e05620facc05030e0cdc0f883d10566033c2f792610996312404b80bd0276052c064806703e9302e60283d1030e0cdc1d881f10bfa0ad40e682b3019e17bc30986150c86095c04b80b9017a04ec0a580c922e2430c03581f4980b0f440c3833707620ad40eb91a31f89061e2fe83d1056a07640cd82b3040a468c0c38c3b180a302c8628ba49877061c3838c3b189317f41e882b5039a0acc12b8643019e312468285ef2292177c0ac4d0583e217f41e882b5039a0acc12b8c490c86033c2f785e50de249b462583e3082601ac064801d2482488c1da4c4b87a2619426a4c4987a2172c0998f449877061c38381f132160f4415a82b3019e17bc04b80c92f76005c00c806b00ce02f409d814b0b9a050c0fa835d1002200c5f893bb217e3a0a304c661305107d61d883b50f86208ca1786010a49061e61d8c4907a20ec417485fd32160ad40e681d903360acc10291a304ae190c0c392610cce4c1435b81590b323d020c3cf8b1a0a3d1c6dd8093321a21bc0c386050c1253ec8c981f498930f4415985fd18760ad40e68257019e17bc0eb81f102b204cc2ef8c490cce1b347a087290abe4c3a624cc4b0b9a0d746244f418c864984c77860299a304ec8b84c3b87a20ad404b814b03e2075c067813b2036498461d917083e317f4c8583d1056a075c0ec819b056608148d180cf0b8e131c23684d10192014c7a0905d066e406c362913f198e33440f882732d8a21f289fc63b29f6218c43688791e7200147ba505d87a23d127a0c3d1056a075c0ec819b05663d0419b8f45876259e41da4f41840a3d041248f891e8a340c82e90c58d9209cc0f8913f2a513d0610290c532123d04663951119a13d067a08d651ae609cca944f419e8203847c24f41812661ec0708f40b21b219443d94fb0c0e07d2862c86f218a64268298d0501c236ea862c87b218a331c66886c903e14316432887b29f6181c7ba81f503e2024c6b241f184e607c22fed90b07a20ad40e681d703360acc10280cf046608c42fe90c5321258cc26883592032368cc86847d202d643631d982110d620ec80b97fb1891642605097bb18766422862c5fd01420324033806b07a2033c2f784c702b21804627835f0af6209e86283b08bfb02841e880cf0b6a17f4bdd85ff02b117f62d980a10192019c03583d1019e17bc33391c1104e15ec2fe8158b2170f4415a81cd1e0164262f784d106be541ac7dc3d102b145c62f797bb0cce173436a9170b1df1774a74587b8d9209ccc3d58e98f761edc1db589d8d9209cc049987baa5244fc0f958658a1605621afc36106bd460e3df9182b0b7108ca335591ab223632b2ad65530b63b1c1058eb4b0b708741088f58a72f0fec9cb985aa38b4c9c8e252038ba616249019314b0c70ddcc21c5132605600e28990de9377006400f80c91d9d26ce4dd89e5052626ca4ddc2a3051e26eabfbc42907d95f563af95feaf93025c2669862af6b1d6ca2f41978af2065abc4d83f14a55d5e01797c8ae6f025cbea48cd8526233292ec5d724b9519e01d9466979b08d45e652d18bb24b42b8dc0a12c994ac62e892b0ae3300ecc3257138b26600a85ac7c32169401e31c9006ae170874bda44f58ba213d27e2c5311f894ebe00f93ae9273086449c43ef8c820fba1aac20d06a945ae11c916aad3f1edcc77569d8d9a6272b45c1db2fed554e0e295528fab1ddc3ea556987ca55a2767cecf06ed4bd62e092f4acef0104c74536f84824dbaa5dc24d2975029e053969ca1df1784877529fa53e0ddab32c28f051228f2b2cc7232e2548ee2c6923a914b15fc45255cf8b3259daae5c5b52d3d56f636c9664919b031c466405183b6014292ec58324b94cc62399330ab77164492355ab826e56f27e2c56d1f894ebe00e93ae92731b1c49c5569aeae0dda9e8c5d727a155962ed968a87df00ec1f75505838e54da425c60d0c321ee434f884b0f4547fe28b91fea6e720049b954eb8bca178c8ac54678c82519c0b74fb98c76429a1aac25f012a550a07ec35501fa446279ec2d505b23c7a67bceed044a3542662ccf7198a3c9c0d78f3c99ef3ee40d181a519ed3ee666e81a71f7152f667d819f1de552ae1758ed8a793183cc3d53a9a95639a29c9c79130854dae31d94faa5a3) (q (ReplayFast.packedGroup 6 0x10aca3841878b0a3022051c60d0c1e1ca204fc0972d9d01ae281850716e900ae0fa80cf0bde0f440159261098e01ac1db83b10ffe5ea42b587bd0146027c06485cd0142053458140a387a205641e8806b076e00ac93083b12f5215ac06785ff0266208a035c06b0192025c00e83d1019e17bc01584c7030e49847a298fb0bfe144c1598c49180a56941c68537224901ae0c380cf0bde00ac26398fb0bfe0f4405192611e8a144c15982b5026617342b5856d18921804034805f071a14dc0aa806b04820bec0f14c498a565afa2dec52b2bbd061e067802b07a216f40c382b48b7b16f40b180a30056498406784cb268a30141e88c4b076a31249114c4b8b7a058c051802b24c2033c2659345180a0f4422e8c4982e6061c1594c058032007c06445bd819e00ac26580a3180a31245b981e306260c542de4c4980560f443008158980b00acad283d1019e017c0ac850f01052e1ebd483b0970b160492d4b7780ee2a925b9c305060e16f229bc1f52b4a04420c3c51302b100ae1e8802b02b24c0c54b83d102b2177c30185990abe437c01595a5019e17bc0c3968116e6134441285cd02764dec5488a8b152a235c546418787a205642ef86030b3215f498190df00560a0c1c980c1153260e45488a8b0f524b7c2eb8077129e25444a9869511ca213c29b87cb084603b2015c3d1019e061c015815916e7177cb3f402b87a200ac0ac4b0385960dba41fc5e526f50d4627f850716e500ae1e880cf030e1c8415a819b104a1344ab480a303ea56942f790df0bbe4c0c088860321fa157c2cc964d2d9e173409e813b02664dec1d883fd06a2078caeb8b77206e409c79f90411d2a197c3c8802b19f50d46bf581c92fc9061eab480a307a2033c1da83b7030e056486f85df2606180c2cc85670aca562c2b1855f026607d4ad285ef02221e7c9b9835121fa1734936956f2d9e11ac1fe8679063a18ac1a58155263e0924120865686a356941ae8351063a3014b67432d865a372c83d847d2105133e2f78569099e1732352c1e305690cb6196909108f6376a196c47908fe374a0c3c3d1030e0562035c38d2f0604ccad296a5180a5814064836f00d616f20c3c5df0c0616641e89303076a437c1db82fb03ea56940c382b3056a0e340e481110f3e397a0c3c3d10bbe180c2b1855f2606437c0518187019d01ee472885900f509161e291cf1039061e1da8133076e0bec0fa95a50bde0e4c06081110f3e0cd415481c92856061c3b284d10b9a0d4472f418785061d5426a87a50b8e0dbc1b983bd1136227444f869511ca213c122933d170a061c5be4245848a1e4cb0a8ab32d5e2a9a122ca9f030e2e1cc248b02830f13e4b8840a3819e061c3ac87630ebe028c23297bb012e07c62f284b081470f440c38763260a033c1e881870ec61d643af8699107e07c415795a502f6028c33d81f507261a948ac832d071a0ec41da96790b8e431cc538244865b033c1e881870ec61d643af8699107e07c4ad2817b03ea044472f891305f60cb2352c3d1055e1d7c3b1867b072618443528647048a0b34165838d06b20bec12b8c3b8286244a122c2af050661041228c3b07d22a945458383253930eea2b8a9e848b3c2c80682cf210241e4825847d048a37225add8ad2db120fe61d879e8d33437c0ac40a396b6033c1e881870ebe1d8c3ac883f0d5e1a64352879f014520fe1e880cf030e1d7c3b1875903e20abcad2817b16b607d41c6883f241e0ebcbd4879f065a560c244cc49305e122241fcb5b07a2033c0c3875f0ec61d640f882af071a0e4c41f4b5b819e0f440c383b52d02056241fcc3b107e2d6c5ac96c7169d30ee0c3876307a24c1241fc79f272617f61c1906483e355a4358869b0d4e1e7c05183b1076a59e42e39597003a5eea051d56901460324bdd801708d607c2051c01d0142028c22e86df03e35fcc3159373076d061e1e882b3030e0e340f841f5802a006c06441f187a20ec41da815903e2157c2d985fc83e3033c1e882b503ae061c0f88159076a0ec40e685ef027a05140a685cd104a1ff43fd883f104661a430180c90996007400f830f17e242fc72e41f187a20ed406785b50b82172423684d11a0a03220c3c3d1056a07340eb82b32346033c0f8814303ea061c1d88c3b04ae190c1da83b10272051c0ac883f1896170cb3c4c4b8bde52dc8a44c3b8272051c2f780a1040658cc36d8fc50b99061e0f88139028e061c1e882b503ae0acc8d180cf0bde30ec1db8c4b02ce02841b0835903f203249f18067063a33448c14c4b87a230ec0fa81f102860ad40e682b32b4a033c12b86431d06056409c8147028648f41e882b5039a0acc12b86430bde17348a4850b189655a4bdd8413003a1172741c3d1076e04e4ad280cf07ca171c236846b099e5bfc1b790c3230603e40ac90f1022130ee0f8813902860f4415a81cd0566033c1d787ff1876095c1b78e8308ca11acc274e838272051c2f798469877028406483d1019e07c40a3813903ea30ec2e08d0590460562668c1cd03ae1914624d8313065208e033806b107e208a61dc5ef0ffe17342b597a883eb07c409c81470286061c1e882b5039a075c15980cf0bde498426886672ad207d460588250e461734b7f92410c86191412b80a12f3660cc1678bf298171ca48e091a683eb4984ab480cf09a207c409c81470286) (ReplayFast.packedGroup 6 0x1cc2505ca0d14160092c9ad1d12b8164ce32486530fd164c6a65992fa82a3b22c96c4dd06ed59c628b967092ab141c4aa4f37a9de156c79b592b8936096242bc857216164a67ee842919d9649e94c91fcb24b0a7403a83c323ee22742ad855325354a9e96892a72891648e12c824f2dd65872c90c0a706bd0c56189831522ad606e185830922ad5b3638487f10bb21b8c230981b117a24f4b6655ed814e1732411d491104657b4ad753a7a74e0fbaa66c5ad0936437aa09c2cb1cbd4f8e023817aa527341c78081ad20b53f3e6df906104323e3a7bacf7504e2389a77fc16302d2397a73cce791f7e0b647d64ed58b164a4a768c3770bde4f8a6aecd5d1da2086c10e8dbc9da353347e74d5d9dfe3b541108d5c8bd317a4a09820f1da1504ea098ef6a94b529480058a38c22628aa52cef305ae41026a7cd4f2949647e66f820f199d5d262b185650cf159be6b98fd12e923662af0cf631b2208547e45447841608847c34d739ae63e3c1108d82a82717a41048ecc9da33e141038fc69d935784764966f1fa13b26a0982091dad3afe1f183e509aa0dda71acec91c6a3b4410482231d7d3b4676882171d6138d67649447045238d2c8ec1d12ab1080604d8200b0ff3e3426a543d8ac661fa7c6d30b2786135a7c4c76711f6077a5c2c5d517093b9e00595ec9d6b3ad47738f75040e3ed275acf891eb2086c75a4f89841e08247634e598ed6199c3b74d81950629741d28aca9afb50f46be8dbd04163e326bec221041236026b9c20b19a308246df4c4b989635cc6be820b19a135f66b98f89044235f26b9c223044a08346b94c4198823962aa4c6490c9e5252731ce632a91646e02095f49db33eb476c821f1ff55526aa48ec69ddb2c0c7764f7d8b1217da7b6c0412a9a50e43f24e7d841639e2738ce711efa0b647b64d459a8a082c10c8e7c9a8b34fc1068d44a27707f40fd860f2275645eafa8c0898934b04bd0913698133124604539fa73e4862c1dc207041a3c6ac17c207043a360aaaed9171dad467e3668751233d3bb6c178eed045660ea776cd4d042635b2731d55d1d6a08347764c41b1f608347314bb3aaae31045d957e9afd23bca620cc15043e3102c8ccec71cf20b547d659179ed608446cc59159abe3b5c1058ec298270894609591399ee3b1ac88c2251dd9643e8208e9505c23bca960c60f0c224b04100590d8ca64f02c85cfc11efe081c106820b1de640f4a128daea8e751cc68b5909842639f2aa4d5491eb163ee73a8e6f043e395ac5dc04921c562b614180e501b23852a35c28328d6087c10e8ddab0cb04cc1b6584780ee289a9edc50727b642c2963c70b308d45b630c916ca31f0d9c8c7836c95e7141c27e8af28233046496358558f6e20aac24d855143d611e93d8bf8aa5f54bc50f583f8b8e209426e58338bc2165c90c48718c6e21c29c3c5d32ada13ec9c356218bc24e523e5c8eb11ca23a434a85872c4210a43e558318ffe0dc2c17cb031da23d941088d92a543175c3f887a90f1e4a845f05809851e49e61cd9278a4bf497c96f57f394ea0e5454357eb83fe4f0c0fe81370b995e26c1f978914ce0e8453c575783fa56ac0ff57339f7e3b1c16b8facae2315ac36a922aae03559c8d79228a603163c94a885926015bde02f84cd019954f639a953cadd318e401a83ea91eb1cd447a40cd81420332b72c7590eb6116ab70caa7073e2952b6cc4cd0a3d5b1e31a81ad214d5b16364827303e55afe049819f042261eab57cf2b09a95a5ebd787e2acff165c200478382ce5e6c3c156798bc249b2b36c5970af558fe182857a8d7719240e686ba8eeb019c06445858c9e092c856431b8b0a1dd208cc7fb0ffe1f0c08c970f0ce6065400a811b0635585632f916eabfb244cb218488abbf41147c7826f1e910cfe822833f201151e63a0903ca41b1fec3fe920d28f10cfe19f8f8ea93f13eca4f9454a61f5bc498755d783160c7aacbd5c52c7d0c8633b8320ab1760e49fc54578b2e515aa8cc3e306ee301439084dca8af515c3cc87e2aa235ccc2fb53f98f3e419286cd0d910154fce19293f327f1515e3238645243150be80083d520114ff63db859b2af64fce32287eaa773164ca4353798f3248a29a2d3791e914c3e8a786532f714c16025817a9e8f09c413c8f46a5d75ba4380529d91222262946c5312d2d3fde15d8ff6847708ec485517184ce45c292dc44325d5473e5f58c690a6a31628d3c7390d8a11fc375505d834a41721a6c235069a4a328c9c75329d1460e0dc9536a2e319840c1513f8d9243fc39e865b1102225c38a50ff84c2546287ec52f0a565dea862c041039e020285fc8ad121e2414a78868ea1035c7c347507983a205ea82ec65f2f65412e0219700a04f18d40d0865f0d1d406e20d8088a01b1d5ca2f4fcb84ce5bda795c6671e553f1603197c29f17106cc364f7b88525d5a7adc5b30abe4fca3d0c52f0a5619143ee87a09e8317142d98154961b1e543c88b0c9e5714bc296864327713c2e3aa8e838d9a1caa6e4c03d0a5a14c404b96e09ab7157cafe4d4b8bc212c2682c6612a265bf438b4cd1841236e2625cc4b19a235b410b8d8899a308b410c8f5a9897364c7b282151f953126b728f2b04163dea604d6e51f752c0e581821d044a082c75f4b039606356c1038d7c9607083410f8d4a904744ccb7892188a6f))))) (q (q (q (ReplayFast.packedGroup 6 0x49243c28aa32d3e1ad42279905146111d60ac84750b521b8c83088950b5e1b8c8308701040a0a8c7e896091e02056c27f82a30bb21b8c1e3889b113a227c45f91ef11ca216448f96b52b3220443e8874f07ba19040b787870fe619f4a0745af87262a1cbf982a32ada58044a28707123e2fe22d4c47502b21b8c2ec9061112a5b5c44d91ef2ada56644088a870f1e16a427f998f150111d653e8475072e295a23ac2a31fa205642ef9045005638dc23a8ab126be2a6c8f2999888eb41141518fd1076205642cd87b7056a0c9cc3387eb337e0764683412b82b2177c6268c51152a18145468a7920c2176427f87f528aa415449e8601181a04ac09d85af116236fc54784750a1e4134545864d07fe01dc0218d06981b2a543029061189e314c8a39149330a613c32590652d3e60e25b8cb710a3e415244ac7b70b3630320c1d64503063f44cd699bb0546060c7e899ad112a66eace0c5d92ec1642604498d781be341a302c6e31519060ec6b90610e02586c12496092ca23e3c6df80931e0200cc10283b5056a6424605904503360ba483182770d9207cc43e8867106e429c30286350306416c0e08f48aa97552c55958d7b1ae66eccd658d78dc62a3455998d714ad66fe03b8a9ab3772a545678399150966b61da9044b2130ed4bc49044ac8b055cc8499bb335a3f4456399bf2c8a36facdfc0e301aa037c82a8e371a0e1494a2f844f20c61cf482d56458e02313c62980b3029604ec8a496450c86173482d873d0e8e418cc1a9054b37b515455659bba0c266ce56386e3155966b614199b2a26b44d487f5909876a66b28d6c611235963ee36d880498833104c7d82073211300e6018a8ca5ff01dc2c7929510b24bfacdcc20505654d9601e9364b36f1fc4c3559b583463abac88c21d322161ce308987296af1b943748b569aa7354c16b8d9cb3673604c9d59b18dd2376acd7d01f079e4112af8c135004a1174af859ad9b024112cd5c07700ea2b8a8ddd0f30ab646eab84d7090e161c2458e5709ae122d8285bc45d216d4bfe97f9234a7eb0e249fa4b4d8fe21fd45a656cd89ca5b32925c71109ce031c92559a985560f6acb2c0c732c9669ebdb8d06b34b2dbc3718b58abaf1f14aeb59a3850e0f1aa46ca37073e293245cc3c1117222742ad8859291906660b98198a68b418c9a28e36b343337c0698e0eadfb1b2402b866104e60614b7e8714b33f4e8412c4937801624da216c5050859667623f906096430ec4822493788d24dea3e7c9370f9d0a2e1458b20a16f255c1b648b9878222e485b58c58bb26312c0fc661303d60a60cf9828b06b1704c1a55cb8b92572aa40cebf290154f6317953cb31b0dcc48953f38f764fcabfbc6332fed54e639d9538832f15b40cb57cb834e5f2ab63c02d2d8d5ba623f96e8a00f00bc803570b8c6a5c2a9d7c013275d625e0249896a5eb16ec97a471d8e3a1c6439083770c555e8e01497a2b2ab02cc38055ef8bb257ba91dc505247522962e788a4b1270e7c56857a5806e5e92c3cc1a7312560d62da9834ab971704ae545e78b22179a29fc6530a7d599e3259878aa7309e4a9c535f8546599a802c10b26bd23d632d88f49e6b3cd470f827f20094c7615199548aeb1f142ba87bf26390c86cc687c50641666e06a8ca4b333295c0638aa8b32f4384b9552ef818e4bbaccaca61018e2aeacc9cfd501aa38e2ca4c71b03f26522cb2c46132c964b61f183e53259664693692cab31f1b8c45f91ef090259d6b3a9598b0bb0c14c2e598d88ba0da431558ef8f6e166ca6f98eeb2cb1384977439bb2ca0e741cd8a62965b0a8c1478b2cb24f0e74c9358d18a566342cc5c28f33130e5cad359878eb641522a6c7850a99635629590ef0bc24b9e22e92e6ae0f49b4401845d24565c1a93bd1f70782156c2a99276a9db1c44c6a94ecb30b14acb759148b307135c1bb58098dc66022a68c6f129a166068a386fc897b160427084bcae8b1774ba2597f94962aec9538ab0b2fb0fa4826597b87322a1acbcc39f07322942cbbc31d2f5e6042cbac7b90f6a5732cb7c39f32dd65ce1098dda90e31c3c438597184fe37dacb7c39d149d65b633890e6b2d7142c3d258118af619dcc08596991365a6acb3d41d0af545de3f391770fd5659653b839f149d635e385839f0fe2635acb1c70b073e635a969c40709c223149695961ac7a3ca2a85c6f92a15657e1f48aa4833318343538198b2bb177428592aea8470aa4a11595b84a24f8c12a595984a2597c12a551987ca54628f8d1f12841653e30c994eb2af488c9ba5955851e297aca9d3a3019d65468ed85c32859653e30f872ab01313ec3a554238dea1a9c3b750f5851e16441cd81150f560f14c0490f5113a216416c9422ae8b1464ba249678e22139c4b39314b17f1fe4c5f594d8ab6492294dc89d0ab64a6aca5d3a720f51f4634294ef0ab61f42ca4c46b0dbd4d562ab935491831ea427f86e30fe2176446059479b3234e406e8dd2b28b1edc606d4df1819650e2e385c906d54fae91393eb05f162ee3f287b50f45283672c876b3176119450659418cce1faac9fc73b1f9164f62768e44b1771dbc25598bb096155c61ec901ea41b4834ab8593b9fa20f4482255118ba61fd41be9510868b0e541ba82bb068a0efa94ec37924110d1694e8344b27316dc2e384acb26f1e445974a0d88ce) (ReplayFast.packedGroup 6 0xa4c0ab8ae8981b0a2c1478adb85462b6a145c3bb05152dc61cd8fd10bbe2dc47c68c0c9da364246df4c0d981a3b448224f8d8bbe055ccce4ed18112341c06c80e531c238dc82a826b2db2418a606cc4f18a664841af91e50112341c06c80e530d92dc61cd99b28d4f037c6df467d854656da1cdc15705690c563f9812b062a2dc2190c0971c6d0c562ef935f062a0c840ab998f147a144c301856326360e6c38186a70c9e1db4a678ec88737641c7c6876a86430c549af85df24a204cc6278c53064250ac49790450cfa026ca46815529965904a194321862a4d7c7e898c3320e35cca128ec8862b4d7c7e885df0266313c629831502ae0c84cc796f30cfa144c60690552ad2180ca11856326365a642e3836d07363b42190cfd103360cdc0ab998f0a264154981832128460e6c0f794252b550e6e11e836181c636fa190c1570bbe49446278c5306c209540a195652b150c569af85df24a204cc6278c53062a407c33e839b319a0c8437a95b120ca5c04c204321a08a3f442ef8133066e313c62990611da2180428980cf1c6e09a4ce183772de604cc0fb80a70b9a20041b2965702e205cc8618320acaf0964ae5c1432fc93b46c6696f321be55a4a118e590f3e4dcc85b467dad025ab218ac3bb040a3f442ef925103360cdc6278c530cfa1bd437795cb1f1e595c1db81ef284a36fc76886010a261d4c3ae8315019e418c82d8f49318238da0f7cf8f1fa2177c9288f01049e02e49ae904d284e218c43c81ef1c6e033c99c85131a0e5dfe0729054acaf465ca8c87ff2dfe494cb25930332f9572e2ef8c4f18a6648411e85132b5736fc768c0e320a919f67e885df24a20cdc6278c5320c20d8412a8251028644cc74c9565209a19f4c66879f20ca14d414799368cfb3e3c1dd8fd10cfa65f4ce198e92efd0d862ef813306c207dc0fc99211da2144c86f93030c06508c3b58e590aca1e7c3c1535f8bbe49443998133066e0aa415695ab26be595c83087612f7a1c0c86f93030c96572ab2bca3d308e3e3cce282191c6e595c6df5847947a313c629892f013636fc1159847151556ae15485df24a204cc9af90452b5641843b087550ebe5ef43819055219a416c32696e108464132ad5d045026656ac7c7836d0ffe5b84a468213308d56ae8228c4f18a624bcad5809b2dc236fca46822b308f3c048999846a6bf0aa42ef92510e660cdc6278c53005650ac71b8f8f338a41843b0935f20a96716ce282131e02072c0e681b52266341c82d8f492fc618bca8059c5812a066c51b8ee304e221f47a48867038206d40df905b1e02341c31794fab3873e3c10286e10bf6094443e81b703a2073c41b8f4920b623c468359bd9e921b1468256ad8ffe5ab25b8c7f302ae2dc47e899ad33674c747e859ad94a60a4c54a55cbb07241925b8c7f302ae2dc40ab82b3040a572a8d7c647312a46bc0aa5847839607344a755cb85d2611c80f4b7182561fccae585df181a2dc4cced1e5331f033c97c8e36981b0edc8228a6714a60e9c54c4b7196e204ac3f985df0266313c62987ff0b9a30343ff99ac981b663c60655cb8bbe04cc6278c5307361ffc2e6999d23ca572cc90836f32fa4dd435a969f0dae006c8c8599d8bbe313c629813307361ffc2e68b71333a66b64169335098a1594301599d96e20e6c1dd85df189e66721cdc3bb076e0e6c822599db2fa663e98198e925c165f61dd8c0cb2bf254447295baa5a317643f887a92d0656ea461d59f11864b42c82c41b0a39611e0ea81c903ae06f46838f0120b63d2431a93e18cbe60a202ec66500ba06129bbd05d1e914d16a7c8e368fe704ac3f98159308e3f4452e828d145e4f8452e8fd126ee4114134826304d64d12c36ce37098e4152c23d57102b159162668bc68fe70564ab887f31fa157de10280bea6bf035c06d8dbf25fa341a883d57f1e91253ebf1905a83074134cce8dbe825704ac4a78159030657dc2ef9106a4e32a9c552926314f5441e9289271076a4114aa596450a26033c8838e37203e0c2c7a4827b26be298ab22d2512dc213e482a55f7830605642ef92512d021f0c0678e37220e4be2adcc0891a0e531e03a9846a20f033c71b8c4f18a6407ca6380c714ae2954273807720aa341c3008089220e07540418fd1007a03546df54c794b22a7414780771fa261b468352f9951e031c5295281851a3f424a7d281129e055c6c0904507720c9480f494f82ae4a046c08a83155a2b2c56492f9129e47bcadc528182ae4a029bbc393335d4a0609595f72c8a2ab43db92810d620ca474982ad26ee531c55085972d4665f455f55f782ae57dabf9c3e914b557de0958a83155a2b242ec85912bee5916b87872114ba2adc06795a6abef57dc5385281945e01d46838a2f14e22974a9a9280ab4f031c71b540f9562657c561535f876a29441cc9044a4e32a6453c83b514a60e948224c0d865e407a590ce3701ae36fa44acab3158a0fa45534811aa4a3d223f9cac70526297233ec25b04be09849a245af8da658cc2d4d1b7040511d68df85cc83075e24590412b8256055c5418ac7155a66f4cd9894520c2247c52e82931fa264ec5fc965104ee3e3a095c18302b204ac23a8aaf150a16a41cb8a5e8b5317642d49271159916a62ec93030b5229cc98e8fd12b4e0ad43c283272af516a685e8115113622748f788592d42)) (q (ReplayFast.packedGroup 6 0x1a2c1f687ad0f123cba768c04123393ab6ad58fd095ff106c1cd86392dd2089445680e31f1a03544879055012638dc57f8f8e8cef0644096867720c2249e327878d84863ab233bc191025a024420d8dbf073619dc82a844f20b66214b7488ad121e18e409585f31f1a54f404790632f6a38da33bc677040a08647568f8f0c1e465406b8e368cef5ba4456890f0c723e34bfd8093011e418c7c78e37045e4c2a0c8c12d1b7e024420d812b0be63c043208ed120c206447e880e320aa113c82d970b035621ac47180d508f7545c71b906308771d4ca2f41919b7e02440968ed120c23c040c882111f1e53e471b80d720aa1d84b2841919b7e02440968ed120c22dc47808641083604ac2f98f8d08f641543b0843b089e1134290905b2ca23e3c7fe90630cb61e346278c5300be249c0cd81a1203e3d248a98191061219da493c6c9189e314c0b7886310da21e400281f31e9209dc0df91532a76411418986768f1b418c364864102b636fc01a83dd1c6e13748d285b50b9221f40aa911b11f204041f6878d124d3ff6bda95251c6e3d240d0890710c605ba7c6c035223a0faa768cf01006a106c1cd96e9045622bc42480b1011a023cb268e3695ff113cb7b905b2a7a418a096cdbf1a0e04b423b4afba2a638da096c091025a2bec57f87612c112bfe1218afe95f704b46838dbf006a024420d90610c7211fcb7488ad115e24144248afb040a08647c7912d1e922bfc768905b034e197c069868f1c6e1cd498590629da31d8c0e682b095ff0f9cc16845695f704ac2f980d3016238dc070809320aa3e3cbda802b225a08bc83190451e9209f457d412d9a0e36fc048841b1e0204b483080e120aa1d84606828b96e204ac2f9828b20b65b1c431887901a638dcbda94f920c63e3c01586c9208a09dc0f9428b8ec204ac2f986431ffa3e3c06985211c6e13348d1828a825b3c04683847f0456519c949819f1e9202b606991a31c6d02466df80911fa204b4056904d00862bfa056c12d01223f446df8ed101593b8e10295f49da3010457fc0d513d34ce471b440988460faa056c9e9081236fc09680911fa2532c458886310d221e442380e320aa1d4c83180d51c6e3b4405690ff15fd3b4601a8e5981aa38dc058809315ff5c6c7c748b19e0205bcb85819b033a416c80f8f490c86551433686bd05fa1f7491944099b7e04b404888b120aa27a42048fd1025617cc28e98e715d3010402f949503a60212204c9e9116236fc048812d00e604ac780825920c211fc7e8822515fe161c39990550c7217cc28e80d52f0e12dc71b88eb099a525494a90630cf61b148d3843121d22424204828d312127a64589055025617cc29249a78372548a3c3c6670f0d22c66df809110c3038c7e8478783a64a8a23bc0df1fa110863638f8e825b02447e898d71b7d0246048808901eb075480f40919b7e341c574809120c21d8433e40918e66341c09585f301c241543b1875b20c6024425b851c81231b1482d865b0c5e341c0958c4d18a21e1c82691331e024a4c115936b21d251c4431886910d6174423b94dd0b0e108447088e311ce23ac38987170d1a1ea43f889a710c222c407a809102591e1e362865b0c5e00a423f84292f3e27a445388ad276a238448287130d161ea42e987871e5d3036102870096e3024c04793451f1d2bbe0708d0695d3341c6df812b0be6149433e47f3a0aa41843b784790fe52b6e326935c95af10ac212905b0fe7625482646ff8dfe1b4c764447d8f521f3a1cdc47d08fe415418ac44320990a2e83196bf1e9107be6838f012526067c321923f1e91068e83196f71c6d04ae3f983150bbe04ac14592510112341c0f7839b1fa2068c50e89391da25054a5d8ec892733f446278c5320c2641c112892f013636fa1cdc157055d07be3f983150bbe04ac14592510112341c19b839b1fa2068c49c86f515ae07bca5d86a683df177c92880891a0e3f440d181ee95af177c92880891a0e08f435341a3989e314c0d481a3035e3c047a4901f20b65554336864906120c2c35e859b302124e609587f3062a0a2c1cd8fd10bbe49440448d071272036471b80cf0bbe494428994952a924c0c72c86bc927341847e882050bbe49440448d071e0209649b58869115a177c92880891a0e050cab29381209a401c82a8513019e14de06c8e36873708142ef92510112341c399839b0ec21d543af824904864154831905b1b7e3c04949853687370aac2ef925101121ccc19b906107362b5c7c7893925261d8c80f930306692b5e683822f04624a4c6df87630cfb038482a439ba0c2177c92880891a0e1ccc19b839b1f1e19f449cc241226636fc49c904c8cfb41847c786c7040a177c92880891a0e0cdc780825726d602cc43188791dc6025471b802b2d9e4114a618f488737418410285df24a21ccc099822f04623c046df81550c764dac434886b115a20ec471839b20b65e7c82687ed315e419486f875b20c6196c3c8868c873741843b18759235e415419697fb20c50a560a18e9885170a2c1588fd102ae0a52145c5df02660e6c7e88b711f1e2ba41458f8d0112341c6278c53228e613cb13905b2fc606bc56b829315dd0a2e2ef828b0cfa47940678e3704be2b6a33ec28b011219f46834ae996e20e6c7e88c0d1f1a02246838ae9035e656c82d4ae9981a3e340448d0731c2) (q (ReplayFast.packedGroup 6 0x2b62184c5f304ea4154035876f0fe6074c2818aea84eb3f4401e906129e6413431c96a91f1e641c184841b089e09d482d8e370e860d54419887d1e92240c347865923050c2601e96a91f1e3f4483085250a3a12dc5748e3706120d5482d876710fa1c7c41b918326ed0c2639981d32a9a064c3ab823700c6418cc2699bc81d73f4402a8091189e314c78080eb033606ac0ce901f20b63d2403195452ff20c2476d924e832700f4aa340eba0c23f447808055012204ac07581931fa24154210d6530617037471b41938836087c31d84df0886113c826905b02de5c643a1886b27b2238c475868f0d26239432e8be081d741847e88f01043e03ac82a812d0ede01ae27e806a825b535482684790a06519a075d2fd0be6149428e9061007a3f4478084b701d61d9c38d84c50e3e04b4629825127fe04cc0c9904d07fa4b5c2de83652465064e71b905b20c23f44780821f02de218c436905d1e9254dc0e1901e81d71ccc10f94d50eae4134831816f0d8a218c470981f1e92018cc0740558122015402380eb0482064c145c19b02e9064e683906126de416c12080472c0a02fc7c780970d8e38dc0c9828b1e9209c4a81891720990a2e1208047017e004c0da81790c1a06520c9ca1d036a05eeb0a8f4881d7024402a80471a0e04ac7e880eb033606bc0bd905a81d7011c07582052be6641a075cfd11a0e17cc075977f1fa2341c0c9841b0a6e09d6830905b0c5e3f443a18047012e02fc11b8f8f0d8e065c7a497c920c61d9ca8b865b04c2148447f84b73121065e12d865f0d1e238cbfa41939fa2064c683412da92e1492075cfd11a0e4184bbf8fd11a0e14dc2f98d07312e413431c83dd008e025c80680bf20c608dc7c780eb04c2057c36287391f961984b7e886f10e621b447e887b11061eb42fd82a50732605a075cf490cda06ec8a940559a0e4184048812b1e0218ec02a8fd10352087c9b5886b11c603ac20d80d91c6e04b482d87432a2e409c8318f492f925dfa096d77f01b238dc04b85f3201a418c10f81a926d6036471b886310da3f2cb678f4881d7341c095809100aa17cc075812d1fa2064e292851d292a14da096cf0120c203ac7e8821f03524dac431886d025617cc292875720c63f2c7a480d91c6e5fc40e2901e81d75dfc7e840559e02341c8308c4f18a6015410282131f1e026c075819b2526067c7a4901f0cda554caad892f03260bf493240eba0c23c0402a82131f1e026c102910b20c618ec68385f301d6106c09690552c0a01140248e99209a065c82d97a50529065eb02809b22161d8c21c85212786569426e412d84263e3c10284df2bb2026c88591950dba4e2c94240eba0c218ec2f980eb20aa5814292804500921d8c74c904d20b60a2c21497a481d7026c88580eb209a01249de83fe81d72b5c83190610e6e137c23c8aeb16ea04143b240559e0218ec68385f3189e314c096905501d64dac02a886310d6625c024887911c2238c82d96051f1e065c20d8433052a418c3ad97b50a4238dc262890704ea3d248228673029604ec49085cd307e1ca20cbc6c720aa17cc96b85250a3a4194399875b096e418c2e988070cb60a54860868d0e26161c13b87c9129503ae7808d07189e314c0cd9293033e1d8c7a4901f0a421494336844b032e1034185857a80ab41341ee90550c76341c01685f302de218c43588e30516149420d971901d6002c05c8a1d020a416c14a90632f6a442c71b80551f1d0a5639a9514820b075c80f40eba09a41542f98d070c7605bc43588e30516149420d971910c60f7401696051f1e4f644798853050602ac075805580aa041414a428b8e661d8c3ad905b20c610a4a8a412d9e02341c6278c5309be04b482680490516066c949819f312a111421a8f49203e5624336819722f20c2e185963c8517012431d8d0726d621ac41d819189fa141cb0284210dd504b6780863b1a0e313c629842508f2401ca3388ad03364a4c0cf890f1e92407cbfd866d20c6065c3ac9555032a0bf403798f3246502466df8091025a41340c8864d0516110c82a84770f1a218233bc25f04b638dc7a481b905e511de096904d032219346df8f0108ee08141088f8f0da61c0a23bc12d209a0a2ca6a905b1b7e024422190550322010c09588610c6a36fc0198b7108ee211443390a70342407c7e28f4888ef13f4058428b9b7e341c23b812d209a0a2c0c8824321c10a2e6df8d07032211dc7808dbf1a0e19dc070828b20a919de7808d0704223e3ca7c839b81a638da0c8c12d209a024420d8dbf20c20644221804329aa0e6c82a867710c2072c8a7403181261b1c74c86eb0062448a33bd05b20c241543a08dbf1e0208ac33b8f490f1209643b78b048f13035c71b81bf2c1519de0d0902728ca60820c8d0611b7e341c23b812d209a36fc04881910caa013ca758d07083604ac2f98c4f18a619dc82a844120b618bcbb38e372f6a418c39a868b1f1e61e47a481b5229d1a2e11780a1125d19de5778dbe8323341c23b8f010456341c20d812b0be62bbc82a844120b64a4c0698e372f6a418c39a9470825b02446df812d0322010433b8fd115fe41847718091025a106c0c886771b7e3f4457f90611d5a113c82d863309be00d41ee812b0be63b447c7815f01263e342e880d51c6e10ec831873d04c21b2432d90ff227e21f4481911b11f2) (ReplayFast.packedGroup 6 0x5014bfa41819fa2017482a842101d503d6185905480bb41847e88f01043e000c239805d1b7e096401980f51e92060482d874303565c2c87488690d8a1b1c42390631f1e02c4046910a81eb00cc7e8821f0c7603ac0018473033a3ee4431886b10f220eca1a80f4830362e407540f581aa5ff40d18f8e80bb41847e88f01043e18ec075800308e6126c826803b00ba416c3a181ab1f724e9c43585331076238ca78868d0f8e1e3c9fc405d9e0200ec8308fd1043e18ec33d80f51e9206747dc9467274e218c435858110da20ecbfe906300ba094450e81db203d017626f8073189a314404d96f71c6e099402c97b300ba060433184311166236c17782ed208a5e6c80440f580c6071c0c940eb81d6341c7e880f52efd05ee869872a81eb000c25086a681d7341c7e886a720c203ac7e880f5040a641c8e1906321c205ea0c8c35f2af905ee82686391a0e000c239988920b606bc095d7e32f3a5c7c14a40f59a0e3f44bbf906101d6341c7e8800308e6126c826863901ea416c3a181af2fc642fcbce40f59fa2418407a906302c619243ab8667091e126c24f8c4f18a6036471b84cd06ee5c8c2e6922321cd03d624d904d0c7211ccbfe8909121a21b443c911b1f965e747a4905b0cda06ecaac82371f1e0d5457d40eb9a0e3f4400180eb0d4e3f4478081a908e612842539055209a109407a946681d7341c7e886a7000611cc7e890611e0218ec10f8d07005a06a47dc886b10765ff483180eb20aa1d1437586c71f1e02f48e140eb800611cc7e890611e0218ec10f8d07005a06a47dc886b10765ff4831886310f203ac0958e3706aa470c7c7412b9e023f4410f930b2f923e3c7a4825b146d03ae05e800281235e646b9406b888244ca02ac7570f0d000e095809100aa03ac001806b1e02072ca5d406b80060924075803d017e05ec82d80972c0a3e3c03581910eaa57fa0c8c63520aa38dc831873b09721b2413c90c1122a240c0c8819b2989064632d8d050d1e3d2420d81bf1ccd05ee3af995480d70644001c0eb00060934aa6905b297606e47a4819b1fa200f42f996a9017e3e3c04b995504b638dc399905d10e6225c03580dd20a901aeaa6905b0c9e53cc0bd904d20c618cc8608833096e6412001c0eb04be41547e8803d000602fc04b830a800703ac12f90551e023f4401e8205047a02cc7c7827520b61d1c0d580030d9a01ac20d8309209a0f84201864d29d610d47a483510df510d60d5825b08690d466278c5300c60d4418544358c6a197c81388ff120221b443281850002429a1a8c1650ce64374ae696f50ef255ba035c1ab3102413421183088007416c31a8fd103564154831876d00d6106ca8b88ff120221e443290ff0006429a13ac23d1f1e081401e8c4f18a65354826827520c61d44035843d08a210d40cd91b9203e1f641a8443580d6106ca6a8309209909d601e8c4f18a609d420d843d08a20c240cd819d203e3d24bfc8351b10615ea184c4fd28cd09d601e82610336067404280631e910986a13886310da21e400291a51e9238dc0e3958484bf3c047e8803d0be6097caf98f8f04c2418c3a9870084bf17cc13a905b0356137c37080ab040a08f47c7826120c61d4ca2f85251c6e106c221825f012a4134a13971928ce218c2e793d910f223a40f988bf0d96121a130c27520b618d40d582610836110ca8b904d12022194a13426184c209d482d873d03561474c4084b7209a43049d6942684eb1d74c5e40eb81d6092413a804729764dbc327819b036a416cc4d90630612415439d90631e92011cb5480bf1f1e613404b86c91c6e12e4682430984921d84caa80be84eb3c04184905b0c6a4a4c13a90551a0e03ac1248c4f18a60d4422b80490c9a53ac98f86cf0e050d4621585f300d62b6c1a88755209a418c32d868f120222a427e979c86135f54075427581d606463b095fe81d75094075417b8ea64d9a075cd071fa203acbbf412d86064112075cd071fa23c042f980eb20b604b420d817b325e5b1a0bdc635035221ac47180d908f504b678086351a0e3f440d485250ea6418c56d904d2fc6545c480886502de03d606c82051d925e6471b40eb9e023f44321875d01d6081437f40ebb12e413432085f30eba149420d84df03521b8405594fb2e32519c43185cf27b221e447480d9117e38dc243843b08c6418c87f94151f1d0156048812b00aa03acb2790611e0203d409685f31e0205ec82a819b007a58147c782130c765354826803b08f209d420d83eb115a243c0c84275a9aa413423c803d2c0a3e3c363806b2b0a1ccc3ac8e370dd61c14831417b84ea04b682d81a1220d03d6830803d2c0a3e3c109863b0be60c2482a812d20b61d040bd841b01ea2bcc3b295251e9220cc190d60b1c6d05ee82d905520c200f4b028f8f0d8e4fa403582a90eca5614a92817b1c6d0c2601e96051f1e084c31d86c704ea416c184841b088641347fe816f20c621ac4718294861309d482d803d2c0a3e3c292875b20c6196c1849585010a38dc031916f1e910c2601e96051f1e06fc1548f49017e45bc19042758ec662f2075c09100aa04ac7e880eb04ea5edc82d81a51e92407c03190c484eb41847e885f304ea41543a2803d2d523e3cc8386c70612106c21a905b0ede18bc0cb8af303723d2221ad0551fa24184a6a81d3209a2bcc23c876b0cee)))) (q (q (ReplayFast.packedGroup 6 0x11cc102824904661bdc6df8f8f16e21b2407588451086219c43c81f3234a613413b8e37208a468c82d863529ee066c8c0901e8053000400190610052081401680391f1e084caee4039840a3c941029061189e314c780822b00b636fa016c029040a418c8308001000611cc68380ad005a3e3c10c8dbf008e4dbc82d862f0e6a03d4145803881eb4dbc82d9115093606d482a8f49085661e2016cd0720c200040018473225a3d2407a905b0c5e069c01c802d1b7e04ac082839a8257125c33e41058002313c629868a805b313c629802c81eb60b400040ad9e02418401482131f1e08ac6df82050006314c627802d278602b4c7f402d813600b2056c09b093e24ba01ccd0702564132016c4a5125d00a683190610d8a00040018473005a416c32d87352a7a2424486887911c2446c05680291a0e03d47a480391f1e61348d296c50e2e38dc04984b700be51d46df4039839663ac11786530caa419482680391ede3a6207ac041039644b47c791a5064100a60569063000611cca9e890f108e243488d8903121221b40008c4f18a65e7482680291e92069cbe588f12a264154c26827d1c6e122c24b822f03224112014c001000611cc0da912d222a3e3c1208dbf012600a405840ada0c6000c239953d121e211c4868867121221e443680011e025b1c68380ad1f1e469471b80eb1b7e03347a481a1000903ae019917e819b06fc02f94752e2a5612056c00308e654f448688671e025b1c683890f108e240c484886d0e6a02b47a481a1204e544c0b7841b1c6e413402f9340815b3c04b638d070002000c23981bf237a54d402e8dbf006602c4047901f1c6e0bf4c1297e480bb08c49f6402da0c200b4cd3800126de36fc831800308e600a406681cd045e44ba016d06120c6000400184731e0200b4683805d1b7e00cc05680cd9f1e024c058884310f24694aa18e3723466132056c0030002418c830802d1a0e01746df81d9015a38dc06b80ea815b076402f80cd2e2a022202ec1d91e0218ec239805d1f1e02b471b91a5110220ecbfd80eba0aa113c04440ad8c76017cac281930836112482a904d2ff600ec45583ea80bb313c629823100b7026c02ac5e5125d00b6780863b20c600b46df805b00aa3d2202dc001033e53ec431886d2a52544c13e8e370056411202ac0ad000100b631d90630002000c02a8f8f005a3d24c268057033e19848c68184805b00b431d84732346070471b91a510fa220488d883b2ff6415480f849b209a0fbc1f5879508365e9c8324055800208c402a8f49033e041450e4055813600041188003038207ecaaa901f06060bf4bcb40019fa2015482a818120b603d402e805b01d6000c1b08fd10e8e11cc25394bb209a066c0dc863308463d240d7865f1f1e1a3c33b88ff120221b4454818500020faa0c0c18101eb016cc988f011fa2065c82d81ab00aa415402d800308e603d20cbcf0100b601740cb82052d39065e7e8800301d6016c02e805520aa068c7c783611fa2065c7a4819d08e6129c01e904d02de519c431841b120e27a20d1c05520aa016c7e8941506c1065e333950480bb016c075805d040a646cc98405d80aa41547e890630e7e016c075800300ba060482d81a31f1e1b241b084a7297641340cd81b9084618cc0cb8f488347017402d8ed101d5017602a905500b63f4400184731e02017482d81ab01eb038c6df84a70123616c826405d9e02015482a8fd10616015482a8fd120c6016c075800308e601747a4819d01c636fc2539415209a3e3ca33841b04c1017602e80ea80ab016c00184a11b7e3f44c73805b00aa081400184a101223f4202ac05b01ea03ac0208003094236fc24c904d006a3f4423981a320c6015482d8633034a3e3c04980b11f1a211420d8837134e3d2482e89e8834b03ac0d1906300b6000c2508dbf04ce3f420d1c05b01ea193c0758041000612846df8499209a00d47e8847303463e3c11c8179039e407a0d1c093226a02c207ac05b00061284a658f011b7e1264826803501d63f4423981a320b603d4b8541a380b6000c25094cb1b7e1264826803501d63f44239844f116203d643488471cb101760e397f080b73f4402d905506c2016c82a90610352416c3178fd10e860174075800308e603d44d38f49034a197c13280dd034638dc7c78237261503d600180f5040a179449c40f5a0c2418c362805b035241547e8905b0e8603ac02e800308e603d4a9e890911c2097c7a481a5303e13b447a425f808206e4b05405ba0c206a482d862f1fa21d0c02e80eb000611cc02d8dbf044a097c83189a71e92069432f81a31f1e099eb7b98e684bf418400180eb00ba06a402d8dbf04be3f44112905b0e8611cc362865b2a7a2424436887911c209d47a481a504ce4174002981f030a38dc7c784b700a6033213ac04100c606e4042425f81d63f4457f831480b7418482d8473093e126c02d825f04cb08148e1990684bf18bc7e8874308e6269c7a481a50cbe068c7c781af846e470a02dd04d20c2416c7e88c4d18a2418c0d78f4900b6081449c405b84ce06940ae865b0d8a0f74317874311ea54f4213841d1212243441d886d11c2182c481888522e2061438a87af0fee1a34152839d00b64e6c97b41af8082018c0dc8080835301740c0d7b701d50156227805480bb3f4402e905503020d820d1c6c704b6) (q (ReplayFast.packedGroup 6 0x14ac2cb89290fd50c5677c82131f0d0c2e6f582131c010c2631a81ad2ac25b1a179c7bb06061faa045c08b28e90bbe0cf8f4285db14acb3642a59f0a084c77b42958db24d82096c5df008e02f40968825102a6474a1c969e851704ec36a819284eb164c4114271a72216f2133d9a11b11099606d8e0e84c31f6c2bd425f8f2e472a0fec0a7324216a20f7d4330e5d079e30c866f30b106be10281fc83570e8c54241a9a75e5e0c10141a5966e505c5b241a386be56f20cbc14302965ebcbdc87790005064e0a596d30005064633386490d7906166f58e1f05aa3782014c02919fe037464c4181828655920bdd36503cd04b602380bd0276633a095c32726850416861831c81eb02f4aac40f1b2d6158ca5b40eb8f760caa02dc0cb00b6456a068c56b0b8620a2066c29713c902c633c93c4815b4db422090de811b023463d80d5193102162f780a1099602143ba853d0af5023606c80df1a5d02162f784c706be5dca02dc067019500d620d851e8063106c1ff402981ca03647194003829604ec2e64001800200a4018800304861d543279172800700a400080310eaa000c2398c4f18a63c0401a819b203e016c68395251e92068482d864330a245d48dc841b08a2113c22487d920aa41342bd8085007619041f58f8f115e21240468dbf01230844075408d807a620a02dcf010d9a1d54039819f252607bc7a48667234605ea01acf01006200a4000800308e600d4683805b20aa02147c7808d1b7e00cc10880eb108a219c853816f0c6a413482d81d9089245d2046d5251e923c0412496531c6e023482d865f015a5f14068408d8eaa03c2042c031000253e4a0a8b2080b700c40148001000611cc6278c530932128424e904d1b7e00dc7c7821101d651340b740378d9a1d54119890b2fd61ffc05186fc806b00a40008031006a415401b80e11b7d00de3aa82492ae20aca01ac0731e0200c40018473093212848268dbf0c8200d47c7821101d65134a7d40358062000c2508dbf000253e4c818e36806300a4000800308e6418402d905b0c5e00dc6df808d010a066c0488d07006a415425787410caa4454c759649040a00c47c74035805200040488d072a4a3d2404680850336000c830805b20b600dc6df84730eb602c40668e371f1e023c13882192a8621fc4239117006a0c540444085811a000c000802920c2016c82d80371b7e18bc23980911a0e54940e580411e92197c07a9055095e1d0432a911531d608147c786c722de1bac71b890d00be240c042841b0d1d03d6a928f4903961d6c0588e37019a3e3c363821922dd033611782b08163133495c409180060004014906100b6416c01b8dbf0cfa016c82d8003000200a483080371b7e0e6c9308028811b016c82d802900023c04046929303422042046c003000200a4830805b20b600dc6df8033045611ccc108869108e02c40478e3724c241540708d0700be4c8c07a4037806e3c04120808d1e4a341a046c0371e020904239808d1e9203340489054819b00b47c78473093641347bd827124c238da048d7cb120222a4bce90e1209902360da82f31c6e036ccc382b0806f00b47c786c708e6084c0468d072a4a3d240d095251e92197c0168f8f04261b1c317916f1c6e017ca3a84cd20aa1d04375890d10ce3ee401b8e99304a407a046c62f08e65b1c434886b115a20ecbce86eb209a1d0424d905480b700040148759203e00e60eb83d9056900b636c805c80530004001847320c600a401689271a0e00e482d805b1e92069c0468dbf01a638dca7c984d1ef6413424c867c811b196c68384730942129c82a904d2fc61cec31990812f39016e0008029005a249c6838243036a52ec6df80e10122415201cc00100526394016c02920c600040018f01011a016c82d802d1e9200e471b94f91f1e08446df84a1094e02b482a904d115a1cec2118905204d00e6780805b20b600b47a481a102b600a48318001000611cc02c951310de22a40568dbf16e200ccc8180d720aa126482683dd07de00e441a40ad8c6a11cc25084a720aa413401d8408805b418c02d905b0cb63c0431a808d005200040018473005a3e3c1088dbf0942129c82a904d0e7600ec21183eb114e22b447089052a721a3c71b80cd252500b6780802d00520004a7c8e37282a36fcc8181bf0122035c82a40918ec20ac202dc08d1e0200b401490630002000c239875f00b63d240568f8f309a08446df84a1094e415482680911a0e03c60ec82b08123190401d819f00ae1094be3950e80b7468c71b805b1f1e08446df84a120aa036cabf8d0680b71d7c02d408d9e0200a4001847301e2416c31a808d1f1e04147a481a1012236fc083c0eb289a53da048c4730942129c0489054820b00a40828d0720c61b24000800308e606fc80f81071b7e2dc4075884310f246940f98e3704ee04b4a9d410780c600f4be14105800611ccb638869108e22b4075979d0209023678080f1005a02340144105a09a129c6df408d9e02416c31a8001000611cca0a81291b7e004c005808d006602c44228867214e4a4c07ad7c3203d03c6780802d00520004001875f015a03c40cd82b081e33e3c8318a1d03b207046838f49309a5afca948dbf10de129c432816f209902b600080290ebe3c04016805b8da6487201cc53301e2041cc588e98805b00a483180010006) (ReplayFast.packedGroup 6 0x56ea138c9e9152a27a413890cb26060dcc5518077028a137c2cd97ed15824a941f39301113a4c741e342718bda21ec3fb8593027a0514952922909160fe413847f78fee27a443d850b21962c8c1c8879f172a02f48208ddf066a2a8c03b8d270af24e740ea8b379ca603547fa4b23a32e1e7c5ca968c90f727a48658149028a2a8c03b90df10f61e7c6ef8d2720824254071808903aa3fd2590c0d501c639124f4c7f72b261464b408149219648dc2b289e921be177457f80772d7a0e443cf98410b8e11a437b8d27208220a4397808903aa073c1294aff953e5adc55249e9a32e0cbc0678daf2062035c71647f98af24e723fbc7f72b262b3c3fb9593219627a4cdd8a9506e62a143fc8aa300ee168a4f4c7f7028a4c0c26f959321960dcc1c68a950b361fc4c358aa31582292403b92a52b3e0f9c1a047f78fee2b3c3fb83730fe22a544f4838d3376601c56649e9959a16443d4879114920a5c3e747f795e6146486590df0fee2a9c03b89a68fef0dcc4f4879f06e61fdc48692a1156a610427690948fef1fc43fb92a1153d22d688988b48e1b0a4c38684c090b7216c08f4afb873262fa579d4b70ac643b428590df0bba119486595a502924dea577c0770a0a345a575c5052d3643cc341935511392ba60638b5a95b34d049864ad780ca43b23d7c5d70f5d23d647a8a98927f2a5c54685910f2224fa4f4c9e925422a424f4d9b716d124762ef838d123a29224d3d7ed1589252ebf68ac2922b17b448a493992722ac4b4d97ed09fe226c4548ac292735a6c44e88e510b21e448e24921ad6e2b4248ec5ed0a56665c1ab8eec922f205c1cc99bb2a96631453f49158a2a5b0a487d9b714891f263e4889a921b0dcc484d9b7158523fe030806521e12386c8b9654901b1644b6d96c1128e156c9d845a3a51e0f0494d91f689772a6425d84f311c112ee3f886e511fe203448c891b118a48048f788192ec2155c2d185d709762d72482c5d72009240e3c891ba91ff1c2447048f9ae122c8a47ad9b715212386cdb8b5c916b22d454c48db95222d0cc354717a3de1c5a41ec5050d0601dc41e9242916b511453348b3a52e227485e48a98dc647bcb3a88a891631e3c55548af81a6369a455c39714c522a645f91ef2d690d5e1ab95ec912f1e4414cc29924de5b42442c8f50975220e15183c71132226c44e88c523de239494a888315621e44ad495bb0f9a48ec2d285570e6a2a6c3a095cf09762aa2441d59b28aa2a1a440c2a3078e226c34a91ef267a2204b688a4c91031e149148ac490ff21fc27f8ab290ff2acc371969b113622fc34a91ef267a5664b5a8ac50f0a5dd243dc78524522e5215bc327056d21be3f883c7113647bca248aae906f0e343f88373054620dc43d8a43318a1c241e38a412196226444e8a3f24022164437487b85461fc44fe83c71136227444f91ef10b2247cb6894490f0a21ec55a8aa92452432c0809459153921ee38484f3101920de1b98133071a0a8c3f885df0bda20dc4ad8959078e226c8f7887d10f6290243ec6e3338120de151838d0266177c2f6837313fa0f1c44d91ef2da251243c2887d0a1611940a48145095a48a41f08981106d21f69f28aaa90f7142c0a4883690e747dc2ad88a090df653440c4861adae1b8c44d91ef33812126cbd975b15750d06980889c85e304541ca82bb21760bc41a085530aae4bc4913969323aa030cc3d483b840a0e4241bc465255e12b48d693dd25d6193497386cd0ad21e92183c3072c7d20d648e874e8dcf13fc373926890670acc7e040b788d202dcba248238fe20dccc3548118baa22d2403c3a514a51fde4fe8b7c8fe717ac3d993332b011f6ea24926f2da91f663f887a92d06491a3e4d1ef28911ebe2ec8aaa8f1b03740718c728f13038469547878f52657c96f475795224a0c54647178bae59aa38ac07719391c4e5bf84f917191c163828c9e84ff09e413f8cc08e0b32440d08c8e8dff2a3c54c871114a51bae3758e4301c234da375c0db01a6374233ac6751af2036c694467581a603847014663801a0114a0943ef87de198a21ad5370cea018ca989535064a10d207fc0b321ba050c07f46cb8c1a1b2a36ec5472cc11b2e30b87028d933bf46f582791d6d1ae665b8cab05aa33ba017c02f2fed1a9e26399568d2714bc3fd867d10551a3e11e853c8cfb17c441281a28cef03ec1634663a09e33fc21490468cbb01048ae462f80ca114a2fdc5e52cd116a61f183e53305161ea7c992d0da6059c92997a92af115e600993fa8a7b026c92c45379a8636cc29a8dbc8163494c058451d8d620ca40ef44cb801e008408844c78c96600225cc22b1b7d10e60dd864900df01bcaaa42658eee5712014c02904ca337a037c66d2a6201bc21c44278ce6109c8e04477840a07fa133c75708ed02360468266894b15e4b90426584ca3f1a24bcf85298236d223dc41b0a4911de333964488c7018488244518fb21f84c4191650111112e2db9160887b16dc9a3443b8b724dfa21cc06d0d71109e339953f084e065221ac7eb0b3a0222213c013232e1cba210c64922a9107632a804f22ba0aa489b4409885254021f7c3ef209210ac67e43ef88461094680439d9eea3ce218ac31520ad0a96152905087373e0477a821320850d8632d830886ab197c31a868d28ca53da1a8c5bd0f450c861158db0863b))) (q (ReplayFast.packedGroup 6 0x58dc4078945123e2a5437196cd1bb6348c03b80df17f21c1c5459869151d092e10980ef01860dcc125887f159d092e10980ef028a4c0c26f8373049617643f8834524521e144078949114609c4cdd83c0868b66dc5608a8107322182125c149028a030c1b9838d0e02092c91487850bb20d148e6894911465a6c524424b81860e34380814906e60d14487421384262a6407793030a26177c928859b028a137c06185ed04960e442ec83570a5648a42d693792e2658ec3c283e7001200341b08aa71512531c905930112850d5e5628539154d092e07793030a26177c0a4813d018617b41c6824b0a56665c1ab85a31499092e9288471161e14e45804213849603bc98185130bbe49442cd8145018617b41b98213072223d429592290b5a4de4b89963b0f2e44cc004800d059a0d84cd58cad197e0b54679421381de4c0c28985df24a205240a2813d018617b41b9838d147a02bc5e883571b0623d4ccb97132c76357c004800b040e084c06596ab0ec2376a125c0ef2606144c2ef92510b3605240a280c30bda0dcc25d8391049614ac91485ad26f25c4cb1d87850012002c00680cb06c217648e6894911460ecca6383c3b336322a1d9d97907850d8689998cb0d620aa40f0811d29ea1f5c8ab424b8722144c077837304960ecc8898dc306c20aa47ea80d501be38e43fc8d0c86c302243868d0c8497081428987330b361f1c06185ed06e61eecc66939701121c345d58c8b08fe092c3ae8361197e1fac68f829d06aa606c666470db36e5db223fcd13191611fc6914361840a1ccc370824704961d4c7b48ced1fe60d8476b44bba606144c2cd85df0292051409e80c30bda0dcc1c684bb0a56665c91483570f0a168c2ec91cd23c22524451870d319628e2386d5a3078d168e05782972aba357c6c1876132e512ee1b9890f08e302bc14b83450ec236621a2c0af33610d0606180ef068a2aac2ed90df0b3605140a492290b5a4de43cb963708e258ec899800d09760d0455944bb81862d3c03b8c8b197e32b416a8cf32232608c1c68cdb042228f21a0c1450186437c2d683e709be1fc41b999bf0682168c1c6954a86832904cdf8a9b0682567a238c0c31566030c54687f101de166c2f680c3027a176c86f851b330a143c26f837308e2245c8fb83c10aae22644629201155e522c5544471829204f42ed852b018617b41b9838d06ae20dcccb8b05160621ba1a2c0c310462aca081c7a9281903be0ab8103068a2b442ef834501de030c2f68373097665ec5a68ab10bb2242486f813d028a58ec9dc92290016187c3c2960d101e16f44a484711146144cb6b8acc8977177c92891e5159a245cb6b8849113111f62c7807709f24aca1a2c0ef01860dcc1a2847d028a16b41f390df09be16442ef85d904e21f645448acf24ce49444a1927100ee4c0223ec34525a211f225bc5d90fb10d16559926314f90c66ab3922907ce040442d96ec84e322a4cb440ef81de040e0618373127e2a62077c0c302060e34077837304e21ccc380831915662c5458996888633177c3f88ab1068a47945bb893884e303bc1c685df0206030c1388ab317222e5c58a91e50a2602bc38981491ba509c6061838d06e61fc418c8345096e09c458844b78a26437c486434584e22c1a18ccb8b1706144ccdb831881df0e3408180c306e60d14b4d889b23de03bcacd8ab2868b177c0778ab3096e2b3c9288513068912de86f847d92422b121a2cb7916121e44acf84f92712226a18cc7f121be2aac48782718f92567a081c38d0186040c1388ab311862c52138c7f1096e65fa081c38d01860dcc0778ab308c2139c52687912bdd03be2c887910fb211f42ec82971481030e0ab80c281db56849e840c381da4c0c28580c304e2432c5458a8f0e1a294a076c0c304e2432c07680770a0a040c07788850f3e60e46938579273a042697c8e5282071774865850b08ca437c68b8149095a010c41f40ef84e2030c1b980ef11b61fdc0a2960d245103be1b9838d147a12ec2ee87f7028a20049dc40eda1962a2a062c78f0bae2f8418c947681871f3413880c501da01dc2cd81452606142c26f82a30e6611cc1b980ef0722081406197ed2d362ad444e92a507ce4c02061c0772606137c2cd82a32fda5a6c44e889f10b24c0442783dd07ce030c952897e81df0514c30838d232e1ffc15983930fee39fcc69810b14dd03b603b859b028a4c0c28584df06e6220407689a7254a0f9c1a0969a81db01dc3f885a32d3621ec1cc88990ab629fc9009324818b1f3413889e9028a4c0c285837709be0a8c865847306e625c44ba8973153a5a6c44d889d113e1a548f78859109e4cf454f90ef0fee48a491187ef0ffe48543c28a7b040a203c2d3834514d2030ca6383271095030e08f80ed01de042408180c5018644324f4d3030a160a8c86589e8910305141b9838d110220de399883693d31ccc1b98aa7153a1c2457d883714f51f363e6827106e620cc5798abb0e1a2982442c5dd0fee05143fd93b890f701dc2c792912d3520ce03b858f15d51fde2f690df0b2604f40a285bd09164a923e6c37304e2432c57984730fee0814b4d889d10b2239444d91ef113223145528a9d2b521f44add879109e6155c2d288850f991fde13887f705461ccc1c89197065e20ca3fbc27121960dccb4d889d11ca2a9c55283f98f52) (q (ReplayFast.packedGroup 6 0xc8c598832907120eacb7984872a3248349d985e3266a18448548860890f1ffc1d585f106462cc41948389121e2b2453a8acd0ba604542c593b30266178c2de84f108be2ac437184fb293a23a447588bf10b2121c055921b2d49243e3ff83ab06462cc41c4890f158e29c49d981330b2256d408a87ab14ba0ae4278892b12662ab4445891f05ea0bdc131c27d04c62fe2487cb3106461ffc099838907564ecc27893b714e629ac3c88ccb0f4e56ca278c4f12d0d243686195d7216d2426160963891f30b2c24448f5857e6062159c7bb056501e6232807891b75bccc1548d58956505425648c391862b42469c2251f8d230e543858114e922a65428a871e6e288a280c507155d01e628382a100f21a1c28094e30861227e5348aa71546255452a488585565742441d703150d17d615085f491031c2c995474d80f24b0a25fc0c7097d17d61498ad48a0317d428086870e9921fe15083d5102521ee39a8fe290df1ee495a48618aca1ef4a43485b80ea0a849ed484f83ee463a425c50325fd13c62959678897f13c438884be85670acc18f48218f660e9c4104849a832463a41fd133333d20de37a93fe90470e84cd7481387b23f42408c4e531b1203e39988f886ab06841aa4807810a416a3e4c56b0f91200eb1b925a8ff3021480f42758bb609d2056c0ad2265062608d81888fef200cca4425f8f6a097a3ecc4a715b51f362f797068f071b643c1436990060da23e4c55f2d2d1d5e2b8971082330eb408c4609818e259a1bac3752005067e0cf86088e27176c9dc470d810a3f42382c84b273117562ca929689831c442604581a5c64a2a26ed55d305e645223fc6730ed90e4626f84f10a064c6c5bc43618732201a18ecc1b32c10bc62e991f084a7174c12942b38a56165cc0842998bca6642129d75928ed092e3c2912084273fc4c1d8fa88213082c7d440ef8a0a01dc472929510b24d2c91d40ed8dd23762042c1570109030e0638a5a810b030c042824b042603bc1b987af152a181414c8a90810b04240619303042603b428f859b01de65142ef8149028a1edc2959457254a48a4b1d92e107c244cc3cb800f07224e8c9ba97ff32ae171c3fe841309ba021401582528497030c084859b01da03bc3db93030426147cca285df028a0dcc2c0824b05461b8c74f8c6b1fe24b841c8823f063a0b8478d424b954614e456040ed86e6030c07781090b364c0c26f85df0426479407681450f6e17b45478a95151a181423085d905322a4429592a524520f9c22084330f0a092c2bd87f5056629e214cd33d282e1e5446a8a671286465c23f881281db177c8f28109028a4c0c2cd80ed254a11042198298856703bc08487b70b361fac98185df0186515c0a292a52c6e084c8cb87ff071a0cac7fc99970566078214cc0ef02121edc2cd87eb028a48a43c282132606137c1b98299063a2ae498e8a5f018e0d841c88a85040a0e5c1de8899113a222c44888c510b25174178870714e64dd45b997fe86c3030c084859b01de084cca28149027a0e34159891c8533177c0778109028a48a43db859b0fd617b417692bf0f0a4c0c0619457254a58dc1098149155e2aa41518299019e295c52096ab018e08fc6f18e2505aa37d2076c2130212166c98e85df23ca033c06180ef328a05243db83730baa03b41b086e31fe2376c72782b501a61ad4691870183aa1faa2eac0c30212166c0778213328a465c1c682b30baa55047f845d59556505c5354361950a2b048f597ed14e601d4c338a30863b0a8cad0959881db2abc5558a7d054603b2109c5df01de04240a2859b0f6e030c2f6968124a20ddc18e82130a56515c95292292c765c4c89987970012002c007800d2cf6016c863921506c24be4b8999ab191e323416a8c9684275a04546821315150c76077968106ee177c9288109028a4c0c26f859b0f6e030c2f683730baa14aca2b92a5245258ecb8983e722661e143cb80090016003c00691d70e3a59ec02d920d0fde48541c98361063a531c380870514b22a741479301313d1c16230824b0dc21d9c14183bd113a227c980884f144e4b0c52a47019552295c51480c70e09175606180ef2606177c92883730b02137c3db859b0baa14e4386984514de045438092748e1b01dcb408ab5232e2a043808a5b072e2ba22eaca9f2fda505ca6398cb14d1160655599bf2fd9042608485df01de030c2f6852b21be164c09e81452bb6186430f87bd0ff620a42e684c5306a002caba96fa821303bc061837302121604386983916d22dbc5ac85d5267a1b8ca0b88d51672250c8cb88130fea2d02386c58102121e7c07780c306e61c348cb832f15861e54820470d91062b322c0c0ef0e1a465c2c0470d8212030c3ab80c306e65adc4418ac08213177c928810916ee252a2d1c0772fd904260848581865e1602084c0ef2d021e7c06191970722033c2d198390211084e03b82128b47177c928879f0b461e44820833505523fd457f87018a720a3c52d45a3ad6e2aaa2c0c79f3082410225dd7cd245111fe3fa8a7888e35e2471c43b3ab5a0f1a1abd2d3117903be0ab80ee868b0a4c58f4341a2565a8c3b742718b022042125c5d9302a1202109c58f18062a3c54896ed11a64cf2077c341042603bc2ef8149028a04f498180c306e6092c54c859b0bda17643f888f5245216b49bc99850f0a) (ReplayFast.packedGroup 6 0x19941c780c523ba040c0bf86890f6e17c418d825f0b2e0b24c5a87eb23ba484c8128b1713a20f448eb8fc105262d2a18dc0c523ba05fc081838f2c0e16820bfc103018a1edc8ee817f23961e1418d858b2ba6299218dc103018a05fc8ee825f0592162c081838f284223ac42c8263822a407cb15812282ff05fc2c5942111d21a54461417f871e03143db91dd04c6162c0bf81030bf223ac42c9227022a505c80f924907460df47498b4485ef5aac17ac3c301b2037c69c4263818a1edc8ee8263020204542c5923084c702f4081838f29b65984097882b058e0e4c42740c584c62b240628263122d06c605e81b129b503161318ac9018a21841c781031126407a131c2f514e20bd41318acb0b3e1e1a17ac58909e2098e18d8a71063604543d5838f020656ec3c8892b1266222c48f826315060df480e97cd1fed098e09993b307120eac15c88a9158e297417a82f704c62ab218dc0c528a2218420541b18dee10ea062c31b036251a418d80c503622cfc4828abe8363243cb8193b714dd031606283d10362040c47e8689204923f60d8838f02062482449c37d081503160d8893911262a0ca3480c514e1224e0d8831b071e040c449817f11f924e60d8838f020602f44908ac90f221e7c7df8dad01be4c2453849218636224c487c5d311fb17e44748695121d224e3cf98412e0640741be8a80836304cc9d98389075622a418d88fd14e204540d881150f221eac449810b157d23f60bf85f911d223ac34a88e511fa243e99e8ac291fb6104ae088c3a67a29ba454d75f0ffe1794bc1926d2aed22363a08fc890ff12248e4891290bf1a7cbb8484fb35e0daeb158e94858b62ec3f54137826e117409a802506d60b1485b4837ade605cc0b895f08b9f040c9fa43898712173a411c7b90b3a47ea3fbc7f70c551c463718fba8d13243c54145d186fa3ed22e7c1032b91167eaf48aca8ab30e241d587ff11b50c8e9678ac482ff17442e78aaa82070c8c194832502060e3c0bf83a39442288c50f837d10450c8e08183a3064605fc0ab8a2f1466514451143a3871e05fc2ac859f02ae2b245658a83074629c22cfc5d30816162ca2888c28ab3055c1e7941f0b3e2a0c53895e70ab1167e205945106fa3b84a1745598ab22a0c9098a708ab30d24205ca65276e2a1a198c60f02e620da125d44b1589040e081838f064a055c0bf85a715061c44532410382ae102c125838f0ab20cc40818ab1159201d485785d91daa23a4080869523de4cf4905837d15861e1417095e51e01040e0ab945102050cc60cd838f0dee0aac05e825504b217940bf8331229e12ccb9184690b3e536a2acc1570816092c427885f15622b24857868910ea239cb878559118a1c1c39093691575217e0ab82ab071e514452e837d2501213e1e782ab071e05fc05e94a70dee451412a920d2c665c72344d45b10e9040e5568acb0b221764081440b82ae05fc541817f0b165084475885911ca01d40938921150d092e205824b071e05fc19485a71445102e1258157064a0e3c0bf840b0b4e2992205c5a7150a04542058a828ccb2ccc2d3c37d00011686a0b8b488817162c03a885f2161092e205824b064628cc205838f02fe2a1c4278acc8b3f0c8ca9396488817055c125817f0646102c5418ac7145e0df443f440b8b2251441d0c5d30d1222a2171d463168d092e171824b14e90d261be99ae8497055c1718115295e05fc5668ac9150e162c2e9850727be4b6455288e911d647bc42c81230496482a171c15705c605fc538945114c90b8e0ab87ab02fe081408a8591276e2a0c4c28989158e1fd449c819b0f22503415d837d2b6a167c2d385a1111a24ac49685e70742222c448840b110e47bc17b834905c6169433286c72fea18ec47e4939a50e28ba062c7ab06fa031455f450189fa1402487d5e714e121decac82031dce535a2aacf9320150e8e1d190b90aaa206a427c37d121d1c462c598a90d1348bca10419d833a0e9cbf399b48827103c209851e8afb160c4bb417f82ae05fa243c5992b1106761d38cbf033a33321d3cced2fce3b5a18ed0cb0a321bdc2ee8a0c83671264c954137826e006c42741b1a3da2e4a0bfc3cf0362121c517817f232e0c940d88487071229745648acb0b2201d4146879110360fe4bf6948312662afc383870b0e2209f443b8ac7156e06cc155867b0d122a84939940b2e6e59320bfc1b1090e28bc243833123ba0f640d88a5d159629c49f5828d02fe0e9c2be8c1d06392476b5297770096093a409cddb1012377a0d8c813123a162c1928487036228cc51a942123a20fe20d8c325071224e456881b114c124e62c5942111d6239442c94ef1243156cadd491da32e204a43ac5d11239204e40991dd10ea121c1c48a4f144206c453b48759026477424381150b160e2444788752a5e51b451a488f8b1604cca6d8101246121d643a82f9111d247627e90b2911f4ac452b4875a5622aca409c487066106c62c5942111d6216443a88e724021fc41468075255a204c09382db0ab606c440c827d24890be617c83a7111e4dc246dc01f0026002c00d88da921f0a84409448782ae121a430c5e307564ecc99a9583021a2182243c3230652121c4878ac9122f29d4568858b1aea2982487c323090e243c19184870b1213c2487cacb2bd629c2278c791276e50848e98a76890f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c474869511ce4804280838f0206215c385809d2656207453e855b07264cf48598aab1452097c153826a857f162c2e985f911d621644748695117e140455986e3267a54445628a89018a040413b92ad054e28d2159c24b0742162c2e985f911d6216447491ef0d2a239c9008473137608141598a5f159e26344c887f1097e4cf455c8ac1057e2a141d293ef06fa574c40e87b10f5a21c4bb042bfa1de165c295898f0bca04ccbc187cd02025c34089923515450ace2c585d30bf2239c900838f02060acc15f829307460e4c19182a7309201d442d8cfb04f610d479f43a3b2760df49968a8886470e3c08183da857f162c2e985f911d21a5499e88eb14a2296cae985970f0a447cc19854902020f9c4258a548567162c2e985f911d62164474869500f226ec1c78103075204ccbc181010b9e0a9c1918089298e04845d6933d255a044c1598a2c83f3040c1d498530f760a4c385874b0dc2095412c81f903ee012c861831f30325e3c07c82c1057e30b4088860d31a90e860d5807915922b342e98507216223b448f83a115a22984149885727ee027425f8a8715622aec2e785e5017a4bec15386c0874306ac03c8acd1592141c85888e90d2a23b448f83a1150e0e8c55886e30b1654421d1c1ab00f22b3456490b111d21a54476891f07422a1c2f280bd15922b3485888eb10b24a542c585072a2223bcae986e115861e142a48aa516ee4d24b9f43a1a71e29843838293267a2fe456183a315610c8e08183a90b9e0a9c48498530b3a208c9f990b685c70ea4c3242c98bc602e40a196fa850302e4b42427d86fa64ea13bc3a9071e040c135425f8b2e178c08183a930a604cc1c7825f24fe447cb5289090ca202e405990b72186185c47a426b8bc609aa091c123278d09ae0a1810d021e165cc2987bb324664cc8ae9143004a20dc0fb961b04a9097e2cb85e330a604cc93f96a5223e5f741fa80b901661e5c486424b80f20e3c08cc103075a0f6c15381188357097c12581ab155a176456587f10b22040c3c883f91036520c49691ef10161b8c56382ab14ba09dc135828104fa3d64706978d1e4d097e0d5825f0b12508447588e511d247bc205425f80f20ea42c4942111d623940d5824b071e097c27e82c90f2204cc2c4942111d623942e987c707f2570c993810127be18f455342c98b12508447588e50f220fe4191425f87f22aca0d5c24b00f20e3c08187c3075a0b2412f81ab155a1b8c8cb8a830f220df417c95bf2031097ea28807904960e3c1648589284210bc12f85e311d6040c1d698530f8617c43e38a7d05c625ac1d08a5107561b8c153914305260fdc2ca8fbb21ba6612217d19700f1092e125838f020610bcb038a82885f10bc12580792f06040456583f9126a21749568a2f054e173a217c24b017a1f1c03c838f02060eb41649853085e10c45508903158d10c62a4965d0a561f0c2f885e50a920fc4a3f9631027211a4b1085cd0ff65222217c24b2d6e2afa17cc37d2039092e2c4942111d223ac8f788e505f2092c205d71707f22a221e1c10107132164472932885f31624a1088eb0bca01e41c782c907120be41d19451075729ec0778a84874714ac1c782c9075a17c4081813327661ffc2ac96252f064e3c27481f9021e0a6430682be8713040c03c83ad30a61f0c2f880bd0bca1f1c17c852b0a9216541f8947f297e04e4b18939908d25884b0f950a85f3092c12f42c98206221212fd4510f8e220c540424b8ba6571cbc141aba8c62e220ccc24b151101e60ab8078830f058cb318e5c813b0a4c385980880f3027403c8a7082ff1e540858186818b178cb5280ab090a49fa03cc5d3013a03143e3838f020605fc3f8858b0bf2239c900819914e666a41c99245103a1e9c2ab87b10f5a4814527858b0bf223ac94a870f00f225944b08a690a0601dc2188ef1085d066652785070ba6162c2fc88ed123e23ac42c88e72402215c149870b097e2fe49958a6514da29ac2ad85e5017a5e0c97d8101246a29a20bfc09d02fe29da04ec2c9071e040c06281ab33520e4c155809d02fe0ee45658aad282e2afc2cb825f316e262c4c395cd14ba1ecc17c924b145e2adc0cc87f68593040c06281ab055602740bf86f72d7647fc0678acb0fe21ecc2f5811514ba2adc55080c71042163c2038bdd273506ae04e817f1596297408182f9145e2b1c15382931f81048e14992c6813b03141c782c90b160e2404e8103074502763f887b3022a162c2e998170b0250840d588e911d6505c8f78859013a048c5408a7b0202178c2cb947f243e29f43c2967c87130b240bf80c5071e040c544941706fa2b147fb859731b90b261c781030b160b241c483a3b1b666a21c4c2c902fe03141c787b3302e162ca1088eb10b262a43f888e7240220643838d75022a04cc2e9810314be54bca0b8d11054e0274447812314b6296444f8a57020214ac2f1927f0bde1ad4371962720650b2608a81330ba605fc062810307120aac4cc899b282e02745628aa70bc64814357933f32ea0b221c4c17f018a04542c58133071e040ca1088eb10b262a45678a63146a505c14982a7182a223c5628ab30bc6165ccc28710863703647e042c98eae1d9a03cca6900ee140c2fc88f310a623ac94a819b051a1d340448ced264229b468b82ab0182149403c8a7282ff0e3c06291dd02fe) (ReplayFast.packedGroup 6 0x98e1258a4d04d6098c1d7938f2c4a1b641d4852b074d0ea607791e314890e9e2f1975684d7098c1358a3d075203bc51d895912b60e9c9e583f9a8a2292a1d3c3a714890ea61258a4c84d709ac1d4929d01dd0ea61358397146d09ae13583bb086109ae13588f311460e0c1e3426baeaa03ba131c0ef0be6098c0ac41e5865e0792131c3bb27aa09ac131824b01de28ec5268a39149604543db93df147e3a4c50e887514822444909426b8bc603bc51c949b147e16548e3929729322902131c3bb01de162c12593d5149a28e42f191dd14965084a4d88eb0baa28fa125c0ef0b1610b452285e3284223ac472885907f2292c2cb824b0752098c3c2921f243204040a283e7255a12244258a1d147e15248cd91990f6a4f9a131c3a9085a29142f180ef0b16508447588e507f2292c2cb824b10b21fc4178826b331a486408083e7255a212c50e8a3f0a9246643da826284d703bc2c5842d148a508447588e507f2292c3cb826304d6292451b80ef0b165084475885911ce48042e9842d148a12fc4408a430ab65c340938077147d0ea6077858b284223ac47283f9149621642f98159064a0ca42178a3884d710b452280ef0b16508447588e507f2292c3cb82632ba628ec09985d312b2256ca728a43097e28da131c0ef0b161fc417883732ba628eca1088e923de174c405842d148a23ac47283f91496165c2f98159148213f4aa082630f760c941d487eb04d61d8c8184263948203bc2c5942111d623941fc8a4b10b217cc0ac842d148a178c51c93e72562098c1948a1c886b03bc2f9977c8863599457c442d885a28f449880ee885b14cc58540ef948e03bcc6442b78706407a077ca4701de1fc421685df010a292c2188435147604cc15b959324a24bf451f808902aa63340808a39236621048fe42b7948e03bc2168a4b0fe22924151992714720eec0428383203e0adc3864435948e03bc2168a4b0fe20de41cc91f5324a28e450e98cd1492658c51b44318bbe02142189251147e01dc9a8443192b625643f8808514920a8cc938a390f760e0c4fe969b148a226c8f7887d148224542718a3e885b10b4077c0ef149910be9138a1c81df10bc51e8a47010a03bc52283a72f1610c21d3d44b147503be52380ef0f6e166c2178a3d0bbe17b4295824b08620e0c3fc8435064e24a450e98d1055e568c1d344359476021451c9213239212ea218ca4701de4c0c3db842f147a177c9708a37019e021452183832b4d03be523842f086203bc5254431947a0214586879f0bf910be0ab8a46885b4aac51b440b9ca6202472740ef81de176c51f925101de28fc2ed8a4923ca432c5218a41119a28da077c157147a164c2ed80ef0d06141441982a3237610b4404883481df164c51e807701de163452492372d02290452185d906321e149848a39232e28dc51d9665331103be52680ef1492164c2ed92370c0629042898a430c1228da077c5db01de254498c8a4c86930a0c1a4836a87ef641c10482231f510fd6c0283f51e36085c76143f5841e08a47d443ad89e613b45a943ab82ce255a1d1c63b033d0e86be78ff3213a1d1c849438f871e3f7c7f387371fd10e3e1c787410e763fb21c7c87b1fc10dae844873f0e8a425a1a4c73d0e8e423a191c32301aa03746d343239c52038c69642f9980255445e942bf842e3792159c2091a7a14d46bb42ab8442085473785351ebd0a9e23384b0851b089c10a8ec284fb08b47f84277850a3b2c758826f1d4d09ae19283da84bf08647b5424ba1c24e7a0fcc29b2ae506ae78f90a30456377a0ccc4e510221c2448c8748824b534412c41238f726502090c36b203d0466602992c82075cc4602995280f3055c03c40c58f220be203cc11900f20314081838f33520ea42d38a828233040c03c838f018a0aac08c99a907260ea4a0085d32ba2162c2fc88e711d248048f781210d62632c9d285970f0a06643f8881d2806202a090c5d30b1617e447588590112531c6768121248a156c093412194c60a3451a4119835601e41c7811907260ea41a48a86823303141558322818b01e406283a102422b1c55686e3071e046456587f102fe2afc27f898b14ba0a4c091870b0e962a0c48c892304be480442e810104ee4cac153855b0aa604945174121871e01e408c80c5020604841538a2f00ea2b1c5658a5d0e1633ecbf6903f01122afcb86872c824301e40628ac714ba0a4c1c7812107260ea413e8a82824301e40628ac7071e0e8408c8acb14ba1c2c14980bd13161eec081824b145e09ac15981332f0604040fc89191246480442e932b0ab648d455091990d6a0482159ca831b020df47e141218b3a0e3c563811915961c2c05e898b130e04ccbc1810103f2246448d892324021a5442e932b267a156c2a98abf024243bc1f8879700e65f8485b426b8bca2b1c26f850509e62a8455b970d23325c54957864b22da1e8a125c98b130e066c03a85d115065fb460a8cdd2f062afc04494c52c6103161258079074226ec15980c5159e297c2c585d30bf223ac42c88e90d2a0e3c99e8ac104d62a141d2834884d7097c0808277255a0a9c51840c580f226ec2c585d30bf223ac42c88e923de1a5445f85010f76040c15f87f104d6295c371887d267a54444058a5b14a21e1416f8597018a26ac95687e9021e4cec50f426b8fe2162c2e985f911da)) (q (ReplayFast.packedGroup 6 0x7e446c98a70e0e091a0fcc0e9004605044f389df0f1e03344ed86250c261e6c31086fb245a2792011c02312bd04660a088b113fd008e08c81f9019a06ac0118aab0f1e16241bb94210752239c47489c1240247bc13196db14025acc4e64023823206ac0fc85890ba605041bb83e504ae3afcc5384df0bee239c9008263004660dc0d585d30b123afc26f85f711d6239447491ef2d42570414384f5139e4e3c4e1428793964e3c4df402383560044011801f0032282c4b184f513ed098e1cf92de84af04640fc81ab06ee1c1c390824712c613f49014247819a06ac0a086250c261e6c1bb83e1210e091c84a92030a2222da123c4fd03550466310861b02321ca438380cd035607e44c982910b12508447988ed1146247cc259211301227348cb89c083f303340d58141141227fc2bf81f9142e527414888ed123e6024383811883f306ac0a08a090afe03344ff837707ca5084473920103f2629c4fa983709e907e60a083770e0e1c8450d87f1073e2072066c0cd12be0ddcb5d80ef05120ddc066850d32020504c1b8256819b188430980cd0dfa1b8423981ab028203a400883e50bca02f421a937b09be03b40fc8a0913ce22944a3969483f318940a086130f36186c35b80e9213e377c0d585d30b12268c2fb819b11d21a548f781f913ca281c4f996db0a765d0c4ea41f987c2421c31982050d0627647c694670546024c78f8ff5045e3eaa066c141306e050407486250c261e6c24280ef019a5cba0d5c1410c4a184c3cd8a13136a06ac0fc8a0f048e121485186e501dd091e0a080e913c607e450782a3142626d431286130f363fd40d586210c361bf41248233048e10d449d8caf213d07e607481ab0bca050450989b513c60ddc1f096bb219203bc4af828704ad06ae0a080e9140a284c4da89e30c4a184c3cd89fb0356257c147825703f20ddc1f0908708f20fa484a851113e1095e0a086250c261e6c1ed8ff483f3050431286130f36428a0d5c9fb0282284c4da86250c261e6c3108a0f0df648b2074c0e90356050450989b500f21894309879b06ee188430d81f904ae1bf4c808509213107e607481ab0282284c4da807901de1894309879b0022188400f89fb017e1c0c0578dd8835701e407786e50dd2283c12b89fa81db0504c1b40e980f2188430980ed0dfa03bc0fc82630c42184c37e862502821e6c1bb842f0156640426f850901d206aa1bfc14109de285a074c1410dca286450b8a0713e61ea490184ef27b21f2c38388e911e664b48f7885301825cf411180e883f301e4310861301da1bf4077814106ee140cc8084e909be14240fc86e5142e281c4ea93d90fea0dfc38b88e883f3174c0a081f9142e281c4ea84ef27b21fd486c41f9828207e4504842d13ad07e62e985890bee23a48f796e303f2272a281c0ed00f2188430986fd04c726a431281410c261e6c0d5d837214503b603c80ef0c4a0504309879b06ee004431080230c520f8c00f801901da4f5c38e80bf0e065754aaf8263055a05e4c1b81aa81db01e407786250282184c3cd83770022188400f80ed0a2207fc12b80bf0e06152413189ff15560ab43c78179035503b612b80ed00f203bc0088621003e184c05f87030a0614b60a083e1141214b44ff450380f2007c00880bf0282422c2e980ef0c4a184c3cd80190a0617dc47491ef0aa22aac500878f0fe21ea4b9e87cb101608b40418c888aa301e40778141306e4e22076c07901de18940a086130f360044310801f13ea154412b80bf0e0627ac05780ec8a930f84196425784ae0dda296c0af1b8d149613f82448a032cdc6ef44f1872620ac3e1978882070ddc31283e30c2665ac08190ec8977310476282d91d81050625d98630976177c4dd83770f6e4c0c29692e10b3652dc4c98085028265144b7897b0dc641841bc896a897f108c68544bb82820562242c0bd085d10d61bb83e107ca179405e942888631fc4c93442f8bca5d8a1fcc2291dad0f6e3b087551d7d050603c80ef00221884011801f0c2600640a083db2abe0f5c1fc95190dfa44dc1fa43f987ae01e41bb85ef07c200441f286210c4a14b430988050862000c0bc842f0e061bf42f2978487b705048ee8431028201e48ee83db2fbe1794158837707c20f8c86487552e490f6e1c5807907c200441f286210c2610c40bc842f0e061bf42f287610959050603c80110c42007c1fc8141017e07fc131c07901de004430991371dd905060a091dd04c505061fc85e52ec601e407783770bde0044011801f0c260064aaf83db12fa050489b8e3487b717941f283f90032007cbb183770bde14b41f180c907b660fc00143db803217941f083f9003e008c03c80112abe5d8c07786130286052493f8e3507b62cc40bc43f980f20ddc31083e3003e184c00c87030dfa4f5c06483f888630ab44dd442f8c42007c0ff816a84ab312c12a80ee885b15fcb9a40cd853603321fbc3f7320e3dac10b8ff087f30ddc767850d0b51098e1bb89bb04af1434ab44253894263d20b5c25702d603ba125ca5115120e7c53c40ef885a28ec07783f9085a10d451e80ef04c6174c125858b284223a434a91ef267a29142cb825315fa482c3c2936284a7098c0778373085e1e141298a3a885f165c13183d5107110b607785f304c60e2c0ac43a98b1264d4b6543a78b7a50ca135c39510a1) (q (ReplayFast.packedGroup 6 0x3cfa115c01127ba1bf431186cd32ad084e1098f011abe08b478d4213842612e483042138452089c6ed41ff8c3e584496d87a283f33a447fd82d92075077e7d98d9f04163dc20d5cd451ce9061ea308d3a82a7555c5df414f829e08ac7f7821d029f376410f8d9682833974b99814f1db264446d682d71aa1047678c8fac819b00449a6801d819a25b40a0811d003a061c0d5899907320e7c3f885d306e6162c2fc82f111d223cc3c291ef11465d841e386e10506054c077838d135d06ae0d5801c830f00740c381ab823a0dcc90441878726061c4b4839712b9061e0b38169026660c20a0c145023b007408e83830b16508447988a32dde050208ec16302d25f9208cc8a32499007600e898682070c9c15a40218ffe5bfa00ec08502c605a4bf281030042172c042811921be137c2c985df030e17c40b381630c3a185400b8143028205ac14186e10ec2661428a850b09321064ab393910f6e0bb4a1f801d2c021c1c08e419d87060eca08ec3830766263a00ec0170c3a106400e80cb010a04642c9818702ce05945b98383073a2572010c0850232164c86f85df0be2059c0b180210272050c0a085bd02d612343b099848043021408c90df0c4e008400b87130b5a1edcc2a9375033a43c40d58305023906ae0b181691d01067630e8017099210cc20c4103819a040c4b64187819a25b20b6c76102d5046631386150231040e081816d030e26640ce898f05060e0c1df8899240227b44ae419d8bbe0214141816302d249444b9858f033a26543d49673246506762ef925112e602140b381632b264b944bc87610a7205ac0c08980830f26640b3816902da02141c98367019a061c4e483a51361061e0b38169010a0e4c1b3839f073226ba0b6c0cd13c228540b6839f136d05b606689e1070628540818283077a226444d920123de1fc492f92dd1422156cc359277140604040b68785240e17644fc947f114227ba0bacf3d2751054e0b3816302d212ea081c103028305140a180ec8207050450a87f1019a2784bbc83830206059c0b181692fca05340a4815302da284426e952d01de5a944e8416db0d6631c5014153938a058c0078165002e598c19389a5010206720a0c16702c602142ef80e901da050c77f86270c4618543d197b9094e1f6486f851b0df504663d181408207040c042811901d905062658efe823302140b1816902863a02081c16702ca3dfc79f8fc104b626da076c16702c64514a2180ee81d3094471a80ee819b01e4077862702ce058c0b2861502d2040c08c80e9030e03345b18d4f02da05d417582d706521e74a208f30819b03a408180cd0c4e1854076832916621e740a08153029e57ea076c0e90232040c076418781d2046408180cd079203b20bac07901de059c00788e081db01e40778167001e2384066838b02c605940ef808500f203bc3138167001e18540b48153029e39740c397b90d621ad496b849b094e3a3c76282bb01d905b60b3816302ca05a45b18d4f05d63a9c752820b1a9103a608c80cd00f203bc0b6817507aa03a20bac16d0232040c066899d04ba0aec1c589a082db046408180cd00f203bc1e4816d133a0a2406683c902063f020b6c62302ce058c0b2861502d205b45fa8e632caa602c7638bf30e060aec142834f135d046606681190792040c03c80ef02ce058c0b484dd029e5fa208cc10300f203bc0b18165023206ac0fc851d0c4e18543ce8175138d07e603c80ef02ce058c0b2899f02da09dc4d641ab819a0f54c29417582ce058c3c88ff51f56081c78f4141819a01e4077816702c605a476281411dd9046608180cd00f203bc313862302ce058c30a81690dfa3b14776811930a60c943ce81419d820b640a78c408233059c0b18a730dca084a081c3d7019903a60b1816502d205b477494ab1d55033603c80ef01d20e1c066816702d20d9c4d7816702ca577a074c07901de0e1c07440ed93a2141c4e940e980f203bc0b381631d920f3480f40cd80f203bc1bd816702d20cfa05fd1112f620e9c0fd40238c1a523a00fc5b724ad0066a518175008e0952008c01900220504a58898a803300440a085e300320f8400f88eb2cba0f0c2a7401fad9600660a08996802303b41bb8023002200642ef91e50106184c30d80bf02821adc00f80850c4a1e6c1f0909f1a4e421c832842906f2272cc7e89ba803f007c06680bf004601e431086130dfa4a7c08c837f01de05041bb97df01d214b4373850f13e903a63c78982819b007c0a0974d13cd02fe01183770a2655a200fc023010a18940a086130f360ddc1f083e5017e03342898ebf003e177494f88d520ca3eac37b875501de08247fa401f8046021431281410c261e6c310801f13b601e407781ff0e0641947d582172145033605f80cd01d2008c1bb862107c6186c394996a819b033405f80e98c4a0504309879b0c42276c37d80791352428a066c103004502fe30984730c42033437d80230c4a05043cd837707c202fc4f280e90dc65a3c3e989b32cb607647f740bf8c26188437d8023010a18940a0879b0022007c03c80ef135207fc82f8fa7042a02fc6ec40e98282279c4ef89d911ae2792066c0cd06ee008c28984730c4a0504309879b07c21884843909508f2428c381807918310336291802382820ddc1f280e90356033401189e713be276c3c784f513b2) (ReplayFast.packedGroup 6 0x36341ee8d930c7221d430f87710ef636140b080f31b0e07440db8d911ac621bc02b865f08ee35b436381eb259121d629f85e32ef521c60e7988690df59dcc458c772a063632270c4e120f5219e26286d690cb17e4258486190c22b64041486180be2b5a42dca67232e29e242bc72f2f591a3632982c4810f1f1c31a87330f2e10bc32c886f082e1a34043890110ca05bc6ab90a690a31f7c2a1879e89fb2aac27e84e7171d20e606e80d718ed1e2606d883881cb38540728788908b50dc62b484380f22122303c5f105f60c14910995108f10246019809083e731c439e8c668123024c04888451086219c43c90a70c0e07ca24ec49d2295213e3bd97b882eb05d4772884f20290b5e83b8f0505ae402a427c2e11d11212e1c586ae84df09bca814849810a0562420d1470c9a14b241fd88b096520e6c568e1501a6363a402c6490c4a186c12a438f8c9e14421b5c64f1009077e7ab81df043236121a4c38f06921d0c1b542ed88ea0bb241bc58b095d208ec4584aa904336846a382d91bbd2076b75852c903704cc1e642058b2e6612100c2050401071610281c4902b081462440bf840a02fa402c20522e51fde1029872845708141154325840a0c9200cc20500310aee10282ba81df0814a274011802203ba3fac87701dd0eae1d580ee85930b240774125824a03ba198c33101dd06c60d880ee8fd32474077431d863a03ba0d9c1b301dd1f3646d80ee80f301e407747cb907e03ba365c2050d951ec610293568f5b08144244787840a4f7207fc0ff01dd02de05b80ee8f070814615453d840a14f23abc205235901561028054835306a40774721840a665a23cc47901dd1c761029980825308140944717ae8a03ba388d95b01dd1c3ea1180ee8e0708147c446fd840a61fa37cc20525811bde102972a8deb0814bb546f1840a6432377c20522751b9e10297ea8d8308147b646b7840a4872357c2052ab51a9e10292ea8d4b0814b164699840a63c2217c42f01dd1a561028f6e8ccb0814897463d840a4a1231dc2052f3114fe102853e8c570814c3a4629840a599a313c20531351896102982c8c4308148a8461d840a4ba230dc2052781184e10290b48c130814bd845fdad7603ba2fcc205278517de10294388be75e0c07745ebad4a03ba2eac2052201174e10294a88ba3081448545cf840a57ca2d4c2052a99169ea6d80ee8b430814985459f840a442a2c5c20529451606102947c8aff0814a1d4575840a4bf22b9c2052159156e10291c28ab3081488a4553840a44422a8c205221d05f6102817c8a9f081487545498de203ba126c24d01dd090e12180ee82e305c4077453b840a44da11fc23f01dd08de11b80ee848309040774249849203ba11ec23d01dd02f605e80ee817302e40774239847203ba11ac23501dd08be11780ee846708cc0774231846203ba059c0b301dd05e61028178855f081415742b1840a0ac20fdc20503f514de37780ee85530aa407745358dee03ba296c2050e05096612c80ee8a471be4077417382e603ba28ec6f501dd093e12780ee8a23081437e450d840a24ba0fbc1f701dd081e607850d0412081c5fb450d982e083c5f7450989ea0b4473782151a7d140e1688d3c89eb13d46c282091add13d611082151ead0ace15984f51fcd0ace10482231f450aae6be82ab1cf614dc1058e730a6a3e0a155c2ab0566564227ac2171ec513be8288ef7043e3f1a0e2c8fb038a1d9a140c6d9065100460088280875700441d540ff802203fa274c0110d4d02c600880b0825b004409644cb80225282082c011020912ee0089956897300449734485802215d223cc0112a1511d6008922a88bb00443c1443580224832217c0112b9910b600898b287ff00449e743e5802260321f1c0112f290f86008965887b7004492043cd80225a621e4c0112b390efe00890c2876700445f843a98022205209ac01102690e9e00893ba874b00449d1439d802225021ccc01124a50e36008922286ff00448924377802243721b9c01108b90d3e00890e486530044315402580220092192c6152dcd0bc61788f15041e3e8a178c229042e3af2175c2091961053e0a794ac85771b2cbd5428785ba4102089c11310fe244c24490a9100215cc07c8111026616f415d8143278605aa089c87f1226122407c90a9100204442f18573026616f42b3941100f2044c245860302b104de68b88af1c51044e008801d1226122485486110c3221fc15d88010ae603e408881330b7a30ec0b58359026e0184036825900f2159ca0883ff014e044c93e85110d49044e00882bb12261224854861110fe20042b980f9022204cc2de8c3b02d6029c2b3941107fe007430c8359026e018412c85e300f247a414381010aee044c22d90d10eb2302c0ac881505d60e0c17899a510124c1a178ca730dc62cd2175cda3202e035c71342bb8022007443f8913091203e485488010222178c1438573026616f42b394110c3e186430885770ada458c9d082bb0e0657e41758c3b049e0d64053813724e61444030875108b50bae3b086988577187c30880790e050a1e00885730ada019c09a90fb00490a161b08a9884bb519c843411d9ce2047412e423b871608ea13bcfab1cee14d47cd4263981e30c41058bd0823b0b6408e425d9cfa350212dd28d08e9095e3398f0a84a35b845454247a97a)))) (q (q (ReplayFast.packedGroup 6 0x13023ded4d701d11b1e26f86c68e1f036c41c46c18ea65472349c8710d8114963c0870e8503059c1404235902a08d2270c1c325511306a21824e897b0c04a0e448382d21dec194412d82c604b218cc58f0631114600e894c8533546c14c428b82960a2a07fc0b901fd0d5e3de86928683076c228432d87d222f446898f9170909c627383e904e2037c06c835709050bce1f484e084e312f406a8270841b177c1a092510f8e0cb4c218069041a295c14784c1155108362ef834124a2166cc2187f1010a0bcc1cf996f14b2632c9538089143e149410642f38bbe0d043f887db24a21f1c19692e50b36610c40b83bb00d202142f680770b1e0bcc52c84070a4a20dc14e8a1f319a0edc5278c550fe520dec938ced149e632c044452585520e0cadc42f380ee033c40b83bb051e53b4c938a6d319602245d58ced1a1a32943b183b505e66484292434180d220dc9558340906f1fc42ef9251065a29841cf828f070621ca3b8c76104250966a6c82588c730a3c52a45d3814e4c4a28cc3b726b50cb60428aa50b360e0cbbc8a69319656e2106c29d227906c6c8f8cb2816f303c05b8209042e30a205bcc17041a311a034d0cb03621dc4ac9851900d22ddc03b8aa721be03c454f87070af901a628c85d308ca1dc42ee9593010a437c30180f10ac643b4ad2973103ea02dc2d0937b00d204ec0ab832d219244c41fa432d8e361c1c3aa8639076a33241968a608ba711942ee8860896b02d4054431d84aa174ca2141b1836202de28c90df0ee20c7415480b6836312d40d890cb019e02140ab80b725f2294c144883700ee2a2a41bce1d1c1632940e58df5041e38da0d8c5192196437c0678085016e06c414b88368ee3177428c80852d02494486f8771016e06c414b80cf106f0e1441b901f1fa2415406d81d51a0d20de1c28e368ee314642ee92512d02055c5458a8f0ee24be4c9e4771ad02033a38bc071004906c605e853503620aa489882588bfb021448985ad0f3d0c6e8a7988f106d06c605e8535095d02de91b85990b2615940ab95930a32021418d85fd017a1c5c29a80b70362171c23384af009a0d0c89890e3080205ac3b2860d04061cc48cb882b06665e6c244431ba46e164c2cc855f02ae177428c80850bda0abc18d89370ee20154a21431b82ae0abc28c831b297603d43b7431b810a055c157831b1d9111fe336847e8f1b108c2158cd5041e32e23c4c7770f391dc62ac88368e1f0d94c7d459f8b3e2fbc5fd822317ed167e2cf821b045230a22cfcc47043e305a25ac5ed096a026c02a855f246d0c6e2f6809b0a3217742fc88d500921bf402a855f019e11dc30795930a5610042b4856b0ada055c30b855b282a02143b496711d2e03d4319833506362f7a25ac5f90bba14642588129246e16642c9893686e3341c69388091a450c8e1918d871c1a035c7db42478bf2167cbdd41ab81ca345c0d58770848b091405085130bda177c37e85fd0e1e4bd41238371282a1daa1b8c5df0e1e58cc2f68513048a028437e87890bd5091e28985df0c06610c1dd85130bda091405085df0dfa0aa4387823100560cd42e0868b2f1a5934b4084b506e2091ca97470f8bda144c12280a10bbe1bf404298992a0e1c3c099823102aa1e2606490df224d1c3e38785ed0a26091405085df0dfa17f4c21808502ce1b64a838133079a0324b2686110a3a09643c486492816565a387c78d0bda144c12280a10bbe1bf42fe9843010a059ca0a97532f761b64a838133079a17341b290df23ca1c3ca4a8143314a397a40fc59305911e3628985df0abe180a3c4d1270bd51bf62fc850d0ad21bf2122c513048a17e426b85632f7d1dc641c8c94848b09142b185132f7d091628984d70b6a091430144b7817205c412c43418b2212dc52b42458a26135c2da92e509b61c1c8769681068209143c4878d073e1dc23c6c5932d6e2b123c4d8930ee341bc71c828f01ae3f541188dc28683164c2cc832d16522c94597807709f20fa498b8d16865b298c2be8a5a848b0e4c04296810a2643b426b84db0b6a4b942cc85930e0e17241a082830eaa08c40aa98af065a2acc3f8824486830e4c2c9859906821dc41478fdd078a225444c9201103d1dc6a07828f1fb91bce3798fe081cb1e2407246338ee21e343198cb28f1b087c1118cb68ee333a465e821b1a051bce1148ecc8d4b2b8c27c8ae48c73119437983cc8c6708a466f43719b4a33d40709020857b1a9411c41ed9b9e088c6c741eb89b613642b193f083bf076415a4069812e01a40124135826a0dba0d5c6c7315a345a02bc5f70016622c2bf865303fe11dc2bf988b03561dec02b41abaef64b6cae2413daa0635aa084cb9917361732079cc25184e173202bc13d0de204240f581df04be04f4c4586f103d63e641ee81610c420dc40e881b70bee0104013857f03563d946748f2d1fce03cc049842900ae197c3198639000e5e8c15e88f103da237a084c53f044a042229fcd83041a376a1e5c3d506e317dc00586f1027a3024c45857f0ca607fc23b414d977a304c61f413d827a053429f87793116194c2bf884f0bee002c09483cb06e220ec1ea990a879702141e581588d8f62b43c646398c42066c2fb804131161bc40f58ce91fb63cb47f38057258a18cc21497a28503199c14041eb8bee010463b857f1a7e009c00586213116) (q (ReplayFast.packedGroup 6 0x69e04480cf197e6384cd5828f1da5067e11c822f261e187c3fa4185a6061edc0428185033e1f6c12a84c100965d3a0cfd303003a0f94b4f859b0bbe494403487b7010a060411b80e929be5da43a98619097506162ef925101125a040679303003a0f94b4f815700d21ccc04288170eb61d8415793750ff64c3c0b581430302580c3d1862d030a08fc0cf82cf1caa39947308ca71cae069cb7e419f9d0a32a472d819f1cd508fe16882db1d663b7c7548edd1bd2102465a418581121ae40c298e11e8e1b24a5c8f34846f597c9f1969e832b017c012417d8db21d9a084c109188505e637882408213042412081c907b20aba0bbc5c50b8601741b74109839214ac028913102f205f411f98f7304e1a543328195046e05dc2e285c30b8214bc29885690ad615b42d9855f17920ab40848bcb30460d2c16582fd181e2f141378bb4846f14ac02891310a5e14c462c828d1752473c63182cb05fa10a460381a715d905de0be81c9047e623400581770c1e086423b8c0e832b1a542978531059a2f3414682ad0432303a0bec52b0a62585c7a041798b16090a0a6cb2d068a2d9a028c051029a622c421414d80a2622c028804f0a564db42e285310222169a05bc0b7053a0a845b340b795ce0a8c57b4051816e05f40288041046e3b8c438814c80a3157c2b484590c9211540ca817d016e05e411b853b0cca0144359814d29a6098a156cbaf179e0b645dd428d97d631a416c8c38846f16cc05b85c5032a210c0aa41958a5614c4b0b417d8a5614c4b0b85690abe05f422c84550ec618940e68079056905f605b85c50b66609c0aa40b78ad2157c05b936f0482621422c40b782f205f405b807882fb509402381630b86170429785690abe05f422c84552fa619241d381bb0c3608dc36f926101660e6a0bec1790abe5edc05b8163008e14c42b580b3004a584cc718335188502deba98149016d05e60b185310abe05f40bc8047311e186c3249613113d05e60be81790a2e17042b485b30abe12cc771804108b218948b5826282fb171442185a70096171491e85a682f317042b485b30abe12ac256845508a616a4126415f839a1faa08ec079181a05e408e819500f217441c5812900161d54aea86d302be178c40e856102f9057e0ca8079023a17441c581290036002c0af86d30a5a192c0888912832b0f640bcc11d00f205e41c585d082fb1b4c296864f0c96244c4508111091214ac449417982be15c4a65807882bf0474369887f00f104762b8811d02f213040ca80790afe59840be828d09ea057c2818079051a05e40ca8571023a13042bf966102fa0884284428d82be04747c7415f823a15c403c815f19a2057c08e81790ae213040ca80790afe59840be85091b1105f603c855105c605f20afc11d00f205e410a820b1fa105760ae815f02c23c8a0cac07902f215c408e831d0ae205e408e8079098218ac9b682ab155602bc03c886f166221f208ec1790ae201e41c587f7032a193c2c280570b1614ec315800d16620b3408e8e71051a082c7df428d823a36b20cac07902f215c41ea965482f30f5c2b883d91b5e06541ec8157000201e410a8c0d0eaa0ab43b082b10a5a1b441468559110a05e4315800b2f7613f2158c2270c9e3bca0cac3d100f2192c0ca81332f7a14b20cac07907a2192c31388af0ae2055c000821507b22344158875f0ec20a34493855902f21544365852d08ae002400595a50da20654bdd83171eee10643448529072219d466b48d180f20f442b8800107b223442a894b491a3192c31388af042a52d40da83171eee14a40578ab2918713d46ce48b7916e3582458c8b11afd21ee6bd887b1b6d22de6b182091ac922c66ca82091b7522be26586230a5922a65ff8c010b9922967e382271d99228648980f90911208e65d820f19b115c62b883d910450bae1668e5e836306c410d82ea90475054a12807902923b22175c2eb196515c6a1285710cef052461d44fd9f4209dc27e45718286192c03c852d0d9e30343fb94890f465ebc0ff85e30b2e51ec9ae92050ae25a9a17fc7e10af60bfc33b435d9dc6208a1adc35d06b6462a44fc0b500490c2e18582bf0a520c5244ace091c0a1cec70148938da61494373488f9e063704113904290eb2f1c95e91b4907f17e4439883e8e2f183c30d439b8ada15a42988716861721d41cd42bf9be20c2c11482be854b0a94447821704523aea447cf9f041e3c4215fc2bf1be1222e6e782151f3d2216327804b02f1220e4418d7b045a3e8a441c217042a3752440c2130d5e0fd218acabd018e298a178c2f1062905b60b684c090ff193c296487d9ae2361c1048da290f708246c84771810a1dc486f4609842e376a146c28d00f107ee2fc8609236e07ea43bc01b001a57da41bc8371d9121d643a8217041e3c0a43aceb904523e42439c1290016467213ecfd104fa3662437c01909812186332858b0ecd213e5c3882e90730efc9448024906f0fdca12966e903f3b2430d966e902b1edc2ef859b25ca0f943f547f38f6e10d4bff860f29be194c3ad87bc816f081ca1280b68ddf07ec09886ef0d5e17445e185df017e05521e2c5e30739049e1e28899113a480442c985f00e6637c0934211817a207a048c2110121041e1088106859302f416441ff8c1e07fa198c2a906611d36276874c8cc7011c33147dbafa2) (ReplayFast.packedGroup 6 0x4ca1f41858b3617c40428087003a00e42ef87b701160ad40af826f0246515c30b867105da4afc193930324c21c1c26f828302d61b84ca28499091a16b409c85bd0ffe2094bc4819d25f20614717419d833a29cc1ba8a8484df0e747418bc7027605aa136c5f1104a0ec4099836f0be66482129c08701160ad419387b7109d08ae42f82b483df022c00e8087056a1cac19393fd0975068e0b581ef2cc1065e01c801d0f6e176ca2b87970749057e0e4815e829b2f045d882cf177504b60ec87008117177c0d18039003a166c0428603029a022c12c80e9013604b411581e7032e219c33e9861019908ae14680e904b21edc2f894570f2e0e943de98613242123c1af4197825a068c042808b01d2166c04394b7178d04b60d18085011603a412c809b0f6e5ea49ba87fd040502c69ba85c7003a021c3db859b27fa1fac21684bb0cd63a1a045c59b0c06068c01c801d010e1edc042865304a61fac04593750976171c2e587fb0ffa1e8c9878721036e02c420981e90a8e5e02045c0390b36194c30181a3003a02142f8808b296e143c1d284c522660d5c0cb8254811700e42cd87b704a61fac329814d0c06068c0ab801d010e02142f8812d0a3e09b412a86f12cbe066c19381b7329e1e8c045826f02760a2c1ce87ff104a1964be69789052a08ac1ba8b18852b38747ae8f292e963f4a137c5f10b361edc0a680870c0604b428f81a3010a00e4129826d04aa022c2cd87b704a61fac01c81a3010a021c0a6812d0c06147c13682552cbe0c9c0a681570be20a2c97c87ff104a11c2136c7b70fd659dc32986d92ea6029cca7872b0cfa1e8cbf086dd30a904b601c859b0f6e094c3f59677029a04b4133c0cf05ed04b62cd86030be204b2129c0390ca605342cd86030346007404380850be20ffc129869f0d6a12ec1338255312e09b4096851e84db13140cb4267852a131433e42538072194c00e87dd0b36180c0d180870f6e021498786210e22186425d9177052a099c86a414d807243f461880d103460214074828d04b2026c10191970a56055c043814d282e08ae53982a33359068e043859b034e068c1299944834f166c04394b73289068e2cd8087010a069c136824f328a432c0d1815704560224195919721f20bda115c59b04de180c0438039045602140d3826d049e651424690cb03461f741938157010e0ab4bff9861257a1cbc2bc81e0855b17c41af83b0834702140d3826d049e08ac2cd826f0c061edc00e80870fd60ea406781a30a3e123433e84e90d3e022417b41a3803a0ea42cd87b70fd617c486583e3014e068c9ba426d8b3609bc3db8039003a021413687eb055a1fec3fe83b32de25982156c26f04da166c3db87eb010e4dd48ed8e8284df021c2db98ef26e909b601c96770fba069c11c822b0b360074043860304da1e5ca489945261e11e424c848d064e06dc4dc808502ae00743db80cf04dd06161be818484df17c408681390b9a02a43ff8025082e19e44129789011a08fc64d8d3101be3842136c59b0072069c3db94df003a021cca297690a92186439584ba8457166c01c87b729be5eba0d3c59b0f6e537c043822a819b0a343de4039aaf65a7c00e80870f6e166c04285f1034e00e406681d10d3e1aac19383ff071a12ec14683b304de14bc91082c705fe005400d841908ba52dc136428d8db21b34074426f803a5a7c066869f0d5612ec1ff957b03a200e4043859b010a0ecc3959221296e0d64136d94501d1033601c81a72d3e021c3db859b04da4dd4146915523ba465c3078611019909b601c81a72d3e021c04287ff0ffa09b42cd85b70ffa1ffc2e585c30072069cabd969f003a021c04285f1079e09bc1e785f1328a190c38e860707610a36043808526ea45548ba84210c1e1ef2137c7bd07621924c2e426daffe45d421087bc807355ecb4f8087007107a605e84b2834f55ecb4f801d010e1aa435a83ff23021edc043969f0d521a7400e83e307fe12ec0f4859b2196651404281a704a907a65e3845d0142433a0d3c0872d3e00741f186b52af61aa41ff83cf056a1a7425d859b219665143db80850be2069c07480ad008e01441a0968f0515069e04d845c810f177c0ab930300d25a043db80850be200741f2969f010e1ffcc308133232e483cb2580cf0e321d6ca29919106de648487e82590286067c11f8c3717ee0b545f4419f97c62f6c1678bd4830b0e0c53c4087a60600741f2969f0b3620542ef925102ae01a404287f307620ba4c65830305f60614377819f010e050c0c09603230a08f40ff87bc810f02142ef801d102a166c98183e52d3e055c3f983b131960ba418182fb030a1bbc0cf81e924a202241c99681019e1e1426f80690e661f1c04382830eb64dd4bd687ef16e659840098101083219640d3823f04da0e0ccd5426d98e6323c6488355193d08fe1c192f8834f02240d38237077a226c44382e7047e331c0d08d00847f0c2417742378112033c97c99ab1931069e0d38899077a28920d3c891118a069c56e8adf15c2659456941a7868e16ac50f8a2725de28aa043c0850bbe007440a859b26060f94b4f81570fe60ec4c6582e906060bec0c286ef033e494404483052d02033c03487b70be2096429b94df2c961d4cbd780b10ff65984bb487ed011a022447b80cf034e0b3c043901119e23ec4711826d31c1))) (q (ReplayFast.packedGroup 6 0x5060be909d21361ce47f540a5814a087209fd1191d3503f635187dd2f2665da05fc843038a0ac4424823b109605141c58553017e0f543f28201029e050205fc3d5017e0e2c2a9884b2f9a1be43bd80fd0c2663ec0a98350817f015c1c5884b03d22ecc09f80be828b212c0a2838b2c2206ba0a2c14507aa05840c382e284031bd40b041c5871621220dbc5e5107d05f6beb8ff10e6a1d0c7f94177809641e20aece9f1d421cd474e41039f8e64fc7e640eb8c2a188c37d823e811b15949c640858d56195a022c32702ed0066034859b0072055c0428019008a0234bdf82350a261d84157863d0276632c1db80eb231e0c2a075c6af01361eb2046c08d008a00643b8408d870e02340228069010a2aac37480af26061d846dc408d8b3601140ab82af3196006401c80850bbe4c0c92883b70ec203ac2d18250808b006404294cb038a00640348157010a05f4022808d0c3e1fdc100815d0206244c9b9832a82071decbf2408d838a05f4024803d0206006401c8157010a02340ae819f0c6502360e2808d0a6601a42cd86d32ed214b40db87bb29bd07160468533003201a404284c101d21fdcbb482aa811b0064034801d010a02343fb86cb038a193419486d30982100cc5087d8838b01a404687f70032166c04281c509820aacbb485db19850aae11a81430b36021472f8913059661f417582fb0eba5214972423580d221da0e2c069011a1fdc00c859b010a1b4c29683550c96537cab387bb070e06dc6ae81c5097a068c37c41c580d22aac04280af1aa506de042866302f9023600c808501d209640be8045009202320bec0690b9d023600c815d0b5a02320aec08504b203a4034859b0d62632c38181c50a7a0782046c08504b203a4034853d0c66040cbb640198b36055c04287210d260574332858b311e0d5c3b380190b4202320aec7210b3600e4358836103920dd4790815d0c1e193c3b787670a261cc2046c387011905762cd86b10e420d840e483750fc606dc0cd988b00d21f1c0ab801d010a15cc29d861b08ea0034361987d02fa1b4c6be82d5055605743188aab015e08d445b88c3052e1dcc4ee83910d9a22c21c8c66111ba45a20bec17d04a90dd63908069010a4f242fb86530de214b4005847704a90d8635882c50ca64e921abc2af0c4a0724346834086ab01a4263852c86a71b4c288434d8ec2437a13ec02f04f90d2e365852d071a1c644144347a0820b7c74a4345892e222c11682171af10d060e6987686433c1c68b431d9d5e0b847aa4317a12242343a18fe48613034c7224305860a345c833842920d90c161828d09085641a2182c425097d0c0e04d805485ff2ff42cf805485fb3d4c92a42ef84423212176c223045a31da173cf61042e3f1a159c2d90566088c10b87411ec10b6616c874511190b6682787431f8d0b5643d94472bc108962f288d482c3015c0b0822518110a0e0208ee28433335410c8c7e84d3373c6e687351ba108d66c28d9705b234fa112c3530469054609985e50971053e946814f030e590c3c0815302a1061e0c3991283f307e48a7418785c2061a10ed1bf040507e635a913082c307e40b082251cf107a610e991882c30b546a0413d8bca07a2017c28328d6058429f8ddb005e088c6ee8dbf0b420d3402b8d391b86622c17682e704d2372c29d86491bae36bc43881b7027a322a0b0c225207a21c406f8d22805f51ac141853f1bb61ce436282231b7e015cc458ddf1b9618dc1ee82ed03360b9c29d86110c9256546eb8da10cb605843b98daf25da182c0e78793114e00bc64542e780960b9a176d88d0d2a0b9ebd0882083331fc43718198843b33dc10e821f1b510b8e0a4814e85ab36b416c8d9a85a3074433242b187ae20ea156c3b7283644e214ac01d0f2e1e641768417065109be1c988312f11093e12785af04b109b631f864120fd094e1258285072e0d84531423f82c6059c074422b89423032114c4ef0de6088c10d8f1083fb22946c741ef875a2d842828b50834f166c91c41a38bbe5cea0cfd9ab041a01d4bb2419d808e1ec20cbc14b228e462c0c9418595ea13e457841778f76166c3f5408180820224040851b0b3218ba0a6c8a111f1048e6278bff045231aa081c51b270903ae44780eb045a08a46aa40eb86423bd2058c22717a1022e3f180eb0fc9021e30895da8073055c0458039003a021c3db859b010a17c42ef9303024652dc0d391e502064ff43f583a92f5e00ac0588725098a209433e86bb000605aa081c1230206065c12941038b361edc04580870246040c195815f0072069c2ef9303010a213c3db872324c2132415a812d064e0614c2a83b125c25d7c0cf8177029a034c5d28b9d059e2e8a0c2c7ff307e068cbe6978902863a6a091c039010e048c0c2819d030a021c011419db29e1e8a0c2c12300721edc41797a926ea1fec3fe87a30c1a07bc1d841238bbe166c045801d010e1edca2b81230976094c11541238f6e177ca2b80850b36022c01c801d010e17c415a815f04de185c091867105da4afcae5859b0be20214043801d0072177c3db808b056a057c137812328ae185c33882ed257e0c9c0cd99b926064984295853305061e140c2819d30aa0e4c13681fd0202151c239829525f208fc1de889b110e0b9c9d3904c852b0a547188ded059e388214ad3a71be906763ff96610e5e) (q (ReplayFast.packedGroup 6 0x658c52a415780025cb2043c001010e0562085c37904bd021e0438a9d0b222a7c3c78157154e042c53490f514a9042e2eb810b14aa662c53d410b8bae0ebc20c838302160ae41724157841a15f43848aa2810f16442c98a9d010e055c86f851f154e2a8c99b870912a2520c1e1854c82af08345534087810e1ffc2f681330b7a055c3c883830202176c29588b907120e4c44e8503078e01a498e4157834616b42498180810f29ec54e839724521e142c987c7010e0de44b985910bb622cc5348157154613cc14f82a32d361fe43868a270f9e226444d81d70aae23148f788072b52479c2d241578f8616b42ed852b0bda01a40ab818122660d341a584bf049d0e5e1bc81010f2222e41cb8a548c5b1ba41094333800206340c7833282eb1e043bc8174836313a422e842b03620fba1eac62d07a9184e309860a8c5b0b841bd462b9ea210a47a5462780022892310d02305be3a32045c0010115184e16e82db1d45182e78f825105be39a2304d4531ddd181e1ce870d01be0e2a1a7c133069d17ee0008158834b00040d245f7870e097a2f4c001007205622b6c00130aa15b445a40d18be2034441491470731173e00e8013001650cc1bf43b180020ec22d5c1c1037a1faa24fcbc702d5088e147821f893e088c10f82508447088cb17449f86c2088c7f8405d8bf20474091805d093e459a2d3c16705c5168e10983910e6a0f8a2cfc0a13131085610a8f668b17376c72780d31a45040e04d871708ed00be017810287df00bc1f74585805e17ea0c1c02f03050ace01782b285b300bc16c42ff805e0bfa0b6c02f02d90b9e01782e681d700bc0754573805e22c216ac02f05a9093e017824e829b00bc0a641b1805e06c22b8c02f0b3d048e0178122868b00bc1a2428d805e0a320d1c02f03450ab601782ac8adb00bc89c44b7805e12da1b8c02f06e100a6017802885e300bc17842a5805e0a9228cc02f0a3104d601781348ac300bc40f4553805e169a2a8c02f1009153e017894e845300bc114453f805e6192010c02f0041044e017811281db00bc0764121805e0482077c02f01dd14f601795fc824b00bc09240c5805e031229dc02f2c490cc601783308a5300bc3f441b3805e06ca286c02f0f991426017901e8a0700bcbe041a9805e06a227ec02f328513d6017966e89df00bc75a433f805e0cfa12ac02f04a913a601785e889c700bc77d44dd805e5f8a264c02f2fc9130601796fe84b300bc12c44bf805e598225cc02f2e4d12ce01796f2892f00bcab142bf805e0afa19ec02f0679123e0178bec891300bcab54471805e2ff222ec02f299110b60179232884300bc2604419805e5022209c02f275d1026017926486ff00bc1bf434f805e0d3a1ffc02f20990fe60178e3287ef00bc82943f5805e3f321f2c02f20b10f8e017906282d700bc0b540e9805e03a21ecc02f18890f5e0178c5287ab00bc74c43d3805e313a0aac02f02a90db6017836c87a300bc82743cf805e34021e5c02f1f8d0ef60178db4877700bc63d43ad805e33fa1d4c02f1a5d0dbe017836e86cf00bc1b343a7805e32621d2c02f1c1d0e760178dbe873700bc82a4391805e416a1c5c02f1a0d0dee017906486eb00bc71b4361805e3f421abc02f2089087e10f821286ab00bc41b4079805e2202000c02f00f20e1c000435186f6097a110c2ed19d107b6110802f03da234c6da41ed845a07b2110c2131fc208846e7432b8b7e053a111c22307f102fe01780bf1f9d0c767ca8f9c861700bc8278f9d041e3c3a175c02f0982128407442e3805e52d215bc1312e8d0ac620b857b00da19e2155c6350342461a148c02f2e46169a147c02f326109f601799310a6909c6138827d084a336c1048cec84fb3f741048f9a84e33f941048fa084bf00bc00040cd805e096407480cd01365eb2128c02f1e0108de3ca971882af00bc0ab85df24a201a410995b9046e2a6c37482a90c723f4211bc02f0bbe4944adc81572d0201a42f8825f04a22aa427c823684bf00bc627823f09c5094601784ed00d23f441478a57046f00bc7e88297096e0a3c82a85df24a201a411b81812dba5fcc8264237805e09420abc02f0bbe4944b40815700d2084c54686e90bb208dc7e88a8f151656e413884b715220604128c7cb030508de01782a9046d08fe017857901120aa40e585750a1a05aa11dc02f0ce65f24b22816a843b106c1a1421b8c8a120a046d13326da02348bc4213805e4182105c02f07760cbc15b4115822a0a4493c41fd805e07f4a594207805e532a0fec02f03fa086c1108d58840300bc76441fb805e14bc10381670da60ca20f4c01d065107160178f1320aa083c7d041af805e0fda0cac02f023a052404d854f0bf2048c0018187805e31b20a9c2c1295d053e2dc85c5026607ea0a4c02f07e904760178212817f02fc7d4822d1b0502fe10a860880af09f4017c84900ae02ac0c380570156212403c80bf07a60f2c01740bf817e0f5c42440bf80ae212403c80bf04163f0202bc14902a6015c42480791b5e0f4c017c02f029e04742c54153909205240a983d31b5d015e0a480571092061e1eb815280af212403c81490c42015c0e48dae82fb10a47d240bf817e3dfa0b0c31d1cd9047608e94931661025e01e80970329054e05f84dd1085053e771802e828b073c32e402f817e00bc7f8825f1b31) (ReplayFast.packedGroup 6 0x8fe0008a9283d7000454a41e58002299a0ddc001152106460008a78830b0004529417580022a620a9c001076d04860008b6c8053000c040851300521dba036c00100c201b40f240fd80025a042898069033e345c0c2820d0d4900a6014851300d2494407e812102ea08bc15482750266054c2f541758242144c01480fd00d2494489981090bda1bdc09981a30baa054ebb7836e8243144c07e810900d217b402396a7048103f62e38120805301a401492512266042400180810a2617b492880872d0201a411f81b08053000c04085130edd000e28992e502c65a0403485ed0c92494407e800302a617042e385c908d605d434d81d3039a0ca40d580472d4e0844ba982c10286000428981cd03a606acb4083b5005105d632486bd032219ac26d4029800219240b196810a2607440e980290f3e188445a848500220c7a0a9c5130243501c26b40038a26054c03492f50e3619240b180031036541a001c5ed00d2020432481530e361c7c3ac851302c60ca429792e524a206440e892f504aa050c00187810241054e0a980a10102144c2f686fd045e1daa0a9c17524a2192428992e5010209540e686bd29ce17240a941758a2602049b7876a82a74c140aa40fd83760b22040c0010a2602040a99681076a03f486f879f076e4dcc0ba801d0c861d7c0f5869b0ac210ba0f5c0010a2602043a881532d020ed407e90df0f3e0edc9b9817530d2190c3af80690d7a0aec19a94e70b6a07ac9f1852883d719dc2104175800200743a886430da60d941ac82390652529434d833481fb00040a9851301021d44b4083b7076a437c97285b50b6e16e426a84970aee1eec2cd86970d6217b400c80fd26e610ba0a9c5df0a2602043a8986903d6190c3018563263605d402f80892d164c4434d81d302a505d604087510a26180c2b184d508da172486f81eb019205d4a0a912702a905d604087510a26180c2b184d50b8e14fcc3480872d0201dc0ba4253a0d6109483741758002094c6864153b21e120cbf4408182ea17242e385130bbe180c2b1931b0abe4c0c034808123e6437cb5180872d0217b40d88497061a14fc27e94150dce08cc3b6871f09a210bc0a98322861b000403485132d0202048f9808721be5a8c98181b1076e0c343cf9372861b05d42e385c900d2144cb40808123e6021c86f96a30362125c2ef86030ac64c6c2af85ed061a1b9c21782330e3e11fcba4430d80020edc24b836f061a0cbc38f9748865f021cb5183ef070e10ba160c00106de0db416083b682eb144c2ef86030ac64c6c2af8069010247cc86f96a3010e5a04a7384d509ae1d54b98832f02ea193c40d81b180020ed4129830482eb17b421081b10286000c0ba842e865f1684a83851d103508d62cf84d882f70e5c65d409780020cba040c0810a2601a486f809702f61f4c113824c812f185428e8235012e435411340818a2601a41a1851d21be1f4c040857901120aa43b684210e5e5b240d1408186861474034851321be412c4938513008201a486f87d301024ce40e78322879f020c99c841509b50d0e289806906860f3c49383d70ed90f3e1a18069079e0f5e366852c879f144c1e743438a26193c1a183cf83d61db4a7c82e28687193c1a143658da611dc31d800b003652021a1c755051d05ee28990df00d21f4c34782270a6e0924289876d0e3e00f486f80690fa6022499c808302f64c0c00b83290686054c1a7434380025a041da82530a263f5471c80dd20dd089e034857482b300040348158829f12e484a40bf8bd21e7a058d88b04b1017602e813b016201742df814f017d02c602e84a70dda622c2df85c50b9616e437382e280bb622c02e8227079e02c2113c05d09461bb43268499044e0f3cc458365051e0f5c20c85a708ea0dcc0aa804d09d604b41a144198ba20b8a1ebc05d079e1934c45828f0eaa0f5c2c382e287af01741e7849931160b8c29296b908590d963af841885f3387406b8fe480bb622c1e7816b0bf207c41e7816b04b20be402e422780020f3c2ac822709320abc12c42278ab20f3c1b2811d016302c45e98c01044e0f5a058c491023a128c8b188a901620f4a1b2c559079e0b8c1e7844b0c9a15640b381290ba2002c1b9880106ca1534225864d0ab24e44216454d89d63c84264851f8a8e1e8a275c59d2cfd0d0e790918906851066147844a879f622c2538194878f14ac028913087870b74693439799e20b3c1e7419f8002067a1cac55101d106c60d8834d88ae021a1a5c46505cb4e2c04342c9ab1e628c336864906510ae634182a30b1a01dc41991bb101213aa14fc5052c5109ae3438681020d08ee12a84210c9e1bea0c0d2250475021e14f82c9010e0604b4085fa810f021c5514115981a0e1431640878bf6021c14f82c9007204541c98a55154a1e2c9084115859200e4043829f04d6106415c8a55154a1eac08a426b94f617ec14f8087072a0b2401c8aa50f1609aa043ca69010e0b261a68aa6810f021c8cb8a7a810f0d2c14f8397010e0b943c8944b0bf62a7c2c982c92d36226c8f7956d0b4a2a6c370995c873f1b8c10943978bf600e4552434d8bf60d3414f820d05462a8a1a6ca55069a17ec14f820d15450d3614f89ed053e0e7c94c434b87060a7a172c897053f0004545424f800266e20c0c087154a055c5508039154e08343f88aa30706))))) (q (q (q (ReplayFast.packedGroup 6 0x108c25680ef07e600921c4c10107061e441c496de85db0bb405e42b98dc629f40c886e5017a1b842fd995d14fe0ae4211843b095e154c1f8810125aa2a022b7c2a30ade1a1441a45878bca15f604684230c0511e63e185f1107103be3e185f10026005c08d84110af614bc2e083c703e203bc12782b508f201f428a80868af3104403e84548a37119428d457590ba22ec7ff45718bae4d62293c04307f9107e3c785270f56485c984925d125601cc20f83e70bce101422a456f91ca21643e8456d8072092a294c67b0a51158621483ee8abf14d40f545598b6617140aa4557817a00c22a8c0fd08a51536207845289b703f426d43ad8a560eb229bc4d30a5b03f4043452987ce0d3228ec0872b0e1152188c3110efe0b2a28dc0fd09ad14662ec9352805b00b416c42ff872615b2094c12905fd13562b7996c832f04ec0cb432b86561752268ce3b069901b608d806c819b465c06642b38dc20aca204c81307390da62048368896b465c42b435d8b620d7208ac4730229126e09884b48837134412543638092126a052c36301490ade05a82b684db18d41364001800213521fdc41b07f5100620d840087fb106c1fe445b88361afa043c45b010d114e229808688ab115404344418882021a221c443010d0fc61f8808687e70fcc0434445888a021a21bc437010d10ce21980868a2f1acc043407f80fe021a28ac6a1010d144e35680868a1f1a7404344f18d52021a224c449010d113e2278086887f10fc043444d889a021a223c447010d138e2ca808688231044043440f881e021a269c59d010d0496a8d92ca81df03bc09241eb833a07aa25bc53b08be0ebc854449d893a345a24fc6b5010d115e28d8086884b3a0c24f44238a2a021a1eccdc32ea238e2196c32d07b2036406f8d3087b331f406a8c9a85b30b6410943bd9a2e3cec7bc902d313a369a180c7450e6e3ef2104c5bf02a907be2f887c10af5044e180969081e75294089996680a316a42b48051181e372426b808701e60a5c10481ef07b103ce2e285c3183e308421180f284e309c412f432188ae021c1908425077a3392212c4230856338a190c457010e3f7c67384251fb10886110825e844b01742fc82248617097c1858457010e3e541078320893b4234214907a8937126c8ac4489a1360e066918429210509a6069826885df097c1778381084a3c241078f968703208c12f42ef8f1a097a176c38104bd088611082ed05dd08666e28c811b9a115c10c42e785ce1222247c50f010d0b0e3df804100360b0c0a28104823f2164980934f023d09be137824a890f303408e43d58c16184c1ea447190e608e202bc6f100ad094e1298d0c83f703a436786d10c2e183c0fd848f0b99117e099836e860b3464212907c850b0c141a6424b88be0a14125445fb2f222ac12544599a3a021a1e7c5f1079d10366528e3d0852392a1fcce4b120e3e921fac62b19990ef67eb84291fbd0eb62cb91a107910b4e169900e832b50540ca43a981b603841d442f1875a0ef41fc402d8426138c01682a50e820bc21dec0db01a60ef21f7c459010d0d762dd835c879f1ffc099849c879b145c04343cb854613c21a2d14f04b10cb66708d8b01a6384215fc2590c9607d2123c3b108320412122c65f0342477a11ac2350e8a1cdc1fa423587961ce41fb422788ae0fbc04342198852021a108c47101d215c42ea41f584b2587421041b1a3e6021a03ec07d010d067e12184ae833b0e0c12f40fd881a021a04fc05d0a6902362cc808681135fbc0434083b2ba033a040c3853345000e0018029a576021a001c41b00060914041984304e9000e0148003010203a40b5822705520222041c41b0052000c04085130af2020c113824702d5020e20d80290112000c04096810a2601a415484b704b2020c99c83cf0422105438384d708be02341cb817503761ebc950931524020cb2046c4f9072d00a6c218029010e600c04080770f3e0dc2014c0293006000c040851300d210342cc968f2b125b9402482588053610c2ef980300520204b408513046a17e48f287650ed60aa40cf98a506e100a628990df000602040b5851300d200a49c08049081a121a014d68f010202340148370811b000c04080e902d65a042898069033e0aa4152878301b6591c15f40298a264c0c3cf40038bbe058c04096810a2601a42f692e5000600a40ce81f504821da438d92f509a6591cb29809f00ce47cc0468087036204cc1e681730592331407e41f58052000c289968100d2437c8f2936d03ea56940439339036204440d1419d8052000c040851300d2067428c82af039647cc2898081000600a4034819d0a320abc0e581090bda021c899868b07de0d1444184230856086468745198ed2168412a400180025482278c0010be902de00080b684df000413741ef800207ba156c0010559077e00081de89d7000442d44d98002146226ac00110890a16000828489a30004278424b8002092a25cc0011169128e000880e892f000437f44858002181223fc00125f111b60008b5688d70004bc4442f80023d1220cc001104d0f5e00098e8876f0004c1c42af80020aba15ac00105690ed60008b3a872f0004546436580022d521a1c00116390cd60008a8e865f00045af431f80022daa186c00116d10b260008334858300041da42bb80022c6a13ac001152d) (ReplayFast.packedGroup 6 0x14540ac81eb0c1a17940b881d703b217dc05e843b02d607c40aa96330a0a07dc2e085bb009a10041e48541234204da0b8c259017a141411441498036199c05a815903d607340e881c68037006cc4580b502e205640f5860d0bca02f421d844b255e154c0a4854108020444bb78447030e5f640d54187845e072422f807b067a51e481b4149b1ea17ea091c08d0b26100200dc0b5031617940ac86190c1a00741ea820f2152590c3e29197024602f425892af003617042dd872d2e920842091c11d0246061c0a484932625062e30c818b0ce606440de814c816b056405a82b503b508c6026845b088a50b41f880f68423013430686790562084205ac0bd063602d4157812901d1084620783c90801006e2578013003611a46a58450841f186430684c90a3e10b20edc345095d071eb1183012c6a3eda0e0ce431c7e1cd472041bf819e0cb20cbc40f0a2a0fba07dc01d01f60efc8c84165846a084a07ac4e508c212045c088bf080a246cb82808681cb000c0f540e38e660ad206ec60315de023206dc08d2f7d035e26f81eb0a0a13cc27f84db0122038c15a824f037e08c407280d701ba07040eb8e2b0e6e381c1398dfc81af07ac27984ff09be141426d809101c6093c0728231037e0ad406d80d701ea059439b873b04f23e8a0b2cd210e82346a07ac1c103ae09fc67c40e383d613cc26f850509b6038c04884ff0a0e059406d80d719d62e7c5d087370e7633a4673941501ea09e4667416583d613cc26f850509b6038c04884ff0a0e037470d83a517b22f5c39b8e19282a190c6ff80f50e1609cc6fb81650cda10e40378de70336083ca338e13094e2acc1c6819681eb2c9c59585df02761a6405e40e385460a4c1a140dd812207ac06e873f0e6e1cec70b81bf1c8d037604881eb1c921d1c3a08e1b037e393206bc09101ba035c0718ff303d60ad40ea81bf20721d0481a40e383be03747f940d781ba024426f81eb0a0a136c27f850709e61cdc39d80d7282a038c0df80f5038e076c0e99971164e13bc05e41bf849e092207ad415005e3d8c13c8343164e0e1405e40e3a82a136c15a94bb01c611747b1827901cb02f459340e3a976505426d953332e22c9c14780bc81af136c06b82b503221124071953305f9038e5938b2b0286177c09d801f01ea084414840d781ae06440ed8fba81af066c12781bf03b208c47a7830b1f45024626f81eb0a0a13cc27f80e504ae024406e80d701c61cdc39d82ef1baa077c6c942ef89b60bbc15a8d91176e2ee4321806f24d62962177c19b06323644224851303a6363421082ef1a990c660cd824f037e08cc0ec8d691af60c2e330950881c7035c06e8d95056a07546d5409189be07ac072825709fe024469b80e31c360ad412781cb033607646f98e490e8218d4726810704662252048c1eb0e6e393c0f5873b0e7e137c28280e504ae13fc04882b51c3902460cd80911c2e11240e985131c2610846f382ef86a6519a048c19b03d6093c0df81cb0466076444a8def1a6a02446fd40e583d6137c07080db01ca1bac15a873b1a6a075c696425783d60bbc39d825701ae1c3c64182b503ae31e212bc1eb0e761cdc36384ff192a31cc6508c9f056a093c11982430382066c12b8c8f19220246139809085df321c06b8ca2850b0eec06b83a684af31d406b8c9284570aa47418257236907161a682850a0a0c6418e419586fa01ea00cc1950bf6071498182ef003208ac378814885df07142fd8019038a0abc1a085fb260606541158148838b17ec0a5813b028606541a3830b05de07ac0a48c0d045615f428281c485df17b41578069321e05240ea81d71eb621043b082ee86170c2c15743478bf6050c0ca86f1068e18a40a44477807a61c400995f6868f01a4a66861d02910c2e0e4834704bd0bbe18582ef069910d62008431881e021a209c733049d0e26282849c832b026c23b860f0c3606521a4c1410ece07aa198c5670aee114a18cc393067614ec03d42ed8822118c04342bb85260aea15cc76f03d50a7628b81ea84134e3c03d419186921da40f5412786ce01ea08dc5b1041104661c184a2822b1eec8d081888103143c2a6407b80f6020403a8a2280f7020451185fb03220a7408a807b00722a240938383071504562b6807a810317ec0c8807b01020c9c1c187f88103020453240ef87d21e142b840b3891e14b2040c191010201ec2fd820d00722a22040c07b03d606442fd8039054610c4544407b950e020403d85fb0f5601a4001802914fa29fca95807715024c243c2831880f701ec532408180f6299454385fb03d64f3404685df0c0607ac54393cd0bf6108c2478a7d14fe2334528407b950e17ec05981eb022a29f40c880ef000629fc52889690052659446488cf023201ec45183931446020419884348233046446741158bf601a40f580b3816603ba044c457011103be2fd819101de07ac1068a8881df2a2454387a921e617ec2ef808d0c06108c2478a7d118229fa059c1910e6603bc53e8115150e0ae44b487c30be217ec27f83890bbe15bc5118a51119a29fc176808d091e03f408d80b90166004423c90f100fa147208dc55902aa1724098857b09ae046c06442ed91ae46ecb7c8a8081df064439985e512d22a1c15c82a30bf60bb41c4841302aa172409780ef0d0601dc282874f0aea248a077c5e5011a)) (q (ReplayFast.packedGroup 6 0xe0c1b240138bf6004c121801b02c6013c32a94eb26da00c48a783c70bda00dc04485ed09c657e4a7491490b9604cc1bb813904de104403e8713010e045424783b1037d00de32a804f00624db4a75914f078e4cec28b960f229204e4af240158be2029c099835f0a05004e2fd914f00c2073401b801b26da1954027803109c6004c05980ce8027006c027865529d6058c8a7936d006200dc030822f039207340da841d002a019c2f68013032a1422009c131015211bc2e3958d0036013c32a94eb02c6004c9b680150062138c8a7819b078e143409a831100d615dc219974101ae0ef2035c30f0c11005600a810d06fd019e2f684e3004a1044043848f019e06242528067026617ac26c87ff10521b5c2de406780f60b1c1d880fa80c300dc00d936d0caa013c01884e3229e0954030841100ce07ac2fd80b5035601ac2478141257a01c403680390e5902d600d936d0caa013c01884e329d6033c247860280cf145c04384570bf5018612a803700364db432a804f29d6058c1bf80b5079100de00d936d0caa013c01894eb229e058c0e5814529e601f412a837f07920284191401ba29e013c32a8163017a006c009815903d600dc2f980670396074c03e806500c217ec20090f12452099423a854902821cbc12a4067817a019c0b88243093206aa0b8c655009e00dc2a980bd0bf6048c03385c90be6056400d8015229e07c42118401223e44640b88013017a12fc2f98163083606a412a81c9036a091c1ec4171b2ba584401c81b902be05c20dcc1eb094a1f540da818d8e5a0502033c037017a046c00d8655009e53ac1e380670bf6048c8d0857d0802447c3bb95c5052a152404140378036449c2a08655009e53ac2fd86030bf6071409c801b224e15040ac81eb0caa013ca75914f078e058c24c848b0a16173401b81cb03a623fc0a0877d04ad00de00a8013017a058c133822f039207340da8083094a00dc3ff90c7019701ec12380fa806f005439682b106e601ecc3782c101f5006e05e8655009e53ac8a7816306fe006c20083c9006e0aa429a82550142063201bc04f003600dcc388aef03d500de027801b30e2058c02780bd0caa53ac1bf801b08020f2424c8037019505c612582c10659032e0b1804f017a1954a75837f003610041e48255016b028417b4037817a08bc15b80830bf5006e00d84230bf5006e02780bd0caa53ac0b1837f07e203dc1bb81710036090c05a85cf07e206ac01b80cb03f214da01bc3f1006e07aa05ac1eb229e19541e3816303a6111c21b81c522c615ec3be82570741006e02780bd0caa53ac0b1837f07e203dc0b881eb0222453c1e381f1003607a495785bb08ce071c0e581d3037210dc16180b508ea111c2bd41c783d6044413481cd20f209545e381c684d307acca797d901ae345c13481c082e3453c1548535079a145c3b740378f3e51cc0b8803705460eda0f4c01b0962119c0f442578daa19bc194425380d20ad2124c42f01f508d62e58431010e06441c680fd09a908a615a82f684230ebc03d420f869e01ea0edc45703d507162f685fa830709441ff818328cd063e03d80fb81f60cfa093d9931b8503ee07d8126831b61c417b418b82c60c940b54187805e0f4439e83f682e3377c69380e1212905a60eb8286829b0e241a6414986fa097a07dc0fb0aa904de06f8d24821f18d408340d182d2059c259807b067e034407dc33b06723dca068c16902ce12cc03d8555067d02d604b9028810340f481b8735207d00de6cc80e119d9007e00d86170c1a14440f5803707e211cc00f866d0ce60e8412182330a0a42346e98f1304d63e8200fc0370a82006c30b860d03d60fc4087852b003e19a4333802d0a0a3184040846328e50206c389472803f00dc2a0801b0c2e183428881eb07e2124400f810f0a56007404083c9016a0e841218233093600ac282987120de4234849839b1e263e848558d16816b07ac33880b5012e141484a839b18c2044c16940b583d61414818408183d600740098417010219bca8d84630af60efc04b903719f610ac81840818cf21f142828097206100de00f810f0bc214ac00d8619003a12b4c1992f3327248642dd846507921594271803701025d2405a81eb0e5a20ac06884710b5e12d41ac80972949034625b807b2c86141419e40b5803614d43aa858106a9020630c818d0666063c8af814c806f178400f921909c660cc299801b0c2e1834239866d0cce00b404081eb0a22116c01b819b2f6e1414ca58f128103199c29a827d0d36218201bc02d03d61414a39402d8ebe07ac288845b0a0a090c11981d91e9a345c7d08dd321265afc789401f821e1784295801b0c32185c306801d2912150c2a387b9095a020497999390b7617241e48463052a03ec1df801f0cce034417f815304a5007e2a392f3003a043c30b85e1095a16ec00d861929120f2414a83bf01f614ac3dc854308c60eb42329939056206ac11380370eaa117c0f583b1038a1cb200dc6190c1a006c3d185e1003e10ec257854702a9007e30c860d00361e8c9cc8597016a1a7c0ac80bd0c36007c33880190321007e05e81eb003e093c0b8401f87e2114a00dc01f003612bc0ac81eb0c1a02f430d83870059007e00d84af003e02d40ac81eb0c1a14542f280bd0956186c28285c10b760cac152401b8292006c05a801d0cd2) (q (ReplayFast.packedGroup 6 0x7429185fb0bda12341ed939902fa08cc285808b019e01a40f58423000603ec09a81690205021600e80f702fa04cc02385f30bf617b42f2856b010a1234291854904660f3c1ed87c509b1021601380850bf6142c06780f3026902162fd850b019e01a40f58423008e000c3c487d50a46008c842806d0e6a1222013c01d01ee05f40458133008e17cc2fd85e50006042409e8467004e0f5c23a87bb09fa506c0424027808e000c09e84670bca4e5421e85fb007205f430085f3033616ac0a081d707661f9c3bd82ad020a009c2fd850b019e022c211804708e603ec2c58fb910d2211c71680772756322a0a0c039008a0ab43f14109807200742f68047091a148c2a4823307b6136434f804481ef17ec285807b019e0df409a40cb83520baa045c5fb008e000c04582910be6090c03d837d0c0d022e2fd86010a16108c03485ed008e000c0be8243027a10f423380f701960424b78808a8213058c0b9847502bd032e2fd817d008e000c121843d0bca4e5411781390096058c1298173039206d4065976f2282559a065c36f019503de08481cd08b619240bb804b02c611d43f396f10e0a0ecc241879701ee449c0a0417d8bf6142c133412997a22f9c06a8c30820711cc03681030d021a1c0838dcb0852322a023c047049e1d84094811d80320472094c047049e01741e687630ec20424c42825f0912085c1168103025205f42148c5d0606372a0becc8b175a0c0a094cc670606375a081cf9b02fa336a023c129020604a402384f50252011c0db412982521284103412985d6096404d8128820706cc08181b683673b8c0d7412982520baa0cfcfdd19da10a47f5419584aa2194089418f8026067a0b3c023329e199c1408e8302ce12ba0c6c2150ae506260fe916b2f21061e1b083910e8e0e6a0b8c5b30b8212b20b6c7e131e9044e08984ae82cf004c0b5414188ea1a7c1d9849f2706476413040b1816212ba09fc1f700f504be1f9834c8227004c12c40d1a33e199c41280d107190436124807a8107161c001808301825ce4078c1eb012a14142f29303332a037414f81df1fc9020e0f585870a0a02f4001808321be03c420080cf0219020e326864701060702088c5e5017a1524153410d80861c52066c46330e1025614982a30309024e3758675019a61ec04a80931a6503366fc80d31acd013e3b6804e8153164c2fd40a586ce063a008c7e50fd64f2423a400982264afc2bd87d7012d000e00185fb08ae07ac24784410886033c05280110a5631ac0048c6506c61cd40118c6e8023029400885fb0bbe000c2478457084617b42208433088610fc009811101520ec420c80cd060e15ec08682b4815317ec0098003087e110c21984410bda108c22b848f0bbe00440528111007204ccc9087ff02d660f42e681430c1e187caed80a88223033c396815305820d24183830f32420ad40f190d702d6062418980fe814b004400185fb091e033c2ef8457084617b422181110c9a029404391488023000c2fd848f019e177c22b84230bda11042198443087e00443268111025e0f6409f846b04961f0c444413f8266589a097c40302766612088c52b08060022008c1eb002215ac2e18c6b18ca20ac39a872d18dd004606880cf0bbe07ac08c812f004604fc03d80111c7266640888114827f04cc2814011883611ac1c681ef0022065409ac38b06ea034c1ce412f815a4334b00846a823307ac39685a30232033c8508e510dc6666208ac185072e233419a411186f20e7a086c31303c503ee6fa8cbf01a6357a079c3710812034c20540b581e6643a059c6cd2fb502b683890750e6a41ca054c5c90b6a50c41b18154814b19348c9408981160b22043c5cb026610ba001c0030bf500265e88bab01a62f9a001c0130bbe000c326849900d600c4004800b008601342f584bf2c3203240b6808729d210bc4164087897e106c16083d880db375c72580d31a3d000e2ef80030ca2087403585eb00060874328806b0bbe055409784bf0ab2004c0b585ed2b7a09bc217821d027d01ae02485568007177c009800300d605ac2e7806d0bd6013408880f9085901b62f696330406021c36d825b00d9021e0b3872f096a080c1d8860f099501ae02480bd07f9000e0098003091601aa036c24b00d901c605285250b7901b616082d680d7164c88f85ed027216f405e816b0b26447c086806b218e10b2035c5250859000e2c9911f0286004c2c9911f009a00c4308806b000649f4086806d059a10b2036c16b006a164c88f810d003a14ac2ef85ed03ee0f2420a842d03d60b2c089931310ce168c1438ef28007164c88f804d0a56177c2f6801300d2000c15487630062022c30882c90286529429e85d302d901ae00981b304b2012401883fd0ca2164c0a1911e805f061c01787470e7e0f92027c3a103d5004e027865529d6006c0188013011217ea01bc2d9006e0c5a030c0d91a3d004e2fd806103d6004c120824d0caa013c00d803126da53ac035803900da123c0c6406d89c6180a035c01b26da1954027803109c653ac03594f30c0501ae2f6806100260904126801b26da1954027803109c653ac1e3816300d6064411a808701fa0a2a035c3c70caa013ca75801b26da00c4009824d048207ac030848f0bda05040a1828b272256ba033c3910e860d82030c01b015a17ea01bc4ff0a0e) (ReplayFast.packedGroup 6 0x51ca032c02b001e015405e994705f2003c590404b801e02f42f2857d0a0a012a02ac29b070e0d82015c01b00560154015800f013e09f42af92f304fe16a427a8271053a52ea02ac5e5001e065404380bd0ab606ba015c00f0102008403c80bd02d606d40f8401b80360562010c00f26de0734157818e8037006c0158667001e179405e81110082059c04a84650042071a00dc01b0a0a003c1a580cf01ad00ae00d800f005600b402a8413070e156c0b24055805600b4282800f095e0fc4a7084130536003c11081ab01c216846c987371b2900ae015818b00aa190c12082530826098c608815080ab05ac3128254805700ac00c839480570064321826104a604f410d84950952129c282800f008202ec107826b03f6356c1ae828f0b5215a422a401b801e006c14d84131846308401584e905ce058c324824104a60542015c01b0826003c016802b03d900b6321828a8057026c00d829b001e104c6108c2300a9006e05e801a804b003c818401b85620094119801b005a1794020800f010607a40348065005646a403784ad08ca024a037c6430a9211d411980650922356c037877b0fcd01be2a4806e81071524082801d00df0ecc07140258562006c321800f08420094c9c81050502020c2fd4025856203b4020800f004a012e7f28dd301aa3912012c5e5001e033c232926d099e5aba00dc5e5038a010400781630472090c00d804b095a05c4c9c92f30b7601a403297b701f206ac0128311234202a4bb7402d8bca0104158800f005a12b4c9c846500de08cc8d580690056024e00780e303be059c0cd80931a2d01be00785e5005a12b42dd81710562190c0e083cb053e01bc77581e28383003c016993903d21794256846525e60714158864303820a9433681dd273a0c8a0e0c19b001e4bcc0f181c10792138c2bc41e3801e11cc76694671fad07063cf800f05460edc817402d8bca071415885490c861244115801d005a07040f1422b809a003c152801f0801070602085e5001e145422481c118462f945d341e38c86003c1e5917b18463084118402d81c601042f282b10c860764016822b03c6467a016d1ab092201042f285490c86003c016851518c20702158c00f0226077c2f292af019e374c1848d16808f0234229400f808e02f400742ad88220fba07bc73301ed0aa6399842482cf1ccc0b341898e660622086c3370219020e399808281e31ccc07841198e66046203dc73328bd005600a807a83d71ccc23d40358e6600d2028c73300a100a601481ea83171ccc0c542a78e661482118c73304610246399809081af1ccc06b42a58e663eba14fc73308b5007e399801e813f027c0f541df8e66077a112c22503d50a6622f807a852b1ccc15f424b866e092a0a8c15100f507d639981f485231ccc243423b8e6608ea0acc15903d5017602e81ea851f0d6c03d4079866e01e20c0c733030109f613e81ea85171ccc1a940eb8e6603aa05bc733016d09be19b826e850f1ccc26a40238e66008a0d1c1a300f5083610681ea84ff0cdc15e4001866e0002102c733040909e6399836a84e71ccc1c7426b8a7e01ea134c7331d05099e3998c0c8043008403d42658e66653a130c73306490496399812484b70eac03d42578e660a62037c73300dd094e3998786849f0cdc25c42498e665e3a123c733084d09063998756846b1cccb22422f8e6611b2116c733330908a61b4807a81471ccc051421d866e11aa10dc7330d6d085e19b842e842b0cdcbb942078e661a9a101c733229107f61af807a83f363340f541f78e66615a0f7c733309d07a6260807a83c70f8403d41c7aeba01ea0e2c5eb00f507061ed807a837f1cccb0d41b98e6622220dbc7332a3d06d619b963283671cccafc41a98e66583a0bec7332bc505ce39995fe82d3465c03d41418e66470209ec37300f504d63998bc682671ccc95e4109866e1cba082c80100f5040e3ff807a82031ccc39540cb866e080a05ac7330e4d02563998728810f1dac0f540818ebe07aa034c36d00f501961b7807a808304cc03d4027866e0ee200bce8b072100460e981d904b1003e02380030bf6108c013800f002e00442a484670279005e2fd84230a16009c80d806903d6011c2918173004609647c581d90101003e00b800f30e100462fd8601004e17ec211901b008207540ec81cb0bca011c0018065007e44a400885fc80cb17ec2118027203601040ec81cb033617b4023800308e661c4043823300ca04b406688ff0a5e303c3cd8bff17a209b408340658bf6108c285802701160e64032807b0496106471c808506ad01962fd84750ad60104043848d004e108cc388065203607540e585ed0bca04cc1ed87890f8a02d2043c0270bf6108cc3885ed008e000c148813d0b82033423a87892822449a020c0410c0217ea020c027008217ec285806903d6108c04581290bda011c06687a708ea0e6439680870202025470e883d3329021e2a985f3097e021c13781268083011c01f8041019503de0f581d322d6392c3a18e4e8117017c95b9870804f17ec28580cf0bf6009c0348228810b0de423f4027811617ec03481eb0a16108c023800301ee033c0be8027010a040c09e816b08ce041439680fb026a162c03681d7050e0b3c9cc821b200101b6842873500d904168cb97a9012e21d2081c02701ee011c2a481330bca)))) (q (q (ReplayFast.packedGroup 6 0xdc00a407b800201ec00a406780ce005207ac0f50029071e00081eb002900d600a80010069071600095f68383005400082a6837f005400082ba81bb037400a41b980020fea0a6c14d002906de1528014836b005400082948367005400081f4835f000414880148357000411d80148353168c00a4181830200520aec15d002903ae00a800101d502de05b80148333066400a4195850e00520c9c1f30029064600a80010409063e0008267002904960928014813b027400a418d902200520c5c00127250626124801482fb091c00a40e381c600520b9c001090a00520b8c235002905b6000819282cf0054000822e82cb0054000822c82c7230400a41598002412a051c0a300290546a7f801482834e1c00a4135a93e0052099c0150002080a097c9ed0029048e8798014823f235c00a411383ee0052088c00103de0052087d81d0029029e00080a6821700044334107802a00040df4105ad620052080c015000206e2078c0012c0503b6000880281cb06dc00a40e1800206cc00a40db802a00040d440d7800205f400a40d3800205cc00a40d197f20052061c0150002543205fd3cd002902f60a080148177334c00a40b580021fb2058c135002902a60998014813f53f400a40958e7a0052049c2a100290246151801481171c2c00a40878e120052042c7350029020e3a1801481031b9400a40798dc60052037c00122fa0052034c001072d01963a2801480bb13dc00a40558e8e0052028c7410029013627d8014809713fc00a404782020052021c0b5002900fe3a48014807b1d2c00a4031a2f60052017c67f002900b6149801480570e1c10940298bf6005428284df01b5009604a8015802a17ea011c5691756316c2b08c64803f050c96d40158002007c2ef801525ca008c1cb8ab1041a2acc01484ed00ee437c1cd8aab06f20092011c001003e139c00a80e5005201dc86f8d170116149c72282f30185007e000801501ca2aa406d84f900ee437c68b8ab50a4e436a00ac01f002a08340ed85df01ca17b403b8abd00722aec01181690f8620341bc8ab507a60e2c2c991290199008e00a80e5003e083455e80390415007e0008015041a076c00f8ab300ee00e4558802315562034012d3d302d229aa011c001003e00541068ab30072076c03b84df0bbe164c08f820b113a05a4c098a56803f008c0ed8077002a137c2ef801f0b26047c44e88c932ca4df43838383041a0f041c9960114c5007e00f8015041a076c29c8ac5017e61041c1837a80470054105801f802a08340ed8039003e07e453b98ab10aa2314cb28a62803f076c00a820d007201dc072901b019e0c54652401580020e5c072833503b60054cb28184802b007c4648859252a231c8f781db080e137c2ef80e502ea163c03b847d2dda06ec1f3852b0b264a94a0885d92696482c00a401f919e214c464929511ca076c203801f03ca163c03b847d2dda06ec1f3859328221e1401181f9030a1d343134023a77e09d200fc7f11196254c3d9881701ca125c40c401580020054081816928360a6200dc00100920ff401886512451003e23b800182b200ac007801b00021414048834b019d000600f80e3001e00041e5801b2f9e3f8a00fc01b003e033c06b819b00560094000800f08e6013c4de8dd3211a063c1198f13021e3e8200fc00f0336006c1a5850500560094000800f08e6013c4de8dd3211a063c11986811e26041c7d0401b8bf600ac012800f005a53f401c804b0046006c01f8505005e004c01e82a9003e00b4a7e801b0096008c01f8505005e00f401c82650e2500fe00d80230002003c1a683f10079006e0118001001e04bc011804b0a0a00bc02685050056012c0078023003600b40d180851c8900be0158001001e134410c80d31a2d008e015800f0046010c01f4023801e0004011802d005612bc1348671008e141402580f11c89008e01680230bba003c017404b805a033a01ec02d004600ac0128013055200040078123086900b62ee800f00561194256802532ba148c0168043005f048c301402d805a14140078b3c805b0004007808d0a5900ae05e8025870e0094209805d0002003c1138025055e072c007822500320b8a012c00f004a000415c802500ba0004007802b06420a0c111402b852e0a240c24025801e0004015829b004a0acc7f840258056003c00081910ab60092015c025282a0804012800f053600042538321007a1254254826104e60d7402891b0804b0a6c000800f00560624012842105aa09e439d818d005d0096007802b0bca0092015c00f0161009636985f9040d00062fb81590056000400780bd004a044a015c0010056157c04082d104f900ae2f28001001e00ac2fd816d0afa0a7c0eb8069009500ae000802d00560abc02a402b83ae0744100402583ae038a010cff506c220247f8401b85e20ea414240018bee00ac01284f30a0e01bc00d825f00020de41974001817a0194010800f0222006c03c802b004a1414071821502d6000428985150bca11941a584ad01a202541f98445003a3cac1cc825723420dda01fc03f0b0901e601580250a0a13cc283806f0036003c28d810b065d01be03285e50056003c2be9303053e076406e40658bca00ac00780650bf615f4282806905363f92034c00f0bca180c2b1857d0a0a4c0c05e81130c860a9433387a50116) (q (ReplayFast.packedGroup 6 0x10843268017012a0bdc0a681710065005e84f839105ba3c5a009c00d0012007c00980171fd6193c12681451bae037c68f40138012003400e801f00260064a1290a300420154048814f00360edca1e8027039e122422c40278f2a02da00cc009001a007400f80310c9e030c0a28027006e0d847fa8c3100320b7c73f4037812a00ce09b8ddc8063007c009802100aa053c0188381039e406a018c409003e008401981cf006100ce2048021004600c606f837080471134044401d801a002437080170106008400e801f8392038a00ec009001a007437080170106008400f802301c61b84040801700a2053c00180830042066c0ea8183101203cc93080ba80470204370801700a2053c00180830042021404481d50a9e421493080f2803b020400486e1001a005c028814f0006020c010801f003a02240ea81430c26153a00ec009001a1b8400b8081003e02e4041802101c61b8400b8051029e0204001801b0106008403c801d03aa065c15683ef00460ddca1e80fd0316070405d85df0249007e3708051029e0204001801b00f2007c26982c90316066c12e8f1e803f1b84028814f0c02071a00dd4112ace071c271400d801200343708079003e008404881be803304e40a38132801b002400c90a306f6041c07081110c861b4c367800c8033002400c810701c2044432186d30d9e097c006c01d06fa083c13582fb21520b2c309800d03a2457200cc21305ba0b7c78d81771d3d002600486450032006c0eb93990061007e0eb80e2803703ac00486450032036c3cf93990faa58443d093910bc600c40db81d109c606d4074947b013617ec2f68097077e15ec07e816c801317ec00c800921be1e7a004c01b003e06bc0018008803f006c00f80192cee072406d93992c2206ac17b8171069100262fd801b003200cc00485ad034651bc06b80cb02d50026019801f003606d40de81d50bf617b400c88510046007406d879f2732025c1e4816b05d212d405e804900120ab42449085006e02140bd403787ea12241d19084801300643cf80710012130c0534033803e006c0da81d50bf6177c2f6819b003204c4012816b00ae0df409f401b828617ec00c85ed0bbe00743cf80970e2614ac2c9854b28f61dec3bb8779003602640e28033077e0bb407f40258c96035c2958132803f0b2400cc037003e00640c7864b01a60384061823300de1b3c368811b2ed216f402091090219006612f80190fba007c01b8043008e4f243eb87df00b2079c02d81af02d6009405886510372000c29b4059806e007c3eb87df00b2016e0af80e280b31f7402d402582d606bc3ee804700b2068c2ef85cf019500663ee801f006e010c02393c90fbe05e4078801900b200e4012805b035100960f3802480b7057416d80499e2e3c740428f1a808f00743ee87df25b6178c02384bf02aa04c40208351002605ac084826f042e02b2023c799003204ec001806b005210c408c8c610789010e00f81d501c500de00f87dd0fbe02d4aa780370a6214acc588022806f1f7c3eb801f009202d43ee8047006e192c3cc804303aa01640a69433224e00e406480a30286162c000806d091d016602d814c808f063c08e4037803e00dc02380e280af153c0c140478fbe1f5c00f8049016a1f740ea8327029a506c02d8039013e044c247854f028603ec167807719e500de05a801f003a1f5c3ee803700de010c0ea81bd064e0534a0d805b0072054c0568001043a0bfcb94813c8087038c00f4037803a185c25d87df003e1f74071832728364f242a28139007a054c114824b0159007e3ee801f031e192c061804f0006009c325806f01c25da4bd781ff0bc604e40994027832630d200fc7dd008e087c00f8003004d007e3ee801f004f4c0c01b401f8fbe1f743eb804704b203a41a4828d004e007c02b80430072070202bc25901721f5c3ef87dd00ae17bc2319871091e17ea02bcc3118ca020c635401f803e079a013c09b0692009c02b817100f61dd48a681e680af009c01183490276052c02b83ef01ee03f401c819480af067c244840d01060182023c05700261f74b3b80590fbe0d2495281e731da07fc0318067008e067c04190131d39011e3ee83490fbe011a031c7dd1fe2426c02a909100c6622c00140638fba59dc02c83490fbe4a940ff848903ce011e1f780fd008d016687e96770fba1f5c3ef80b50afe0164013c321004e0d3402a8065060901661a4805900b7071c07b40598bda4c0c0a182f704aa0284266805a8093057cb78403d82ca0384bb44033800601240e24027893a0d32005c3ed0f1e1a42003c18f000603440978007031e08cc11e80c10bf60bdc799806301520624966848f096a002cc384007811e00cc38380c1031e000c31a815b047a08cc37080290cbe068402c90a7048a218c434886b04f6031c43688e3258a0ba40948fdd186630bc01e812707ba247c0038117004e17fc0e3869107be5c643d585830ab9009e0a8810b013e009c26281fc8217209433e9103021504be0c7800301a208f41198d9881a303040c7823d0126035417a8dcb02de218c436905d1ad605f40e18dae8117024404580d124f604ba072c64d01ca030c17240f78382000c07e8458802b03dc00a406d80da00520c3c187002904664de8014800300540008118822b00540008114815b02b400a40378002) (ReplayFast.packedGroup 5 0x9d200fc079001900760068019009605cc8484019801a004c02585df003206ec0ac801d0c0641ec1f4808c803b003400d8013003206ec0ac80d7091e0fa41db9086803709d400681630669006607085df0b26437cb7580ed0f3a006a00bd2db02720592009c00d002e012c0b982750fe2166c00c8013003a0cd407e81b108aa127c072862700ea345200ec00d0bb2021c07a85290331004e2478013066900660b985df0bda01dc1c5837d008205fc0dd81911a45005e00685df0f5203740b183350246123a009c00d0fe2176403c84d308c206640c6867b117a24f4240880b07ce1e14a1e83ee801b0674034400b8166131c0374009833a08fc00581850bb201340048a610017002c2ec8275011647e4568814111e605a44518b7b14e9002e02685d91efa23b448f88e923de23ac2c4809d020a05d4005837d0269002e47285892b6a13aa004cf7d11d247bc0824007819e11fc24b809f1c85001600e8005031e00aa002c01d001a0024009800701c200a400282511e3e3c4c3c887950006006c216860b07060c3485480f9287a0c9cc58801908b10016004800d003a004c00280070466038400b80210006007c005819b03aa06f4011837b046e0ffa011c42d0c6a184c16e90a91eaa349c17493e080430024014909505ba0e6a00fc02f0c6a002400c81d5037a05341fa84dd038e180400f809705d260a41e1401f807201143f18153014a12f430940198032071c80d814c803302242cd82c88017008c04482c90ac61162002c013003a0024002800784264cbc8514005802600240068019000a061c00380551e260b7484a400780524232002c009001a004c00b8013000a10840048019020e02540058d5f1bba001c0b88d38801700240098019012a001406a800b0a0237d416e837480170024009800b000a1084b7b90a507c60b7478e4005801200340098021000a421c1ff82dd1e1900160048013000a050c30540058012003400e80130042002c00c802d012608f4055807304da00ec0b7886310d221ac4368879115a238c00f83eb07da012c0a184e104ee0584483800501ce21344298519124a1e44155803e803f05bc431803b047a02e40a184e130e2014c02f8161048a0fe200cc3611fea0b7476b400b801a00840838013001200641908feb1fea3f7467699291dae18c401d81ad29f60b84434886b1cfe22b447181430016108432d8ff302e20bda00cc0210012006400f80168043193400180c3009d007e0838009003e349c65f82dd0715007e0a6809501b2007c0108df51ca6050c1708de280431b040c084cd03c243dc01c82c8803f429478e82e102863a8200cc1070366))) (q (ReplayFast.packedGroup 4 0x2c025848f011a001c13a80410bbe17bc007802502ca06ec1db8c5f083d003e00682e9022a002c025848f02e6025c815400b801a04540038275020601042ef85ef00ba047c0dd85930b7a059400580bf03c9002e0b9811504121314002902a800f05cc13a837d000a031406d8212800717c48158c3d020215ec3268643066100062fd800d0032166c00985df0bda00042c7901b000e00d4007800300221b8400b800b0fe200142638015036607643f280ef037500560e982c4801702e4c38841500be00140054011801a001c0098001001e000c00c859b0022050c952801f266206ea008c00d0026000400380190b36205c03c901b002200d46ed801b1fe20d2412a825901aa133400a401b801a4cc480d80110256003c09681cb03aa1ee43da83d7037605ac3f290730f32093c12d400f801a063c0b380af001e376a003d30300310006009800700fa01fc00c849f0002177c2f6801b000a131a00dc06f0f92188c1bb8132800f001c2478335001a043c0498626800f003402588170002006400e801b09e2030c08886d105ca001a00ec00d00960394003401b801a00642cd85510c4e0cd4049810e8003004c00c9303089e123c40b80008033007400c848f003500660068019003e31ac00e86010026177c2f69331037644a406687a70246) (q (ReplayFast.packedGroup 2 0x2401e800d00f2001481e4009834e000a003c00d02ae010400180090be200e40d28079000a178c2cb8006801300340ab80410006000409083b50bda177c2cd8005282e01e418f800782ca40f2001c00d001200040ba800d022a001c0b9800b011a123c07e804b001e07943e18211000a000a007c00d022a) (ReplayFast.packedGroup 0 0x33a05240ab8041000600040038169024217b42ef859b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36430 : (runProg 6 (evenMask 217) (s36430,get4 s36430 0) p36430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h16 h26 h28 h62 h64 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3150 109),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1093,Z4648,Z1093,Z1093⟩,⟨Z1781,(R (R Z6348 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u80 Z2479 80),Z7098,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3525,Z7828,(R (R Z188 u72 72) u76 76)⟩,⟨Z1168,(R (R Z5262 u15 15) u79 79),Z1168,Z1168⟩,⟨Z1964,Z6725,Z1964,Z1964⟩,⟨Z2640,(R Z7238 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1390,Z5480,Z1390,Z1390⟩,⟨Z2066,Z6851,Z2066,Z2066⟩,⟨(R Z2784 u126 126),(R (R Z7460 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z957,(R (R Z4230 u15 15) u79 79),Z957,Z957⟩,⟨(R u26 Z1530 26),Z5819,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2244 43),Z6969,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),Z7597,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3237,(R Z7742 u28 28),(R u65 Z31 65)⟩,⟨Z1109,(R (R Z5196 u15 15) u79 79),Z1109,Z1109⟩,⟨Z1847,Z6470,Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z7121,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R (R Z7850 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u8 Z1220 8),(R (R Z5280 u15 15) u79 79),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1985,Z6744,Z1985,Z1985⟩,⟨Z2664,(R (R Z7291 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3830,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1412,(R Z5547 u87 87),Z1412,Z1412⟩,⟨(R Z2099 u72 72),Z6878,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2821,Z7489,Z2821,Z2821⟩⟩,⟨⟨Z993,Z4270,Z993,Z993⟩,⟨Z1583,Z5984,Z1583,Z1583⟩,⟨(R u45 Z2298 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u90 90),(R (R Z7622 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R (R (R Z7768 u28 28) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1133,(R (R Z5214 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1875,(R Z6556 u28 28),Z1875,Z1875⟩,⟨(R u49 Z2532 49),Z7159,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3677,Z300,Z300⟩,⟨Z1293,(R (R Z5299 u15 15) u79 79),Z1293,Z1293⟩,⟨Z2021,Z6793,Z2021,Z2021⟩,⟨Z2680,Z7421,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z705 78),Z3875,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1487,Z5714,Z1487,Z1487⟩,⟨Z2196,(R Z6907 u28 28),Z2196,Z2196⟩,⟨Z2852,Z7533,Z2852,Z2852⟩⟩,⟨⟨Z1022,Z4484,Z1022,Z1022⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6066,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2322 109),Z7012,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7651 u28 28) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R (R Z7793 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1152,(R (R (R Z5232 u15 15) u79 79) u87 87),Z1152,Z1152⟩,⟨(R u45 Z1892 45),(R (R Z6672 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z7197,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3733,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1327 26),Z5366,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2050,Z6821,Z2050,Z2050⟩,⟨Z2734,Z7440,Z2734,Z2734⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4205 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1507,Z5770,Z1507,Z1507⟩,⟨(R u107 Z2227 107),Z6946,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,Z7572,Z2882,Z2882⟩⟩,⟨⟨Z1038,Z4570,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6132 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z7044,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3098,Z7674,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3176 62),(R (R Z7704 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1097,Z4684,Z1097,Z1097⟩,⟨(R u43 Z1792 43),Z6404,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2495 49),Z7104,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3569,Z7833,(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1204 8),(R (R Z5267 u15 15) u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1969,Z6729,Z1969,Z1969⟩,⟨Z2648,(R (R Z7247 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z3810,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1394,Z5493,Z1394,Z1394⟩,⟨Z2076,Z6856,Z2076,Z2076⟩,⟨Z2795,Z7469,Z2795,Z2795⟩⟩,⟨⟨Z970,(R (R Z4235 u15 15) u79 79),Z970,Z970⟩,⟨Z1547,Z5828,Z1547,Z1547⟩,⟨(R u43 Z2248 43),Z6973,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2949,Z7601,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3258 u128 128),(R Z7754 u28 28),(R u1 Z36 1)⟩,⟨Z1113,(R (R Z5200 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1853,Z6478,Z1853,Z1853⟩,⟨(R u113 Z2520 113),(R Z7131 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3633,Z244,Z244⟩,⟨Z1240,(R (R Z5285 u15 15) u79 79),Z1240,Z1240⟩,⟨Z1989,Z6753,Z1989,Z1989⟩,⟨Z2668,Z7400,Z2668,Z2668⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3854,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1457,(R Z5563 u87 87),Z1457,Z1457⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6888,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2835 u87 87),Z7504,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z1001,Z4340,Z1001,Z1001⟩,⟨Z1599,Z6014,Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R Z6997 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R (R Z7629 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,Z7777,(R u65 Z68 65)⟩,⟨Z1137,(R (R Z5218 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1879,Z6588,Z1879,Z1879⟩,⟨(R u113 Z2552 113),Z7164,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3683,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1302 u90 90),(R (R Z5304 u15 15) u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2028,Z6798,Z2028,Z2028⟩,⟨(R u49 Z2694 49),Z7425,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3879,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1491,Z5738,Z1491,Z1491⟩,⟨Z2202,Z6932,Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R (R Z7538 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z1026,Z4514,Z1026,Z1026⟩,⟨Z1652,Z6074,Z1652,Z1652⟩,⟨(R u109 Z2326 109),Z7020,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,Z7655,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7798,(R u65 Z126 65)⟩,⟨Z1156,(R (R Z5249 u15 15) u79 79),Z1156,Z1156⟩,⟨(R u109 Z1925 109),Z6694,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3759,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨Z2054,Z6825,Z2054,Z2054⟩,⟨(R u62 Z2754 62),(R Z7445 u28 28),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4210 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1514,Z5776,Z1514,Z1514⟩,⟨(R u107 Z2232 107),Z6954,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2889,Z7576,Z2889,Z2889⟩⟩,⟨⟨Z1042,Z4589,Z1042,Z1042⟩,⟨Z1742,Z6198,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7071,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3102,Z7679,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u62 Z3182 62) u64 64),Z7724,(R u65 Z23 65)⟩,⟨Z1101,Z4698,Z1101,Z1101⟩,⟨(R u107 Z1819 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),Z7110,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3589,(R (R Z7839 u64 64) u128 128),(R u1 Z199 1)⟩,⟨Z1210,(R (R Z5271 u15 15) u79 79),Z1210,Z1210⟩,⟨Z1975,Z6734,Z1975,Z1975⟩,⟨Z2652,(R Z7253 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3817,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1399,Z5503,Z1399,Z1399⟩,⟨Z2081,Z6867,Z2081,Z2081⟩,⟨Z2807,Z7475,Z2807,Z2807⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4239 u15 15) u79 79),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5851,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6977,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7608,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,(R (R (R Z7758 u28 28) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1124,(R (R Z5204 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1862,(R (R Z6490 u64 64) u128 128),Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z7138,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3642,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5289 u15 15) u79 79),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z1993,Z6780,Z1993,Z1993⟩,⟨Z2672,Z7411,Z2672,Z2672⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3861,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5657,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6893,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2839 u87 87),Z7510,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z1010 u28 28),(R Z4382 u87 87),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R (R Z1619 u79 79) u87 87),Z6042,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2313 109),Z7001,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3016 43),Z7638,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z87,Z3397,Z7783,Z87⟩,⟨Z1143,(R (R (R Z5224 u15 15) u79 79) u87 87),Z1143,Z1143⟩,⟨Z1883,(R (R Z6599 u64 64) u128 128),Z1883,Z1883⟩,⟨(R u113 Z2556 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3707,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1313 26),(R (R Z5311 u15 15) u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2038,Z6809,Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z7430,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z716 78),Z3883,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1496,Z5754,Z1496,Z1496⟩,⟨(R u43 Z2212 43),(R Z6936 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,(R (R Z7560 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z1030,Z4534,Z1030,Z1030⟩,⟨(R u80 Z1659 80),(R (R Z6098 u64 64) u128 128),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2331 45),Z7024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3501,(R (R Z7811 u64 64) u128 128),Z139⟩,⟨Z1160,(R (R Z5253 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1939,(R (R Z6708 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u113 Z2613 113),(R Z7217 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R Z1381 u28 28),Z5389,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u8 Z2058 8),Z6834,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2770,(R Z7451 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z921,(R (R Z4217 u15 15) u79 79),Z921,Z921⟩,⟨Z1518,Z5789,Z1518,Z1518⟩,⟨(R u107 Z2236 107),(R Z6961 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,Z7584,Z2893,Z2893⟩⟩,⟨⟨Z1064,Z4604,Z1064,Z1064⟩,⟨Z1768,Z6304,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7078,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7684 u64 64) u128 128),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),(R Z7737 u28 28),(R u65 Z27 65)⟩,⟨Z1105,Z4720,Z1105,Z1105⟩,⟨Z1833,Z6460,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z7114,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3614,Z7844,(R u65 Z225 65)⟩,⟨Z1216,(R (R Z5276 u15 15) u79 79),Z1216,Z1216⟩,⟨Z1981,Z6739,Z1981,Z1981⟩,⟨Z2660,(R (R Z7264 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z554 107),Z3826,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R Z5538 u87 87),Z1408,Z1408⟩,⟨Z2089,Z6874,Z2089,Z2089⟩,⟨Z2815,Z7484,Z2815,Z2815⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4250 u15 15) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1576,Z5954,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2986,Z7614,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z5210 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1869,Z6518,Z1869,Z1869⟩,⟨(R u49 Z2528 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3656,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1254,(R (R Z5294 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2006,Z6786,Z2006,Z2006⟩,⟨Z2676,Z7415,Z2676,Z2676⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3866,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1467,Z5669,Z1467,Z1467⟩,⟨Z2177,(R (R Z6900 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2844,(R Z7522 u28 28),Z2844,Z2844⟩⟩,⟨⟨Z1018,(R Z4404 u87 87),Z1018,Z1018⟩,⟨(R (R Z1624 u79 79) u87 87),Z6056,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u109 Z2317 109),Z7005,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3033 107),(R Z7647 u28 28),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,Z7788,(R u1 Z100 1)⟩,⟨Z1147,(R (R (R Z5228 u15 15) u79 79) u87 87),Z1147,Z1147⟩,⟨Z1887,Z6638,Z1887,Z1887⟩,⟨Z2575,Z7190,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z359 8),Z3713,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1317 26),(R Z5332 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2046,Z6813,Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R Z7434 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4194 u15 15) u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1503,Z5765,Z1503,Z1503⟩,⟨(R u43 Z2223 43),Z6940,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,(R Z7568 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z1034,Z4556,Z1034,Z1034⟩,⟨(R u80 Z1668 80),Z6124,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7032,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3087,Z7668,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3517,Z7821,(R u8 Z160 8)⟩,⟨Z1164,(R (R Z5258 u15 15) u79 79),Z1164,Z1164⟩,⟨Z1955,(R Z6721 u28 28),Z1955,Z1955⟩,⟨Z2626,(R Z7228 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1385 u28 28),(R Z5420 u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u8 Z2062 8),(R Z6845 u28 28),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2779,Z7456,Z2779,Z2779⟩⟩,⟨⟨Z932,(R (R Z4222 u15 15) u79 79),Z932,Z932⟩,⟨(R u62 Z1523 62),Z5801,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2240 107),Z6965,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R Z7591 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1077,Z4630,Z1077,Z1077⟩,⟨Z1774,Z6316,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z7089,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3121 45),(R Z7691 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3151 109),Z7697,(R u1 Z4 1)⟩,⟨(R Z1094 u87 87),Z4674,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1782,(R Z6364 u28 28),Z1782,Z1782⟩,⟨(R Z2482 u128 128),Z7101,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3545,(R (R Z7829 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1201,(R (R Z5263 u15 15) u79 79),Z1201,Z1201⟩,⟨Z1965,Z6726,Z1965,Z1965⟩,⟨Z2645,Z7239,Z2645,Z2645⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z3795,(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R u8 Z2067 8),Z6852,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2785 u126 126),Z7464,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z958,(R (R Z4232 u15 15) u79 79),Z958,Z958⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5820,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u43 Z2245 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2942,Z7598,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3250,(R Z7746 u28 28),(R u65 Z32 65)⟩,⟨Z1110,(R (R Z5197 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1849,Z6472,Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z7123,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,(R (R Z7851 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u8 Z1221 8),(R (R Z5281 u15 15) u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1986,Z6745,Z1986,Z1986⟩,⟨Z2665,(R (R Z7292 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3831,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1444,(R Z5550 u87 87),Z1444,Z1444⟩,⟨(R Z2100 u72 72),(R (R Z6880 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2827,Z7490,Z2827,Z2827⟩⟩,⟨⟨Z995,Z4280,Z995,Z995⟩,⟨Z1585,Z5986,Z1585,Z1585⟩,⟨(R u45 Z2299 45),(R Z6992 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7623,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,Z7772,(R u65 Z65 65)⟩,⟨Z1134,(R (R Z5215 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1876,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2549 113),Z7160,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3679,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1296,(R (R Z5300 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2023,Z6794,Z2023,Z2023⟩,⟨Z2681,(R (R Z7422 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3876,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1488,Z5716,Z1488,Z1488⟩,⟨Z2197,Z6908,Z2197,Z2197⟩,⟨Z2853,Z7534,Z2853,Z2853⟩⟩,⟨⟨Z1023,Z4492,Z1023,Z1023⟩,⟨(R (R Z1649 u16 16) u64 64),Z6068,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3044 107),Z7652,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R (R Z7795 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1153,(R (R (R Z5234 u15 15) u79 79) u87 87),Z1153,Z1153⟩,⟨(R u45 Z1899 45),Z6674,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2590 49),Z7198,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3739,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5373,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨Z2051,Z6822,Z2051,Z2051⟩,⟨(R u62 Z2748 62),Z7442,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4206 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1509,Z5773,Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z6947,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,Z7573,Z2885,Z2885⟩⟩,⟨⟨Z1039,Z4572,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6134,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3099 u128 128),Z7675,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u62 Z3179 62) u64 64),(R (R Z7711 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1098,Z4690,Z1098,Z1098⟩,⟨Z1807,Z6414,Z1807,Z1807⟩,⟨(R u49 Z2505 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3572,Z7834,(R (R Z193 u72 72) u76 76)⟩,⟨Z1206,(R (R Z5268 u15 15) u79 79),Z1206,Z1206⟩,⟨Z1970,(R (R Z6730 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2649,(R Z7248 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z3811,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1395,Z5494,Z1395,Z1395⟩,⟨Z2077,Z6858,Z2077,Z2077⟩,⟨Z2796,Z7472,Z2796,Z2796⟩⟩,⟨⟨Z971,(R (R Z4236 u15 15) u79 79),Z971,Z971⟩,⟨(R u78 Z1548 78),Z5832,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6974,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u26 Z2950 26),Z7602,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3260 u128 128),(R Z7755 u28 28),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z5201 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1856,Z6480,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R Z7134 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3635,Z247,Z247⟩,⟨Z1242,(R (R Z5286 u15 15) u79 79),Z1242,Z1242⟩,⟨Z1990,Z6755,Z1990,Z1990⟩,⟨Z2669,(R Z7401 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z618,Z3858,Z618,Z618⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5567 u87 87),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6889,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),Z7507,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z1002,Z4356,Z1002,Z1002⟩,⟨Z1602,(R (R Z6026 u64 64) u128 128),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z6998 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3009 43),(R (R Z7632 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z7780,(R u65 Z69 65)⟩,⟨Z1139,(R (R Z5219 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1880,Z6590,Z1880,Z1880⟩,⟨(R u113 Z2553 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3684,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R Z1304 u90 90),(R (R Z5306 u15 15) u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2029,Z6801,Z2029,Z2029⟩,⟨(R u49 Z2700 49),Z7426,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3880,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1493,Z5743,Z1493,Z1493⟩,⟨Z2203,Z6933,Z2203,Z2203⟩,⟨(R Z2864 u64 64),(R (R Z7551 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z1027,Z4520,Z1027,Z1027⟩,⟨(R u80 Z1654 80),Z6082,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 Z2327 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),Z7656,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R (R Z7802 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1157,(R (R Z5250 u15 15) u79 79),Z1157,Z1157⟩,⟨(R u109 Z1930 109),(R (R Z6698 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),Z7204,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3760,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1371,Z5382,Z1371,Z1371⟩,⟨Z2055,Z6826,Z2055,Z2055⟩,⟨Z2757,(R Z7447 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z883,(R (R Z4212 u15 15) u79 79),Z883,Z883⟩,⟨Z1515,Z5778,Z1515,Z1515⟩,⟨(R u107 Z2233 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2890 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z1045,Z4592,Z1045,Z1045⟩,⟨Z1754,Z6218,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7073,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3103 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z3183 62),(R (R Z7726 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1102,Z4700,Z1102,Z1102⟩,⟨(R u107 Z1827 107),(R Z6454 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),Z7111,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R (R Z7841 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u8 Z1211 8),(R (R Z5272 u15 15) u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1976,Z6735,Z1976,Z1976⟩,⟨Z2653,(R Z7255 u28 28),Z2653,Z2653⟩⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨Z1403,Z5505,Z1403,Z1403⟩,⟨Z2083,(R (R Z6868 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2808,(R (R Z7478 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4240 u15 15) u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1572,Z5854,Z1572,Z1572⟩,⟨(R u107 Z2269 107),Z6978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u26 Z2962 26),(R (R Z7611 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,(R Z7759 u28 28),(R u1 Z41 1)⟩,⟨Z1125,(R (R Z5205 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1864,(R (R Z6491 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z7139,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3652,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5291 u15 15) u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1994,Z6781,Z1994,Z1994⟩,⟨Z2673,Z7412,Z2673,Z2673⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3862,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1464 u76 76),Z5658,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2155,Z6895,Z2155,Z2155⟩,⟨Z2840,(R (R Z7511 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z1014 u28 28),(R Z4384 u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1621 u79 79),Z6044,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u109 Z2314 109),Z7002,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3018 43),Z7639,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z7784,Z88⟩,⟨Z1144,(R (R (R Z5225 u15 15) u79 79) u87 87),Z1144,Z1144⟩,⟨Z1884,(R (R Z6600 u64 64) u128 128),Z1884,Z1884⟩,⟨(R u113 Z2557 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1314 26),(R Z5329 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2041,Z6810,Z2041,Z2041⟩,⟨(R u113 Z2714 113),Z7431,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z717 78),Z3884,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1497,Z5757,Z1497,Z1497⟩,⟨(R u43 Z2213 43),Z6937,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,Z7561,Z2869,Z2869⟩⟩,⟨⟨Z1031,Z4538,Z1031,Z1031⟩,⟨Z1662,(R (R Z6100 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7026 u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7663,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3506,(R (R Z7814 u64 64) u128 128),Z141⟩,⟨Z1161,(R (R Z5254 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1943,Z6713,Z1943,Z1943⟩,⟨(R u113 Z2614 113),Z7218,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1382 u28 28),Z5393,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u8 Z2059 8),(R (R Z6838 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2772,(R (R (R Z7452 u28 28) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z922,(R (R Z4218 u15 15) u79 79),Z922,Z922⟩,⟨Z1519,Z5791,Z1519,Z1519⟩,⟨(R u107 Z2237 107),Z6962,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2902 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1065,Z4608,Z1065,Z1065⟩,⟨Z1770,(R Z6310 u28 28),Z1770,Z1770⟩,⟨Z2435,Z7079,Z2435,Z2435⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7686 u64 64) u128 128),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R Z7738 u28 28),(R u65 Z28 65)⟩,⟨Z1106,Z4728,Z1106,Z1106⟩,⟨Z1837,Z6462,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z7115,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R (R Z7845 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u8 Z1217 8),(R (R Z5277 u15 15) u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1982,Z6740,Z1982,Z1982⟩,⟨Z2661,(R (R Z7271 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u107 Z558 107),Z3827,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,(R Z5543 u87 87),Z1409,Z1409⟩,⟨Z2092,Z6875,Z2092,Z2092⟩,⟨Z2816,(R (R Z7485 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z989,(R (R Z4252 u15 15) u79 79),Z989,Z989⟩,⟨Z1577,Z5956,Z1577,Z1577⟩,⟨(R u107 Z2274 107),(R Z6982 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2993 u126 126),(R (R Z7617 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R Z7764 u28 28),(R u1 Z45 1)⟩,⟨Z1130,(R (R Z5211 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1870,(R Z6534 u28 28),Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z7152,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3658,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u26 Z1255 26),(R (R Z5295 u15 15) u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,⟨Z2677,Z7417,Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3868,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1468,Z5671,Z1468,Z1468⟩,⟨Z2178,Z6902,Z2178,Z2178⟩,⟨Z2846,(R Z7525 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z1019,(R Z4408 u87 87),Z1019,Z1019⟩,⟨Z1625,Z6058,Z1625,Z1625⟩,⟨(R u109 Z2319 109),Z7006,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3035 107),(R Z7648 u28 28),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3436,(R (R Z7790 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1149,(R (R (R Z5229 u15 15) u79 79) u87 87),Z1149,Z1149⟩,⟨Z1888,(R (R Z6650 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z7191,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3716,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1324 26),(R Z5336 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2047,(R (R Z6817 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u113 Z2725 113),Z7435,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4196 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1504,Z5767,Z1504,Z1504⟩,⟨(R u43 Z2224 43),Z6942,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2876,Z7569,Z2876,Z2876⟩⟩,⟨⟨Z1035,Z4560,Z1035,Z1035⟩,⟨(R Z1673 u128 128),Z6126,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u109 Z2356 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,Z7669,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3519,(R (R Z7822 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1165,(R (R Z5259 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1956,Z6722,Z1956,Z1956⟩,⟨Z2628,Z7229,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,(R Z5423 u87 87),Z1387,Z1387⟩,⟨Z2063,(R (R (R Z6847 u28 28) u64 64) u128 128),Z2063,Z2063⟩,⟨(R Z2781 u126 126),Z7457,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4224 u15 15) u79 79),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1524 26),Z5802,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2241 107),Z6966,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z7593 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z1089 u87 87),Z4632,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1778,Z6334,Z1778,Z1778⟩,⟨(R (R Z2460 u16 16) u64 64),Z7090,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7693 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3153 u126 126),Z7702,(R u1 Z8 1)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨Z1784,Z6366,Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z7102,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3551,(R (R Z7831 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1202,(R (R Z5264 u15 15) u79 79),Z1202,Z1202⟩,⟨Z1966,Z6727,Z1966,Z1966⟩,⟨Z2646,Z7245,Z2646,Z2646⟩⟩,⟨⟨(R u12 Z463 12),Z3799,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1392,Z5484,Z1392,Z1392⟩,⟨(R u8 Z2068 8),Z6853,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2786 u126 126),(R (R Z7467 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z959,(R (R Z4233 u15 15) u79 79),Z959,Z959⟩,⟨(R u62 Z1534 62),Z5825,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6971,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2946,Z7599,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3252,(R (R (R Z7747 u28 28) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1111,(R (R Z5198 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1850,Z6474,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R (R Z7852 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1223,(R (R Z5282 u15 15) u79 79),Z1223,Z1223⟩,⟨Z1987,(R (R Z6747 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2666,Z7398,Z2666,Z2666⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z3832,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1446,(R Z5556 u87 87),Z1446,Z1446⟩,⟨(R Z2101 u72 72),(R (R Z6882 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2830,Z7501,Z2830,Z2830⟩⟩,⟨⟨Z996,Z4294,Z996,Z996⟩,⟨Z1587,Z5994,Z1587,Z1587⟩,⟨(R u45 Z2300 45),(R Z6993 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z7626 u64 64) u128 128),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R (R Z7775 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1135,(R (R Z5216 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1877,Z6578,Z1877,Z1877⟩,⟨(R u113 Z2550 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3680,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1299,(R (R Z5302 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2025,(R Z6796 u28 28),Z2025,Z2025⟩,⟨(R u49 Z2682 49),Z7423,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3877,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1489,Z5719,Z1489,Z1489⟩,⟨Z2200,Z6913,Z2200,Z2200⟩,⟨Z2856,Z7535,Z2856,Z2856⟩⟩,⟨⟨Z1024,Z4494,Z1024,Z1024⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6070,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2324 109),Z7016,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3045 107),Z7653,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R (R Z7796 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z5247 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u109 Z1918 109),(R (R Z6686 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2591 49),Z7199,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3756,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5374,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2052,Z6823,Z2052,Z2052⟩,⟨(R u62 Z2749 62),(R (R Z7443 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4207 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1510,Z5774,Z1510,Z1510⟩,⟨(R u107 Z2229 107),Z6950,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2887 u128 128),Z7574,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z1040,Z4576,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6148,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7069,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3100 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 Z3180 62) u64 64),Z7716,(R u65 Z21 65)⟩,⟨Z1099,Z4692,Z1099,Z1099⟩,⟨(R u107 Z1815 107),Z6416,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z7108 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3574,(R (R Z7836 u64 64) u128 128),Z194⟩,⟨(R u8 Z1207 8),(R (R Z5269 u15 15) u79 79),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1972,Z6731,Z1972,Z1972⟩,⟨Z2650,(R Z7249 u28 28),Z2650,Z2650⟩⟩,⟨⟨(R u78 Z492 78),Z3813,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1397,Z5496,Z1397,Z1397⟩,⟨Z2078,(R (R Z6862 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2797,(R (R Z7473 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z972,(R (R Z4237 u15 15) u79 79),Z972,Z972⟩,⟨(R u78 Z1553 78),Z5836,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2250 43),Z6975,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2956 26),Z7603,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3261 u128 128),(R Z7756 u28 28),(R u1 Z38 1)⟩,⟨Z1115,(R (R Z5202 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1858,Z6484,Z1858,Z1858⟩,⟨Z2522,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z251 8),Z3639,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1245,(R (R Z5287 u15 15) u79 79),Z1245,Z1245⟩,⟨Z1991,(R (R Z6763 u64 64) u128 128),Z1991,Z1991⟩,⟨Z2670,Z7406,Z2670,Z2670⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),Z3859,(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R Z1461 u90 90),(R Z5573 u87 87),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6891 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2837 u87 87),Z7508,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z1005,(R Z4374 u87 87),Z1005,Z1005⟩,⟨Z1605,(R (R Z6028 u64 64) u128 128),Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R Z6999 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R Z7633 u28 28),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R (R Z7781 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1140,(R (R Z5221 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1881,(R (R Z6597 u64 64) u128 128),Z1881,Z1881⟩,⟨(R u113 Z2554 113),Z7167,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3686,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1305 u90 90),(R (R Z5307 u15 15) u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2032,(R (R Z6805 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z7428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3881,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1494,Z5751,Z1494,Z1494⟩,⟨Z2204,Z6934,Z2204,Z2204⟩,⟨(R Z2865 u64 64),(R (R Z7556 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z1028,Z4524,Z1028,Z1028⟩,⟨Z1656,Z6088,Z1656,Z1656⟩,⟨(R u109 Z2328 109),Z7022,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7657,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7803,(R u65 Z128 65)⟩,⟨Z1158,(R (R Z5251 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u109 Z1931 109),(R (R Z6700 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3761,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1374,Z5384,Z1374,Z1374⟩,⟨(R u8 Z2056 8),(R (R Z6828 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2763,(R Z7449 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4214 u15 15) u79 79),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1516,Z5782,Z1516,Z1516⟩,⟨(R u107 Z2234 107),Z6959,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2891 u128 128),(R Z7578 u28 28),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1046,Z4600,Z1046,Z1046⟩,⟨Z1755,Z6300,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7075,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3104 u128 128),Z7682,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u62 Z3184 62) u64 64),(R (R Z7732 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1103,Z4706,Z1103,Z1103⟩,⟨(R u107 Z1828 107),(R Z6456 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),Z7112,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3593,(R (R Z7842 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u8 Z1213 8),(R (R Z5273 u15 15) u79 79),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1979,Z6736,Z1979,Z1979⟩,⟨Z2654,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3821,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1404,Z5507,Z1404,Z1404⟩,⟨Z2086,Z6870,Z2086,Z2086⟩,⟨Z2809,Z7479,Z2809,Z2809⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4242 u15 15) u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1573,Z5857,Z1573,Z1573⟩,⟨(R u107 Z2270 107),Z6979,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7612,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R Z7760 u28 28),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z5207 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1866,(R (R Z6492 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z7141,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3653,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5292 u15 15) u79 79),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z1995,Z6782,Z1995,Z1995⟩,⟨Z2674,(R Z7413 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u109 Z663 109),Z3863,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5664,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2175,Z6896,Z2175,Z2175⟩,⟨Z2841,Z7513,Z2841,Z2841⟩⟩,⟨⟨Z1016,(R Z4400 u87 87),Z1016,Z1016⟩,⟨(R (R Z1622 u79 79) u87 87),Z6046,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u109 Z2315 109),Z7003,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3028 107),(R Z7643 u28 28),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R (R Z7786 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1145,(R (R (R Z5226 u15 15) u79 79) u87 87),Z1145,Z1145⟩,⟨Z1885,(R (R Z6625 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2558 113),Z7188,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3710,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1315 26),(R Z5330 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2043,Z6811,Z2043,Z2043⟩,⟨(R u113 Z2718 113),Z7432,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z722 78),Z3885,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1498,Z5763,Z1498,Z1498⟩,⟨(R u43 Z2214 43),Z6938,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R (R Z7566 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z1032,Z4540,Z1032,Z1032⟩,⟨(R u80 Z1663 80),Z6110,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u45 Z2334 45),Z7027,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3080,(R (R Z7666 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3510,(R (R Z7816 u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1162,(R (R Z5255 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1950,Z6718,Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z7223,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3765,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1383 u28 28),Z5396,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2060,(R Z6840 u28 28),Z2060,Z2060⟩,⟨Z2773,Z7453,Z2773,Z2773⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4219 u15 15) u79 79),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1520 26),Z5792,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2238 107),Z6963,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2916,(R Z7588 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z1067,Z4612,Z1067,Z1067⟩,⟨Z1771,(R Z6312 u28 28),Z1771,Z1771⟩,⟨(R Z2456 u64 64),(R (R Z7081 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7687 u64 64) u128 128),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R Z7739 u28 28),(R u65 Z29 65)⟩,⟨Z1107,(R (R Z5193 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1840,Z6464,Z1840,Z1840⟩,⟨(R u113 Z2514 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R (R Z7847 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u8 Z1218 8),(R (R Z5278 u15 15) u79 79),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1983,Z6742,Z1983,Z1983⟩,⟨Z2662,(R (R Z7286 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3828,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1410,(R Z5544 u87 87),Z1410,Z1410⟩,⟨(R Z2097 u72 72),Z6876,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2818,(R (R Z7487 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z990,(R Z4258 u87 87),Z990,Z990⟩,⟨Z1579,Z5970,Z1579,Z1579⟩,⟨(R u107 Z2276 107),Z6983,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7618,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,(R (R (R Z7765 u28 28) u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1131,(R (R Z5212 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1873,(R Z6546 u28 28),Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3671,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z1258 26),(R (R Z5297 u15 15) u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2018,Z6789,Z2018,Z2018⟩,⟨Z2678,Z7418,Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3873,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1471,Z5697,Z1471,Z1471⟩,⟨Z2193,Z6904,Z2193,Z2193⟩,⟨Z2847,(R Z7526 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z1020,(R Z4412 u87 87),Z1020,Z1020⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6062 u28 28),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2320 109),Z7007,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),(R Z7649 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z7791,(R u1 Z104 1)⟩,⟨Z1150,(R (R (R Z5230 u15 15) u79 79) u87 87),Z1150,Z1150⟩,⟨Z1889,(R (R Z6652 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u49 Z2577 49),(R Z7192 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3719,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1325 26),Z5364,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2048,(R Z6819 u28 28),Z2048,Z2048⟩,⟨(R u113 Z2726 113),Z7437,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4198 u15 15) u79 79) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1505,Z5768,Z1505,Z1505⟩,⟨(R u43 Z2225 43),Z6944,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2878,Z7570,Z2878,Z2878⟩⟩,⟨⟨Z1036,Z4567,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6129 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,(R (R Z7672 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z177,Z3521,Z7823,Z177⟩,⟨Z1166,(R (R Z5260 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1959,Z6723,Z1959,Z1959⟩,⟨Z2633,Z7234,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z449 65),Z3774,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5463,Z1388,Z1388⟩,⟨(R u8 Z2064 8),Z6849,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2782 u126 126),Z7458,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4228 u15 15) u79 79),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5804,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2242,Z6967,Z2242,Z2242⟩,⟨(R u113 Z2930 113),(R Z7595 u28 28),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z1090 u87 87),Z4636,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1779,Z6336,Z1779,Z1779⟩,⟨(R u80 Z2474 80),Z7091,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u109 Z3145 109),(R Z7694 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z3163 62),Z7703,(R u1 Z18 1)⟩,⟨Z1096,Z4680,Z1096,Z1096⟩,⟨(R u43 Z1789 43),Z6386,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z7103,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3564,(R (R Z7832 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1203,(R (R Z5265 u15 15) u79 79),Z1203,Z1203⟩,⟨Z1967,Z6728,Z1967,Z1967⟩,⟨Z2647,Z7246,Z2647,Z2647⟩⟩,⟨⟨(R u26 Z469 26),Z3800,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1393,Z5491,Z1393,Z1393⟩,⟨(R u8 Z2069 8),(R (R Z6855 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2787,Z7468,Z2787,Z2787⟩⟩,⟨⟨Z960,(R (R Z4234 u15 15) u79 79),Z960,Z960⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5827,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u43 Z2247 43),(R Z6972 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 Z2947 62),Z7600,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩⟩,⟨⟨⟨Z35,Z3255,(R (R (R Z7753 u28 28) u64 64) u128 128),Z35⟩,⟨Z1112,(R (R Z5199 u15 15) u79 79),Z1112,Z1112⟩,⟨Z1851,Z6476,Z1851,Z1851⟩,⟨(R u113 Z2519 113),(R Z7128 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1238,(R (R Z5284 u15 15) u79 79),Z1238,Z1238⟩,⟨Z1988,Z6749,Z1988,Z1988⟩,⟨Z2667,Z7399,Z2667,Z2667⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3833,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1448,(R Z5559 u87 87),Z1448,Z1448⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6883 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R Z7502 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z999,Z4300,Z999,Z999⟩,⟨Z1590,Z6008,Z1590,Z1590⟩,⟨(R u45 Z2301 45),(R Z6995 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,Z7776,(R u65 Z67 65)⟩,⟨Z1136,(R (R Z5217 u15 15) u79 79),Z1136,Z1136⟩,⟨Z1878,Z6586,Z1878,Z1878⟩,⟨(R u113 Z2551 113),Z7163,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3682,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1301 u90 90),(R (R Z5303 u15 15) u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2026,Z6797,Z2026,Z2026⟩,⟨(R u49 Z2688 49),(R Z7424 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3878,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1490,Z5728,Z1490,Z1490⟩,⟨Z2201,(R (R Z6916 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2859,Z7536,Z2859,Z2859⟩⟩,⟨⟨Z1025,Z4502,Z1025,Z1025⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6072,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z7018,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z7654,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,Z7797,(R u65 Z125 65)⟩,⟨Z1155,(R (R Z5248 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u109 Z1924 109),(R (R Z6688 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),Z7200,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3758,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5376,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u8 Z2053 8),Z6824,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2750,(R Z7444 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4208 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1513,Z5775,Z1513,Z1513⟩,⟨(R u107 Z2230 107),Z6953,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2888 u128 128),Z7575,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z1041,Z4580,Z1041,Z1041⟩,⟨Z1731,(R (R Z6166 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7070,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3101 u128 128),Z7678,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 Z3181 62) u64 64),(R (R Z7722 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1100,Z4696,Z1100,Z1100⟩,⟨(R u107 Z1818 107),(R (R Z6446 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),Z7109,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,Z7837,(R u1 Z195 1)⟩,⟨(R u8 Z1209 8),(R (R Z5270 u15 15) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1973,Z6733,Z1973,Z1973⟩,⟨Z2651,(R Z7251 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z503 78),Z3816,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1398,Z5498,Z1398,Z1398⟩,⟨Z2080,Z6865,Z2080,Z2080⟩,⟨Z2802,Z7474,Z2802,Z2802⟩⟩,⟨⟨Z982,(R (R Z4238 u15 15) u79 79),Z982,Z982⟩,⟨(R u78 Z1559 78),Z5838,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6976,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u62 Z2958 62),(R (R Z7604 u64 64) u128 128),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3262 u128 128),(R Z7757 u28 28),(R u1 Z39 1)⟩,⟨Z1122,(R (R Z5203 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1859,(R (R Z6489 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z7137,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3641,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5288 u15 15) u79 79),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z1992,Z6779,Z1992,Z1992⟩,⟨Z2671,(R (R Z7410 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3860,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5574 u87 87),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6892,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2838 u87 87),Z7509,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z1008,(R Z4378 u87 87),Z1008,Z1008⟩,⟨Z1611,Z6034,Z1611,Z1611⟩,⟨(R u45 Z2312 45),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3015 43),Z7635,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z7782,(R u65 Z71 65)⟩,⟨Z1142,(R (R (R Z5223 u15 15) u79 79) u87 87),Z1142,Z1142⟩,⟨Z1882,(R (R Z6598 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2555 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3688,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1312 26),(R (R Z5309 u15 15) u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2035,Z6806,Z2035,Z2035⟩,⟨(R u113 Z2712 113),Z7429,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z714 78),Z3882,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1495,Z5753,Z1495,Z1495⟩,⟨Z2206,Z6935,Z2206,Z2206⟩,⟨(R Z2866 u64 64),Z7557,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z1029,Z4532,Z1029,Z1029⟩,⟨(R u80 Z1657 80),Z6094,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 Z2330 45),Z7023,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7658,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R (R Z7807 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1159,(R (R Z5252 u15 15) u79 79),Z1159,Z1159⟩,⟨(R u109 Z1936 109),(R (R Z6706 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2612 113),Z7215,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3762,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1377,Z5386,Z1377,Z1377⟩,⟨Z2057,Z6830,Z2057,Z2057⟩,⟨Z2764,(R Z7450 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z906,(R (R Z4216 u15 15) u79 79),Z906,Z906⟩,⟨Z1517,Z5783,Z1517,Z1517⟩,⟨(R u107 Z2235 107),Z6960,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2892 u128 128),Z7580,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z1063,Z4602,Z1063,Z1063⟩,⟨Z1756,Z6302,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7077,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,Z7683,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R Z7735 u28 28),(R u65 Z26 65)⟩,⟨Z1104,Z4712,Z1104,Z1104⟩,⟨(R u107 Z1830 107),Z6458,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),Z7113,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,Z7843,(R u65 Z221 65)⟩,⟨(R u8 Z1215 8),(R (R Z5274 u15 15) u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1980,Z6737,Z1980,Z1980⟩,⟨Z2659,Z7263,Z2659,Z2659⟩⟩,⟨⟨(R u43 Z528 43),Z3825,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1407,(R Z5537 u87 87),Z1407,Z1407⟩,⟨Z2087,(R (R Z6873 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2810,(R (R Z7482 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨Z986,(R (R Z4244 u15 15) u79 79),Z986,Z986⟩,⟨Z1574,Z5870,Z1574,Z1574⟩,⟨(R u107 Z2271 107),Z6980,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,Z7613,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3322,(R (R (R Z7762 u28 28) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1127,(R (R (R Z5208 u15 15) u79 79) u87 87),Z1127,Z1127⟩,⟨Z1867,Z6498,Z1867,Z1867⟩,⟨(R u49 Z2527 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3654,Z283,Z283⟩,⟨(R Z1253 u72 72),(R (R Z5293 u15 15) u79 79),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1996,Z6784,Z1996,Z1996⟩,⟨Z2675,Z7414,Z2675,Z2675⟩⟩,⟨⟨(R u109 Z664 109),Z3864,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,Z5667,Z1466,Z1466⟩,⟨Z2176,Z6898,Z2176,Z2176⟩,⟨Z2843,Z7514,Z2843,Z2843⟩⟩,⟨⟨Z1017,(R Z4402 u87 87),Z1017,Z1017⟩,⟨(R (R Z1623 u79 79) u87 87),Z6054,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u109 Z2316 109),Z7004,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3031 107),(R Z7646 u28 28),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,Z7787,(R u1 Z91 1)⟩,⟨Z1146,(R (R (R Z5227 u15 15) u79 79) u87 87),Z1146,Z1146⟩,⟨Z1886,(R (R Z6628 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2574,Z7189,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z357 8),Z3712,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1316 26),(R Z5331 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3886,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1501,Z5764,Z1501,Z1501⟩,⟨(R u43 Z2222 43),Z6939,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,Z7567,Z2872,Z2872⟩⟩,⟨⟨Z1033,Z4544,Z1033,Z1033⟩,⟨(R u80 Z1665 80),Z6122,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7030 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3082,Z7667,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3512,(R (R Z7817 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1163,(R (R Z5257 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1953,Z6719,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1384 u28 28),Z5404,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2061,(R Z6843 u28 28),Z2061,Z2061⟩,⟨Z2776,Z7455,Z2776,Z2776⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4220 u15 15) u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1521,Z5798,Z1521,Z1521⟩,⟨(R u107 Z2239 107),Z6964,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R Z7589 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1076,Z4620,Z1076,Z1076⟩,⟨Z1772,Z6314,Z1772,Z1772⟩,⟨(R Z2457 u16 16),Z7083,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3117 45),(R Z7688 u28 28),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3236 u64 64),(R (R (R Z7740 u28 28) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1108,(R (R (R Z5194 u15 15) u79 79) u87 87),Z1108,Z1108⟩,⟨Z1841,Z6466,Z1841,Z1841⟩,⟨(R u113 Z2515 113),Z7119,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3617,(R (R Z7848 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1219,(R (R Z5279 u15 15) u79 79),Z1219,Z1219⟩,⟨Z1984,Z6743,Z1984,Z1984⟩,⟨Z2663,(R (R Z7289 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3829,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1411,(R Z5545 u87 87),Z1411,Z1411⟩,⟨(R Z2098 u72 72),(R (R Z6877 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2819,(R (R Z7488 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z992,Z4266,Z992,Z992⟩,⟨Z1581,Z5982,Z1581,Z1581⟩,⟨(R u45 Z2297 45),Z6988,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7619,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R (R (R Z7767 u28 28) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1132,(R (R Z5213 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1874,(R Z6554 u28 28),Z1874,Z1874⟩,⟨(R u49 Z2531 49),Z7158,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3672,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1292,(R (R Z5298 u15 15) u79 79),Z1292,Z1292⟩,⟨Z2020,(R (R Z6792 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2679,Z7419,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z703 78),Z3874,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1477,Z5701,Z1477,Z1477⟩,⟨Z2195,Z6905,Z2195,Z2195⟩,⟨Z2850,(R (R (R Z7530 u28 28) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z1021,Z4480,Z1021,Z1021⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6064 u28 28),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3041 107),(R Z7650 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,Z7792,(R u65 Z115 65)⟩,⟨Z1151,(R (R (R Z5231 u15 15) u79 79) u87 87),Z1151,Z1151⟩,⟨Z1890,Z6667,Z1890,Z1890⟩,⟨(R u49 Z2579 49),Z7193,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3721,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1326 26),Z5365,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2049,Z6820,Z2049,Z2049⟩,⟨Z2731,Z7439,Z2731,Z2731⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4200 u15 15) u79 79) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1506,Z5769,Z1506,Z1506⟩,⟨(R u107 Z2226 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2879,Z7571,Z2879,Z2879⟩⟩,⟨⟨Z1037,Z4568,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6130 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3094,Z7673,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z183,Z3524,Z7825,Z183⟩,⟨Z1167,(R (R Z5261 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1962,Z6724,Z1962,Z1962⟩,⟨Z2634,(R (R Z7237 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z455,Z3793,Z455,Z455⟩,⟨Z1389,Z5473,Z1389,Z1389⟩,⟨(R u8 Z2065 8),Z6850,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2783,Z7459,Z2783,Z2783⟩⟩,⟨⟨Z941,(R (R Z4229 u15 15) u79 79),Z941,Z941⟩,⟨(R u62 Z1528 62),Z5815,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u43 Z2243 43),Z6968,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z1091 u87 87),Z4640,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1780,(R (R Z6346 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u80 Z2476 80),Z7095,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 Z3147 109),(R Z7695 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36430 ok36430)
