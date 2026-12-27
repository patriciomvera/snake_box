import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s42022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 104460852903984) (lf 57349)) (node (lf 1026915284316102818) (lf 918813493921284112) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503843527) (lf 9371810782835944980538) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 828739301008605196) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 123158389325859) (lf 134153572876356) (lf 13490004101)) (node (lf 15772115115) (lf 774706000279355420) (lf 15772115115) (lf 15772115115)) (node (lf 936861435992506508) (lf 9372081009808703979598) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958119) (lf 6567779561946705330196) (lf 1958119) (lf 1958119))) (node (node (lf 10671480967) (lf 878307491057238046) (lf 10671480967) (lf 10671480967)) (node (lf 7852040213) (lf 1144052852273938460) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771093) (lf 122606686961702) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114833147) (lf 10738303024) (lf 17114833147) (lf 17114833147))) (node (node (lf 118757994430600) (lf 954868679756505152) (lf 118757994430600) (lf 118757994430600)) (node (lf 1432213954964701214) (lf 7379562412976084877352) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 9224371956932425629850) (lf 846770197561163784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 12617809956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 1098981675117740082) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 9371657637358869921808) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 9298167921729048674362) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 828739304498331660) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 918823943845543952) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 954855485616750620) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191291231262545068174) (lf 116009215295500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 1098959680723877908) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035244958226898321416) (lf 864783498371137576) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135252682358950) (lf 9297933719155262193694) (lf 135252682358950) (lf 135252682358950)) (node (lf 974919) (lf 116010825646136) (lf 974919) (lf 974919)) (node (lf 139104664395965) (lf 1540256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 837756402512576650) (lf 1135017070347386952) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 127552476479496) (lf 16980353237) (lf 16980353237)) (node (lf 3244331) (lf 8560118003799113007142) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 855785091518414904) (lf 10000375941)) (node (lf 57728186064937) (lf 9371720687753653223440) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 9298086860234290741312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 9002947933666353479692) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017453136398098436) (lf 92369915805724) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040583311) (lf 927843783054671900) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573325) (lf 116009215361044) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104664461525) (lf 107762072190996) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674566190327676371080) (lf 954857684640038947) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105016045559987) (lf 9371810767442782191646) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 1826924) (lf 5973385289) (lf 5973385289)) (node (lf 9408965512754617893054) (lf 6789167521225479897124) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999887088878043278) (lf 954876376337989699) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1597507) (lf 7600923344060025405484) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 765699906978791436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506491) (lf 7010564482205951082538) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 1098986073835339844) (lf 13356032135)) (node (lf 1044928033423917192) (lf 8265042144118633463824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 9298167929425630068808) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126030764498567338) (lf 9529851918) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 43431850270727) (lf 116559171977244) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466419) (lf 1135017065582231580) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 1310803) (lf 14027399313) (lf 14027399313)) (node (lf 7986913385) (lf 91270203408422) (lf 7986913385) (lf 7986913385))) (node (node (lf 14295408787) (lf 954865386523361338) (lf 14295408787) (lf 14295408787)) (node (lf 9224227823600260169882) (lf 9371954882630858309662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 765699906710355976) (lf 1007643) (lf 1007643)) (node (lf 3293455) (lf 846774597486788644) (lf 3293455) (lf 3293455))) (node (node (lf 303139) (lf 1135030259721961507) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 7822347323339725979692) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 9002749775282748817420) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 828760191729549360) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 107759387836464) (lf 1106053)) (node (lf 1324080283297005574) (lf 1134986279256293392) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1098955282677366796) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490266249) (lf 734173610343907344) (lf 15570141288) (lf 13490266249)) (node (lf 26941055131661) (lf 918821190502694940) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 9372081019704308629600) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 738671709997269012) (lf 17114718443) (lf 17114718443))) (node (node (lf 7600770206283894702214) (lf 954870333990141982) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1387172460662915092) (lf 7527028273677414498334) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 9003002018649834406084) (lf 116010825220144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 1098976176351641650) (lf 17114816755) (lf 17114816755))) (node (node (lf 1269787) (lf 1008911876090257472) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 8265006128515753967656) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 1044909887320358920) (lf 8389402717) (lf 8389402717)) (node (lf 3195173) (lf 114360215797796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 114361155321906) (lf 2483101701)) (node (lf 31339370061863) (lf 7527028265980833103888) (lf 31339370061863) (lf 31339370061863)) (node (lf 119311039013061) (lf 7600959383852160712768) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 936852085981970444) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 954842291477438480) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 837764092583575580) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 950357387305697292) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 801722104780570644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605734408) (lf 1008898681950502947) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 466985) (lf 7527109338470707314718) (lf 466985) (lf 466985)) (node (lf 1777875) (lf 14161510508) (lf 1777875) (lf 1777875)) (node (lf 1139548161054572732) (lf 13154648132) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1279072873654468620) (lf 954875276826345507) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 9371954888128416448552) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 7674485122781442850828) (lf 778319) (lf 778319)) (node (lf 3457325) (lf 114360350015526) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 107764488110136) (lf 13221666949)) (node (lf 101716168335525) (lf 7822257235954015617040) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 9371900858127027437632) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1098955282677858316) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743109) (lf 102258473984028) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782286) (lf 1144016568389681180) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027448521) (lf 14161182740) (lf 14027448521) (lf 14027448521)) (node (lf 134706416615636) (lf 134150351650836) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 936836693155217544) (lf 1135001675037114412) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393267) (lf 9371846796239801221150) (lf 138001394393267) (lf 138001394393267)) (node (lf 729161) (lf 6051162634893771505672) (lf 729161) (lf 729161)) (node (lf 3293443) (lf 9002776810074652622884) (lf 3293443) (lf 3293443))) (node (node (lf 10805829777) (lf 1144027568137027662) (lf 10805829777) (lf 10805829777)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 936836692819181580) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 828755797172748330) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 13960183888) (lf 9740061023700435124228)) (node (lf 1400875) (lf 8265060158517142978576) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 9371873843126332932172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 12617629710) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961376916589078724614) (lf 123151745310748) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308986035) (lf 1008918473160097820) (lf 16308986035) (lf 16308986035)) (node (lf 942163) (lf 1004396186398179364) (lf 942163) (lf 942163)) (node (lf 1693418338862694456) (lf 828755800662409258) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2080563207) (lf 1008913531397734458) (lf 2080563207) (lf 2080563207)) (node (lf 139101174472877) (lf 7379472340983537303592) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810635) (lf 936836692550746120) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 97867541135396) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1144037461594194016) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 8265096202707324796972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 91268860657676) (lf 1925315) (lf 1925315)) (node (lf 3457353) (lf 11945787440) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 134148204101680) (lf 1597573)) (node (lf 1384615) (lf 6862900443329807499280) (lf 1384615) (lf 1384615)) (node (lf 57729796874249) (lf 9371864826031473524794) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 7010564465713276665868) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 774708755769425936) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 1134993975837704220) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1004392885984198664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1949928) (lf 765693303735009300) (lf 1949928) (lf 1949928))) (node (node (lf 44531361898509) (lf 1144001175226703902) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819308711) (lf 9371702681051725103134) (lf 12819308711) (lf 12819308711)) (node (lf 9003002017000365523092) (lf 116011630624816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 1098979474886524984) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 1144019869408149568) (lf 3959660571) (lf 3959660571)) (node (lf 17114341567) (lf 7600977385056530694184) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 101164197019656) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 134151425392676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 134152364916786) (lf 4630618117)) (node (lf 57727112241161) (lf 9371702673355143708688) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 12617613324) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 24740957921293) (lf 24740957921293)) (node (lf 11476983951) (lf 927836086473162780) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 1004407179904008204) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 828743702544842772) (lf 8389566579) (lf 8389566579))) (node (node (lf 88520417992841) (lf 1135014319756378152) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515689) (lf 9297996769550045495326) (lf 1515689) (lf 1515689)) (node (lf 1728711) (lf 1827004) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902529118) (lf 1310828) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926222979120) (lf 7527109346167288709164) (lf 175926222979120) (lf 175926222979120)) (node (lf 1827023) (lf 666609713886167052) (lf 1827023) (lf 1827023)) (node (lf 3309875) (lf 801734195516145706) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 127555697705016) (lf 2617319431)) (node (lf 128105521160359) (lf 7379562399781945344016) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772262603) (lf 7822338331533634011208) (lf 15772262603) (lf 15772262603)) (node (lf 8255299691) (lf 765699907113009166) (lf 8255299691) (lf 8255299691))) (node (node (lf 774698310208405636) (lf 105557411520540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 954868679756480540) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 14161510560) (lf 123709085556937) (lf 123709085556937)) (node (lf 974963) (lf 103365100175396) (lf 974963) (lf 974963))) (node (node (lf 12013707411) (lf 864793387331960867) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610987) (lf 9371864810638310735902) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 76974940848136) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 103365099257892) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954577) (lf 1135023662652096547) (lf 123705863954577) (lf 123705863954577)) (node (lf 42336097181701) (lf 8265042159511796252716) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 6272631652368769122316) (lf 876647) (lf 876647)) (node (lf 3473729) (lf 12617859114) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 16376103028) (lf 9740205152083120300038)) (node (lf 90068884532266470469812234) (lf 9371873810140984098832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724082829) (lf 9298167931624653324364) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 738678309751390228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731956871) (lf 139648916504604) (lf 9731956871) (lf 9731956871)) (node (lf 3825623061) (lf 1008919572671741980) (lf 3825623061) (lf 3825623061)) (node (lf 1990867) (lf 116011094540324) (lf 1990867) (lf 1990867)) (node (lf 2056315) (lf 1098971778305130538) (lf 2056315) (lf 2056315))) (node (node (lf 12416360585) (lf 900825489529700416) (lf 12416360585) (lf 12416360585)) (node (lf 138551150198956) (lf 8264916056523206393896) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056415) (lf 6789140484234552836104) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 828752498637864996) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9371954890327439704108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 846770197829599244) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 101162317971504) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 828760195219259442) (lf 1204363)) (node (lf 1368199) (lf 7600770206279531741200) (lf 1368199) (lf 1368199)) (node (lf 99135754527527676485877768) (lf 9371873833230728282170) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 846777894411108364) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 878304191582781456) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 864783491727163420) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 1044951121154342920) (lf 131405666967755) (lf 131405666967755)) (node (lf 1900752) (lf 801722100888240148) (lf 1900752) (lf 1900752))) (node (node (lf 26939175837705) (lf 774711505823563816) (lf 26939175837705) (lf 26939175837705)) (node (lf 104465954128038) (lf 7527046288075924013086) (lf 104465954128038) (lf 104465954128038)) (node (lf 680007) (lf 1826864) (lf 680007) (lf 680007)) (node (lf 1711436586065756252) (lf 114361827065936) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10671579275) (lf 954873085252239432) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 9371864816135868874792) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 1098981672299167752) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 103365233475622) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 103366441926712) (lf 9463472261)) (node (lf 31338833158153) (lf 7527046280379342618640) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 9298077853035035983936) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258185) (lf 882782500026875916) (lf 7047258185) (lf 7047258185))) (node (node (lf 80999653353768227677749252) (lf 1143993478645571600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040419471) (lf 1144008871808172060) (lf 16040419471) (lf 16040419471)) (node (lf 44535388905489) (lf 1098994316951322636) (lf 44535388905489) (lf 44535388905489)) (node (lf 958549) (lf 1098981673104474132) (lf 958549) (lf 958549))) (node (node (lf 114908697043081) (lf 837764093187670060) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115739) (lf 7600923336363444011038) (lf 34638576115739) (lf 34638576115739)) (node (lf 2023623) (lf 14966882372) (lf 2023623) (lf 2023623)) (node (lf 1148555360443678942) (lf 8560036937906308562980) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86441664369572064459407374) (lf 1144026463994478659) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 9297996777246626889772) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 666609717912698892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 882798990016774186) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 1098982775300456510) (lf 11208302727)) (node (lf 128104447385737) (lf 8265006115321614434320) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 9371873840927309676616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 10738581518) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 109962102112284) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369121227708629008) (lf 918844280247222300) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085556881) (lf 14161281132) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023667) (lf 11007164452) (lf 2023667) (lf 2023667))) (node (node (lf 1946329107) (lf 900827140340645946) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150620029098) (lf 8265096195010743402526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007709) (lf 6567680476157833232392) (lf 1007709) (lf 1007709)) (node (lf 3195149) (lf 90167201628196) (lf 3195149) (lf 3195149))) (node (node (lf 15101075617) (lf 1144030862041055267) (lf 15101075617) (lf 15101075617)) (node (lf 117111747322053) (lf 7822338316140471222316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 846766899294666764) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 1044928579286925354) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520455) (lf 3506559) (lf 134153170223166) (lf 11342520455)) (node (lf 15772000427) (lf 9298167898639304491024) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 9298113889528636407886) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943823) (lf 1098966279941685268) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 878294296917508126) (lf 13892722831) (lf 13892722831)) (node (lf 7852154901) (lf 1135023662652096540) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632900) (lf 1044951123033391140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389615675) (lf 104464342564912) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563942537) (lf 927847087293972544) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956091) (lf 7822257249148155150376) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667)) (node (lf 3490077) (lf 936852087592583204) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 774698303697944592) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912860231) (lf 7600923351756606799930) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 765688909715030028) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 114361826410544) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 1098982770468175920) (lf 90117)) (node (lf 8412490009117514285188) (lf 927820693310242832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 7822320309438543102010) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 103363488645132) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342585993) (lf 139651063988259) (lf 127557308317776) (lf 11342585993)) (node (lf 8633913990596238000266) (lf 837756396002066460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990906280989769868) (lf 9298167936022699835476) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718415) (lf 6789140490831622602772) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 1387139474911428628) (lf 6346436652957855711262) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 134705007206597) (lf 14966636582) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599027) (lf 134151156957232) (lf 16980599027) (lf 16980599027))) (node (node (lf 118759605141652) (lf 954870336271843392) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953575611) (lf 7527136365566029725736) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 765686710691774472) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 855774096402137124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3473761) (lf 12617924658) (lf 1089541)) (node (lf 31338833174565) (lf 6346436645261274316816) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 9371954898024021098554) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 918841536031588368) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 1008898681950502940) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 950349690724188172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 9932505108) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 878307491728326696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 14161477688) (lf 581655) (lf 581655)) (node (lf 139105000128732) (lf 1098982773421408318) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1279038238836817932) (lf 1144024267454660680) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325151) (lf 9298113868637915480104) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9127690248) (lf 16980353229) (lf 16980353229)) (node (lf 3309867) (lf 101166210285606) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 104465953177656) (lf 11074117765)) (node (lf 57727649128457) (lf 7084387473004291375120) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 9371873836529263165504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 114358605185036) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 107213658325020) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465014505614) (lf 954865381221548060) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448525) (lf 116008409235476) (lf 14027448525) (lf 14027448525)) (node (lf 1135041812513980628) (lf 114359142055956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 936828446616682632) (lf 954857684640227372) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105016045559979) (lf 7822320294045380313118) (lf 105016045559979) (lf 105016045559979)) (node (lf 729173) (lf 15973736558) (lf 729173) (lf 729173)) (node (lf 3187075) (lf 846770199440212004) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609754) (lf 954876383787122766) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 565315) (lf 7822284272944942678060) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 87970325856268) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 801734199408476202) (lf 3522875) (lf 3522875)))) (node (node (node (lf 891803995215036551) (lf 3391869) (lf 13154877508) (lf 891803995215036551)) (node (lf 8560118005452542083208) (lf 9298059812248247402512) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162573) (lf 9371954905720602493000) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 97866064740366) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 43432789811215) (lf 116561319460892) (lf 43432789811215) (lf 43432789811215)) (node (lf 7718002739) (lf 1144024264971190300) (lf 7718002739) (lf 7718002739)) (node (lf 15101206673) (lf 1728672) (lf 15101206673) (lf 15101206673)) (node (lf 7852597305) (lf 11141382182) (lf 7852597305) (lf 7852597305))) (node (node (lf 14295408773) (lf 954865381221621818) (lf 14295408773) (lf 14295408773)) (node (lf 106115557187757) (lf 9372080983420424912926) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 87970057420808) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 7010564478907416199204) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 8265069181109560524844) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (node (lf 3375433) (lf 855781789896425520) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 13153894448) (lf 1138821)) (node (lf 1324114368224616482) (lf 1143993478645252112) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 57729796874309) (lf 7822338323837052616762) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 9395634188) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 878288798419763216) (lf 134155988795496) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 927828389891653660) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 950336496316022792) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 9002749779680795328532) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 1008895937332641822) (lf 1187857) (lf 1187857)) (node (lf 12819308723) (lf 7822176178857304195102) (lf 12819308723) (lf 12819308723)) (node (lf 8117540287063797563540) (lf 122607894986800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 11946688562) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612379) (lf 1008913531800387648) (lf 2080612379) (lf 2080612379)) (node (lf 12953575583) (lf 9298023796645367906344) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 9127198728) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 127554355527716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 127555295051826) (lf 4630585349)) (node (lf 26940786663433) (lf 7822176171160722800656) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1044938477039058956) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559947) (lf 954870333050617872) (lf 15944059559947) (lf 15944059559947)) (node (lf 103365704237196) (lf 864785690750451740) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535523156041) (lf 950360685840629772) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 9002812830075578630164) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 1008898681950724136) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543145) (lf 7600896314765679738910) (lf 4362543145) (lf 4362543145)) (node (lf 1827033) (lf 134154580099188) (lf 1827033) (lf 1827033)) (node (lf 139104597278908) (lf 114359947591760) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10478164980977407000588) (lf 954875282128011340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 9372080988917983051816) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 78074720927756) (lf 1040479) (lf 1040479)) (node (lf 3178801) (lf 127554489745446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 92919941079177) (lf 8264979093723850162192) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996939) (lf 9298167925027583557696) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 9396125708) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 102265520603164) (lf 112709673787525) (lf 112709673787525)) (node (lf 130854635749518) (lf 900825483422728220) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206735) (lf 14966489108) (lf 15101206735) (lf 15101206735)) (node (lf 1135041812513980628) (lf 765702107344224292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 7822338308443889827870) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 6272523563778688778248) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 93469494558756) (lf 3350935) (lf 3350935))) (node (node (lf 12953329823) (lf 1008922871206674467) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 87970326347788) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375425) (lf 101166478721066) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 15570796648) (lf 9740205138888510980100)) (node (lf 10994520700901422022666) (lf 9298077826646756917264) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344827939109294114947084) (lf 8265096220299510841420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824868412175078228012) (lf 7674728318260832927758) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 87420906365067) (lf 123158389325852) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 1135019264605519900) (lf 16308920467) (lf 16308920467)) (node (lf 679955) (lf 116009482977316) (lf 679955) (lf 679955)) (node (lf 13872483031964266987576) (lf 882798996190953514) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10805747849) (lf 1135014320964337722) (lf 10805747849) (lf 10805747849)) (node (lf 105565801365676) (lf 7527046293573482151976) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056413) (lf 10738532360) (lf 2056413) (lf 2056413)) (node (lf 3490065) (lf 846777896021721124) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 9298113870836938735660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 765688905688498188) (lf 1925283) (lf 1925283)) (node (lf 3490121) (lf 103366441500720) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 884784) (lf 1138823)) (node (lf 11342766215) (lf 7084261372214724771856) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877828) (lf 7822347331036307374138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 801717706734059532) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 774698305241579536) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 1144001175226662940) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1004393985495842824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973810384) (lf 7010528441314304147476) (lf 15973810384) (lf 15973810384))) (node (node (lf 26939175854089) (lf 1144003926154002462) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577454265) (lf 6862963501421172195358) (lf 16577454265) (lf 16577454265)) (node (lf 729159) (lf 14160855088) (lf 729159) (lf 729159)) (node (lf 9372081034555501134010) (lf 12349341752) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3959676955) (lf 1144021520621748288) (lf 3959676955) (lf 3959676955)) (node (lf 1564859) (lf 7822338313941447966760) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 882808890184990728) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 765703199339659302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 855787295641944120) (lf 2483200005)) (node (lf 31339370061861) (lf 6862963493724590800912) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668971721) (lf 7600977398250670227520) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 855760902262603788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 1135014318145765392) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419495) (lf 954857684640038940) (lf 16040419495) (lf 16040419495)) (node (lf 44535523123217) (lf 882782498349154316) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389566549) (lf 9002839851673342902292) (lf 8389566549) (lf 8389566549))) (node (node (lf 114908697059465) (lf 1144006675268616232) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526441) (lf 9371783745845017919518) (lf 12953526441) (lf 12953526441)) (node (lf 2023635) (lf 122608298065982) (lf 2023635) (lf 2023635)) (node (lf 14093884496544902398014) (lf 16375873652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 1135019269370642508) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691421857) (lf 7600896322462261133356) (lf 106115691421857) (lf 106115691421857)) (node (lf 2089183) (lf 6567707499954620760076) (lf 2089183) (lf 2089183)) (node (lf 3375413) (lf 828755793683021866) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 1098979471933669432) (lf 4764803079)) (node (lf 128104447402121) (lf 7527136352371890192400) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 9298077857433082495048) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 87970460073998) (lf 7449960523) (lf 7449960523))) (node (node (lf 918813498284261508) (lf 105564055535644) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 1008911876090232860) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432137) (lf 14966816928) (lf 14027432137) (lf 14027432137)) (node (lf 1040503) (lf 936838893184614436) (lf 1040503) (lf 1040503))) (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 7822347315643144585246) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 5460875831733246869512) (lf 1843417) (lf 1843417)) (node (lf 3293449) (lf 855774093315014692) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454623) (lf 1135023665269669972) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 738667307924226060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 9002866885365735079978) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152083120300036) (lf 3408255) (lf 114361960628286) (lf 9740205152083120300036)) (node (lf 10994736881380117200906) (lf 8265096187314162008080) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 765699907515662356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113809185431687) (lf 139646432993308) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852204083) (lf 1135020364117164060) (lf 7852204083) (lf 7852204083)) (node (lf 1728659) (lf 122608164306980) (lf 1728659) (lf 1728659)) (node (lf 8523849851) (lf 11409817642) (lf 8523849851) (lf 8523849851))) (node (node (lf 14563844233) (lf 900827140743299136) (lf 14563844233) (lf 14563844233)) (node (lf 138551351550124) (lf 9297933724652820332584) (lf 138551351550124) (lf 138551351550124)) (node (lf 1826971) (lf 846766899026231304) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 9002839860469435924516) (lf 3391773) (lf 3391773))) (node (node (lf 3020234789) (lf 1144052856904466556) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 7010528436916257636364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 1098979471933243440) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 9002839868166017318962) (lf 1335435)) (node (lf 1892519) (lf 7822131135164449013776) (lf 1892519) (lf 1892519)) (node (lf 99135754527527676485861384) (lf 8265096210403906191418) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 7010591487311040937996) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 864780748316999696) (lf 13624254603) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 900812289282998300) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131405666967695) (lf 14966390792) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255365235) (lf 828743699055116308) (lf 8255365235) (lf 8255365235))) (node (node (lf 44531361882121) (lf 878296496611885096) (lf 44531361882121) (lf 44531361882121)) (node (lf 135252682408114) (lf 7600833264370896437278) (lf 135252682408114) (lf 135252682408114)) (node (lf 974931) (lf 116011094655026) (lf 974931) (lf 974931)) (node (lf 1711436586065690716) (lf 127555966599272) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550660251) (lf 1008916280780783688) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 8265069178910537269288) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 12617580552) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 1044926379994775590) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 1098981675520393272) (lf 10000343173)) (node (lf 57728185999397) (lf 7822194185559232315408) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 9371864829330008408128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 107761535320076) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017446539126980612) (lf 1144021517400522768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819161231) (lf 864793387331960860) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 9395920908) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 12617678868) (lf 8389566565) (lf 8389566565))) (node (node (lf 114909770817677) (lf 864785697394393132) (lf 114909770817677) (lf 114909770817677)) (node (lf 11585104751532957909018) (lf 7822284265248361283614) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108007568621060294) (lf 15570108499) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1148555360443547838) (lf 91270471270436) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521357615247) (lf 1144026468625399884) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305118368) (lf 9371783753541599313964) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457348696) (lf 9002677717688710758412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 93465736511530) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 12752224318) (lf 13355786375)) (node (lf 128105521160329) (lf 9298023783451228373008) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 8265096218100487585864) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 109964249595932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381414416) (lf 927851479636181020) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432081) (lf 14966587500) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 765703206855852070) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329093) (lf 918841538850160698) (lf 1946329093) (lf 1946329093)) (node (lf 9224227824150620029082) (lf 9298113863140357341214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761883) (lf 78074452492296) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 1098968476816900132) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454609) (lf 1144030864524427348) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 8265060173910305767468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 7010501415318493364236) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 1098971775352274986) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490004103) (lf 3539327) (lf 114362363281476) (lf 13490004103)) (node (lf 102815948431499) (lf 9371954874934276915216) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958123) (lf 10738630676) (lf 1958123) (lf 1958123))) (node (node (lf 10671480971) (lf 837759151492251678) (lf 10671480971) (lf 10671480971)) (node (lf 3825508373) (lf 1144030862041055260) (lf 3825508373) (lf 3825508373)) (node (lf 102762089264516544363790356) (lf 116009483468836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833459) (lf 107762877497392) (lf 8523833459) (lf 8523833459))) (node (node (lf 14564139169) (lf 927848738507571264) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956063) (lf 8264979106917989695528) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 747672308155727880) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 1044938478649671716) (lf 3522845) (lf 3522845))) (node (node (lf 125905424130181) (lf 837748699420655632) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893181639) (lf 7822284280641524072506) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 9002776796880513089548) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 127555966140464) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 12751192112) (lf 90119)) (node (lf 1026913085091496068) (lf 954842291477118992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503777927) (lf 8265042167208377647162) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 855760899175481356) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490069641) (lf 89619861569552) (lf 13959528528) (lf 13490069641)) (node (lf 1417261) (lf 864777994168942620) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 9371954912317672259668) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089199) (lf 846766899831537684) (lf 2089199) (lf 2089199))) (node (node (lf 13892706439) (lf 918841536971112478) (lf 13892706439) (lf 13892706439)) (node (lf 1387172460663029796) (lf 6862945487022662680606) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 134705007206549) (lf 14161362986) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 1310768) (lf 16980599019) (lf 16980599019))) (node (node (lf 118759605043336) (lf 1008911876090232867) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953575611) (lf 7600923341861002149928) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 828737101985349640) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 104464611000356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3490145) (lf 855781792983531570) (lf 872488965)) (node (lf 22542605918217) (lf 6862945479326081286160) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 9372080998813587701818) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 954842291477176336) (lf 13624500363) (lf 13624500363)) (node (lf 846771849111306380) (lf 1134999473395925020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125265038) (lf 950350790235832332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 6789203541226405904404) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750796) (lf 900827139132686376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362543145) (lf 7084387480700872769566) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 14966784056) (lf 974871) (lf 974871)) (node (lf 139105000128700) (lf 12751994942) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 9371900844932887904296) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 134149546344456) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326251) (lf 1044938478783889446) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 7674728341350577111096) (lf 13221601413)) (node (lf 57728185999369) (lf 7379535378184181071888) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 8265096213702441074752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 1044912086612508684) (lf 15638241449) (lf 15638241449))) (node (node (lf 112709673787531) (lf 94568939094044) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635782310) (lf 1008908577555300380) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858316945) (lf 116011094409236) (lf 114912858316945) (lf 114912858316945)) (node (lf 138554908754148) (lf 1098959680724369428) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 936836693155233932) (lf 954870334929666092) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648939) (lf 8265042151815214858270) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288969) (lf 16376389748) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 7010528450110397169700) (lf 3227907) (lf 3227907))) (node (node (lf 999903581619609742) (lf 1008919579315667022) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 103364831576076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211583) (lf 97867943788586) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1044949475376562256) (lf 1122313)) (node (lf 1044936279962468488) (lf 9371846788543219826704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132458639373) (lf 9372081006510169096264) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 101164599672846) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794827) (lf 123151745048604) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920815357025861650) (lf 927853678659469340) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8265082710607389065360) (lf 1826976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693418338862825560) (lf 93469226172458) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 116558232961156) (lf 954870335869190202) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472891) (lf 6862963506918730334248) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827037) (lf 103364831543304) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 801730900873592868) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 1135030259721961539) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 9298086849239174463532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 6272640659568023879692) (lf 1892515) (lf 1892515)) (node (lf 3408201) (lf 97863783039024) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 13959299120) (lf 1204357)) (node (lf 10847144904496058220550) (lf 6198817656675055681552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 8265060181606887161914) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 6789203536828359393292) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 878294295977984016) (lf 16375513196) (lf 1138699)) (node (lf 24741897609229) (lf 954849988058529820) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 1004379691844468744) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040927441) (lf 90169885884436) (lf 16040927441) (lf 16040927441))) (node (node (lf 9346855575561) (lf 1008913529518686238) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416606375) (lf 8264898036627138740254) (lf 12416606375) (lf 12416606375)) (node (lf 9003002018649834406036) (lf 14161510448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114816699) (lf 103366442352696) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378259) (lf 1135012670153392192) (lf 1946378259) (lf 1946378259)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 97865662087176) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 1098968476817391652) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1098976173398786098) (lf 1409392645)) (node (lf 57727649128487) (lf 8264898028930557345808) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 8265042170506912530496) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 103363489136652) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 1008895936393117712) (lf 42333143932939) (lf 42333143932939)) (node (lf 103365704188044) (lf 900814488306286620) (lf 103365704188044) (lf 103365704188044)) (node (lf 53331750412365) (lf 122608164110348) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 97866467393556) (lf 8389566579) (lf 8389566579))) (node (node (lf 88520417992845) (lf 1008913530189774888) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953526441) (lf 7822257243650597011486) (lf 12953526441) (lf 12953526441)) (node (lf 1777863) (lf 1540179) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 13959954512) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873654419468) (lf 954875276826345539) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 175926223028272) (lf 7084387488397454164012) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 6051198665889813790732) (lf 778271) (lf 778271)) (node (lf 3211569) (lf 11140956198) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 936849884811231288) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 9297996761853464100880) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181295691) (lf 9371954901322555981888) (lf 7181295691) (lf 7181295691)) (node (lf 8255283307) (lf 134149814779916) (lf 8255283307) (lf 8255283307))) (node (node (lf 112711552868493) (lf 102259078152220) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 918839882200645660) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573265) (lf 122606553661476) (lf 123709085573265) (lf 123709085573265)) (node (lf 138554908639444) (lf 90170691289124) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 3422724115) (lf 1144008874291871788) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 8265060166213724373022) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 6789032397843495747592) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 801730896981262372) (lf 3178761) (lf 3178761))) (node (node (lf 15100813471) (lf 1008922871206674499) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 7600959372857044434988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 1098966279404814348) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408193) (lf 103365502402602) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 1540204) (lf 79791760605864921497911300)) (node (lf 10994736881380184383522) (lf 9371864802941729341456) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939107644646129676) (lf 9298113888429124780108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944442740780) (lf 114358739402766) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9731956875) (lf 138549404860444) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 1144026463994478620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 122606552743972) (lf 1745107) (lf 1745107)) (node (lf 1693418338057388088) (lf 1044928582776586282) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 12416458901) (lf 1144016570873266234) (lf 12416458901) (lf 12416458901)) (node (lf 138551351550138) (lf 7600833269868454576168) (lf 138551351550138) (lf 138551351550138)) (node (lf 1810587) (lf 6125057697579801018376) (lf 1810587) (lf 1810587)) (node (lf 3522833) (lf 7010591500505180471332) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 1144052852273938467) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 9371900847131911159852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 6567806579146423091212) (lf 1990851) (lf 1990851)) (node (lf 3539273) (lf 855785088431358000) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 16375513136) (lf 1204359)) (node (lf 11342766215) (lf 7379409277394614468624) (lf 11342766215) (lf 11342766215)) (node (lf 99135164195684672269221896) (lf 8265069188806141919290) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 9002812825677532119052) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 878296495001272336) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 774711497837576220) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 122604673695752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1949904) (lf 765693307761541140) (lf 1949904) (lf 1949904))) (node (node (lf 44531361898505) (lf 1144001175226966046) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577405095) (lf 7084324430306089467934) (lf 16577405095) (lf 16577405095)) (node (lf 974937) (lf 134154579509296) (lf 974937) (lf 974937)) (node (lf 2072701) (lf 104466222415934) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 918844288233209928) (lf 3959644171) (lf 3959644171)) (node (lf 12819325087) (lf 8265060171711282511912) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 936852085713534984) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 765703203366191142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 936852088934760504) (lf 4630683653)) (node (lf 26940786647049) (lf 7084324422609508073488) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 7822338327135587500096) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 104463000387596) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 1143993478645309456) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819193999) (lf 1008900880973791260) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412305) (lf 950367282910494732) (lf 53331750412305) (lf 53331750412305)) (node (lf 1024117) (lf 101165002326036) (lf 1024117) (lf 1024117))) (node (node (lf 114909770817679) (lf 1144021519011135528) (lf 114909770817679) (lf 114909770817679)) (node (lf 1531963) (lf 7379562407478526738462) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 14161526846) (lf 1827015) (lf 1827015)) (node (lf 14093884496544365527102) (lf 747687701318516772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 1144026463994478627) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557171361) (lf 7822257251347178405932) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826975) (lf 6789068428839538032652) (lf 1826975) (lf 1826975)) (node (lf 3391797) (lf 103365501911082) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 12348915768) (lf 2617368583)) (node (lf 101716168319113) (lf 7600923328666862616592) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 9371864833728054919240) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 103364831592462) (lf 7449960491) (lf 7449960491))) (node (node (lf 7527046280383705464964) (lf 105557613084700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 1135012667535654940) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912724066449) (lf 104464342736958) (lf 114912724066449) (lf 114912724066449)) (node (lf 974951) (lf 90170691780644) (lf 974951) (lf 974951))) (node (node (lf 945853788618653843) (lf 864793387533336634) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 138001260109995) (lf 8265069173412979130398) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 720654014831771656) (lf 1777865) (lf 1777865)) (node (lf 3326217) (lf 936838887815643172) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1135023662652096579) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115941660810297348) (lf 9371846803936382615596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 6567779557548658819084) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 104465013653546) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907719) (lf 3441023) (lf 1098982770468552766) (lf 9731907719)) (node (lf 12550774955) (lf 9298113855443775946768) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 9372081008709192351820) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493627318350) (lf 801728704534691860) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671497359) (lf 139651063988252) (lf 10671497359) (lf 10671497359)) (node (lf 3422855189) (lf 1144027563506122780) (lf 3422855189) (lf 3422855189)) (node (lf 1744981) (lf 950363985986175012) (lf 1744981) (lf 1744981)) (node (lf 8389615731) (lf 101165807632432) (lf 8389615731) (lf 8389615731))) (node (node (lf 14564139157) (lf 918839888039215168) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 9371720700947792756776) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 101166076067876) (lf 3440925) (lf 3440925))) (node (node (lf 88255274378863047984037892) (lf 711647907975233552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 7379562422871689527354) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 7231889365801174908940) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 12348489776) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 101167015591986) (lf 1597579)) (node (lf 15503515783) (lf 8264852992934283558928) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 9298113878533520130106) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403045515) (lf 878307490117713936) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059301) (lf 918826688060915740) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 950340894631034892) (lf 131405532717199) (lf 131405532717199)) (node (lf 111830139851395719213236274) (lf 855765297221992468) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44533509398541) (lf 837761900606865448) (lf 44533509398541) (lf 44533509398541)) (node (lf 135252279705766) (lf 7822194193255813709854) (lf 135252279705766) (lf 135252279705766)) (node (lf 679959) (lf 14161428530) (lf 679959) (lf 679959)) (node (lf 1711436585663037532) (lf 12617777260) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12550627475) (lf 1135017065582231587) (lf 12550627475) (lf 12550627475)) (node (lf 1564831) (lf 9298086847040151207976) (lf 1564831) (lf 1564831)) (node (lf 16980386013) (lf 104462731952136) (lf 16980386013) (lf 16980386013)) (node (lf 3162411) (lf 11140464678) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 12617973816) (lf 11074084997)) (node (lf 57727112224777) (lf 8264916043329066860560) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 7822347334334842257472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 8560226075896518934540) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017453136398098442) (lf 89620801110044) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583335) (lf 900822184887795740) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 9396019212) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566549) (lf 855765300309114900) (lf 8389566549) (lf 8389566549))) (node (node (lf 114909770817673) (lf 878307491996762156) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104751532957843482) (lf 8265006123018195828766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 15571083368) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 765702099828031524) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105014166282395) (lf 954876376337989667) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115624272032) (lf 7379562415175108132908) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457348688) (lf 81373255860236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 1098971775351783466) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 936856487249707076) (lf 11208351879)) (node (lf 828755251310133384) (lf 9371810759746200797200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 9298113886230101524552) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 846770197963816974) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 112163272884252) (lf 1171471) (lf 1171471)) (node (lf 1369129474381381648) (lf 954873077803057180) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206729) (lf 134151156957267) (lf 15101206729) (lf 15101206729)) (node (lf 2089207) (lf 91270202916902) (lf 2089207) (lf 2089207))) (node (node (lf 5704491029) (lf 927848738104918074) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150619963546) (lf 9371900839435329765406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 81372987424776) (lf 1007691) (lf 1007691)) (node (lf 3293453) (lf 11006246948) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079184) (lf 1144030862041055299) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 9298077842039919706156) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 7674584201973245181964) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 11409391658) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9731907717) (lf 107215269134371) (lf 127556503011396) (lf 9731907717)) (node (lf 129205167038635) (lf 9372080975723843518480) (lf 129205167038635) (lf 129205167038635)) (node (lf 990906280989769924) (lf 9298167932724164952142) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114718439) (lf 6272631656766815633428) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204069) (lf 1135030259721961500) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400632852) (lf 14161313828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833451) (lf 114359947362352) (lf 8523833451) (lf 8523833451))) (node (node (lf 14564139145) (lf 954868679756480547) (lf 14564139145) (lf 14564139145)) (node (lf 69823216705567) (lf 9297996775047603634216) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 103365099749412) (lf 3359007) (lf 3359007))) (node (node (lf 125905692565637) (lf 864770297587531792) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 8265006138411358617658) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 93467883945996) (lf 7047258149) (lf 7047258149)) (node (lf 3440975) (lf 12617351216) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 936856480001851440) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1008885487810871312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 9298059835337991585850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 936825693676109836) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 107212047613968) (lf 134154378182736) (lf 110512261177481)) (node (lf 26941055131685) (lf 900806791724777500) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989720716) (lf 9372081013107238862932) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958095) (lf 7010501419716539875348) (lf 1958095) (lf 1958095))) (node (node (lf 13892837519) (lf 927848736225869854) (lf 13892837519) (lf 13892837519)) (node (lf 1387172460663029780) (lf 7084306415907579953182) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 134704470204565) (lf 14966669354) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 103366039699506) (lf 16980598971) (lf 16980598971))) (node (node (lf 118759605141640) (lf 1008911880586788928) (lf 118759605141640) (lf 118759605141640)) (node (lf 106115691405471) (lf 7822284270745919422504) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 103363220209672) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 107763145932836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 104465550524466) (lf 1409359877)) (node (lf 57727112241189) (lf 7084306408210998558736) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 7527172407557188288576) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 882808890453426188) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 954852740864573456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103365704237220) (lf 1144006672784883740) (lf 103365704237220) (lf 103365704237220)) (node (lf 8781650092016033906830) (lf 76971384373260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 7010564470111323176980) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605750792) (lf 918841537642201128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 532537) (lf 7379535385880762466334) (lf 532537) (lf 532537)) (node (lf 103367511432038938879508502) (lf 122608298721342) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104999932092) (lf 936856485370658884) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1279072873654468628) (lf 927853686511222860) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356228145) (lf 9298167911833444024360) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 720654015100207116) (lf 794719) (lf 794719)) (node (lf 3391789) (lf 12617826342) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 882806689282687032) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 7527109330774125920272) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 127552744914956) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 107213926793244) (lf 112711552835723) (lf 112711552835723)) (node (lf 130853293572238) (lf 1135009369000722460) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085573321) (lf 116008409726996) (lf 123709085573321) (lf 123709085573321)) (node (lf 138554908754132) (lf 9932996628) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 936836693155233928) (lf 1008913530458210348) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 9298059819944828796958) (lf 103916399648923) (lf 103916399648923)) (node (lf 794713) (lf 720652915320127496) (lf 794713) (lf 794713)) (node (lf 3252619) (lf 765702103854563364) (lf 3252619) (lf 3252619))) (node (node (lf 999903581552459918) (lf 1135020368882270286) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 882793497290637324) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244351) (lf 7010591503803715354666) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 1098992670905106512) (lf 40134926016521)) (node (lf 1044936279962452104) (lf 7822338300747308433424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 7822347340931912024140) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590572) (lf 103363623354382) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43432789794823) (lf 123156241842204) (lf 43432789794823) (lf 43432789794823)) (node (lf 12550824083) (lf 954875276826345500) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 1004393987374891044) (lf 696403) (lf 696403)) (node (lf 1693418338862825528) (lf 801734202898137130) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 2080563219) (lf 1008908582051905594) (lf 2080563219) (lf 2080563219)) (node (lf 139100906021037) (lf 7084324435803647606824) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810643) (lf 855771899257929736) (lf 1810643) (lf 1810643)) (node (lf 3440913) (lf 9002812838871671652388) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 9371873825534146887724) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 747674511205515276) (lf 1990891) (lf 1990891)) (node (lf 3424585) (lf 1098976173398310960) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 15570108464) (lf 1335429)) (node (lf 10847144904496058220550) (lf 6346391609265000529936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 9298077849736501100602) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 846774595876175884) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 774698303698001936) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 1008893184392282140) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 950349690455752712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15973810384) (lf 91269397528596) (lf 15973810384) (lf 15973810384))) (node (node (lf 26939175854093) (lf 1135014319085289502) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577405107) (lf 9297915704756752678942) (lf 16577405107) (lf 16577405107)) (node (lf 9002984002601856041108) (lf 14966816816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 855785095008075832) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 1135014321366990912) (lf 1946378251) (lf 1946378251)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 8389369941) (lf 846777894142672904) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 11006738468) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 11946262578) (lf 2483134469)) (node (lf 57728185999399) (lf 9297915697060171284496) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9298059838636526469184) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1098981672567603212) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 1008913528579162128) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819194023) (lf 918828887084204060) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 950363984375562252) (lf 44535523155985) (lf 44535523155985)) (node (lf 958579) (lf 846777894947979284) (lf 958579) (lf 958579))) (node (node (lf 114908697059469) (lf 1134999476013858856) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581241) (lf 8264979101420431556638) (lf 1581241) (lf 1581241)) (node (lf 2023641) (lf 1728700) (lf 2023641) (lf 2023641)) (node (lf 69827243663423) (lf 15570567272) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 7379535393577343860780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 6272559594774731063308) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 134151559610406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 114361557975096) (lf 1006706695)) (node (lf 101716168335497) (lf 9371783738148436525072) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893214411) (lf 9372081002112122585152) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 81373390077966) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 107214866432028) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 927847081589604380) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448465) (lf 14966587440) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 801730904363253796) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1144021519279570988) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 9298077834343338311710) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 630578721870413832) (lf 1777877) (lf 1777877)) (node (lf 3211529) (lf 828752495148138532) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910161) (lf 1008922877850550356) (lf 106113677910161) (lf 106113677910161)) (node (lf 55530505183301) (lf 7822320301741961707564) (lf 55530505183301) (lf 55530505183301)) (node (lf 843877) (lf 10738565132) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 1098981674580869162) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 3359103) (lf 15973449838) (lf 9740205152082650513412)) (node (lf 10994736873683535806474) (lf 7822347307946563190800) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 134149948997646) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 138551552344092) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825623077) (lf 954876376337989660) (lf 3825623077) (lf 3825623077)) (node (lf 1728707) (lf 1004403882979688484) (lf 1728707) (lf 1728707)) (node (lf 1693417238545760312) (lf 93469226663978) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14563942549) (lf 1144021520219095098) (lf 14563942549) (lf 14563942549)) (node (lf 1135012671898730668) (lf 7822194198753371848744) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1827019) (lf 738665108900970504) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 8560118002699601379364) (lf 3195157) (lf 3195157))) (node (node (lf 1466531) (lf 1144052854756982908) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 9298167914032467279916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 6789167508031340363788) (lf 1990819) (lf 1990819)) (node (lf 3375437) (lf 1044936275599491120) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 846777896961245234) (lf 1597575)) (node (lf 15503532199) (lf 7526983229984559317008) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527523827993837576) (lf 9298086856935755857978) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1099005867796758692) (lf 97865930522636) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 837761893560287260) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 1004403881100640264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973810384) (lf 93468420816916) (lf 15973810384) (lf 15973810384))) (node (node (lf 44533509398543) (lf 1144021518340046878) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819259559) (lf 7379472335485979164702) (lf 12819259559) (lf 12819259559)) (node (lf 729111) (lf 1728560) (lf 729111) (lf 729111)) (node (lf 1711436586065756268) (lf 107764757299268) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579283) (lf 927851487487967304) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 9298077839840896450600) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1044938476770623496) (lf 8389369885) (lf 8389369885)) (node (lf 3326247) (lf 828753594659766310) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 1044938479991849016) (lf 4630814725)) (node (lf 57727649128485) (lf 7379472327789397770256) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 8265060184905422045248) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274569) (lf 7674728317161321299980) (lf 7047274569) (lf 7047274569))) (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583339) (lf 1135001672419213340) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395977) (lf 1044951121422778380) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 855787293226024980) (lf 958565) (lf 958565))) (node (node (lf 88520417976457) (lf 837764092583575587) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638576115755) (lf 7527136360068471586846) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 14966833214) (lf 2023647) (lf 2023647)) (node (lf 14093884494345342271550) (lf 6789149506826970382372) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777367054) (lf 1144026466477916236) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194305118368) (lf 8264979109117012951084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 846758103201513484) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 855777391849898026) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3473785) (lf 134152767569976) (lf 9597689991)) (node (lf 128105521160357) (lf 7822284257551779889168) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772246155) (lf 7822347338732888768584) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 936836692953399310) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 107215269134364) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414440) (lf 1144019866924613660) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206733) (lf 116011631378500) (lf 15101206733) (lf 15101206733)) (node (lf 17114783987) (lf 1098968479770247204) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 878307492936286266) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 9371873817837565493278) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 6051171642093026263048) (lf 761931) (lf 761931)) (node (lf 3178765) (lf 1044925280483147812) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 1135023667417153620) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943859833552900) (lf 7600977387255553949740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 6789140486433576091660) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 882798992701292586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3473791) (lf 12751568958) (lf 110510650499207)) (node (lf 11611234443) (lf 9371900831738748370960) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 8265096221399022469198) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 103364831641620) (lf 17114718443) (lf 17114718443))) (node (node (lf 113810124972175) (lf 756694358199435294) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852154917) (lf 1008922871206674460) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 1004407181514620964) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 12617777200) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416458889) (lf 918841539252813888) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244511) (lf 7084387486198430908456) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 738665112927502344) (lf 2056403) (lf 2056403)) (node (lf 3473693) (lf 855787294299766820) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 756683904920027152) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528711) (lf 7527136375461634375738) (lf 4899528711) (lf 4899528711)) (node (lf 7315726437) (lf 8560054939110678544396) (lf 7315726437) (lf 7315726437)) (node (lf 3539277) (lf 107764756545584) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 855787295239290930) (lf 1597587)) (node (lf 1384489) (lf 9297870661063897497616) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 9371900854828492554298) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 7674674273965792755724) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 927833887449874460) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 87970326142988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 81371108605972) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 878304193193394216) (lf 44533509398537) (lf 44533509398537)) (node (lf 135252682408102) (lf 8264916051025648255006) (lf 135252682408102) (lf 135252682408102)) (node (lf 778263) (lf 14966734898) (lf 778263) (lf 778263)) (node (lf 139105067245757) (lf 134153036365940) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 1135017065582231619) (lf 12550627467) (lf 12550627467)) (node (lf 2089151) (lf 9371873823335123632168) (lf 2089151) (lf 2089151)) (node (lf 14832804045) (lf 114358336749576) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 846777896155938854) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 7231979461982978293816) (lf 13221568645)) (node (lf 31339370061833) (lf 9297933711458680799248) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 8265069192104676802624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 936825695555420172) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017453136196747268) (lf 107212987154460) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040386703) (lf 918836583665713180) (lf 16040386703) (lf 16040386703)) (node (lf 12396576851988690042896) (lf 14966423564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139104664576213) (lf 104463537258516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 720655664502898824) (lf 918841537910636588) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104749883086422042) (lf 9298023791147809767454) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288981) (lf 134154579509356) (lf 6510288981) (lf 6510288981)) (node (lf 1148553160883421374) (lf 6567806592340562624548) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014166282383) (lf 954876381639639118) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115490054304) (lf 7527136367765052981292) (lf 106115490054304) (lf 106115490054304)) (node (lf 1585320401457315920) (lf 738678309214519308) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 11408900138) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 1044942878306795588) (lf 13355835527)) (node (lf 1044936279962468516) (lf 7822320286348798918672) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162629) (lf 9371900862525073948744) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 103363622862862) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270731) (lf 113262784528412) (lf 43431850270731) (lf 43431850270731)) (node (lf 11215908654132547092496) (lf 1008916274136809500) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 134154579869812) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023655) (lf 103365234393126) (lf 2023655) (lf 2023655))) (node (node (lf 10182981046450943836164) (lf 954865381221548067) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224218816401005428890) (lf 9298167906335885885470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 738678308946083848) (lf 614427) (lf 614427)) (node (lf 3326221) (lf 6789203550022498926628) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 1144030866671910996) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 9371864818334892130348) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 738667311950757900) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 134151828045866) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342520453) (lf 116559171977283) (lf 13154222148) (lf 11342520453)) (node (lf 12550758539) (lf 756691601501437980) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 9371954909019137376334) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 738671705970737172) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 864780749256523806) (lf 13892706443) (lf 13892706443)) (node (lf 7852204053) (lf 1144037459110920220) (lf 7852204053) (lf 7852204053)) (node (lf 134704738771141) (lf 14966620196) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523833403) (lf 127554087092272) (lf 8523833403) (lf 8523833403))) (node (node (lf 101165808386184) (lf 954868685058244672) (lf 101165808386184) (lf 101165808386184)) (node (lf 1432179870104240158) (lf 9371783751342576058408) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056347) (lf 91268592222216) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 1098981674178215972) (lf 3408159) (lf 3408159))) (node (node (lf 774711505958748292) (lf 900799095143366672) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512007) (lf 9298023806540972556346) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 801717702841729036) (lf 7852630117) (lf 7852630117)) (node (lf 3457359) (lf 1540144) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p42022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b641085ba8fab1f5c3ea522b90ee1ffe42487fea453136c2415227a12e48962af81a8a4471c0439d522181ae02cc6e7521f8d6a1ba290ec5470b1616ea90dc733238216ea90cc4e30b95485e2da839b213948562ce85c8a4234364908519986fa064c8cc521389e21602908c39306b60d7417491b6a41f0e241dd44a5899e1292906c5210831482e1ce81c2a413166c26b85c4a40f0f3479352058c1e08028bac18b0de60df40d391752331480e0c18187007647fa900d17510dd0e1e2da8386a3ff16d41c591ff00ae07128ffc5b5071647348b98197004147f62a284bd0b710e1e1c3909ca3b31f2c3e98871104e1df441291d90365456e276915a8f0b1f5c3c251fb9e1a3c7c17e8ed089b3166c26c85c6a3f31f2c3e98871104e1df441281b30ab616ea8bfd17f036545ee8bd886ea3ef0e6484e51cfa39e1df28fac70b0e1217ca8f9c5a7096e16e28f8c4ed0b3e14328f7c4ed0a1947b61ec8508a3d702a40d451e9835202a409f51e789da14228f2c8271049478e0c881a6a3c30dd41d651df8b661a141d1873ea3bb1df443887cb0759476e0598e30a3b3145c2dd51d7873e2dd28eac6850e71464e2739192a3a71be438c51d18cee19f42f951cb8b56472a8e7c871103946662d59198a39b16d41c581c2a39716ec40e887123331df44379198a337165c8cd51c9904e1de40d351c7833203ac0e051c58756470e41288270fa546768ce8806a38320748dfc87110dd46f638391bb8b461c9a8d2c15d234946e61ca85b5213946de14085f2a3370dec8cd51b584360c828d9c73310de21c43e583aaa3630e7418d51af90ca218a8d6c5ad06ee064c0d951ab90ce202427e51a9903e42628d3c80d104e21ac38c47e5900e21943f2480990aa20228d2c5912347139c29f84fd219e42628d0c5ab0de645e4399919f90c646764328872a33716ac379917910c621943bf8873233306cc2928732a32f0e5c39d5195903a16ea8c9c4fd101221543ba81a6a323188439c518f8e3216ec861d0c310c546362b08718a3171aac38c4783904e1e0a8c4c3750365461e86281a6a30b21943b951838dd24606412882710b145fe1d5917d8efa45ee43887caa2f31bcc38c5177834e1df48bac8710ee143c62d790f0a2e706640e141f5806e07d23c8c59f07b2142a318c06d0f2221743a6462f8c6218bc29d51718e1a45be36e873a8bd7179c2f5815305d945b602080d8a2d70264068516984ea0dca8b3c6110a0e1b328b2c60d196219228b1c2b30d2921160f6809905420a0a06dc2d5108a1e2206bc0d70016036a8afc1ef22bd458630886c4a2bb19548ae45c38a5a14bc2e1515f82a244128aec09304dd456e2cc850ca2b3160484a847301b11f7e40d87dea2af44bc3c351558c9e19aa8a9c6230be545461ff8020a29f0f0c27b83d4a29b1e2442282d6a297023c08780b8a293153429d51478092141c0b246598092196241bc84d106d45160cf819d00411d6642f8758a287183c103420b83c6187c10551418f560b5a89fc10f05a944f61088264a277213442051398086081e0f48206a26f448c16e46058786181427b83d6a12707a4849472b8c96186c33385d3107a217441547258e4a15ac395513580be14ea1f8c3c507e144ce33382d72263211441f41ff83d2010c15181fe8e87193c0f28742a1f70b6c3ac884590be1eb23a1c09108ce1d0a3cec1e921f51d0e334883d0e861e74137474b8e962112897c85d0f2144b6048846721ea09c2895c1e9009618541024795907a19a23a3c7470f2944a6893864f0f4a20c62e9874b1061449e327826ca24b0b5c891c79110ba1eaa890c5f3004208742f986df063d447e35186c4a23b0244144826aa2371e4c3cfc85f0f3d44668888756a22f0f14025861507d944561e2804b0c2a0fba889c1e30415444642e879c890f167c23e4481890e15a4240510f88a6120a886c0bf2217210c3aec81b0eb944263ad9107909a1f72882c6a305d9440e0f481fea20307a40258615040543fe420878b909a1e2a87ec65f014a0a0a87dc6130d460bb40068206a1f30ae434950f78eae1f6405f815d07ad20b63a3882d0ba543d633490f38f3a217441e50f18b32152c2e3420d83ca015410650ef90e21df2876c6a30d9111160288444a1d702942c050e98da61bb4873c3af21cb214c42a87ce8b8716bc2e187390af6127a871c8570fd321243f450e18b5e154426f85c6a1bf16bc276854b0a7535d611682211ae943762d890b6996310bc20f853a995f32bc658853aa1b70d7c86cc7110e1e17ca86bd0a1038e43560cc8020888b1874107443f888a14b421f4659878a141c30883f08caf196432b8580a1a715540c250d18aaa061a867c81f219b219440350cb834a432640488550ee9431e2c581a50b7243163b990c390ca207a860c44908d142fe0ec8a848a3f149428f8732a17b09d416450bb8e0e09d41b3835ca17316bc26390b787f6129285ac5af09a2166c2e250b38e0e1ca2858c44f08f942be2d986dd0e1a1d0415c835ca15b16b40c986ff036a42ae39990a98f06209c43c50a78dbe17ca852c19106750d6632f858086af0d642bf8356a147193c33350a1832e071a84fc327075542760cd81c2a137022422050998b4e14fc2c285baa12f161c25d8468a12b025c04d8580a127011c103509183c207d2847c04101a5) (q (ReplayFast.packedGroup 6 0x4a349458bdaa52b139c2a1815d0d72164427e51ed89da47b2946c0b3095e0492945c5a309a61c8c34786ab0c6a1b9a93dc5610ab2069c0d4815702ba02cc5f48bdb24f313b43c852378c76152403383f5096610628b8c5b522e12a562d38325243a209441387d307620b4c2d391b9072a4a440cd85b50e0e0724448916f01f629043698a95250213cc1738a3b02c20552905c5a724f545fe2da917f22e30e6c8b851d787b612028bfcbc5179246e448c81c9146a2dd62c585a70a8e0ca436992810b762f0c40f882509da16842a78865104e1dcc42c86ed0dd218ec3558bbd0a1214341ec8157177e02cc0d64b6d8b461c8a511c5a714452da61ef850896cf1f3c1d84b65904a209c3e983b0952b28f444a8547243a04049408825004228ec413816309da16842a7885924661432511d23724392466905891903b22a545b38b69123216bc5118b6506de2db45ba86dd24dd2c0e2d6917e94472d9c1c98327123216bc8eb8b03031616b4905917116ea1b4c1bd904307562dac0bb87cb0f9a15640eb8d9d10e22194511877d0ee606d408681a8a4eb45e48efc6e924f2218a8ebc919039a482a5b4c919241607645b451998dba477a5b4cb6723322d945b48b751232482c0e68b0306ee0e7c82d51b3a13e49b48d787cca3332da45ba8919215f16bc93150ab872e066c857929096d3246490581d916d12dce1be8b718b5642aa5b4cb6716d22d9454a8b6d8da616ac1bc86ff0e6621bc43887710f9624642d7920b03220eb40e681d70aa62c0c51190ad01c6043c5b681a90996160c2e24b6fa4921ba25b5c5ab23652da61c98b671232482c0e68b0312370dec82d4919a416246448d8b710b4e151c8eb928b07660ed48cc8b750b661b7493491710e7e1cec5b98b650cde15ac2bb86f10b1248f42dd86ab0d66207440f8b6f10e221943fc88130ee6218c54a92750e3606442a681a703520c7c5b481570c5a14448fa83e316d6117425b85630d0614642478b6ca3332a549468b6523ae482c5b885470b4e162c2dd881d10e24662946d28b16e2475c1b29294a517475c5b8928d16ea0e349348b730b12151c2d385bb103e2194431928b24da2d9294cc2b306314a5e1c6925ca52b2dcc949c6f3251d4a462da819b038d4a3e35a923ca51b2dc48eb85470b4e2a542c585bb103a21c4905928b16ca46668cc81cb16054a2e8eb928987060cbc1dc52878166069292cc5b324b1488e2278580a3af488c5ba86dd0b66475c943836f24b30e5c92c5287a4462dd4942c6dd250716cc937c70123a949962d99262a447475c1b98b710b4e2d9c54a921d104a209c42c87d30da6151c48c891b213e0dd41bd837916062d942da819b038e040407d832725021ba45b786ab09da16842a7850d02c6058401051d7a5062d945b885a7152a162c90e881f10ca218c93792650dba16cc8eb9222a507499436e85b323ae496293ec6bf0be549965b88b670b4e2dd4369927d16ca1bfc1bc9264a503151c84c86b9230549f65ba8b710b4e2a542c5921d103e2194431927d16e649fe35a9178a4fb2dc42d38b67152a4874412882710b21b4c8eb85471232246c383927d06f62c0c2da819b038e0d6c1ae809f02020b9c01083270dd21aac35c8b6f09da16842a781630a1949f65b885a716ce2a5493dd21d24e3209441387d3213d475e8eb837516e2169c369839316ca1bfc932c73310de21c440e921d1529486e2d385890de6486a905d271152a482c1b88f20a49f05742c886b92325482e932920b23722c0c0c5927116e6165c35a927b24fa2dd4379871910d6209c3bc924ea4fb0e0c2d79170a4f70cbc905527990ca214293bc779104e21aa938d2650b5e154c90a5265a4ca2a52855d0ab036549a636e9270a4cb2dc4932926916c949d636e838d24e22dcc37c87190d662dbc2768191034e055c35585b30a1a15ac39d52738a9e060a938c5b32445466637f9198a4df2dcc936c6f924d71ad438c52698322151c2d3858b0b76207c432877324160cbc927c1a702ae493a932cb710a8e169c2c585bb103e2194403877324ca2dcc8dc8b030316482c19792570306153c5b784e70d66057427e526789ce1acc27e5265a4160d941ddc383065e0eea931c39722e149863698379236545f60d9917d075d49062d79260a41749042d7920b24c3154c2e4517ba2f60eb292ec5b322e149663869258a4832a545b88b6724822c0c92e925f864e3c4a92ec5a7243a209441387d306460eac1ba837b16ea496e34285b30dba1cfa92cc6850e81495e0ab81a6a4ab153c8f852418b6a47dc1b58f20a417160c54a920b248216642ce8b0316de2dcc0c585430d66494e0ae9192a4a302cc0d4524d8ada15940e1520b952a2dc42d3921d103e21943b9858324162c0c0c581a702ae4934927c1830a9e05745b7524d952a2d9c5b885a7243a482c5818825104e1f4c2b5856506460eac1ba837b22de2dd28c3c5a7230e4872925c08521a1482e2b68565241548662d79218a4934334428524780fa01d40105245864e490e35c86e8a4070cbc90152418b6a15b42c185990b3a070c5b78b7306ea0e843598b75247f1b4c8d0523d8b4e151c2c4918e8f7f21943df46898d1248e291dd1bf109d48e636b86db0be548de8e183aea46b153c28652338d561ba2918c8530b0e48b642a922ca45f16bc26e85510b89) (ReplayFast.packedGroup 6 0x2464284917d25b24b842d7859d0b8a465425484e3099604a42d6832b25c6498637f9260a5c729045f382d301c61d9a96ccbbb176e4b64195863b0a9216bc2ce85c506f643a427182d314654b865f8863b0a920cac36986ff06f24b7e376884f25bb21c42d5886f0e654b6e2d79214a5b32edc8ca8b12a59b4a1496651d58b664752966d2cd17aa2ebc2a392d6a59b169c2a292d525ae253c4a6832b243a209441387d307560ec41bb82d31646290496692b8a5af162c2d383790b76209441387d325694b562a285a717760cac90e863b0da64b4e8c086eca5a3162c37f819106fa472e8e585170a2a2dc2967c0b31b914b3626d81c90b6a03d40e081970332491c0c0916d027d4ae60e485b501ea051c0e0807500fa43560cb90d4a2fb45f458a850912324b3495c8bc48ecf019c3b352cd962a2eb40c8858b258a4a145e452cb8b661a0c1fd84c90e72127c22a92390c861a5a964c5b30dba4752963c5b30d061ce429c80f909494b162a386ff06fa472a95ec5b5257945f68be8bc922df1c042da83a122dd4b0e2da856d257b0e8c0e15263a3ee1f8a85bc5b5216d49460658020a16f041c85b44fb89ce13ea8bed19522fa2f12916d22d10a546562da859d0aa607342e4517d8a122eb448c83290da6151c2c586ff0b5606448be887110de1ccc39888070cde28d42dd881f104a2194413877310b21bb431a863b177a1a3c2699251177d45f62a3858b0b564652403c1c90b6a0dd407a81c48ff316b48be47ed8a4a1bb23bed1850f9914263fc85530b3a16bc284818b257a17240eb87ed0efa1524961477d8a2e16b448c837b03661df443887cb100d2f3e19583ae900f0dec917832b0a920ebc1698a368fdb1fe42a985af0b3a17240eb85c50fda12a43fc84cb0ff216749178509257a16bc48c880724c60b4c0338bcf01c61d9e91b81270fce21543b352c38ff216749179263a4ca2f525e7d26317cd201e9328a408fdb142495e87f912321674917837b03160c94369909f16d61f343e7855910ca21543b9880710a6069c3f686ed0dd2055c31d86ab23de2f3a960c3f508314afe8fb8762a57b246428492b90ff14aee2a984ed0a1a055c8f690e1177e28d4943c595250d4ae62a9859d0b5e17242e281d7251728d425485ad245e132c26b92b9177a2f045df87e301c60fd4224887125154ae691784cb177a48dc5e050e183ae43823f6c5910fd9464e2c89192a53b05740d347f9a4ca246428487f9253a0cac5f8837b0da6062c84f8b6b16061f343e785590a2e219442a8773100e214c0d387ed0dd2055c5f492b78d5648d23a4c00710361d2295ac325075548d627685a1246946262d69188a5670dec1d552a9810a4a962708146a53b14243fc8919035e4a940ee926525394626367852523120c6a94ec5ad243a20944138859103e21943b9881d10e21df419585470b16062c94e84ed0a9e4aa435586ef0dd218ec29286d317aa06c404284e101ba06a40548142a53b16b490e881f10ca201c2a3858b253a4ac61bd920aa55f138434b52a58a1216b490e8825104e21643e9881f10ca201c3b9881d10e21df42a3858b0a1224641958ce5254a0ec41d582d306f6498c52052ab81662f7a952cce319ca14240c5870712324aac2a792af0c6a18ec95486ab0dd21b4c9318bd5010a13849528507087d4aa62d092a8a55f168437792ad8d561c8a955cce512324aac37686350c764ab404284e11ad610fc11e91011db14ab63f68bcea557062c2d686cf0a4a1b4c0d983750e764a763f68bec8ff314240d78bc50ff207742a3858b0a12062c2d68919253a49945e486d30b76207c4128865104e1dcc4038859253e18d431d8bbd010a13842aa8443087e14c488092ab047609161228d78a5571ba435587ed17864aa60d381570a194a762a3858b25392dd685b8bc08ff32f143fc891919ca28d49318b7517914a9e40f92a390ca1dcc0d447f98ff22f1294fc3290dd91fe63fc929f0a8e14240c5870725464a96042855503014a8e042855509c2162c49d893d02ae4a8439186ab23262f0c1ec816102c6120421e80c522a14a862708b668ff3142494f85470b16062c2d68919177a18ec95084a9099e136c2dc8bc1177e207440f882107ea1124438886510aa1fe43b987e70922106420980dd00ca0f2c1e68bc309da153c285813f02ae02a40d252a18e0e3cb45de84b1096e2f045df844f08fa1c8c30886990d2a19fc324529f8a8e162c284929d8b5a16845e1929b8b76207c43288070fdb139c0ae87ec96cf15540428149028e025406c804103012c6e0b68ff4962f214c42a8b668a13142454a859d02512036413880c8fdb1ae427e4129962a16bc48c85530b9217140eb8a0f05a612a491784cb09ae2c5c58d8b1900ce48dc05987ed02521db63eb876ca5171fe424851f790e21fe26b8d0951abf00e40684a958b5e07348fb45098e0e2a5458f8919162a0c942d38547241648741ba8825104e1f4c42c83b105a6283c93d8b230da64a0437486ed163a1aac31d8243046e168458b84ed0a9e14242869101010a35c40b68d5ea4f716cc8b7517f8ac215640d3517185f2069a54ad17f072a246454a832523724a4406e8707039228f416983b10f961f343e787d110e2219442a884910de1dcc42987e70ed245c45f885ab0da6041c5f1923717a2155493d87310cde))) (q (ReplayFast.packedGroup 6 0x171285fc0470a1d42b61e190f69aeb16a497448718a9e4b2a432c1e52251217e300912c8ecf12cc3b3485d8b22494a42ac59722e9214e2d391f8909b169c8ec484b8b6a435a424c5a7218d211e0c992c4907f16148d1474385221d0a41dc37d215912962d884a4905f169c8fe41f58c1207d2415c5a72439209e1158d74888b08c422247d783ca4472399c1e5224d16fe0e690be836b16b40da420983c60822172c5a70b7d079e0f382e484df0794137426b83ca09aa138c1e504e109b60f2826c84e7079413943d387860f4a1eac3c307a90f5e1e183d6892316a424844fd89ce13f227cc4e709f116f62d385bc8b5716ac39941b98b5a06e20d8c5ad036106de2d681b68e6b16ac39a47318b561cc224bc5a9092d12562d48494891f16a424744938b52124a3e1c7d70f851eee3eb87ba9027209c409476b904e1daa3bcc8270ef11fae41387ea800f21340034751909a1d423edc85f0fb51dbe42f876e8f13217c3c4481b90be20fa3f9c8490fe51ea642487a88ed321243b4479b90921e6a293c8550a4d206642a88528f6f21543db469d90ca1a723a2c8650e891fc643287f08f6b21943da47a790ca1e9a408c87110211ef643887bc8f931f2442348178f9220ea3f0c7c90fc1200e40d88028ec3206c3b0475390361d4a2e9c85d0ba51a76425869c8ba720ac2e94815905e174a2b1c8190ac5204e40b85629023204c2b14745902a158a293c8110a4d001e3a28006a60b1b4c5b9c6ff03262dca981c61d041f078c10741b38b5a06ca2dcc5a70b714c0600c82eca3db15342cf91ec8e6f16ac39b4b698b422da23c8c5b30f2113662d784d8a5cb155497250b7899242da8b9c5b522e54bfe0ed9218a42b16cc90a4605806a18128aec1e522b943b630990eca20b07bc882420583d208121f4c3c507d10fbe1e283ee8d5313c4354415589e60552100c1e90401080e0f482028b9716bc2e545c98b5e17222e3c5af0b8d17162d785c48a2313b4288450b89da142a287c4ed0a1d11661e4845887d70f141f543ed878a0fb2250c5b1094117362d785cc880f0f1c203428383da0a0a251c5b10945127e2d8849e894f16c425347418b661d0239cc5b30e711cf62d9873c85db07bc17641c58b6a07120e0c5b50381070e2da81c28e7716cc39d473f8b661cfa97ec39525214bee1c69268a1fb07b487e50b58aa242d2850c5b521414be60058108a5ef0e740e3c5b5038d4bd620e869287fb0ff429d52e98362157c248523b889e120a918d23b0dd118ce10d8632a323162437986d325d12da627686c116d11e4636d91908a1b1b4c27685a70f2214343558bbf24621ba2979c6c10d7e4742976c2ff06023daa965c183030e058492351c78b6a471a89dc4f71a291f9635e87e48fbb19a489d87dca537165c8f148638d7a218a945c86b0feb209c3fa47e589ce165c3f25209901a21aa8d5c5af2411465e0c581a6a31f1bcc2cb87189c7b169c8c747e58e3205748d540ef8fca104a075c0eb01de0082412c6b50ddd1dce09487730a7a154c2a78bc517864a6c5e34773904a1dcc2d98129178e165c49d893d12324a2c2b585990b362f0c5df84e7232e0dbc5d681910df24bb42e681d7146a035c0598e291c7a12bc9658bc0a5db138c26584dd146a2f045de85a9089248dc2b187e310e2204a8cbc825215e1dca71ecbbf178624f45de863b079a12e471e8e370c1a0fa2431c59724a520964128bc48b77169c2dd4825923204a45e387730a8e169c2cb85bb103e2194431882524da2eb2412c329178e1ad43868bc70a8e165c2d385bb104a209c42c85b30dd21b3c8cb52e98a8e4bb294dc5a70b2e4a6a916c6f924791dce5e486d302522f1c2d5859712321dcc29e85530a9e15545e28bc3177a1acc31d922d0dc91dce5e492e90ee62f1295dc0b31b892dd60e681828ee724641948129178e16bc36986f30b2e4bbc5e1859925e6145c2a48bbd09ba43842e38a35039a2c540c58b7510ca1dcc431918b25752dd62d5877f10e606c439880dd01c619bc5ba52f382524bc45e3509d8b5e073484e52f18da61bcc2cb86b525d94a2e2d785c90b8a07340eb928b16294bbe36986f30b2e150c35992ed8dd22144975c86510c61c62974c129178e4a4c5e452d989624b0296bc825104e1f4c96ac32b076148160f49204a4df055c8f7517d82ae060a437c7050e0617ca3f3c56d0afe1ca2284c8550fcd04a68be8509123204a4295852f24de21ba966c77d07512f5638092cc90df1554437477b8fae1dea437c53d0aa6153c96a85a70b1621bc96b894f129a2f545f6832b243a18ec40f88251042219441388550ee61f4c42c87e723c64bac1d886ed0dde13dc16985211482104c25492b8a5ab4b645e8486fa5aa2eba094d17d0a1204a4942886ea5cb0724971c085030121be4378918a16f1a1c85b486f90de288e2ce922e90df0cac97192e50656169c2a3921d103a2094438882710de1f4c42c92eb17762c4c1bd8a2306560b4c51984e125d14bae96b83ab06ee2c8a974cbbb16260dec36987370dda19bc973c6350d2d4b8e19592e325cb2edc9308bf0a5c70cac2d38547243a209441387d307620b4c9718a4125ae28ca971c1c9010a138407a814682534a1409452e189562f6a966c36b237504a648c850922fa4b340948bd5175e0cac930c5ab24c14b669708bb68253) (q (ReplayFast.packedGroup 6 0x2aac5e38597039a2c540c581d7146a154c86391ab245e12a42658bbf177a2f0405993af8892038c1fa8491273b4a8c3fd53918d6a41c25e2c5e10d8924f61e68e3b0c220fa23b9c50d15562f0c3b98bc6927702cc7264773839a2c540c5854310c514369d7854f178a24ec49e850d27ba16843b9854727be2ef4555858b2762055c0b0816327ce061c032808300f228d401084bd0b7620a43b6939127d221240918189031603749ce53e9815202cc5df93c988a612129c8cbc51556162c9d793dd0ee6151c286854f27ce061c0418a350b762084284881f27be2ef425e93b102ae0f2c9c88bbf07c64f229f3c3310ee54ec69ef8bbd178a4ebc9ee85470b4214342a791ef0d564f9c9d89272a7cf2f14555858b0a8e4dba9eec50d275e153c5e28bc70b121dcc9ef8bbd0a8a2aac19885bb103e46149ee8182a7cb465c9f0d0c50b754f7e3b9850d27ab022419890d0a6df21649afd1e50b754d3e35086c4975b038c72b450da75e2f1449d893d175a168455581290a1a058c0b5816d27be2ef49f086bf0d82141c103934f097a12dc51a935f177d4d3e2868aab178a162c9ef8bbd0a8a16ec40f918502ae4d3c9ea8bbea69f4ebc5d6850d02c64f8436082070a0e1afc5e28aab0b164f7c5de85450b7620748fb816d02d6055c09485a109da24ec49e90b117820fd49af81dd269e16d424280a901a2212484a819126dd4d7e26d826708fa19049af53e1a75e153c5d685a123ce2aac9ef850d02da05ac0b1812927c20fb488b93e38c1a099a9f0cbad275e153c2d091e7127a24ec555812907c64f8432093cca7c34ebc5d6850d02c6153c2d091e707c6081c555816d02d6099c09453df8a1a05b40b593af02c62eb455581290a9e2da4323820704cd14365e28aab0b162eb409493af0b42153c28591ef0c22151c2dd88210a120cc4286818527932ef41e58aab02524ebc2d08bc500ca020c03f8a3507da12f420a83f307ea2f04261844f090612845e4c09501a114365d68aab025202249e48bc5175a4ebc2a385a10a9e47bc355893b127a49e42868bbf1792161c38092f30b761ce441086cf27b320643744bad978a2f1c2c493d9177a15142dd881f230a2aac5d693dd82ae4f6e8bf928ea44b1c343a04bad978e1dcc9ec8bbd178a15142c485bb104220649ed8aab10521db4284881f235e1fc48c293af0a9e06140328083146a077425e85b5244a4c1c5d6819b25fa037409180b3177e167c9ee83e30a154f765e28545275e153c276893b127a167c28583cb082a0fcc1fa853b1782130c227849f0b0218a486c52258a9e1aac8f8850f177e0f2c059922508d14f6e35a93b0a7b31dcc5e28589275e153c04485470b76207c8c28aab251e0cc48bf93d782ae06129ead197035a2c5405981c914694f4e0328186a7a30fec24f53cfa38e21c29e6c86f0e454f2e044833121a54f2619190d2a64f46148d79326a78f167c8f8850b0d560f2c90e53c59032142490e53c3889220429e0c4db0d314efe02283eaa77b038c0da53bb87ea468a998c5850a7e12dc1e69330a66f4cdc27e53b9838e4ede07d810100414ed606e93b38986113c99f4d7587ea35d29a7c4470afa4d3c24850b1898642c29d7d3af17891e562e98794a5d71bcc97553b186461bbc31d833112314ebe5e19099103e433494a8aaa894b1a1c25253ad8ce244ca8e7d1cf0b714eae041817ea753020c0c346a985d21aa29d3c61507e14e962918490a74712b48d153a18a4212429cfc3cb08814e760e08b14a73718d437253998abe06c29cbc54b0b3217229cac55109ba17329c9c3cb0d56479a9b1c54d0b42134c93c83d926c54e460599366a71f0f2c234538d81c620ea9c5cb6f09f94e2602283eca70f1a1c24f522b891e48ac3985385a19a13f29c1c50908294e061ce81c2a6ff1b741d0831aa6fb0f2c0ab850aa6f715ec2425379815212129bbc6dd07421d029bac0dd038d4dce23593718fe61dda9b7c707175935d60718d74a6db1ffc3c0536b90de16029b4c5250dd14d9e2ca91850fe206949b2c55f08d14d8e23e848108a64d8602080d0a6bf11442f9535da52a1ae45b7535b8aba1cc29acc5610b5519e62f984550cf2127a9abc61b0c9617dc31e8669103620d29aac6f30da61cc29a9c6ff26a31b4c2d5526f8d5649ba24ec657093a11629a7c0dd25ed4cf61e6933ca69b114c23f534b8da6486a9a4c3f509214d1e01f83eaa68b11442c05343812a03629a0c0f9028d4cfe34384a2a67b16143599099219f433c27c533b8b1616ec0c5881d21de06c299cd1c10b754cde866881f0b754cd63f9880aa6670374249533189f64334997c81f0b7103be2c683cd01de13ea996c6d326571bcc2d553298afa129a993d17f0e314c9630883eca647492427c46cd889e127a363c6cd0bb21b1a06dc0db21214c861fa931f8892124298ec55f09214c6e2c286b3263316e486784fca62f17f498ac78b21214c4e1ce92e8a6230dd40e3530f8e922052863c54b218d4c3630683eca617207c984d0cd25294c1e2cb91d2a5d3084416552cb84220c7a90ed21d0dc94b1602592538c2a081a90ec521082547f6877881d05c947e63808738a3b34bcc39c51a38892123a8bac0f525f944b61088318a25318341f447738ee62aaa893c3fb0875447601d803f0a1543de02d853aa1af055c28750c78b32) (ReplayFast.packedGroup 6 0x54be01c812b29b154b617d82f11e9954aea9582fb05e23d92a95cf7105ea4062a94ce7b1db20bec789504f9d863e2417d904e8cff19fc200849eaa4f167c22784c32a4b0f8c23e536b8b464daaa91c4310c1a00fc1f755218a8a12c42dc409d829e027401054cd8a8a5332a8fc54505c91cae2fb872aaa3b21dc43c87ff23ca123c28985b8aa37153c03e8163030154662c591c50b75545e01f860d08620fb2a8ac29f00860362a5ac5a10b460fc26bdc6110e4935be25b94b49adb35bc11b822d048635b26b7cd6f047a089c6bd54edaa2a3ffa6b7d4ed1add54567c082931c61544e00680d2aa23007400880d8976328cc55480b317614c6629f9318aa1f1db4414550d8396070aa85c4c10b8954260ec92daaa0b184c1004a47aa0a02dc0588a46aa0f07cc3ddc6b90f7554164fd80b5157d540e0219102aa03043c08e91cfa39e06c2a7fd09526c153f67f48ff505e60bc417790151d4651d47ae54fba30a068aa7cc19110b94cbe95385b89f1b461499747bba52a057440787bb06113d267a48f8d05163d6a6f0cde11f1a0a5c7ad54f785ee3b22a7acf5d1bc60a5c7c754f3866e3bcaa78c2ef1db153be7e582ef1e9541de14a8fdc9fab3f54802828b20ed515ea2b86eca9db08c479a52d3a5a616eaa75cfe91ed20a5481747b9a3921ee279fcf3f29d63f941438f64a9d70a2c1478f4ca03700640b24f3f9f863ec414a8f3e9ecf4254a5c80d09d4b479c0b24e819d4a406c7b382ff1d01406e17e82fb1d553a9680d8ea506023d7a815d01d20621b8c81554e980820592a73c595016e06aa0d6cbb70162292a0d1c1a30ab606b2a72c5470b75538e2d086c10e45538624985570b71537e323943c8207161c2dc40fd820603f401054dd81ae373aa6dc04529b302540695227903e1fc48c2858b244d535e04c80d2a9ab139424dc69909361a42a69c0d71c615346023804b0a154bce9798694a99f444413654cd8b1216e2a65c1130921532636286110a15531e2b5856d06b9531613a82a6a98721bc9a754c18012034aa5fc4a30afa071a93cc54d24f152f631a86eca97748cc28754b98082011428540eba94a03ac0e254b781da03c401046898e761a2439e5493839e524aa5ac3cd0b0a43043f8932ea9671bfca1454b18af611f2a57c4d5087d52b623e857b16d903ce20180f3094152ae14a8f44a9531ae47995479810e51e2a30c6d328c1529e1da9022a94b065c0e154a3a7620f4aa50c4e10291527e0cb8154a93b09d4155549b8c7a01b43a98838a93300e4069535d8a864d72927c543249d525e13a8356a92b1c1c1ad5493871e524607a81c4a91f0e3c0e2548d8d0a1a42a22c59b2889137e2a884df0b99522e3598f32a89f0d8ca27548990321bb2a43c0b30b2a06a2a42c3cd2101520e1e686b321012dbe5b784f8a9030e4439f547f8d6a48b28efc58923bd51f62c791a78d66469c27e547b8cca1c6aa3cc64709c210fa8efc6b523bd464635a91909e873d0ca3d94791f6951ee14382931be151e61468e029e873d447a182891bb151de2f086c8a8eb011ca39c613040d51c62ac85baa8df1cdca36d1c10b7110ce2c684fc884710cc211853aa8d71894311853aa8d3184c36454678c161c92a32d07120460bdc7c054638d725182a14d4290b7151862c2938aa8bf1ae42c6938a89f70f3427d545da41245e2a2dc6b524631bcc91885aaa8b31ba4a2bd1810b7151561e68bc2a8a7024c13554518996172aa27c385289b09d41ae544b84ea0a92a24c27d0be5511e2a186b30b1e4e2aa22c4d70b95477e8ef926ca8871e7c3d654418322165c0d4543f9b4e355408c8e52a87b0fec2648442a877151c42454398b1650de2a393e0a32f162c8cb54138b16504c41554358e9619a2a19c66921e743cc1375431832206a2a17c36527f9467e379837d260e467c2d5542d8cde1a42a15d40d17e550a696e881ca84f168c23e5425897602cc42454238d661ba2a10c59128264262a0fc6b30e3150769859098a837136c0a154198086034204fc09f0041505e08384a6a82b1bcc3f25413903e46148cb54118d0e1a5aa07cab9281b0e3492d540b8ad21712a04c4c30d29501e2548698a80b0f242c05403865a0ee2a00c6850e7d4ffe8c09098824f019c09353fd870a0ee29fdc5850b714fe6341849ea7ef1af48e953f5843200829f9c6d30dd14fc6108825e8427084c12e4815902a1f7c1e953efa2120f4a9ccc0e32732124a9f6c28106b94fae07181b0a7d346bc2c78718a7cf0e241dc53d3846a3fd29d8c7e10f1d4ebe8fb8490977f4c9c4284aab831606ca51ac4070a751dce36390708a1b14343b985530b9a138c28687730aa617242cd8bbf1556488451a533581c64d225e1c58d21824cd427c4bc181660f346e34bbd90221fba58ac59b09ae171a3fbc32327a51dce28681d7039a28d458a8aab03162f0c86384a927622efc2ca80b30ee62ef426593af17811dce28681d7146a2aac9d88bbf016616545e190c709521dcc2ce81cd162a062c2a984c71782038c22487f702ae06949efc77121de47dc9eed3a503611fde2ca850b079611a43fb877b03514ec65e1850d25f3135c8634bc7a12a03425e1c50d0ee6167455581cd162a075c51a85531786288c5de91ab0b8a2efc06b84cb01660f345e08e3b01c60fac6d5800925f11dce28687730b32)))) (q (q (ReplayFast.packedGroup 6 0x184c102545b8da6516ab2ec4cf0945596e20184a6acb31c0439356578b6259561fd849caca70844b28c2750589593e82b83b51e654c8e31d858d079a4c8ab26c6152271592ea9e8692ac930ca437456478a8e161c35c90cea187430c8e950dd89924372b22c2112c8714bc18f564186fa4d4a680c2cb1a020b22b00c4c92c0158fe1e6907aa19f12dc1e690cf0b7158f630986c4ac77199438b56398976040ab1bc6b909f944f6196913cac6b18d41325121850209fc89054b386fa52cab19c52f2b2958c688e8180ac5f0eac58187cd0ac258b68d7926aa1d30dec3fc851721d158ae22480e303624db4248562985a20ec2b13c37b160615845b547f98da60dec1d787f90f96158496e5625a1de46fc0da856126a1588e5918be701c62902b10c685073e0b2ab0fc6b50d72311ab0ecfc90dc63f6ab0dc2830bae081ab0cc3c709de14eab08d611095a2b6ab0bc5b309da16843809094ac2b030c0648020ac27153c0b08180ac2312ac25b8af0a647150c991560f84ae10ac02640f181e20864af355939eea3fd482895931c494026824905508ce38927a4cf4920120a541438fdaa01340441478fbc9f733ee414b82891fad3ee680482911f7158362eb85df0c91582e2978182a683133c9a0507d879a18ec83e4dad9b7236b414a8db08a6714cc27882ed06395826af48186abcf0ffc03155cf810a579cae7560780ae00e404552438a86490ab02c4dd0b8d580e273858d0e8901ce47088e3004101c6038800100e51b9e37385150ddd580634393d0abff1b4c2c991a18d6a4682991d3230ddd57f60418331030d57ee1cf86dd2bf30cc49654b6f8a9216341e686b916dd57d61bc95f4abef1b4c1bd91a0a1bb1a1c86e4689a9c61a22afac6d30b1a1acc8d055518aa2131c2e35547873a0712266c4cd0b8e14b4250857d038113ee2c684faaa7f0a64aa34bb1845a54fa523ca47176151862a39460a67b151499e40ef8a8203baa9cc2892a71361611d8d84a633161498c554d846a5532a8ac2ff2aa11a76274869ca337062c8cd471d8c221c72a85c59b2a1507d604c951483c307840fa55998a965662a84c5532a112da62a68b68abe71bfc1bc9350aa6b0cbca9a55f18a86218aa10c15d2841572e379837b239549d619d87c10f7e1e0c43995caa29307649cb438783960e1a24ec4ed2291123e25883f5091d02862c080a109391086369927480b7016c210840690c7218c2b087e4abdf066c2da87070b461602af6c19b038157ae2249536abd314bc18e55e78bc6176c6be8648abcb1ae435a89d6abc707cca7a55e18a6e1602aefc4db08fd577629f947cabb7152c2cc91e6abb302dc451439187220ef2ad4c4d52b51575e1e285ed0bb6153c36291e6abab1bfc379896aaba71b4ca5955d19d023acc1778e8a9b1315fc3934d7d89c256a2413cd6d1b12209c79c82351af9573e1e283c70aaa1102ae6c7210b01572e0c995c986fa571e2d595c58a4a06caae1c011003a034406c95c189b6509a1a7c34f0b0156fe17795bdab763f2414a8fb2ab770a1c1478ff0ab731c1c393509b8aaa0f141e38647213556de2d984ef078e56d636e853aab671c1c2c053bd86fa4ef2ad8c4c3284d56be1e295ad82ae56ae2a7850aa84f0f141e49426ab530f141e380850aaa10f2ad3c3c50792168c24255a59c0238841458deeab470f241e393f89b1335b46c48f57044a3e6a73ac585254e4fea738ce7505ee39c2ad0c977079a260aacfc9bb134a0f344ef51278992449aacec66f2b3718d434855998b32142aacbc0b101662c62acac21107260c7a38ec50707dd1c5e38b85590e3948562a99214a637151c98d55838316472aa9ec6810cf617ca9fac21106390d7e0f781ed06bd343e33085f2888b0154a9e41e383c6111266dc13901a1080e30780430405333e2d785b50a564fd40c14ccd96ca4262657cccd19b60a546674c9599ee14d429b852b192a32ba679d5830f41195632a826c995b32b46878cf2ab2708dc14989189a1f0a4c6874d6f85323502699c60b0c91342e2a48d6e992f183c12c803d0405325614c8d329923325c6488ced04723252648c23f0466324264bcd0b19de08d464b5591886e022aac7c2c9026204229fac1dd026e0612680c27727e91d0e300874299cf193c1374c939926340464a822519d9324e649822104563242649cc93046a339aac6c64b0cd1562e027806cab13084412e558786360abc18e558585ae1ebcac1c747222556060289568aaff024c137557d80a2083aabdc4110c7955e632a826eaaef186c31e55758216034aab9c0552ad155c602a8208aadf0dec5bf556d80aa083aa67c64f299e1e1aab5c787225e0822ab4c61f041d559e04a8108aacb015498141a58316162c0d255638b7a0b942ab851309215586369883aaabf151c17253fb8a7e4feaaaed2a70b79556e2d785b503b945068889140aab3083caabc63d2aab205c3cb555380ae0422aa0c0932a820b52aa8c2fb1efd361611b823d1b09553e1c7950caa9b0a1caa5c02921215526030805d0941551e301954521ff43fc3345545805e4242aa1c42d222d5506a21826eaa7f015430e953d85b2448c10745d18b9e1744334553b80da1f843aa5539812209ba26cc55303ae13628fec0e3096a47f40da553787ea12c424855358aa607640c15533820e4bf2a98c1d5076d) (q (ReplayFast.packedGroup 6 0x5c161b68f1eae0715ec2b5970187b211f2b71c55d0aae49aab70c5890b755afe2c49458ad5f4994606923d0dba5c1aa2cc54728b15aae35c96d8a91342bca4480e5288a303cb6c86b9272e31b2b17c6b90dcd588e2c0865708b152269b4837524b51d9e1698766a6d31ad419383ab0f9e20648b0962f0ab62c0a8b0c51726d126764ce8b0299031a2cb5648f38a4a522245ac3a507ed198e285916123dd03961d280e507ef0db47904159a4ee06a2072d26507ee164c35a95f7064e0cd407281af1902151c2dd923d103a207c41088290ac21bdc37a8f3321de46bc40c87d50e2e58ec37386e90762198c31a85250daa06c40ac88b52c4623cc432968184ea3bcab11d623273f1a1c34848b58c6a042c5d88ee3116a22e62708698916b2b8c108863b154d056606e85470b76207c8c2845b282606a40ad8159015202cc056846308ce3cb479484ff0a061844b408d6b027e013c45a88b9261d32061fb92650b261ad4afb832701ca4e5c7898f3306622f145d48c81273e5b8c9efc2d31e094e7ea8d80852cbe4e767828d6b046a3b62640d6e10c7634cc79749f181c611249ef81a893db0fcc9cf499f84ea0aa24cec7cf0a2e5afa1fbc99f0b0e151c2dd88210a12207c8c2833501ca0c9c640818b2416504c0d4837b02ae056c0ac80b7016602b493289f113da2fcc53e8f1304ea153c1988ef303022eac1358065010a1e844ce8007096e18ec1fb84189903267c2c385470b760c9c41487d524ca4acc580499f81ca5abcb8090af133d27463be83b0933f16540c585990a9643c4b519605099626742a4899f06f629f464080b3273a4cd24cfc18b0a960c9c84f8b030f9a1f3c292918510321ba4b5581a6933b0c9c4cf899d13a23192b80c0e50b32152c19390af2d462c04b028a0906f62b848738aa52daf0e4c1988f0ead5f0c9c57e89e113ca499464489d18d6e145cb5740e593a2039436383a524bb0db485cc6b51e3d274607289d1183a0c9c1bb8193074a0db457c85952e025b6478a8f0d0f9a0c2c8c291711e0d27561ba873a93a3039436383a506da27443598f1e93a303942a186b92dae217456340e5ae0a5c2407285870a8e16ec41487d513aa274457c86b7213e321c1ba925c98bb0e4c79240e58d8e5c0cb8480e5190631744ea89d115f2152485c86b78b2a062c19386d306f64f64b57909f16d61abc35b816702d21f2c3e687cf0dfa46fc8c288190e6e069c0d486ed0c36056cb86570f89c61732b86c0ad261d21762a186b910b95c2e369837b0de62daa072d7052e12320c57c859501ca42e68578c8681cb062c19389d113aa1b4c1bd93d92c4e0eac5b586af0d6e059c0b487cb0f9a1bf48df90b92c4a461439b8c79034e19cc072815b261d5c2636394a89e470e4c791485d83162172b83c6f10e755c1636397038d6a3ccab80cc1d2dff0ddc84f56fd86560b4c1d7531f895a4c7ab7dc32917195bd61948b80ad375a6cb7a56f9879a5bd23fcc37b0ff15bde22496baadeb150c2c684f8ade7216c3ea83aa9cc3382c6c5810d1cc15bc61c992e8a1cf0b4c31d90e88ff31b4c3fc851721cd0ff636f83fcacc30a7cb3056efa23a0612b76c6dd072e4892b75c2370dcd202e2a4880aa6471acc99156e9866206129ecc37b0da6589c1d5851727b21f3ab73c33127555b962c9947aadc729e4b6f8a7aadc3318463196df86f657fab6ed0271d7e0bd47c256db8d6a1ae464144138a9216341e684f90dc6104ab6cc32703260ddcb6b851716055b5e1bb8193064e427c58196bf0f9d5b5643b87ff26695b4e369938cada3132c86356cf8da6064c1be86ff2d124d4443988750f7e206437282f306755b361939260ad97084413056c98c6a1aac37250b98da646fcb1290b90e6d5b1e2a884c70b89487688b82a6901713e440590cd0fd2214490e50e7a1ce1ba232fc65f08b15b1625790c0ad8743642c056c186f64cb2b15c0e30892164c2d6819306ee1be40da962b0efe14743a256bf90324da2b5ec3270dd111b6945846cad7712bc24853358972112499a515b8a96456a8a8c3c722a15ae6369921ead6f055cacc56b58a9652e4b4156b3868a0b12b58c86f0e4d5abe36996268eb31d643a753939032142437793930825500636e839f280158b6b168850a173037433790b88b871a0c26594510b861712b10c2112c4158ae2d6962aad5b1b7439c562b8892038c257962b036214643a2877ead57055c355915aad531aacaed56a78c8e1a4ab52c6dd073e1cfab51c4e321e118c60f180510c615a8636091eead3f1b04394569d88461922b4dc7ff10155a6622491f7102214648d15697ad2e2ff41bd8c22ad2f0ddc1be8c4cacbb1a0cb2e56958bba5a4e2f786c4ad23184c154568f8086597a5e2c5d517895a362ed85ed0d895a2e10894a1863e0c6436c82eca7c70214a504ccb99fe332c17a8d1ea74f012c9d343e987d60fa488b803f27c55a2636986ff06fa4b7ab43c04704095a160a882ecad07152c8ad93252b315a06216911d07d90ffe1ff849cacff43f42c0567d83d207b4152567ba37e4d42b3cc2c5063209a4170833ea61b10ac98656778a86499ab3ac30d058559ce297831aace3175c2f386c4acdf038c248527b871a49eab36c219063d59ae2958580acd3084416156678d4658f2b32c5430a92316ab31c4ad0205598604c80d4acbf) (ReplayFast.packedGroup 6 0x113c07c86d32cba2b5a933c6f927d1474634184db09b25d1407288d711a61bbc2a186b30b1e13d4042855524960604363832302ae511c93394610d9e43344048ad710a2219c37391d30c6a2aec21f870d0d520f6c8e846ef8dde039434184d9188a2b442a396e1103e46149718c2b10422064b0f93df232e5d2c5c352e3903e46142aa9225ae764b8a377c68309b6153c26c80e52bfa546cbab85972d2648942a486b50dde2e2419493df0842214462691af0dba474c92c8bfc8ddf0394341854f2bfa5d5c26d951b2d2648942a486b50b2e5b8440f8821235e206437796fb0c7645e45c656fb8dce1b9436996fa8ddf1a0c26d951b2d2648942a497572dc2207c8c286ef06465cfab49d1ed21ce5c0c3059692a44b5d5c2a795fd0d0613640728c2d2dea151c3779224aeaf546c2a795fd0d06136c2cf95d709da1364072974511a62a642c486b52e062b2c9ef885110b246bc8f291d32a422aec56785b1089e549c33f90d90b025cc60799144ae07153c2cf84ed24f20f64042970302c210f429a9151212a114cb985755903e46148cb57398c6a5ce2341c6832ea7154cb87575186524bc2ba7c0a927c55d361fa84ab08291a0e34180e50d8e587c799574b82ae5b9a412d61300411a0e41280e50d06153c19495fd17111a0e41283230d06151cb70881f230a5cfe939973b82ae465a412c6830b2e0394412854f0d6a57f4a8d8b892e7649946268f3322f2597c4338ed910325bac782573b97121ad42cb836d17fa3c7c936965f10ce3b4440c86e7046e3bda412c68301ca151cb7088211032153cafe86ef104a18d4b9d863b244a13840428d6b087e08f48958ed8ae774bc45c65225a5e230c2377c54f2bfa13b407285b30dba14ec1f992590a9e151cb7088210a12206440f91af230a165c8cb815725c6060491280650dde18ec9368b768ddf1bbcb9f8416a44b49b45fa468381ca5d1456685472dc2207440f882123ee46bc40c854f0b12151c35a926d157657f454c96492e7614843678397244a19bc34193a3159d5d26400878503610f461e8930eae8f165c332972324ee1c6aba2c0e515a55d0e9328ad6ae8315ac964573f87965cf6355850eae771b4c56b51d18dba0e5c8e8538f88924e3a8e8d1d12449511e2aa944702ae0602b9cc8190dc95cde0418148a7bf0ca49ef519da65a46746295735ab4a0a4414b8fb2ae671acc916573189aa0f6423f54238a86508ab97c4db02915cb61d6877d035145ee1bd917b2be55caea389350ae53189c324572781da04fab92c55703515c8e2ca80b703515c861bb9518ae3f15fc964571d832649d29fbc58f27ed5c6e26d8480933b26741d5571987c61442b8bc6f125915c4e22784c509054ef60c993bcae170b441d656d78b1e5a6e35995f6ad0303740a35677816206a2b02c3cd2d364eeaa57d4b901a501361f0911d2972534402651dda3ba06ca2e1c5c30d06132c2b4856b093e14e439c54a9835203740548144a77712ac9dd537188924dc42344f238a8e5b82629c58f2ced2756895848081cb314c072837b1e4a0c9c9308f2313aa482c1c98ac693ab0dec792832724c21b4c6108afd0316427c79093d916d61f341a08559230a45c478540e5864e27546298f131e46039463a8c89295e1b1ca548c86a95f0c9c2a78b011056504c41081570662206493c91f11756319435593df8c761b9a873c3d9010a52ba791c6b513aa0e9462980e5064e3c8c79096d906da0dcc14290e70a8e5b8491e881f10421bdc8d788190e2e1b9c2fb8669107a44441369680a1cf0c9c789970b14f60cc49ef8ba89e4703944ea832718a60e9435a970b1e661b1c7918f211e260db41b980cd066209d4a8d965f05513c8e7998f1318e6151cb708331104220a4a8d965f173220643ea8ed90dce08dc1d84c53a88a5c4cb8b832713aa03945358c7506f649846078c530d8e31b435c8f2298a7154c07289d518ea0dec2cc960518a6439cb6b8b96ae2751144ea80e5272e5c4ab8bc4d92e2e2754b51832701ca31b463a86d324862144866929515d55c5e26c9716a8b70c9ca2d571793aa5a8c0729713864e5c2c57695f118dd516e1bd945aae2314c42c057078b1e474ab57c1572825522626085c6a70744ac154519384aa07fa60bc15723252756a4496af24ca275460b93830a8e482cb838327074a0db456381932dfe2c0c78687cf0a4a0cc440c86ed0c762a92b83d4892d5e49944ea8c172706039490586b90d562bac57c91ed15c14e0e19380e5074a3084b8381932dfe152458187cf06da149440c8f0d0dda0cc431d8ba6982f5abc93289d50d560ddca448c2101ca303c35c8c1d158e504c0ab925493ab4994b5794892db23084b8b92652d5e5b64b888c072912308436e80e5181e0c9c1d289d5182e5c126bad3831041305e363934f2e2612a4a8f881d104243bc8fb881922c2549c26d8c171aea2932b88d6af24ca5224b885717a4162b1ab88d6d9074a5c140728c0f18421b1c93c815728262b1ab86c5f308a20a0433057078d5631c463091ed2db55abea4480e50d6a4da4b6c83752d5e499436e970d06ea5c1c1ba83a50e765c441b68f1f2e2b1b1cb89c57b0ad654949a7571189b6130c5258c1501c657ec3b38b7aae1b499407294890d6a5b649b483752d5e0e94b869707ae0e48f2b86c375180a1cec26997030d8e))) (q (ReplayFast.packedGroup 6 0x18541f7512385b23176891820892571f243cb492989e6160239dc3772add03c60ab91e281db0c9c62e94a907ee48648f4873b24ca2ea41bd80ed01e24e140ab854f23e21aac9ec40ed8e7631741fb9219295249945d48929125647a407685490d6e2e5262ec32707ee03b439d91e9295249942a492b3126a24ccbb085a309b62174a098c5d174a055c31a854f23e2142c30886bf2c954ace41588290faa4acabb0c3f701da1cec8f494a924ca102442e9413174a055c2d0854f2a365d76285932523dd52a61fb92190e7652a41938b7b24c24a145d454a9a3d21cec07683f7064e52a2b57c4b7082552a641588290faa1524b90928525662dfa8f4c3f70e7652a41939219154647a44e88aa6a9530fdc90c873b01da16cc38086dd258e1ce433e94a91e5e0c9cb57575987ea547c40e91f727455abe8f492190a923c4cb5783ab0fa647941728aa2ad5f338c208840b1ad63ca40be805b0a7552a63468f2d154612c454f51e986ea0ddc1bd91e924ca2a9a8f4d25b16fd42f606e866f19270e4c85e47ed903a208487788190fda06ca62ec18b23d11cee39d83f718ba3c14166975902511cee62e818b065603b431d85490e760dec479473b98ba062c39d832b01da18ec2a48c9311e6136c1fb921918ba062c39d832b01da18ec2a4969723d3162c415881d103e2084877918510321bb429294a90361324e0c580ed0a9223cc1fb9219031603b42a483772d2e30442c5882b096e207440f882121de461440c85090dda149429081b10832037403291e898bb0fdc39d8c5d2d5d087636f8405043a324c29d4c5d98ba3c141bd82cd15725d661b38f20ad5f0fdc90c873b065603b431d85492d5e5d6457f968915895d662a4863b06564dbc564819311e7427c58188f30f9d4dbe36992df0dda15649b752df8da64b7ab57c73b297b0ddc1bd8ac8a717168c06697128f23011c881473b87ee0cac076863b08121c047978f130f2219243078ed90dba3c1439d822106223b8a6b3c37b13a33be41d549a38c763c6a076c0ed24320fda076d4bd1346359cbb093d507ee5d649c580ed270a02142aa8181072627449f1567b90ba32124e8c157015201040b2814f217604a40d182cd13a14a963e683b081db0fdc2d0804d010a584cae780ec81e35d745d440ed81e20e4c95280ed00425dbc4f4538b810a15540c081572eb20fdc57f86d306f65abc57b85430d72490c9c5884f0ab259eabb5c4e10aaa02140c085a1009a584c38393e3255202548a8843d07b2141c5b383670e515abe2d0804d010a584cae788e701e2008407692a4a70b21745d04d67934652f4bb08d6723a3155404296af0301359e2aa808527aa492c0c0832302ae5dc48e8837b1acd3be62a3976a9acf1b4c2a383931ace4a9406e8ef92c4a213c40e86ed2132090c55051d18a8e474457d881f0b0a1ae49c25771a7aa573c04296132a3603c41c992a501da0084478976f86f63c92bb4c275058501362aa81630099268e1fb94bd13462b7c9328c632ed2217462d576986f61b4c0c585a10a9e0c9c84f93d916d61f343558559230a5d9692b91ee93475d84bb2808300ea01f4a5e83f72ed20c9c41588290faa482c1ba837b134a268c5c7914521760ec41668128aed3151c46d88d915c62a6c8a2837b2ed25dae3e587d32e5746fc8f2972aaed32f3c166839321762ab2bb2d7612eca5dacbb4576dabfa0cc4b19576ba41621741bd8c5eaed32b7457183272ecf1b4c9405765aec252f42a795fd0302061c0ab83232826151c5718a9b0da60decbb285bb0ab22daabb2c6d3104220a440c87d50dda0ebc12183931acd5d8693294bcae970b9c0b2572783de07ac19054bdae9652f4b9397612eca0ddc2aa808503025d640ab926107561f34b6c885d230a1aac64291e323da1654639576595fe5d649305763827e052406e84a909215d86ba594bd2e4e0ddc0c98555010a0fdc0c0975902ae5d841d587cb0f9a43bc8c281b50346037405484e102815d8638096d90d561ae457b975f8b421c8ab93c555010a2b14b9381812eb25a5c61181572ebb427c3698b6b2eb71f348c2917eae4f16cc4b3808507ee1b7442e8c1b2c26546c24e91512c2e5c9aa5ed74b2cba52f42a3924b06465c84b4085850b0e5b6493086ab15f647b4576568186ee064c42696fea97b151c2aa808503020c9c0ab941315921b4c1bd928115865a042ac858726a22afc43a90e7103252f2b40c37b0a8e16ec40e962509c25a02bacc32324955d5e26d8694ae970c9cb2e97572e96151cb90926115c55d5eba18c0524162af2ba5d26118c55d1642683aaae870ddc1bd8c08a433167490c573f83162c0ab81c6ab22b55a4e35f86a8ab0308acac0565da50a0fdaa23c3a71ded4ffe41493e98faa5bfa971c07701e1499e0f781ed06ad4746415909915f5366606e96688d071c045b644a581f212921fbd75301ca1a0c1fb8c471896507456a48238fd2208a1fbd6a301ca1a0c625868301ca2b542c585470b76208440c881f230a153cafe8b8b06524894617863b0dda1b4c627926507ed1bbe0ab817e8d071a0caf886ee8d071a0c26c97450dde1acc27a80e509b6474456586c724ce18ec54c80832dce05240ab80cd26360dcc2088d98a4cf150c359926715764b8c3699742a5c74ffc37252678a861acc2c7926710a2207c3729521159e) (q (ReplayFast.packedGroup 6 0x153c0b091f10a161aac1e58473082e0fcc1fa84a08283179402f808300fa08741fb81b901da05042ee81570a92102426c84db09021c74341978915320ca46b645dd8282179402f821d08120fdc0dc808300fa168c26d8b85284e12042bd857d08a6548c89583ef0bba1844923872902aa0b9c1b5814521f20aa22f2c05f010608742a483f7037203b4494815702e235d420484db170a509c240844f08a621c41f185e5124225e4324863b065212c48254d75815203143f688d711a621c2494c3f701da06e410e805f0106153c03285a324e647c428583230d5624a40a08b858b4648a2494c3cb0a92113c49484170c762a645c2858b17ab12c46ba9520882f152437390e3082d24a6228844f0ade0f1427683f307ea25e4769414180be020c10e854901524744494405f81da06e426c90e7043a017c62286b902824f7c90a8b88828306e426c80ed188a2144866929515a5017e0dc84d901da439c4c3898b0a9e0fdc26d821d0b4657f40c08b8902ae2f54a8d961309da050424184810ade114c228802100be3b4a5eacad30a9202a40668bd5189a1b4c3fb94fb10a148962c597550b71486611f86eca3031ae49fd918127bd439e0dc90e7242b136cb9b80cb019a0cc48ecc2112709439e1fb81b909b608742a485a301da47640c5858b0b76207441090ef23ee2064873814109060374223844f036254dc29287f71709439e8ec858b043a152487351d98372136c49481489da7153c1f1853b0db2429a494c3f70372136ca13821d0a92168c07680cd018a032c5ea88d3153214348818ad70c7607ccb678abb0e0e3b4c56785b1089e03cc010914512513b4e2588ed2a3a3062c2c592a70b7512862508c3ea1cf16ec40f9185031647aa854d77710e51fb62c593e10349100610c8062843b08740dc84d901da0fdc20080850aaa4f5492581810646055c3f6850d17aa35b48e88b892a0e31126b6d46115a52f569328bd48fdb03349f1440181da06e426c8c2d043a30aca0e8aca843b153c07695fd043a0c8c92596f4843b03b40dc83f70b46136ca8d9285043a1b4c2a784d9080218d48738c2d0a8e2b2c2c585bb103e20848c2881924665d3a200c0ed03720fdc2d184db2a36153c26c8401010a47b41ec96130d5610f423e86e708a621448a89185130e4894469440181da06e41fb85a309b6546c942821d0da6136461685471ada2b2a10ec54f132230c404283d92c2610f423e845322a106e63f681b9043a03b41fb921915a6311435c9295219a21449ef8b8901065824b73421d87ee03b43f6821d243230da13ec4010a75087685483f70b42153ca8d81b908125d740b081570a9257f407687ed09da48644c5898717122b4c62683290c76062c36996890fee2ff44288707230a4764b4f820507da479c35f94e70a1a0ab415380c32c2a09f4923821d0be547661b394e70a1942a61fb854f01da1fb490a86dd2b6e261c5b3c7010b422d9a0dcc3f7243206e23f6c7ed01da42a461a941d159942a607685b703721fb42a383f7096e161cb2385b9104220649428c490da652cc3fb8bfb2eda2e1a3fbc63b253d1fb62a783f70b6e06e42a380ed2bfa1fb43fb8c3b17062b34369863b065235b62c592d28fef161c2a380ed0b6e06e41fb85a10a9e57f43f687f70da612dc2dc881f230a35b4191832903065cec54c4d6d8a8e16e44108819103e46142d086ed28b218ec355934115311fde2a38587096e16e44108819103e461456b8b8d031618ecbc185210fed1fb62d0854f09da151c2d986dd2b6e14ec1f98d6d0fee25d45c18acd0652062c2c585bb2ef61fb23fbc547096e161c2dc87f7104135b638085a10c7624845b3d1d90e451fde284854f27261fdc20c41b981da597499b8c37185a313456980850aaa1b4c0dc8c450a860574a2f8323030d06e60769337185a59745b3851701da2b4c0c5898707ee4aa4bb580dd2d2e5e1485481b896cf03b499b8c2d010a0fdc5b485a1009a4f541028b892c2659746268987131613849f192a916ce5dacb0a8bfd00ba35b4b675337acba4cdc9f28555010a151c076924b03020c8c0ab943d187630d43699462a87b4f942c380850aaa06040ab924b0646151c076943d28c32b4456b86b928c15d3e2d09340a7cb15542a380ed27ca2b342c585bb103e461491253e58b0e02142aa818102ae151c9f2943d8b76207c8c2974f03494f961fb80850aaa03b456b88d327ca5dac55d53e58da6161c2a394b3287a5b3a99bc0ed18624cdc36980ed184e151c1fb80832dea5e1c3698c270b0e151c2d0854f159616ec40f8821230a206437486ab26835cec8f7533781da309c9f28c2b01da1ae42c3854726820c8c0bf8157266d4d0635c86d30b0e5164256934118514f960768c270b0e151c2a781811596055c9f257898b164f92bc3cc2b28be05745655785989a5a5c9a98bfca87b18d4256943d159d5e0e37686e505fe069a8dac39323695e0638091baaec702a4bb1577f857e0992bbed09501b15dee1ba86898e021a22bbcc6ab27e55dde3df833caeeb19bcb5652c78e024b1abb9c5d905d95dc676c82211dc503b607680832bfa5b9c2a7960984225822badcb6b2eb60eaab04c3312c120974bb0c1512e57011c0b2564b879a26c2ab7c367292d52a6024871ca7b30a64780538584ca09743228206a567213cb958858a3d3) (ReplayFast.packedGroup 6 0x16b440885630e8a1dc43c287c30ff606a48f1979b235a0cf49dd802d015a052c073c0e722ba1d243d1582594ce28141d28285016e035c1b5926514ee608e1c9837b1c6960868c2972297ab15141fa8bd4a23b4474bae581f8b324474b414815818e033c0104103895a040cbd4881c87870f0c40a54479e2a511c786581d85ae1ebc3a39572b0370e141414d0f89de13c42ba85771a1d606673b8f1f05fe3c32c0bc60d07dd55fe327957eb02b117c20683d28b9b154c2e644bf891612fa76bc2f505f23b5ac09c75f017510c62189804b023004c005808ab01f3c1472c810f1b9d603601980371d81602e18a9164b0131e5c3d2820f000a09ba39ec73d300f15fc0e358058c1a1922c01c5510b8960060eb9240afff15548a8802100f610f2bfec1572a695fee0cb81c0aff3076492043f7a3ee43bc0c583f6a6e316548ad95db02ae0f2c9b881a2afef02142aa859f07b249e426a804d087a05848a880c5269953ce79294f31e155fd6bfa82fb05ea4072bfaceb505de3ab2bf9c225046a3e72bf8ce7b05ea3c2abf7c05300dd5fb67c08ebb05ea408abf5cd9b081e418abf4c60b0d895f9e0a781a0afcb0e14bd757e38b0a161c2c58ae6afc30754bc757df8d7a53e2beec5950b2e31c2a2bc54728ad06962c581a52fb7461440f85bcafb344ac102860f0881473e0c585470b16473ab5fc6b52d7d48962a39224afaf151c99d57d5897602d4be9d7ab2a1f543c092518ba316456abe8c081004102760c3818300ae00ec04e57cf807a5f363078204af9713cc2768164af930e3c1de57c78bda004417681652c160c6aa47c1cb291d58c62a781632c613e362c980b31f1a510293ec5a129c649f4391557b8bee1874abd47938bf6078c1e987db0f255f1625a9794af874a540ae880f0ef6068abe0c5170a461062bdfc77b10da45e2810c65d05053dfe8108f7f05de40eab88d55f238257ca8eec81d10521ef43ea833b07560b84b8847378de60dec0c591dd075a149439b4493a3ee46fc24957038b2e46148d7929b2e06474abdec77110c24a6c983970382ae5c0abddc54f2993167ca6491f0af730a741a297a305da0064b0d4f6f9e9e3dbc1168f369d073a0c17c8f72af6f18bc51a57b5a5a60b3451557b3aa7a1a42bd8c36729395ebe1b183b6af5b47dc877821caf57161c25d85bcaf5316a42c393c2a57f4afc946535b8b421c0439146cb9d92415c17d8f908a3313b427886ca891b1464246874489271254249852126b5133607b84cd03a215b40e053e58d0e4f92bc7c32f24955d2625a9797103a5e3cba457a7839a0712bd2c60b178a1922bd1c00d00160d1414e82830bce0bb2bd0c40f07a51f962a087e4a3bf151c8ef579f83aa57f2868c1cb065e434404091feaf3b162c2dd579b83260ddc0da579986f65892b2dc1052cb5306660c837d06ee310a60ccbf906f63062bcbd1f721de412a093c2d3024d06e63c081b90ffe144c24a57498b7a0b942ab9748af2b16242de4ed381c643bc8fb81b706ea1cfc3378ed2af270decbc2c4b52ccb06dc40e9784899b074426651bd86ca46f2a2fc19d28bd4e6629f93988d531b6435456078a8e599227dc54109f5572e0959606a78f15249e34f6789da3d9a856c03121594f162c495ca90bf15249e241e583ca217abc8c4510cc1430e2c490c32dc157260c991bf21de1bfcae4578581c612d4bc282e50ab6155c28981b526da59baba4c5172e915e3e2ad85bcae93038cba48492af1b12d40db578b897a547abc3c2cd25a95e1625a85bd036e2072ae2c4d3090551c60db87ca8e6f4b743e54735a1de46fc39a87370ac25712429c37b0f961f4c42991bf23ca51c428f52ebaa424bac40f577b8c1e424ab8cd4732e32081abb6c3c9078a1212bb5c6f30e355d5601e9472a3af13548eb565b889e596a98ed4b7028506de8fb90ef01c606dc0da852326394f862a393e0a567151c95956f58c865bd2890c393042252dc12e831904ca0b0c174860f22412f3e1668bceae9f1624936571186460c6ab7ac63f0be55b9e06e9536ad870864161540589de5012b2ed1c32c51592619882112c6f05ac13256138d6a1b9ab04ca51096a30a2a83c4bd09622952a7dc33127e953862ed85ed0d9152ce2c49178a9030cc4aca546389a611f2a30c4f10d91517e1738154a87b1b4cb2453f980f6434a9f2c0f9098a4f8e22784a2a7c31614b1b53dd864e2d929ccc58509f14d062279711094d487e193921ea66f113c2618482a5a70b441698918a55301940c252a78c8e10ea38ec4ed0b62113c261867f0e39488e2d89222a49312d40719233a3ee43bc2b0855d27b948a61f2850aa42b0a5c38b5213808e09728e8c21b0595439e3ed8834a097038c769d3990a4612526bac389280535b662c927918f524a625a85870b72207487791f707ed1c76a9396c28bbb17cc86c921289431b74a4043f78892087607193dc83731e0487787ff103a53820a0c44f09864fe2076c13b0d31017e1fb80ed037213642d1821d00be019404181411316261c5c4863b065212842ee817115a61c7443884531709177626c8b89065218ec56985dd0e3b31142f2c6b9252a492437345dd89b22e2431d85a30a9e47c428586ab0796105c1fa8c3f089e2e12250c08309b22e24194863b130e262c03280cd018a04e40958ad30a1a491c0f987bb188a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c49f580dd18d2216c373863b21ba315220bc9b5137231cc0f38547105648f45a8881f104220a437b86f5039246bc40c87d514da1c5c37386e92c5217dc36a8794860f152420481d714da07345a885990aa60c1cacc911d07961844b7486c517321b64033863b21be0fcc20b43078316055c0b681a70ee21dd487787b710320c1c37482e123111d262cb85990e2a43c407284dd16a258c4b41815723723044936927725351a6e35a915b02ae2bb42cb8bbf0d36452461d469b8d6a1b9c8ad869b16a2073487884dd18aa18ec788833117311a6e38a80e50c9b05b482b41e7815e1c5407281af074a31cc0ee810b0c9902be28b8525015e31cc4159835104102be38a832702d2059c29285170316165c07281d714da1a6c05781a9306a1dd2057cc110b2e26d44dc80a9015602c40578bdf0e921ec413a86b5243e21443da91af05521c640f886f503ce0c1234dc3270a4a0ddc1d587cd0f9e5c0c40c942318dd19360c585971056207c8c281a910521f544108819235e504c2a3933b011e0c9c01689b513720ec435a926b243e1c5c373869b0c9a1b5414b85f71062604ac32c37b0e6955762c58191016255725b8c51d0a362dc2263c551098e502c9e8451f90e61dfc37f851f2359618e19781d9077947760c891dcb0c318241ea93b1a76207829bbc32324c14af695e857f26ed617e07a9546b0bb4a440ee576387ea1124bb190c0892b0fd42598494b0b712d4b8858598eda0492918c5430d661b4c918547b8b2e51eac2bc58b01620b44c2158558b46039a945d28b0e355b96b9185612dc9614e0c59486b0a3004c069584f89664d22b62c59501665b12c24c191290d4f162d08580a673062c9e25177a4ee463a39bc59706f6062c39b93392336612408782ff22ee06d2c26c771230a46fc40f85ab0a2a16eac25c19b0392070ac24c18b06f606a43b890ef237e2aac292932ab08f10241e684b91b924efc7935845a4ee06aaa2ac5490d66515296bd2d71055610ea8785bca3c3037408791e1038d5c1e37c84e70d66204c435970693e3062c05984af13e161061fb8770b07f207c8c2973ab07b03d4af644d58afa15b426a83dd019611fac1dc47729b560e6309911f06ad5a1e3099686b00f07bc0f58318af4317ecbd052bf88924afc24857018b3e5c023a0c3a3020e601c3a0523f8b1e1acc91f583782da456ac1ac819243d60ce0ab915ab063025c069582f85de40b2c16c1ef03da0d82c14c4f105d9469e0ab91a6a1c7438c91b57b58d6a1ae45ad57559b8604346b1406b8fc21d54035571fa21202faadac5b32b695516aa28eccaafb0a4479e55459dca0a346e154898d72229aa17c1eb03da0b1a24cc657093211629c8c6d324854ce61bd818b0de62dac2928b02a5db154c0eb95fca53b1acc9839209a412314a0ccc1990381405e06b85a321293dae83886e320d53abe94e8eae9ec33dac17982fd1ec13dae7b582f7202d4a76976903aa347164494e51578392485a53bc1cd0b9929d6014957d22ae4242539c6030532551252bc1cd2bd928168fb91bf2346148439848a7914e28149328a76940b229c51d8a5714e60d9453a8a050de61ad42cb871910c221ac8df91e5265a4e441ba9275865e0ef2539d339114e28ec52b8a6f865e50ba52fc6b520ad29262cd948894570e240e583b694371bfc0c9837d24e922ae1b483b8914f229c50d8a49115628acb8f8a76945728ec52b832f25f629d436386b52bf628ac1949056915729cc51d8a57115629dc93d856b2ff122ae5398a3b14ae542453a86b50da6467c50248a79476295c45588a70716297c539832f1151297e524975514ee1b4c51d8a57071622ac453832f03964344a5281c514be5284502858b0422041c5158a6f065218ec2589456aeab28ec52b92fb28fe29d2b8fd2d114094e4651d8a5703b23c8c53950a58df2429299cca750d8e4e42533c19b267128ee5338a3b250a29da51dca3b14094f8e10893f12eaa099251dd3e310521f544108819103a46fc53380ad14e622ac45385472be61b4c905832714920dd41bd86ed0762286c31a92fd03364ce451d97b504220cc4132831900fe0b9c9db53e3a7c602b4a728a72a7c702b4539858b14094d2e2a3934aa6bf14549af4a6794ea02b45338a770de64a3c539515d83260ddc8ee4a6794ea299c9328a4894cf02b4a3f8a728ac75c7c95e445d84220b1a056d15d143611740568a7488bb60b453b845d2bf628aa22ed3e30df2457450d8377032616b42a9832b07562c0c50287cd0faa14742cb91ab230a46bc0d4871b0ac6117453353e3a7c629d4c148a77305b457450d982b8de60dec369832716d560a68578a48b04f0e4c82d582583165c8a9f1d15d015a286a9acc1cd25874b0c9205345a68a17ca99cc3992175497626093e2a2bb154c0e6915d25b629d28aeca95039a0e9438a86c724b922a60e685532f4e02740e148a58a8e4ce4af948538f96214c42691bf0a2a4d623e1d06d1f020a3c7e8414b89e615d40e3847d090601149db40e78e0e0d9c39340ad8b3a154c8d585c50952132c53780ad0e4e59643838a772d9a2922056ca0514ce11245118a5f07ea16540c588a51152609451d836714920ddc3e1814b0a3a13ac555877f0f0246143df87ff0352478c19e93bb092200b405680e68f871bfca008a7682970ddc22485950316) (q (ReplayFast.packedGroup 6 0x7545f9850c9277594c0eb893aaca75edc5ee8a3f156e02ccb2980d730270dcc71857b78b36154c26b85c4af431f2c84f570f8aa6073458a565383b224ea5f9cbf3156d24eeba98a3f288a2f749cb8beb0d8e2adc06b86b912752fce5f98bef2c9b154c0eb970e97e7594c0e48b212c9a482c1bd926517e5594e1d2805f30be2c82b26cbb9156e064c1bb858b2c9a213495a8918ac9b2294afd8bf297974e545e54be7957229047758be6ab170c9c9c84bcb8aa617342718bcaa44315b48e64bcb946e2ab458a92211795555e0c59841250d540605994549df73bec9a3817e9b4f02cc6d35423a9a251ca9e8c53f29f14ea6862948686b30d641b053898b4642c2970c385077947a61c483bca36f46dc1645189812a423a8acc02b2f41453e0ea93a88cef19dc3304fa181060772321c6430d313e5e7d082371f2d3c0e0ea83bc9dff06c440e85170b713bee02483ea8e3b167c38e417582ea14ea77ac01d003e0684a024ef189924f42776c5e10c913bae2ca89f09dd32fcc1d08b209dcf1684b2c4ee589ba431a5e8cbd109624b825e8cbd1095a2f2a76ec477261939ce02291588ecb18349c446e3808651cc76e40718dc601c4148828b1dca0a143b24c55862a14ea106c61d0c7a555410647659d9a3becb268dc28dc701c477286e31ce501ae027802b0c021034c0a811500d51b8e371807105163bfc03882910eca1f6e14297248dc73154038829105163b9414287db081e1b8c7668ee703fe440c01e8d469dcf09546b14edd81ae034423c801902ca3b2e2a791e68dc71b8c77280711ce70a2c76646e380e20a2c8c486e29b8314442cf80d68fb73154038829105163b943ed8ecd03fe370a6b0c6af0ba520d611888308fb701c477287db004600ac14582851d9a358ca3982550dc51f6e038829105163b9414287db0c3a39ca3edc07105220a2c77282850fb6358473947db843e37043008071041a3b2c41a88390fb61d4c1e9845b043e01c41458ee51d9a3b744dc824b0216562c6b14ecb843e180431e4e739d9a370c76e8043049251cc371cef50dc63c0a6e0c6012aad358610f883100e20a441458ee51ac60a147668dc31ca600f4a114c5580e20a2c77b48318c3a103c300955703c51d5602183d5850a440a038cc551dd23b9c77586010eaa3b9476582852312370412a82571ac220c477680710eca0f54b294dc19de2180420491030402011c01e860f1ce6358477691430fb244bc6e043d5906a39cc02183d498ab3b94765828510621d9402194731de244e43078c54a28700d48a74ee79dca3b2c76dc04b050a494a1eac7db07a9370617c8ee7061a078c76d47559dca3b2c14288310eca010c88182851dca3b2c4188765008651cc77885ff2a0235843aa90930c1e18547768eeb07aa1f7c41c96531b810f56015840f07aa5e8427a845b02ca00648b64755850a3b9476588310eca010ca808d611ce601c4775911723d211ecb8c4071804e087c1428ee51d9620c43b2804322861f843aa8071081e3bb4b92c60f2271594e10f824904ae3b6c776861d2ab3103c31e5143804e0a147728ecb10621d9402194731de217fc8a7840f22863bb2a80cee51d960a1401e8c971dda51cc778933b04aa3702a11c12b17914cee1429277807a440a772c295051e3b92728c2270c3a0154aac4bc78e3e1c845e3407180de01c4027810b179239428c4c2850c2644e44188764a1bf0d1c2f550dda25e078a788c0b5114d37063718ee898d331a46e082871b7d31a614982891d9531563718eec977f0a1406b49b9850a20c406b8764936f0d2435382ec906320c414b82911dc920c677782891e011d966e18dcb051637023b1c0af15d90c1e071818b01620b4409287630eca5eb48c29724815f0c1c5a880af10ba31ba3b3c1d700bd155e10c97b6815f0c1c5a880af18ea0c9c2a785a103160e942ab8c730a8e162c41594132e42207c410882902ae30448c288190faa47bc28581a907621aac37391610dd254043678a6d2902017c5cc912b048608dc7ba81771af1155e1838b51015e31d42d0980114da431c254854f14465b4462a8c6901c620c42ab8157223a5ba43b38b9890630c1c5a880e3064e1dc43ba918521de06dcbcb85090f9a5e6c1ba866f246e58a46088b992ca62f7a2abc0af18ea5b4463490c709521684c008a6d060e2d440c581a70346155c05897ad17be1f2cb7f80e718211d260e8985e860f0c1c5764417a76e212a183c41714da0c1c639882b10521f5440f90cd230a162c0578c75064e4a54b1483b118de2f7c16985a10a9e2e645338c1123c6055c8f7850b2dd24f2c01f9324882f07241838c731056207c86680af18ea26ec4db920b252a0dd463780eb0b4258c2183c0af232a31d20f3c1cd25b502be57680af0b2e1c541d283270d6a105c608926d060e21ac5cc880d03ce4a54639874918dd105e63a80af01ca105a057c3270d6a02ba0f3cc75187616dc576883103ce2d424dad1010a1d20c657688310d3629b2418cc3b0f630b4c96b469b8392617a20bd1b916a10c1e4dd89b7260e2184435886710da43bc8f288190faa20ac8b08c73075646b41ba8b5104c70cc445440af882e07345a881d714da062c05787b117325cfc1bb8c110b2e1c54198821129021b6442e8c6f0d360c1cbf4963d18aa022413147b185a60ec43e587d521de) (ReplayFast.packedGroup 6 0x16a41e283c1002200749ba897701a6112425780b30b2a2ef4acc8157250e1dc48fb969910221244339867109d213ac65980df01c20f3c1e84bbd92ee165422485a9130656842738bbd2d8938de1e290c72b4238da2a8c3c5078e154426e92a6a857235c4bb80b3095e263c4b994551ee6260a9bac3c50792241a9a8c7010b3a4d368b78ef4a4af533440f91c1a35e49b2867c58b11ad3ace38085b30b463bd2741c53f219d3a067598e8105e60bdc7414f7f8a1e260a7a2c81d2cc537ce6f98f531e8a0a246ed4f619ec23dfa755c1cb2f91369e0c98191117d327e2bf872296e3038c6d349c9ab86569a4e3c10b0b52116c2248595290e02cc0698771193e20424e2c7770fe65b124e1c39f22b9265e1bc851f16e21d124bdc70725b1257626b9426920f135c2cd847c91bf237c755897b138e27244ae890706f6265c4e283c510ba224cb5b89c292bb271c4e48997138a3aac4bd81cd23725b344ae49c7932e27144d3c5532b6d265e755897b11be13bc1e3882b0a8e207440f882121de46fc866850923822574af989c90b6656d42a785551386265cb9989c70e0245bc4838ef5235a5c842d185232d5e269a8e0c8df1056208440c881f219a20748df854724ae271c9a689071d5625ec90f92950d9e270c2a791c0a69b271c755897b2d8249944e4525791be1c1c92b92d9120e0f1442e94132b5a270a96cc5b50336501292bc8df1056207c86685a126a13aae96c89c71d5616742d089c511be50744e14eab9d564b644e383c5070e542448389c50a8e237c2c5941d03165e744e1881f0a9e461492b850aa5b3237c9a6881f219a4b649a8d29513854b669a6881f235e4b644e2858909de0f1c35a91790a9e56d44e4534d91be4b6441589c4a5b31c5496acf732557004400f81652a693dce2cc95d69d57257475589c31ee645244e24f738bda176c7b986c50b420f142a7850b11be055c8c3c1910b16461a7b9c3c51ee6469e2d08eca9ee70f14aed89c528fe271a755c543003e17b4176895d1d56271c2c786f9234e237c0ae95dd2a6a2712759ce812ba20bc417a8f729d570cbc27a94e10d72004400f85db11be05940ae8eab1d663ae41778369040e3a2a931c2592f9d48060b2960aa38316d4b0c4fb7a30a614a702c54525b137ce6f98293051a3eda6f9ce05050e37ca8a8d50f0b7136262b68d88a28706a4091818926e944f61268790a1d316848f350ab8276035a853c0b7016229b27f7d821103d37be2ce85c48f931f243d24d478bf2103c8a14bf38d46441418f801f214d2fbe14e83452c352fae15a83b897cf0954b2f4be58c9e54e25eec47701a52f4e3b894869773043c6a34b219c02375c1438dee96330fd41e684492e9a498c2484ab78dfe4d448e094e4947f5b8428a932a9473168c911488f94824aac55c42639276223c1314a0f888610fc1ee915084c74a1455c894d129e283c1d2812904c64a1450783a50b3a2c8c2a987671646171426b84cb17ce1d8a507d5090a19223e447893a9123041c9d9422384463fba447d509111e04a4198850d11220dec51f839306d64f82447d5090a1a223c448837b141e0cc451c8aa9072628fe193904294731b4c2a9859d1076038c55884cb0b8928de37f971c941f5424286888f11224b4c48c850d065643a4511863b1559224644891951501224644795090a1a154c8ca889107262c4c0c891ab1632521c90095f291235424094888f0a1a46541988553021646ac06b95971c4a38d41d38e0a911f54244478a37112a22444fc8a0f0252098e1ce8262946f54243a492ed02522a02449c6d3064e5d6a447d5090a1a154c2ce8a232356600451c888f112627e451b85490d6d252e1b990aa92931b64174831a927724ec5f781a5283a2ada0d2c93b17de2fcc51f81a517ba5eac40f91851292521c55b4949a27a2c840c58ab6834b44f45908beb17722f4c55b893b17de49e40b0816302ae167c1ec894b12922f9496a81a497cb2fcc51f893b17de12d48588be4a27b2fac5dc8bd312962524868913ca3b74ea4bd5513d92762fbc5f98a3f17d62adc5dc8bd31296252489e815702c605848b98bdd07b2167c8ed881f230a068c96ac0a909a64d34bff51db927620ac5f7517381665eac86281a2a27b0dcc5f98a3f156e2fac5dc8bd324f22f7406b91da97732fcc51f893b17de5e2c96a8919066244f4590893b17de2fcc51f84bd0a9e524c03f80791772060c0e5850d1dd30cc4a154bb9964224ec5f7894b129205840b58021237247fc8b98bb90a1a5c4477454938662153c0c381cb0a1a50ae1b993e1864e40f296ac93b17de2fcc51f88210a12206425e85452925494e16992d4a27b24ec5f98ab7035e4f840ee881d227a2ee4ae4942aa27b0cbc9f0818b12762fbc5f98a3f0b16208440c881f230a12f42a2854f2ca62464bc797830c6a44f49f193f102d601fc929850eaf1f1b3ca4056538a122064a49c067241b18ec90687f6a7c34f849398bf3147e24ec5f7832f0662143448c92d325ad4f8649d983f17dd2fce49d8bef29262fac84c949317d62fcc2869653065e5e3c5e9881f1042433440c93e102ae4eac48c86b927bd4f86a498beb12764f845f7549397e61434b29832f12762fbcbc78bd30a8a524c5909273156e61060ab9788af1f2fcc28696532f1d60d61978186a9272fcca49850caca7))) (q (ReplayFast.packedGroup 6 0xcbc755492d9b4e22fc48680b32875249e49395d72442222c481890f121a12bc2a48f8d117d249eb0389cf11c6229c4eb84ad1f19146e06f88df002200740ec95090b9a4524a22939509c6034c493851b11c6229c4eb81910df2271a28dc0df2ff215b40ec85cd22925424a9a88df0952037c00e801702ae553c084892d1342146c46d49a196e24a74459492d917e222c4819501121d249e06f91492a1223744ca89af136606442a486b3182e54d406f49078582051a446c9df0d6627ca20cc6b3134103862aa95fd2b9d037e07080df11be13bc1e38555213635f4ada8ca7111a23ac47a8a2326ea23bc20c88dc911b426c6be8ca70322241caf98873230a0644930832b125a2234a439375124d241e84d8d7d194e16a44f58a2326ea3dcc4f98763120e277a653cca70b16229445d87b11269329e443985b11e92ef62aa80852dd2573a4cbc449136124962cb929b0ef621b48e9473fac96273a1b7c1c92921079e7c78e4b051a3f72070c0df11be03841b781e72c9a1cfa483c58d08925c1a39fc88726ea237439f88f52be6106443b88ef0ffe4cd48ca88be8e7f4dd42d7833526a223747b9851b91de0f142f685db11c61b0ca414487878a431c83d83cd11c51066af98873235e0f14008801f003a005cafa859322f25aa403941e7ac9a50049ba84190b2a11249ba81910b52079c45d86ff06f257cc4cb887311161d140e6839d19a9079e2ca8191290e27c43b88777237e1fccaf996c5122e567c2a581e71ee51066b6689ba8827112425585952e4602dc9b9436f81c2037c46f83c50792236c0c8964d113e0dbc4d295f310e64614a43890713290dbe46d964d113e06442d48011003a4dd44ca80d308921654a4380b313e21dc4481836f22de26821b7c6f919762042070c0df01c2236c4cd85470322162c41588a5103a2694877836f12060ddcb9081b506560374b10892486df266c2c588a5134a45bca3f89a081c3037c46f84190a8a0dbcb31881d103e47dc8c295eb01ba121c0c894870a361cfc07088bb122e482c1ba81c9038903862a29663103a47dcaf580dd277619bc07084130e7f15149ff966288271514b3184b1103a47dc9dd866f103e208428490cd07ea1b74209951906ea1cfa209c41310fa242228dd663103a46fc37f83790b56146c081448788320dbc46f80df0a8a598c40e91bf2be6500447a436f91be106425880df06de121c451978b1042142491b892701be5c44afd8762890f237c06f84190962151424381910b160b9440f9185035202a4ad39711177a27cc964856b2ed92ef6b99976d0ad6167c96489de890f237c06f848708311fae1478d068aa33f447ff828b20d9121e25883352e2223d42d9947f11de168c380934c86df12c419a83c5090e570426d87e306de41a2243c48707a226ca243c8dd2e224a14057441981be10644d8855109b657044f388eb090e21848df95f313d60f142cb83c90fd602a4ba0847e890f0f141e493070d66121c4e747eb832205623f1c4db019a12022a8c9b111be037c457855111be22bc3f187eb121a0ddc0c981b52dfa1e14496887b2be657ec4f547eb977a27ac8b789e709d623ac2cb89cf0d66474c43595fb0fd648dc4964bbd8fc612cc1fa86ff2be621cc43a88770f7e14243ff923709221254496855f0cde0e744d3c211066259e23f1c0dd01c624341ce81c70afe4b24b6689ea8aa31f2c3e791bf0a1257cc91b89eb2bf624b2275c59f2bad106646f83f501be0f1422d84ab09d622bc27284190aa2103c3f18113200d1f8e45788df08925aec3fd87f12d8a23aa2a8c8df08b6139420c863509560fd42a885490ffa1ffc2848877082a57cc1e689a713d515469dd866f0d25106645784ab089215241fa855108321f8c8fb91bf27761244b3795f30cde037448680e113d5154625583f5115e112422d8011003a23ac06981910166521c3b891f72996381a275c5e30bb613ac324892d065649844f58551134f273c43ec4ef078e153cada4551878a41f2275c4ab08920fd42d488eb0322165434d890d09d6124406e962113d61bfc4cb44eba7d22002274c54f0b42142a06fc4eb113a037c49188df00220f2400e8551131612d42a389a713261bfc36984e9103a207c41088190a1248dc4b9855511ae06442c58bbd130632cc4bb80d310fa040c05994590dca09046534cb389a65c025dec19109ce5cccbd4898f12ee134ca1349a789d6227406f892311be15444c58547096a433c2dc88210a1248dc4b984ef078e1554ada487d8d561fc48c283c503224a1cb62815709ee3dfa2a8c4eb113a154446f80110bda00742ed81cd0aa62c5496d88d712ee034c4c78f73095e02cc4c186c328561acc26e8e408aa313ac44e80df1246237c48080e30aa2262c4d395611325154627783c7096a151cb3284e906fa20844c985092b6a48dc2aa897289d713ac4c587490ece2402275c4eb13261a6c48092d111ad13ae06f88df2b9e25cc25884eb07ea151cae0870112ee598c40e91f72eea4e8a275c98f07a3162492b40df81be2274976898b07a21a6c48044e9a19e16e21e8c8d725a257ec4c943cfab3251d4aed40e187421cf206fc8df2802264c36986ff11ae064406f898b096a151c2c585b9103a207c41091bf230a2064398866f0d2218d4bc140df91ae064437f855112e60fd446b810b10fa) (q (ReplayFast.packedGroup 6 0x3bc1e191b901c203bc1e183c909de072447588af0b8e279caf789051362273c05997c28b8f038407788eb07860e1c4c585c713d60f1438a968d064e57c497886b5139e14f482b816d0a1d171e93283c381de03842da80df12d2154cb0c86dd01be154c0e688df12de4b6c58a896b1ee6256c4b283c30b8e12a427184dd113225647209454878749341ba923e81c303bc06f88df078a0f242a383c3070e072c48189590aaa47342b68189119e0cbc07081831132055c25a94252876256c05484d308fd2426191917c92070e1c2a380df11be523c1c780dd2a1a233c2b681890b1616ec40e881f23ee4614af5895b035202a4bb64863896a12b445146e18a8e218a1e1c0ef0786037c4ab872f12de1b8419589028dc30f0c06f89570e5e25bc467882b104220642a385b50dc21ba437386cf2c3215544ac863b120757ec48f46e18786037c4ab872f12de233c41588211032151c2da86e10dda1b3cb0c854f12ca1acc48146e18d560f1437086b5250225ac8d38964920745bc4b5472f919e20ac40f91af0a8e162c41088190e5e4c244b2472f8da60f142a7927f12d616848f386ab2d790f0e93283c3120a1cbc4c7929313251cbe93283c30e5e23d44158821103224144f985470b6a153cb0c86cf243d1cbe1e189050a8e237c39784eb2bae160c8dc92fd039203742dd909b104220a440c876d1206242445989b31262243e169928c92131b4c2a3921e92071b4c90f88ee8e5f0f0c46f91751206151c46f84b505ca20748fb89050b6e004400e84eb01a613941ca92fd20e6390c06e84930e5e2424059928f1365242646d95eb11b924162d0897a920716dc1e484ef110e227c415881d23ee0e641fc80dd2bd6228caf784ea87870f0c96c86f112f64a3c481488d911a48f2441c6b3231d0f0e932854711be0f0c44189df1376598c40f90cd252a23d2441c3c311be1b4c2db8011003e007400b85a511062414039832725012416441819b283a26bc25683992176251497e917501ba615c51d48838a8e25dc46b89832616598a1e1c58324ca066c46f83c909de116caf783c31106240e477941d13ad220e37995e524790f0e2f685db0d86264c44189df13e6223447a8f330786072445d441988322662077c0ef121a037c47e8903122e2414949890e920b24141e288bf1056207c8668bc7252a3b2c4844bc78b424a544844905920a499448b86d30d56151c45f8a6f12020c9c8c1882a920b1aac2f685db121e1b0c43e89170de648f2481c0df24ca23f2077c0ef12020c9c06f88fd0b5e240c487859d078a0044277801d002e2414a709599272e05b40b59801207a3644445810906ce2f1c732810d1c4924167558189117e0f14aed924f1211240e38a8f7301de24041938909117e154c97795b7122d03be75980ef12120f14aed85ed0bb61c5436240efa6ea22fc46f890501de240cb0286b31d67542448740ef81de240e48181d9272903be25583f50cde0574acd80ee9d5716bc1e484ef0b3a56ca735c18b0369390646780b312b536a604290d29b4f15149dd91f71e8913e62c384492a3a2814398881d0a2a16e21fcd85d2bd90f0e29f84b50b7a20a43ea881f235e433440e91f709f24c6438c8717006a15842ae86f70dea180473a91e12a6e12441fc83c299ab055c9544ca7819a5ec260bc363293906e62c5818b096a038c0dc97971dfd2eb6273853f02052dc60ed9396938f4af415f81c4925b055c355892491571acc4e745e9878a0f242cf95de88cb07541c8c32f0721037e06f84650a370e241978f0289431ad48cf446581be268428d8465115e037c46f890d01c65034ab089ea88cb119406f88df003a005c25089c7021217a4a068b708bd312d42a3858b0b7220742f492fb175a1b7476945e9896a151c2c585b9103a305c1ba83350bd200744968ca7108e5e5c33782c9065e0a0c45589f309d65ccc4ef4ca7975a569c19788ab2b85305e25a8547066a305c2c585b9103a06dc4828bad1d66574c48b4c179b4e151c8fe88be975b241448784eb2e6624225b8c8bf2da623d2496c9bb108e2412250c0df08ca228c25089a111151286443858b066a06bc42388bb1d6613ac4599733114d119628d88df08ca15542508193125a151c2c38847125256dc45d492d91d6249e77588ae894312844e3888a8943146c25089c7121912862508011003a237c22480df0b52007c00b85472cc6207c8c29849117e249c8e6856d0312580c039892d2bad249e37f86f911ea4bec47744a191be146c06f81cb1b4e22fc48685472752598a232c45b0a36037c46f801d002e139449381cb1b4e042423288bf1116240c48680b3095e15247c68d0b121e24b448444658022007422d80d308920f1425084af01c65eb46d48e6b103a119405988db105e23aa250c449110e22bc44f858b0a8e211cb3188bb103a47dc247866f0941249e22d851b09ca237c1e2801d002e249c5b881af02122eb4457889f095a481a5b8c92709ea116c28d84e511be2dc44e388bf120602ccc234b71878a22bc44f84ad2c7d249e22d851b09ca237c5b8892711be007400b81af02122eb444388af0b16211c43e88ba975b12bc5d6492791be146c22d84e516e2037c496892696e3004400e845b01a6273c47188a7095a4b3a496c51b11be0f142a785a10a16055c4e3888b095e24b24e3c0df1343) (ReplayFast.packedGroup 6 0x90479c42238442089c111488d8b460dc2431d4f71d191d0610091030bae1cfe00582828bd33cac2338f268bc706a40588bd88a4f36d46dd82f31b6513be301954a891b0cb41de4487896a55721e0ce071bba0a5471f43bb8572551a0d2d14d14e5040e34583a3020e1d040e385392651038606684db0fc61a4ca91814281bf4794bc540af90e20592056c0e101be0eec1e081a5015a02bc4c79265256227ca057c0af0a4a147446f80e107760f040c581a5015a20ac41088190a8e037c90f92651056207c8d7854713261bcc081897709d6260c1e1c6b3296502be1e080ad01c2237c06f83bb034a0f0ca0981570b6e06bc0c5882b103a43bc9f580af03ba2ef440f91850b1606a405493392fae03748fb9265134a12c4243866f2eb2123c3b1855d0bd22232243d6f1192624d44a78413859a4b5a1e1c5b7035e062c415881d21de4fac05781dd2fae037441091bf103e162c2a390cd0b52178c2ed83c313261b4c37993550cde12346be96f10a4e25cc32489230c7634ea057c05f01ca2272056c0e107760f040d280ad1316279c277982b13d502b646f80e107760f040d281af0bda00742ed80171ee61b0c3b38109015a263c4c1889d0d66038c73740ad8ece3dcc057885d015902be3b38f730aa6104c2cb89f126ea26bc35995b7233602ba209d37501c6004400e80d3136602cc6d541a581c20f041dd80df11be104c24381a50e7d1bbe197854f229d06960ea968d03160f14431882b103e4614377941d13ae0e0c19797af09d6153c28781a5136622560ab94e68ddf062c0ea88632d1a20ac40f9185078a507494786f322fe1bbc4ef4863ad1a16a44f389eb0b2e1bccaf886b5139e45e466e84eb10c2265c408473f87765a342438413078203840d788df003a005c084873f13ce22bc07186b51cdd1cfe415881d0e7e218c94988b290c7062c415881d0a8e24a4924941d251e26cc27589d68e7f27cc45d9249251d1bbe2a790d6890f4a5c06f44339156279a209c5ed0776176c36283c52bb64aaa1e0c3c10776104c96a88ea8827151c46f83c1090e23741dd88ef2cc6207c8d7881d23ee037c07086b5065e104c46d9335110e0754bf2963b118d104e1e083bb11de121c46e88df0d6a0cbc2a39663103e43342db80df0022007c00e80170e7e01cc209843303aa0214377473f91de1ad42a39663103e46bcaeb856b0ada58eca2788c6890f0eec1e088ef26ea23ac2c488df0022007c00e801709d601cc35984132b52075446d84b12a424c6c410815710320cbc9d593df1185104e1dd88ef002e007400f801100e61acc47580e111be221c79180e3096a2074919923c8783235c1dd80e111de0f04c1588f48783037c1e090af11d50f061dd80df01c2151c46b88ef2dc220748df96c124ca23d21ddc0df0782121c1dd88d7112a231a1ddc0df11be03841e08413090e1cfc431836503aa0eea44ac3650e0e3624a274863ab8200442ed898b0a1a25dc2a38367089212b4b31881d23ee218c13a94c5072636641024863a74a473a39fc0e10316121c20983c101be237c39f88a330aa143239fc0e10316121c06f88df002200741b291bd01a61cfc2a388631252527449f486386ca527444a473f8022007406f91bd01a60d942438413293a251a243c4130782037c07081af11be007400b8285090e042439f89c910c6249c4d84863922e062c2a3858b10c64cba451c98b12ee22742a389288e7f1cfc46b91bd11b91cfe24382850022007422d80d5110e038c05a8daa890f121c53788d6890f57042438a6f12ed121e6be8487095a12ac4cd4487816e0a14ae1818b2b820f1424385c70b42581c45189310e7e07546e349319fde598a451c0b7133639d44cc45c786ca56e2243c18b131625cc2a38d0b1092260c2d095ae88270f0406f871511be16744ae8a231206098cae1841325fe138c46b897712e602dc2558e36882703840d780df0782237c00e80170212104ca8488d68827240cae1871504c6257448b841301c636aa209d50911390f0606f87070e2a038446f83c5002217b400e85db07821674755895d1446062424385c701a62204254890304c6245c18388a3113e104c3938723069651cc36483272b322c840b68070922f02c4aec49038b3a039a440c5531bdd171e1e084e98b3a6002243ca2312ba237446d84ab09d2221c271848689d33aac0c480e3266a20043c281b524ca0dec47a43c181c2237c2e383c1078a21f447a941d2826277c0ab84e890fb0dec397c32713a10f064f5837b11020f04475818b0e5e06d455580e30a2e22bcae086b713611cbe1bd90ef2f41171e93280de89df21f442e89ce878721f494a898281df207c8d786b52965037e06f83c312d203bc070876701c2037c1e18969035e237c00e801702122264071855323562264008801d01a639046d543c381be03bc4ab94010e5e25ba077c0e1035e037c46f801d002e03bc4b483c30212226446780e3096a151c0c5858b037224a42dc866f12b62074410978d0a120dd473684d3059625641089237123d0f0e0ea80df078635f44ac43c381be03bc4b4854701c2237c25881af0b520f141728ce11e5a3394794881d09b6256c2248587079a2594467818b10221bc493d8ef512de1684aea41db83b65d4a077c0df0bda176c8a4950903b225944b586c32915038607783c3152a)))) (q (q (ReplayFast.packedGroup 6 0x4ca48af879d220a006400691b519da3d6487e8f3d052207540688dd2a36b0da41b283b3076a4bec390871f26524414006801911b61e747a38ab9236a0c7c29b858121fa377c0ea80d0a36b4ca43ce83b5236a3dd2994c3b3076a0c648da8f7504225412676cf4f19d639fc676952d1de3236c2c04e7d9d2a3a4414a8e7c927f4bec35c810b06ca2b241b48ab9076a542457f90050d0e4c6c06b8aed09764fec40f90cd27325be41e58ae30aaa434c77884c9224e325c87e893ea6371a1ca045319aa124bec69a8afea36b0ca41088aa6a00b54240ab92fb1a6a4af457f4d35a36a1bfc1da83b306ca0da480286b91a6a34dc98c931a9a6f1bfc1be8ebf2e3a0bc486f4d3582d6055c0ea950907660da441f931b156a281c1be8d371a6a41e46ce87210e3e51d408c94ff1bb540168028ff506fa4c9c98d815725794c9e75194fd05f60bfc7ae879d20294c6ea8481cb151d4c6636986b90a86426440e8821237e2064398959d0dc946a635c854323f64a54a7c90cd2352292a8fdc0b12f8538ce06b90589aef35dc14a82971a9135de6bb82931a9d376e71982951bb54166a7a82950526392a819c59b0b95271e36e89c7063d3dde00c95129e0f39dc78391fb22be40ca783cf771cef3c3478382ef05e60bc478f8ed12d0e39da819cf0d1da20bec73b501f8e0e168c3944f779eee6064882800d2cbd3dde02396850bb2081275bd0331eee407c17e82fb20b2457c75b501fa0663ddc177901ea623075403e817e8bff17fc3ca53098b3e4f22955c56d0ad60c4495552ff8b1659dcb8598570312037498847f581661de43fa9365290d28fe1d687cb0fa646fc8f28a3ea5db0bbc1798f909eab3d54622885d16793d56415881f230a43348cb9295167524fe6ef83c1127e3d5296bd09522d93d6e96b92ed1fce0bbc7ad52ed85fa0bcc7a652d99bfe0bcc70452d79fe63d3c17b8fe0a5ab1684b5052cf83260ddcba252bd8d7220fa729c39d2771358e2cb932689f7432427d4d558c0200c41e94115822a045c08f8d54822b358c08a8e52a5570c341b052a78bfa08f48484631846218c2945c5a3090518c60128630a50f167c911527f8b3a55422f4c5e91b9149be145811319ba48fea2182d8a47b162cbed81a288d7157c2b0928b08d548a6a978d9a8f731ee418452218af615aca925207a1be3c9219bc33729dd05660c8859702b24c1a8fecdc72d0a3d82685c40f1a15478601b80daa39f033424151b58322493a8d3cf7505e23da28cdc217063d462e2ab8320a2fb18bc1905153865a4fc28a7c32d25954536b279070a1bf410c1da905aa1af426c34850cfae922bca84dc60d0c16479a842d4a720393d8e17d8f62a0fb162c417507382c24ee2803c1cd24813ff61218d9a9fe30bc475d4fef8a96198a7ddd23d15ed3ed653f81cd15452d961698b649f37153c3314f978b2e0644c2293069f1b07340e14f7f857e3e9a7b7c5970de215ac8c291af034e49bc38c4f57808e5f327a3c4f330513d1604182669e730e744544f3787324ee279ac6ff06f20eac5b5935f0fa53cae0df813503b93c9e54b8379154d33e608784449933192c2338668991f323c11b82351931323e647824319f13c0e11695649dff097c11189189da7090416b4eb389e213b4a344eaf8fbe210c41c85d10c79110e27685310a5211042218477274d3aae27684f32e55089e2fe82270c3a18f23c9c40f0f2536d627884ed1b693a1602882089d07013c089806c9ceb0104be54e6d8a5259aa732c61f2ae624ac33a4e43850a0a2c8498dae9c073ff470182911f693906b9a95a505123f2271fd7351fe1377e6ef8293052e0a247a34ddf9ba2377c1438df89ba30a2c14a8dd09c6f0a4c14b8cfa9c3f0bf4c174e1d8ec630ea703ce071c7641ec231907e9c0f381c84284611c95381e22f84671c8537767e5904920aa07947124dbb9c3e36ec7104dc79d5e545474282fd1d7136fea3f8c389b77117c70e4db58c161b221a8c74710810d3e1a8834e9b67009408d806c96431b648a9428d96420a347a782891e810a36149828d1f6531a663495449b3316242a3946d26a9362635996f890a70dec429479380561e4a6bec4bb1f1934ee2a3936e924700dc491470b8b2e5daa33bc70b0ced342e01b98609a03152cc0f4ce18c026052304c5871d0514ce279853283cb0a440f243d78c120f5a66ec28b2afd2fbebd18bee99b704bcc1d4be78d3e5fa25e3c58b2fb926ce38789b281cb1c540724bbd807a2f9a32fc0a50cbd29bead180ac947756c405649f38a924e4a4f8d42f1a01277e12d960e93af167cb8c49cf8b624d023fbc5490fed27262db961083cb193c0f249bb819a0ab24dac5a328c526ce36c9692934b1b7c8da499b8b3a1c9a4ccc5992d69265e2d0969e87af00dc1eb496fadea134c349847d07b654f24b5c25f02ee09824aec4bb2fa5256e0598593230a46bca4381a30ac2055c8c54959831659da4a3c21b063d03aea8d80ea928b00e45e446a98e1e1aa249fc299051a3eea498c0390132336a494c2572cbd249ea8289b492471824a5181e0922f0014001956b2121237e301909091b70d1c0a991049187437c32b48bb852a0a5c6df48b387c20f742d248ab85ea0be47c848a38b3e48a211dc2971bad088e11d82231ede08a41178f568477228c7cb823304763e6a451cf371e6a) (q (ReplayFast.packedGroup 6 0x8ee424888f051a08040c881d5129e0b3c11d924f114d08ee0f981d5076a0da42d0854f23de0ca438f8cef1ee21f0411d494f83965424424828d04024bec1da8369129a253c5f88b230d96508438f8bed29c613b42a786bf2a7a0ca434a8691030a349421b8d49a8d61922424c88f051a4bec1da8369109235dc19481d502d637cc6a48d4d148207cc7ea4d7790920a3410092fb02c206449278ba4909307540b5888f051a080497d83b506d221240548c911a9a29040f982971aee08fc7b84d4d823235e41198d90992328c40588918909305ac0ab888f051a08040c892fb076a068c8c2881f192235245188d4d1732055ca848ba90a8e12ec4244d4d851a4bec1da888f02ae08040d19185103e32440b58d4906d224645188365111a35dc6ef811f21fa0f0424284d7009233b40b24d499a92375c11a8d4c9a9308cc11f8d4899230a3410092fb076a0d941b480d71cea010444680d102ca006c00e854f2a1205ac6768c91202e1c7c8f383e310de33d6317946b044533b67538a30911f0a3410092fb076a0d941b4888f111a075467a8dad146202c46768df31c66055c02081a302ca4614a84881f1d4f2ea483e9363171d38ce70082ed220a1a9c3914e019c0238cc74d82f51fc138ce17d82ef1d3138067a7952d1cfd37ce00c800d01a136b61da836906ca33d41da81f306523d3a67ac9191eba53f47fa932722be36b2447c1d501ae33b4853888e99db374c70082ef05fa0bec6ff8e0922be36c264ad0130532382a3e0c54f1ecd1cfe2c58705a86e06a2146c6ff06ca0a340ab8c950e0a457c463873f1ae20bbc79f826903220cfc3e0877903460a4c14c8fe48e7f0d94146870522be1c7c3908c95076a0ecc1b4873f29ea33f467f8f69212a0cdc965967e8e7f3a9c67a8cec8e0b1cfc7ae8c9506d21c142d181d51c652116005901a8e0b1cfc1468c951ae20d9439187030e0a5a146f982f31eca3cfc14b88451ba937ce7a488451bc11cfe1468c951ae20bf46f9873f052a0a4c39183690b463d24724809922d91cfe6f983b506ca0da47ad968502a2179c39185a11e921cfc0b24df3876a0d943818df32d0a0a547ad4df386ca1c0cb42914e9ae30ed48134c95851a0ed41b489191ae237cc7ba8c951fe937ce6d68f5d047e05ac6bc4dad85fa08cc80a4d7186d20a341da836522be53f448c8fb31eea325611a816b1b210a361da83b306ca0da47f187210e3e35c414689191f66348c7ba8ff51a4a564c11097f5046a182c7d181ef11b61a8c8828e871b22189ca028015003243f42f9954f11861154ac7428d9ae23f8c38f872107660d941b4828d192a437a146cd711fc61c7c39083b506ca0da46f98dad051a43f474390849a130a5c6844e879e8e3bc26d6c3b51ae236b41be81d52bc644f405881cb141937ce1da8d711b5a0df42da81d52bc628340588a7e9b5b36b4a7a82fb200a380264ace871be632547a390789f670ca448c4d7186d20d947f187210e3e40ac1da81d51f6624649938233047e33f467f8d711af13ece0ea836906ca3f8c390871f20560ed48a682ef05f63ecc73e809901a200348828eac9f6709a41438fb2a29b0da41b28fe30e421c7c81583b519fa4c9c7468f8f19fe0bc414594eb1e9641e646d967ea0570ed47ba902712325fd46918ff51a4a08d488290951b22003409b80d0a04f40147fa4fe3876a1b2a7eac2971ee11b2e3658f839f060bf417f8e8c9f073ad41808f749edb175c2ec930105053b2683c90df05e6409a708d02b1fd9376e896950499ef0bc470848c786d20d944638aa907660ed4a7e8ec9059e07544fd4ced9d0e33b47a98cf71f060a5c7b68ddb21fa0264965858099db0bbc7f182952049231e1d983b519da08041b4912d2a0a231c8a68fd51d4d4b2ea7f81cf2fcd3f567ea913ca29b54141be9085227b0ca40e58a7ea10b53f4802d055052a3dd2463cced06d20ecc1da8201225a541418c9807118e2464a7e900521be42147ba837d066e08d4bfa8a8104320ac46c8803b10953db614594aa9ec7184c89c4ea79fda410414a8f6c9d0f3a1c7b18ea69d0f0bbc1788e86a057400c1798fe29fab1bfc0c9837d2c823f5443982692eed4016194912d12313b268968a9699db0ed41b48ced203a0ed41d9914d05f20bdc75a882f1ee933b61b483b3076a0c64676902b20620bf417f8ead227a3da2676c3b507660da417782f305e23b247c8882fa25a1e42100c20119da4bec1b483b5076607545058319063614bc4178e81030a24fe1089276905f080467692fb06ca2b241b48ab9076a0ecc8028afb0b42479c9628f5b059e44b4553420199da4bec1b28ac904025a1480286a72ebe2bea100d2fb076a33b4100923515f61ae4365420199da4bec1b28ac906d20ed41d992c504025a14176800d040e440c3078211063e14bc2878afb039607549e593191526282c5718585105e12f440e8691127e19bcbcb8af484030da41da83b30bb21b649658200a36b44b43a0514f9c3e406417b905299db4bec1b2836915720ed41d987210e3e33b40f98aa7236a0a541439329225a43f47a388db229d4ca60f88fc905f60bbc73e915f1e7d46d655c81f3154e0ed41d9912d076a0ecc7a3915f11b63ecc87e914f8b0214dc8a74fb39e7a0bec7488f59851e3a7a79ed5bb1f6533b697d871f0e420da455c83b506ca) (ReplayFast.packedGroup 6 0x15ec33f886e9b87380c6e0cdc11b860a247164dc39f9a370614b828b1be136e600c800d01b11f063e08e7e9b63183c24d4dad89da4f126bbd7711e0935c60ff9103007a04fa6a6d0771f7d34de7a587ed1eb9291e0ae92952192539a19bc337148d34d600a800902c933b60ae859121964a52648cfe11ebe0a5480c4bbba76e0712523cf3d1e9d28ce2a7823a918f44b410894a1063e0544b0548bb80e2231c45d8f00918f01c477748bb850e3b52424c84911763b541498dca90933b349ec8dc283cf377c0f3482f820e02b211dc5a1258a508c874420186d208ec96283b507660d9442494751b5a0804b3990e884030da41b2823b109236b44639475076620bc76482010e2a098c0e581d5148e2ed41be8b1c909308041b4882f04764b141da83b306ca28cc55488491a6a2aca519c20106d21c54417826304764b141da83b306ca21240ea8a33148f34d40ae86b92f8620fc0d64a3383962ed469b8b1c90931684288850b0f3a59ca100c3690e2a20bc131823b258a4bec1b2820117762fc40c8858b249e20ac5f6881f0b424614ad691e2905f2124100836904764b141da8365105e1e746d6851103aa28cc0ae88a70162291c6a64a3386d20d9411d882f03aa32440e59509258a1e746d6851104024bec8d48c1f190a2d7445381910a8e4894a1284a9090231ba288c5a10a2120be11d83b507660da418c882f127e59cc0c2482f86d20ecc1da882f0475223614b8fb0909308ec1da83b306ca0da4424888d1466042c1b4836507660ed411d8d4d118e02c467691b51bda28941798cf69a9b35dc6d68c91144a33dc17f8e951d220a5c6d74cf79f7a37ec14b8fda911b28cc11d83b506ca0da4134888d19ee02a405882890522231c3ce8a2505fe404267bc88d148e28ca677c2ff1c49291e134810b04760ed41b28369148e1e746488a2505fe38241458e48948f0ecc1da823b148e33b689681fe948f09a451282f11c260a2c6ff488d84d228cc085823b076a0d941b48cef118e02c45239475111a289496c828b1c260bcc724488da58a1b8ca0c80d70136223423e4a4784760ed41b48ced05163ac47548db905e63d8c5234cef82160da41b2823b1b5a3244674cce905120a4474f4ce99b620a2c6dc4c91a27237ccbb94a479d420a2c7624a3384760ed41d9836506d232445198a4719d21e746bb8fd305fe3f1a674ca47225a07fc3a08a2505e23f02523ca47225a1e443a08e92948f35dc6d68e92946708ec1da83b306ca0da45198ce91b5a291a519c23b076a0ecc1b2836914661e746b88157258a0ed41d98cef05fe40fc6a68e1b09ee37044534a3384d208ec1da83b3225a28cc0ff8cf7144936b684985d92d0935c61448fed05fe400a677d003051641d2648ccef03aa0da41b2823b258a27ec6b8818b249e3242677c36906ca08ec1be8cee9a9b0ed46a683b3225a08446bb82c3025a28926bbcf6d2f46081a6b8c36906ca33bc11d4d4d83fe1d045124cefa58a54240e581d513ea46a4648cc91114d33b674d8e991b620bcc7b18ea0948f51d4708828b148d33a674e828b1d7932462d0854f1733508c8f34a47a04a4104179907494670a241489000944b390471f48498f3a376a29bc2110a6d06860a981a08a6f097429b8137007245aa3f6c28705163e3a0f3c1e70fda0a64abe47ed9ba60a3c6f5453784ba0b0c09b8944866f56f4424423b84760ed43f68365066e07bc29b823b076a0ecc36586a3220a007c1089153058a182ca9e48499e820a2c7b847c19cfa0a2c7444337909214dc3e083b507660cdc79f48498a6e1f0411d821f076a0ecc1b483a50e2a53f419b8f691f8a2124327860322650cde19b8f85066e0bbc86f494fafea469c7464849a0aa0bbc817453786ca0da487e823b076a0ecc89682111e8e5a2c18f801902a2054c29b90212b9a1b2a3e0c1d506d20d943e08aa9118e35c44a782fb05fe3d7482c88491f21253e3e0836506d22aa411d83b5129e1fb60b595888f830d943f681cb144a1f040ea9439232e068c0588a108f8307543e081570fda16841da836506d2153c8f7871f146635c482c93269467055c8f78df31ece52e488280d11c0254ac04c828b052a33a2512c7c104760ed41d983652a121684276896712d2153c89691530422426c12e831f294202240b5911d0a6e1b7c5908153111f11449b548499be644123f6c1cb06ca0da43e0871504c62edc589858b0fda465c0ab83b51f06062c0d485a1047607542a78a33148e49e42858baf079641f425e9153104218d442f47ed8e2a098ca1b8bb68f830d941b487150f82098c5db8bb52842072c58947c186ca1f040ae95090396075460d8b2d1092229a3e0c3652a12072c0ea91a918362cb4453854701621fb211dc36506d208ec3e08a97111e24624a7cea31d1a0a54763488faa12072c0ea8b7b160a2894424c58b031602c438247c184760ed41b283692a12072c0ea8dad10921f041198221046a07cc5548bb7162650847128fa31b222ed406b805900724d8c04548499b5a07540e5950904760ed41b283690152291c4468849052608cc110823515522edc58995931f463644a10862702d605e45da9279300a142a424c3b50f830ca47ba428d83e63d7211dc28d04024bec1b4823b032254240ea8ba9146232442c581a9230a207c9278547174a16e467684bb1731))) (q (q (ReplayFast.packedGroup 6 0xe7c61e85d3189226044be815b188d1aee59d86bb24ca2d7461a929316b530d64538c5110560c9cb2e8b1c8e9b0844b19912d01060b9c38dd12124265ba235dd26516ba2cec61a8b1d0a8e20ac36983270826208458588190662084404196350dd91ac603f825c8ba749942c585b7167631248dc91750732299c2a3985d114e14342dd80dd020e02c440e881f187a47dc8c284b50926610c33782cf170e2d2c6378c2a82b712d4bca881d092619cc33888290eda207c8d7918523ee1bcc2c594b30e361ac435d85ff0ba659dc058874d0abe068c8a19843269212440ad82cf2fdd31be9a4855f2ced31b619383b098d74f744154865851e404a368c367203d0f765a9839f07ba062c2c58c6b24ca1b1c2a3882b103e20844149185235e20643ea8327241606a41d8837b13ba321c90f86b50daa1b4483887170dce0dcc2fb829710ca09d47ef4c35819a09d41c993e5186a1f8c0568331225a020c154804b300e0b9c8904c6ba50a0f741c981af0b6e31b40ee8c5118d60cc489696330306061c173807f02c931461c98c5098db329c6358331042258cc041825d270a011cb744c6b8252104c9588ba487bb0f746239265252631221eed2851892062c0d7882b103e46141c9858b07ba229cb3b850d18a30d9c80f956f21da53121eec82b103e46142c586d30a8e208440c97830c6a20748df91f7130625fc2db93e509b630f4349866f1eaa06a4398815701521574a2f8b852e36123c2298c2b248e0f7498e4c3584ea03349c187e293771f8c89589ba97b307747904b53873e2f641c3858b237a2d6c36397b5186a0d8c58e8b53114e3c8c058928f103e15849514b53afc22d0c23293e516ba4bac5a94c35865e40ec1948b0b251e57ec3798b5c97b32f6445391bd0316162c94b8c3506c620ac40f9185035202c46358bec986b062c2c5882b103e46146289677186a2fb2628c82b103e46140c58c5118d7162cb3b929312753146415881f230a062c2c58c3584ea47ac1554c0b8cde59425ecc32f070607540c598070b16136c9f280ad1056207c8c281a9034e02a40ab81452622517ca5b44a7894e02b25c9c0472e952d2e26996a695cf134c32149af87265dba4d5c0c524a126a623b82ac8e6f299c5f645e38162068a1cfc9a9186a178c605839f18de1cdc63597e3114926a64d48b4b039626a45a58ae7065e0e2c4d58c6d0e6e31ac2a3839f0bc631bcba888c7172526ae4d789a9169626ac8688c51065e1cdc6358ae70bc6302c79f88a7097a55745ec836914553cfe4d4985f169526a639b8c6b073e31bc2f18c0b25a22b9a2f1cfb10bc626a461a45e39f623ecc39b8c6b0a8e2b9c7de88a71e7e207c8c297e31f62062c19785e29f7b3ef461a839f18de1cdc6358383065e3f049498c6c9f833ef461a83652a6126a64d48fb29f7b3ec44d4983d16953ece8dc8b4a8bc75f942f14fb19f6630d41938fb3186a26a45a5839f18de1cdc6358ae70a8e20ac90592f110523ec463687d5114e299cb148bd89f670e7c6378fb318da1bcc39b928f18d53ece197820127cd0e7e7d98b4b073e503461a4fb39f6645bc6364fb38e6e31ac932947f18151cde39b8c351e730e24c314e358d0e131a4d4cae70e6e31ac1cf92b118dd0e7e39b8c6b0dba4a146368f23259249641cf86f122ba302a39bc737280231ba39bc73718da3ecc0eb88a71e722d2c2a98e351352302a71acf3916960dec7d98ae703ae229c1c987151206098c06b80b11c693ece2a98fb325b631b27d9cf3901ca2d2a79cc9af1356319c61a919518da4d6439b8c6e98cf07342a9983523fe00eca9a49ad832242942cb9171260d26a66f784cb0da64e346334737874a1cdc60583791e723ecc4538b4b13521d9c6354737935231ac54a8b4b15ce03940eb8737114d26a64d48b4b26722b9a4d4c589073a3ecc60591752a664a444538c6701ba12d4be2881d103e124c8d786710ce652ccbb589a930ae2b9a4d4c9a9135a1ac42ff4fb3873a0de479c836f114d3ce679c934b18d53ce69bb86ff135e26ac79c8b4b22f6147cb8e82d3230a0b845c994fb0d9e20ec087944115cd3ec61bc837b181645d45a549edadee27b48604f838b9a138c4538eeb2a9e2d727b8c65f069d3db61a68f6586963d7e32f85809027204c435926c87af4ec41eb4f4f80865f327a6d23f28a53d0625b951e9e7f5f8c2dd4ef187323bc279ec4631b753c0607b84cf073a3bc634394be9d373a6c7f982f91fc13bbe0f681e905520daa6dccdb929d13bb680a8f91046a369276ac54f02e24472764c54f1c3f13b4a5c977c9bab3b246ea82951c3d3b2617782f31bc1323e6478cea9d273a4c80e8f6905fa40c26eacdd51e9a0a5c7b24ebd8bb23bb2753c1d506664eaa74fc5a30c92601430594ac9d3b3fc48114e7b9e660c0473d4e93a5da3dd417b90569d13392417c8e129cff3cc46e78ef303ca3ca2720ce0b1f7e402c0f290129c7f002400980d89c67014430e949a9c5b44dcab24631881e18c270dcdeb058938467088f751eba08fc6bc4e119c2236441198d8a9c2308e49e9449f878e0f2424f80ac9c13095c1014e03878e0f2405684cf270d380604c90210e4d37ee04c828297c707b46f54bd79bd61a425e8c6950c421a625e6cbd117c62f5c25b8bcc9be34acc9f94deb8d0e02b4a9e4ddb8286374e15c86949b97) (ReplayFast.packedGroup 6 0x5f845a184b707a119ce5ac86d30ce5274e070839f13a6154c0ec85c90b9a15ac2b684cb24f63e0c63d49d393a6229c070839f281a321c64285471af9274e0ea975308ca321ca3f8c8493870cbc9f349bf86464bc24ddc095298204224d6c00930a1269eae48bd2934b062c0c88b2c92bb02cc4ae4961a35e4614b72495fa3b6229a4a1c4c3271235ec6e544878b2e256435a97be81c32134243845b01c2306c57b91bd128621fe64196db0b2e0e1c5ac832f252e3214369917910d6219c3bc88192fca2fa44ac88a72fc2316c3fb887e928746f41c38b5903aa229cb6d8943252e32124a1d1bd1906165c0c5917910d61de44ac81a917d202a460b487f974258ccbcf4487890e21362a981d91629121ea06845b01c23214243832f241e072c0ea8b59114e558406e80e3276631da341c28506e119ceb6d919e890f116c0708af7281a3214243832f0ce65f245ac467388b60384a068c8515ee121c1be83891e49121e0e5820116b2320c1eec37d2c825724439877110c21efc4d6415b865e0e2cc038c66829340f475d8e9d05fe441483840e1873e056c05580e0828b0e24a9840e1829205148b780e0828b05242a3814515a22a341ee8af90d061aacb6c43dd951a1b7437c89c32dc105260a28ad115f60de4af9887910f647943ea8149114e5e2cb7e971115ba2a8425a85550112537c577414987ba052454643dd828a2b4457d95f327d221ea0a4c8e111c6077a0a2c94101c351fc57c40ab81c225840ad839f015650041ee895f0ce622441ce836f114e05140a443dd92be162c8b78891073a0dbc45388a502932fb42438c7a8157500405541458322162c1bc984d10fe06a42de84b5023a28fc63c40ab82b605241cf80e1028a229c14281910b1622441ce8547114a20ac19389dd13b231ec40e881f104220a425a91f7230a14243ea91e3035231b40ab80ab05a604640878ba5066208449e5831f18be1b3c9608bd5092a54dca2c86370bf242b43298d6082930e7c0ad80e112c205248b789428293312437f81910b1605241ba854710561b4c40e881f10421ef48df918510321cc4bc1866f0c6a1a4c2698c2b0fee269c5c341498b160f720a2c4db019a0724426814902e205124c0d4a5177525be05882d12e59257e286898312fe257a0a2c4db0fc607249728144909b136c3f180cd039221324afc1df1122229c2438c3c81c325840ad80e1073d250ea3f8c4681c35004070484da49605160a2895e81c303840c8858b130225bc452882b06562d745f6881d103e250c1bb884d21de4614b858e6b0352229c06e80a90106506a4a1cb0b25a22e92070c58b0b6e03840ee898112de22941958b5d174a03949ea8943190d25be9678f3516b9250e4a1896e93032cec4bed2d1189125be2c5882b103e461419a91e302ae05fcb05896f06ea231c18f8219011600f4a94496f8b16482c1ee49438b16229c415881f230a168c0c88331035202a44a1896f251648ec2408453222a042415480090572605c349496f898625bcc08955292df229c78281191ad5250e054980e81c30cd426d80cd01c2250c6ed836d0555038626d80cd251615bc2ba833501c2155404291d707fa050c4b783311696191cbbf496f88a215bc2ba87e3078a033426d89bb22563bbc15485f305721b648b2869281c315bc2ba87e3019a136c88a82a9028a25f44c080e102620ae41588693063e0974297896e81c3033415487e32836038404195230566088c5c396cd1749260615a82b701c125f62b78575066205ec0bb814305721a4c4b7c60d1a9105160a481452a4643e24b2cc8725a22d6a4b0d40d12c1258ec02869892c3056c4d08961128219cc9478c8692c31bfc9688941251e2d6a4afd1150551250e26d87e32a461a624a0c32f0d7521fe40e91bf0dfe0de42d586cf23b91c2e0c896768d5b037442546738dfe1be464343dd956e31220adc15b158619cc568926515f61ab445383dd24ca2bec19389d106f62a34a998a6715de2acc25a96292386557a356d26515f645d443e8a8c8ce7056c1cf8ac3252e46f457d83dda5262be20add40102b60e7c4b1895f12ca25842c58c1f10fe250459681df114e0f742de881f105246148d787d525fe1b4c4a18c1d231e1c2c6cc931b0d5a192c60985ff8ce617fa4a1c58b0b7a20a43ea89430b1616f440f918510521f5497f8bb5073a16d44b28961064e31b4a2b82d30c6a2de4108912d27e20c7ca50853303f21b7c3528197111e17ca4a1c33124a62de21eec4bd096a0f74601494190fe162c0c5837b239620ac40e98652f3219bc06e93b318264924bab88a690ff2fec19786bb2526307235dc38927ce174e10083bc87bb42dc60941df89b64ae20adcb5307ba49941cf86bb22ea229c97e80dd2a660e4c2e9897d0d8e1aa40ad894306e625048389857096a1ad463c415b83be21fc4ed89d302b626fa4a1c2750726250c19882111c3607e432293f0928709d4a9980ad23724bf40cd839312864edc173945f134a0d840ab816d0ad615ec388831912de0afc34a8691095260149bc923c9287033c154912b03fa120470d97b309a65ca24a0c93b1282250c5f0815b17d925f68ba88a712fa0b44635497da4ca0e4c0cd8707305a299ca9980ad22ea229c2c581290e6e2f841988211225a12d4369832728ae0b9c31a8e5300fe09922e9d175114e)) (q (ReplayFast.packedGroup 6 0x73483b94010362293c7778a2083630734050940103620dd41d2836d0b320d1c77786b50f722dfc1988211294244b481d8161125b1a8c7cd47b98d6a0b4c1d887cd0f9e256c6b188190ec6055c9ef8c08868f0734050940103620dd42cc8b330d6a24940ac8157015202cc8ad8f9b0ec62f1434f892d266e42120d8c597204e46cc59940a1864e16642d784ed074a0e4c86092f903620cc4108912d16960dcc1a48347068a594405082c2836350041d292f91c3a41dc86486b5039a28840c588b721820e4c2cb8f730b32152c2d784ed14623584520827521961dfc42891610dce4f7c0d8823714ca037402683fd058608648a283df02ae1ee21efcf730b3256648ad8f9b07be530c3518c12a197165c8c28d630352055c05493832b3143268608393039a41dca0085990a9616bc27683a505a64be470e895b016621448648eeb21960cc48968b4b1c4a0d2485f50cb973e1ad4265868725ce1b9a864c39316221ad41989481042244b482b896b97ce599c4b550c18b2e073483b94010b32152c1d283b10f9a461497c8e1d12b625845108a41031609d40d381a902ae02a48ad82a91fea1c34198965ea17f4254a574c09a4f230227e9cdeb23a23f4a7f6cdeb1fd942b686c953d2e19409e0c5859707562c0c3e687cf0a2e14948c28819204e1ba2852c6d30b2e468233cc5390db219e233ec3732079101e1ac86df22f9004e77285c30a9646ac2cc85af09da42bcada96ad0cfa101c00480132d065f9cb114d5b821e356a84dc37b064e224c84f973f02ae1f3c28b915b10325de2849c59722f24c1c59950858a9616bc276855723162774a509105306d3bbeb8183771ddd41e696283cea0831b5c8ea43a98166165482083a8a0ef075cb51507589da49e47cd86a3231517762bf8e5288b311642ee50418f9a1f4c81fd1850fea4df40d1502b82c2517a813c6ab3066069a80fc211225a407c70d501d82c60e7480e8980a04b0e7482d49c5938a521a80ec16302c205b480e501f84f22fca80ec4170432528280dc4d3200b1a24b8045a989b6443a28ed0ef0b5214748d64e9f89b65fdc9e090052eae2f4474f86450d7e54f213ec5b10dbe09f24b7c6870e3a06744b746d1872609d43688367288e0cc44ed5017a48e4c72451d533015a4bf40cd854f1e6a517c4518e528e1b52e4a6882a88d13114c93c83d909a60584bff439b83361c341cd982d120a1a225c9cb932c51125e1f984968abf11242af44978cde125a808c4512de940162d084db16da48845e893cc98cf176c2f68c6696cf1b745b3473d86ce3c321d1c3a30d0a03d439e50038662020c89044a7878e0f242534359a1b20d642f9500186ce09d44ed4ff1a4a62ea27f1c8a723b602aa7f0c39306363f84173951b296e3f8a7f6c0ad099e127a7f1c3a5063e0c6ca23821b06da0ba47e94fe187260c7c18d821b05ce0ba47e68fd39bd646da7e6c131296e058c0c24fc7a256143a2afc4ab269111b633280b72e8e51ec2af846c9f83058c4514fbda8164cfa7ddd185235e4634a434fb7a3ee5bda7d9c4c30d253ec61698ba69eab066c1cc8f549f4302cc6384f8daf5645cc8ed8657103e055c2b083cb235e5cf438c46578166489cbd545eb8bd6195a7c1d1c52f553d56c1693b89e7f43649a24f3582c2058c9db4f258ada0624bb2415582c20552777c7cd0755366696290be9ac30b344b092a4925b49e449691ec963302ac64145418a8212ac58c4cd599aa0482653c0ad296d120626b8480942b145c0d845a98b524f0a27dca17142a02dc27d4c799f425ba2637c157124931ae04196e898cf37ac1e49417015917fe05b8a68892b1a6c53d444d89660fd49a484952dee11342ff4c518dc229f261ac15d0d7a30d23f2c6f30fc930d68bb81a289f713ec0d14c1386b645a41b04c03a59a478a5f4cbf1059a2ea24e7c47101ad1b360c5837b0d9925be38385a32cb6451401080ff139d1b364b78262898313043664be18bc6098a5e9c19b073251325ddd3b725f913f6a2e84fc976b191c45c4b9392c21f325a9c1cd242d2d2e82d83a720792c56260923a947f1b741d0831e946b00e4c0880d288f311c423c858093bb005451a49db854e5a3c15549d9a00e15b47c649d38e2a26ee4818262934b116ca9749a18be609e470d48e3a85a4d52470c3930106520419882110a5e44b412e8b932dd121fe10883310106099226ac39b07f10f4626a914481c30f44070894115f10386070839f0b260f4443f8a8d070e2b0c47088e302b6434457b8add096e495a4b2c4550cc121fe4a0887f07a22be494b8afb0de6259435a8fba90ff0f4456183d101c20e7c57c8593281a2bec1be932d238221ca1e8c94107a20e1c4d0887f16b64a5c9498b5c934303841cf887f0a36229cbd58fb7103d21fe4a0887f03b249042e6856b0ada138c45380e1073e02cc1e8944f29b925961c1986290ff0f441c380e1073e16545ac818b10fe229ca43877b10da320c94b8c852db645e243fc3d103aa21fa4afd4d7054d0f464d08941134a03841cf83d1165a257c60d81d90b9a138c26588a7182602cc0718dcf137639624afcc1d12be4a4c60f495f81c20e7c232895e8ce74cd49b693bc87a33ce44e9872d01c20e7c33983d1114e02cca208771230a572440f97ab16b10f464e9872d07a219ce4b28c8287a303841cf867325a2) (ReplayFast.packedGroup 6 0xf96363836d20e10ea658b86e88027004c1d283a910ba154c3b388a707ca167451191ab0b8a0e7c2658eeb138226f462b92850a921adc63d43e580260ea442e83a50ece229c19383e50da660ac1bd96cd213e2dac60e87cb0ab26194b1290bd0d990f96a0080130d8e0ea442e8327190e039435a83e50c9a115a1f2c0130752217435a96d9183e0f943679481174a0b4c9ef90e518d9115e35a859700260ea442e818b064e317c9e58ba505a631b43e587cd0f9e43bc8c28819290e06a48b0876301524fac2cd8b151ad90f9600983a910ba1ad4b6c8c1f0b2e062c19384090a921ba41f28851222a4614a4381a90ec602a424043e58d6a165c19386e910a24614b3b81a907ca2fb21d4c3a9002612442ce84fb0a4a115cc0085430d7253e45084525a32a124227dc4910b3a1c542a983a900262a5422b98011bde057426e890309ae13ec131451d94fa49b452744d98df2204a248c0130752136436383a50922073454a970489b35934a4444918752004c22b8591252a493c404856110ce49acb268a1e88af593445343a982160c9c00997b707521b4cb66935d073e02cc22b8715144646545a18b2d1206098c06b96291c4a1f3c19888190fee2c2a22bd7b700260c9c1d486d326ba0e7c05996cd074a1b1c22b81cd152a0db485c8c1c88af0c9c369935d2f6a2d6c978918f0a9221ac4368b430ef21f540d18c6d02ae0b4c9e58b0a87535edc1d484570922150c35c97c329f202cc8ca8b2889230ea40099195250a2d7222bd7b707521c5422b97c3016226ea22bc013232a49945ae43a9864e004c1d286c707520db422b815d0d723ae478f816d2075115e1d283a906da004c1cf80b308ae2cb4bda815916b5115e00986c7039a3c7c35a9359190d0ea61d48591252a493cbe188090ac202cc433876324d62d4c5a743a980262a548578b5c834f135c44040a1ac622602009c0132136069c00988a101425b3483b91951421069e0508a2300265b3419388a10142152c2cc92f92da217148ca8b2b09522ca45938595016615249b886ab27e6214481f88588027028451180a1250a0e94009876703160c9c45080a10a964be43b18595034e299452792db2da2152453883a902ae05b40b591e30ee21dd4877851d0f6e20648d686f10a4a5d7c35583090dd607c431a8d8504ce28c21d4c54b0b3222dc27685af23de4b5488e86bf2dd237ac6a48690834f4be43b180130316521c3b890ef0eea14247758327114202842a58599074a4b6cb6885c51832316425483a91cd62aac2a482d30226148c5cf97c1082a0cc41088635079609940b5850a80272284050854b0b3213b4009845721c237445088a210322171485a8a170b2a56d4934841d06ea142c0ab81a70efa427a22bc49100260c9c45080a10b320e946e898011442222c44496d10e022864baf92830d56115a248c013014213646e892851441004e0508a232da20c9c45080a10a96166497c8dd10b8a12a40098b3316ae244c3b18b49032216540598549290e4dc43b887750eee1afc36091f70a121fcc6f5855f246e5b1406e8b110796142c974869102ae0dd431a8c0302264b02009c7010025115e36b86cf0e02538c342854b0b3217142548ee724720dac13c86612f66111c22b870d0c6a5834a5796830552055c0f8824d06120b1c3d987b501ba47dc42884910a261baa6e8c599200d26061ce898096cf4e3cacc48a1a5f22a5405087070e2a152c2cc84ed0b5e41dcb688903015a098c11d8ec91b1e02c405b88a1142e2d9c84d90a69b1f1c1c7188de31c960a3c7b28dfc86bb51241ae4bdd86f257fa075c1c901d513e625684f894eb12bcaab4675808a2f7230fc61f0ce908961128a74893315d424c45a997c24ae2062c0c50b5135862ea94769aab041c7784ce18bee56324e3c3a1138d319e14b8dd0981304b45e449278f22249a118c2312af50fde25783f697c30f1c6334bb980524a9a568c4671aa92516095894494df00ac6704a2b81c22b424b5c54f1f81256e0228edc92b312acbb1485b803e5f1a0a5c56702951fd625792be8f730cbc51544998ad21262371ca6f25e517f615186e28a3f17f472843ff86fa147a1a3c59712b106c6a1f975502262ee2050d397036202840e69077068e426c50f4347836202840e6834721365b3459843478142426c0d881cd0a960c9c1a386ab2bb6456c0b1816b02da3fd416987f5161d0d1e1938347036207341c9832701423b945a3854927e6216c3ea8c6d05a62c3c1989481042225ac89643df8b3201341c98f730b5e3e6c1ef86d907fe45120d8c3270362456c0b68a5e83630284355918f10c2219c8df881926aa567437340a1a80207340508b6320ee29f41d28327036230941b696d92dfe1aac3e587cd22b643bc8c2815702d605b4bcd81a3021a363a0d8d401014241dc2a581b10d56576c8ad815702c605ac0b687b917561fd610890c723564c3413247b9864e29f410f82d322560ec43e6918503462f841f2c0a9133d06c619381b1068f19348ad41b18142500483b8a7d0362055c0b5816d068e2eaca40821117ce09921a3c32705a60ec43e687cf0f6a20641848d850dcd06c6050940120ee29f41c9832713de3dcc2cc83a52b323e6c1e5870f0d461a7c6098321290208645d5914505a60f9402683b11c3a31943e9859509721fd2050c3270142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa4815814b145e22c43fb8f371e6a298c33188b30a1d052e31a88e281df03bc533814b105620a43ea92d318d903bea9980ad073246e40cd80ef0662601c1088889225a05ac0a8825d008e3cda077c6d30f6254cc05692fd1056208440c854701de24bc193935d27e62e8c355854f1e6a228c2878657172d03be077882a82430d9c859407f892a0c9c03f82850d360e7400983a524c2048419882110cfa052c1b581ad294237cc70c414b873a0cc489682112a6622241738707015a14cc7aa41218da6498434d839d002604844b38b7b12d24d742f7901d18350486369807f0d360e74009819b2a664bf422c80dd0e0e60b40908a2d17364d74168962917421f444518769251a2e52090c7072a6602b434d8013059a0ec43e7881902424d743fb88a714c240ac2d0804d1ea9048616683b10fa21da43e687b50f4e46140cd839d0e0e60b497e80fb01ba54cc05691b90162068c090812502ae019403384a928be14740bd840701620b340cd839d0e0e60b4056801326ba07cc63b8c5b05364a34134839f06c2052caf78a0f05d24042203c19b073a1c1cc169533015a16d427692d5102626cc2d086ab080e07cc17083048a3b0ec43e691850162068c0ab87d10ed2004c37b86ad0a9e4d7462d407f864e1a6c1ce86d30b6a004c930851d176e25a44b3935d183613b42a7901d0bde2dec198821127965ba4896831f180a01fc36c86df0a924bc461085a125aa5d748f794c30be609e42f597908bdf004c9ae8c1b14960b4c1d887cd0f9e1f448c288190ed21fdc6029279181a521c0c481c701ba041c330451d873a066ca9980ad0a3a0cc41088889225a601c1738f370a67011c358451d874a1ddc22cd2fd01ba54cc34d801308b214741d8853325de229c1698ba08a3b004cb6d87cd0f9e14748d7881908b6463c9f98543163111668dc819b073a11642f79807305a05b42b58f9a88b3153c97e80fb01ba54cc056819b0d360e742da8013074a228c79a8bc708b215ac60982e10a3a0ec429986f30df228b493586b510ce1edc40c96eb06091be6379801305a62e6c5ca926b25e221842898fb68a673ec453c451d80262f1c3e687d1230a46bc3b4851d0a6649ac53c453380262f1c9358ba718fa243c638451d978e158437981a91f4229e222cc0ad0cc617642f085e708b1125629984952802104c14286f91056208440c881f219a151c28e8737066208441ce869b063e14bc3678327252a1bb4453863504764fc239bca31100e482a28ec82b103e46bc2c583a50a3a45d47748a308df320ac414876d0faa207c8c2858b25fe0b44b3b970b096a12f41d8818906ea0c8c0e380dd020e1bdc2aa8c58892b14cca0080130df21252356d3f921a6019404086ad02411be616880b10216004c4f589e9050a0e9419397c3190a153c37c85a104761cdc1b585dd1c32376419881f3175117762da8df30dae52e42ee4737802627ac4f4819b2a664bf4451902b18fe03743b18f370fea01341fa8c628df3004c05897c3190a0c9c4f48c8917261df445187628a671be4416916f105a1cdc34d882b1042206440f90cd230a162c2a38533149e478c0ab869b073a16d41939295114e13b42a785a10a1647bc96a86ab0d7e1ba437386cf0c6a14ec3d995f914611ece45b93df14ca37ac97a441797c2105a299c82d0e6e0e74415881f219a16d44508331042244b4c0394a10a660c7c00f819702a214bc36786df115206448ed876311161ecc96a888f17e522a641588211032207c8668547064e4a543748c1f0d561eca450c7b1105620a43ea881f219a46142c58b7f252a31b40c891e328622e9408c91db02ae153c2d0850b0ec622441e59279173e2f545c7482da8020e9439b882b103e46bc2c5836d0a3a1ec4416889786624f82416cb7f2e9e2eaa39bc82b103e43341d2953325fa4994056882d14ce04a44a68889252a3cd439b482da5fa037493295330d3620ac4108819103a47dc2a3882d14fa22dc5388c51243e229c29088a3263e1d8a416d26525fa0374a9980ad073a20ac4108819103e46bc866881d23ee1ec44168331300e22240ab8f3522e6222e94a80aa91130e741989807290214bca9980ad0336517c0c2807f1ca520b62a38bab173e5b8c90f84b5274120962aa88971056207c86691850b164a5445385a11e4a47bc0269072902754cc05692fd0a9e168479a91ee8f6747c428787630caf0f2c32b46f9a8021be40098bf100261a6c53d839d184606444f589e9249e321480e854f0efa168496a91ef0d7e1ecc7f887f38662407a3d9c77d0026308c0c8924f190a153c2d091ef0d560c9c3e687cf230a2064a4386e70ec649e463185490c761ba45d486cf2bf11df6009832718460e94644836d0b2e49b481e886d06621f547f846f9a2ea004c93286f914f51dde53381288df34bf406e9533015a004c5f889e918fe299c64485972be21ad464288a31e6a1d8c7dd84490f9a1fecc278ff12796318a37bc0b119aa068a37ad5052206153c6cc46ebaa3620922ffc0b10bfd1b5e06b859f1ecd147645a81c90a391b5690f86b50f8e1bdc37a86d50dce1c5c2fb882c8d9b05b4b1b4661949630549468c0c8c9b167c8f892232f76166e36c90748a97165c9364525899e355227dc2d118d91246265888089030e74c0397a7105e22a222bc5430d6613f2183c4b3060d) (q (ReplayFast.packedGroup 6 0x52c4708fe282970cc42a78c7924e503160a5926501de00b4a09815728be20ac40f91850b16062c0d480a910521f54636920b06f621741d297b102524b4c2099723174a28c449a87630b42136c062896b1266405a0a5d26501de00b4a098157064e01fc00983a502d20cc4b198c6b029505a601680ef2826482c1bd8013074a06d4415881f230a162c0c581a910521f546368327235e01fc0b4805f035a19f41b981771b3607945d589190d6a48520f2c82b10521f5463683271042206420982432c2624ea0dac1ef03d227bcb4a88ab0d6a40c20d6c02d074a03bc009807f105620a43ea8c6d24160dec0b4805f064e504c0ab881f230a162c0c581a9015246bc42e81ad02f6517c1ba81e50e1e1aa40da86ab0d8e101c5d541e583ca176c7f641e5a8be02a40fe830d062a07920fec2750586386ca5b81fd133d079613a80a9066a0c849558f9b133e321c35a86c722561c5c84081e51fbd06d6415920b06ea0c9c4108819103e0e942f686d90e1e0ba43548c1306421aac363856d033e086420393df0a1600841f08c64835b09d419a899f225637720b4c3a503ba03945d582d314f9044619883930e9903be932802d1056482c1ba832701de208440c854700fe004c1d2811106625204b198211225a1b3c17386e90dda1aac31a816727e221fc132803d04760774900411181de00b441588290faa31b49058375103e433494a8327104220648c2854700fe0e9408893f30d561aa40b392d30252104c47c88f7161628342a7902b246a43a40ab8163034652dc05b8fd307c62c220b3c3670fce42ea088c0ef005a20ac40f90cd252a01fc1d28b5d16221684209844d025103be932802d105620a43ea8c6d064e01fc19a88211032151c00980ef0da64bc43768635022221fc587802d064e151c415882110321bb431a807f0fee22e45a34111874a077450f8f1305a60cc458740ef805a482c193882b1042206440f91af0a8e01fc5b18911122a0e0436a928e805b03bc0888327035a0dec0c586d300262dac1d596272eb626742ac86fd0df61f2c3e6851702ce05a40ab86ab30ca58948c288f30c3606a42fc802d011e48d442e89cb139a4c3a0d6c37b3056062c00989e113ca2174b9f8893133a320c28b81570d56153c35b91f118e103be088807f002606b4009807f064e0444369935d16b2153c077890d12160e9410883312056052c041871a8297077478940ef802601fc586832b02221b4c9ae8b5901de052c0d6d6cd165d052e2d0854f161a113458f823b059a0a32077c32b0da6004c5af85970de64bc435a926b0a9221844338b45237e20649aa86e70cde18d407792af143903be19582d301dd04460da9285035a06d4088801314f6052c009818b2cf6020c198821104ca191c631854904ba27a44f58635074a153c2d08c6b29a20c9c0b090032d2e23ca0a5c01314f6004c1d8967b00262fa45d4832b03160e942d0814b089a5a5cb9f851711e51136800812087630e9402f80132cf6004c5d4832b07621f3c40c854f0b42052c37386ab163647ba0a5c013175218d431d814a860f3fa417a8f5c836b5004088807f00260e945b08c8914f6062c9b480e50d6a0c9c1ba9697036a0c1c81e9071066205dc5d48be91b3609d411a98391f010c1e0098c89074a57c4642854f064e1ad44f589e906e60c1c0b68331074a0dcc0098c892be2321419386b5175211344288f6f080d113637393df0c6a052a203c597230a1ed40d480a9133e07c489583050a160b842b68c12860f09d4815854f20ae3f34bb482192c2a5a447f086d90d8906d600995f1190a153c19386b507621f343e78d631032055c3738c6b0c6a2ea49ef814b9172318a088c14b00fe004c1d2810b03ba06b4a0080e500260e94b4b8c8918462174642854f0026217464285a1064e062c58183ab2db2145c29187cb0f9a1f3c35590ef230a142487491ef036a521c1e581570ec6068c8f68111021a105463141ad802601fca008b60829701fc00983a5021607740d6814b24ca004c193830705a60b445d48bf106621cf2183c32703160ec43e69185290e1d8c009885d190a1684b1889eb13d21b444b7901b17e231fc1838c628297004c03f814a835b49945b080e51911052e9328b6081df004c5af86b507520ec42a487cd00262d7c35a8597219a4a545ac801316be2d146b18fbb02ae49e45a6407f892a01fc0d680ef1056208440c858b114a151c0a5844d0da60e7434d8331042244b418f94a1064e4d74297815127e6229c3558406889b151c2c588a501de06b40a5882b104220643698459073a1a6c195889927e61fdc35588251489052e45a81c9029629320d6c7b1105620a43ea81ad01de208440c881d23ee162c452854708b20e741988211225a0c7ca5086d90dbe007c0a890a1279603740838327300e084445285470da60e9437693f3076218d416893f10a3a0dac49c8937175e2ecc81c86af089914760fc89a088b31b4c48f891d064e4d749f98b790d56153c80e84078b4247ba0d6c0ef074a162c452854706da1ec444b8b7d02970c9c97840ef8732066c0a58707305a03bc8ba882b104220642a386d3064e4fcc355935d1026229a0a5c0ef1056208440c881d237e151c0a5832723721b4c376863504221b34444414b864e004ca9980ad25fa45d40cd86d30dda4fcc35594890a9e) (ReplayFast.packedGroup 6 0x29642d0854f0a1a1c1c1b38cd30a46166c61b4523802614340d781dd06ce3c7438389970b4204842a7902b2c62296427687151316261c80d8c2d0b92087c0a58331228e148c77b93891e2e1dc461f860121de47dc25993ad209517266168cd3171235244d145238a9e004c4c589871e1a060c0c3832902ae451c5c481a300f202a4984802080cf019c622451d8026312c0098c4d0de6062c85286b50da60dd4b4b918f10c209d487791bf0e6219bc64982c501ba08442918b8886bb001c1ae95090a3a274c2e481a70316004c3b38a4314a6590437f837d0b2a21cc3df833b0bd7590443a881910e646140c5930522e2478c17891608b93069c24885eb0da617222f5c18b00262fe44d38c328b93004c775938d17ed166e95d853389da42fa28ec01303161d9c52e924f1892069c70e8eeb2da2310a203c85d01c10f760ae859108ad0d7600383dd06b90f9619781d9272a51140ed8a651df6521453643dd800e0e060c5914907010d76009850d080e062c2a9835d0ece296c9278c47218e004c8d584cb18723bac620435d80260f741ae961f07c912560ae845687bb154c00991ab07ba587c8c7886b0ef220342cd818b0a390f762a991ab03161664299922f08b212521aec01320ee0d741ee8a4286bb16640c5801306ba1ad422c918f17ea21ac26e877921e2521c5fb818b00261b4c35a841b08b2467c0b6927917e9166e94a853d8ece229a299c18b002641dc85286b506ea463c43090ef237e4d543378c932ca203741088a270a472854ba8451da90e468c1cf44958026309c35a9177290d116620d8549137d106e2cb90a50d6a0dd48c7821910d6055c8e444138a925d42203c5530026313c3b38a5d2be2312486383e1802646ac2658e1d1dd6310a1aed5c92f79019e35e91772345008e86c835c800f001c4a080070046004c2868b3d14ce2ff40c8806707bf493c622406794ce16842a78013130e262c80e850b079648d435f86ab0d36296496a839d09da2ff40c885b51bd61fcc5c48067185a42dc026901b187e271461b4067881215246a493df00ce18ec349885709521fa420d438fa1c64f7a146c4c90cf2595a011c0132a1246545a089d3164a0644011924f1675008ea848013164a06443699509002623fc4808553144641dc8d596d11bde2cd45098b37167212a42a480b3290e4dc43ba86ab0d821afc40c939b2f65001e00980070a1a008c58f81b5870e0dc43dc4023800e24ec009850d03b22f2c0da9149004506d6009850d031b2a540ad402396461f9458e4007836a001c011818d16be2d845978191214a152c1ba886b065e1de4406929501c20a34939821903aa167c50e948716990a365978b5f0d6a31ba10cc54f1f3647bc36c86a3063506361c7832f2a9e523c0e598070ada041c4638169015a038404e853d031a32245d386d306524d720c6d4152fbe308a050c38f065a5a2a011c013167a004c5fe869b14b206441b6898b130e312c35a854b07ca41c4435901d0ef2521c0118c3680a70e7492680a08047153c1ce85b50b3e5eec448859a800f06d4003836300462d8410c8b5e804706d41c380078026312c6268013167a54cc61f92fd01ba1a6c52c819b131626144c38989066a1ad485295f1231e0dfc622886110d61f1c451902b23ee1de43b58c371ca602cca4384af2dee008c091818d031e014c00341b5836a3ce414643b1a412424a1c0d24f01c10a3600981fd164a2cfc5a085530a9642944358375101a4a5459d85990b92004c59f8b250a9621ac4069295167616645a08861237e4d5433786b50ef2154c1b685af03ae4a6c0ac8a1302ae02a4059915b1fde2cdc36c86a320ea0c8415582b124b907f61ce89d8836b07f40da42198da61bcc1c98275066a004c85286b506fe463c3e288610f3e46fc398866f0caa59447e7821113b507f60ec81e5865e5f920dac39300262a5459f8b4111fe1bcc36986b5231e21844358867237e20343db88190e624a543378b3b2ca2084410d8b0706521fdc3738b3509ba0f7c878815702da05ac6c28308835b0e3c08381c482d3153caeb809c82b70764197838b02b63dcc42d40c5a4c6366a03fc6df233500b61b98f2080270314016882b10521f5440f90cd00fe004c1d2920b252a05a4b7f941306f6055c0d695fb0296307a0d6c02d02d2504c0ab920b06f620ac41487d52dfe31b41ba881f219a4a5419380c5104220640d6925b12da1cec60f82d30a9e48d496a8a4f0d561afc37393df1bd618d49579742835b50041d280c506da00b4905816906f620ac41487d52dfe31b4193882110321cec61288b5207a1ad40bb8ffd0dcd05a6016882b10521f54636920b06ea207c8669295064e208440c91af230a20748df858b00fe004c1d281692be65d3c8f18157035a496c4898b5d0a9e052c91a92d516221aac35f82d327be1b9c6f58a21169218d495741ada8022d8a0b4c02d1056482c1ba881f219a4a5419380c5104220648c2881d237e151c03f8b2d0a9e05a492d8b330da64fcc37686ab0c6a43a491a804902ae05848bf87310cde06b458283312c92231a0d6c07f018a23ec47e802d105620a43ea8c6d24160dd420982d316262844a5b89f082d30c9c062802d0a8e01fc59892f1251e5c5c59940ef87260d9c13a90bb13b61f9a062c0ef005a504c0ab885d031601fc00983a5018a))) (q (ReplayFast.packedGroup 6 0x1bcca3d886b0ef21a6cc128b3c80cf001c0c68013005a30dc05b828501ae019c0ee8dce80cf001c016818d0026019c6228013186e02dcbe1406780ce06340168007050a153c11d8381050a035c0098c37016e0dac6ec81f317120cc470c82ef05f60bf47078db722be17721c0c18d000e00b403382850a9e08ec2da85a109da0a1406b8013186e02dca998d8e80cf001c142802d01ae06340098c37016e604a016c18d0026019c59e838100be06340098067167a062c1ef818d0026001c0a98067167a0e0452c802d0da60f745fe938d10764ed461f43dd8a9e004c52c80b10b460a143838ce51ece373a1c0c067031a07740098b3d031600b49278c450026261c4c58e9e83b7131422797312445019e0c6800700ce1a6c0098c4503b62964058834782ba16440099295101e1dec8dc81ab03222ff20edc013188a07248fd8a5880cf063403381a78026262c4c3805280cf001c0c681c9050a153c016823b0b46019c0098a590162262c4c38285080d019e0098a59016216d414287070dae4164705402d831a004c0a98c4b034e2cf40c58067031a004c4c3802d2fee30b42cf81a7167a062c0a9801308b2312a016c18d034e001c14281dd0059069e0a9818d0026312c00381a7188a0574a0a88830a2a218443591bf0ef24cac1ba836f0bc629620d3c18d0026312c4c5898702a6076c0d380ea83b70634003815300262964058896b0a9e16d41428373189638c436b8bc90afe071c0d3c375214906360a98007034e0e04a84884d22920d1c14286c7031a5ed45a781db016e035c7264347a2920f7407041a7800e135c2cd81a7068e124442e80130a7a0e7c7758c3c868f0a1483c9397218e41dc85585c91c620d1c1b541a7834e166a2f5c15129d1166e3b3828506e65edc06b85c91c61135e0a980070aa6135c2cd85eb25b5172600985c88bd7004c0e681d7142647ec59d459b89ae0a1400983732c3e1b1c2cd8f1e8bbb0a1400980d71c5e172605880b714a5166e00981cd167e57c459d44d7a72e0a1400981cd03ae284c05884d7034e534c00982850aa608ec50980b10b5e0dac38386d7068d135e009859906e62cfc2cb86f3214a1ad40ac871906ea2c944358779034606a40ab81890a3a3e6c8ad86a106b5101e1b585dd1c610d1e276859d0b5e5b446c74153800e054c1a38013189a25040098c4d0316001c1428c890b2e1ad420384d714f6166c07086c702ba291c94a8c73101e20243bd886703561c5c05482992e364b146f0459b8a9e322435a8013189a001c142859b18e64a84b1d8c6310ce20642e4459b802631342a78c890d6a165c4f480072fee167c26d8c630b36172442891850356055c7cd850b1d4e17844b145c9a7be5e7c5d4459b89b61ad4054972f2e6e01945d481f306524f7c31d885110ae46bc3cd8717052e091a26bc6b50b2e27ac4f48013189a062c0589677249e05643ba877b01c2308c40c886d09da153cb1d87170e3231cc03886f10b3e25ac1ae8c6327be2ea4199902b306a0e0c1db8079068a0d2c010831b08a65782203cc890d6a165c4f589e9002631340c58007050a07549278a7b01c202c4b3b81590eea1dec611881910da58ec639859f12d60d7463193df17520ccc1c1821907cb05ac8ec435d92d6406a1a3c35d068d0f86142810b016253721aed50922921b1c07081d902ba1ae41ae80e10d720f921aec285021602c473c8dcd1be653a21a3c5530ece0d741a343b1868a44b21aec01314ba0f8444043478026062c3b38a5d249e31242cc80b10aa6264c4c885af050a313c1b985970d6a0d1c3bd886d0e3258ec3788c3b0dae25ac26b93371c52401462184b31861054e0038153002631345b0838718460d74070815d253a2504644435d800e054c0098c4d16c227ac4f4854f02b7072c901409d813a07120a9c35d02a6101c07095090762056c5b143b1aa121ae40ae815b0761113623594e686bb054ca84835d080e03840ae8553070e150ca3e8561148e46ac5a84407a292054a1aec38716c5054e0098b4100262a546008191039a264c4c8970f1876291c0298c48800f11341ae800702a62fc428d832f031628f492780e1128224ec35a918f083621ac2cf8779290e2f6a0a9c44d000e054c20344a1a8863b4a0a9c44d06ba001c2e4832f1282054a209c6d314f21284525415382a61b4c2a7836903aa5f84bcf927302ae104cae48855109e31843fb8ba6882730845bd841318090da6369818b06d20df441d8a37214a03742f58a79178e4e349d98c7c86d3292c61085970de61ad438c841b10d6167c3bc94871819054e61185f906d2166c0a983750771054e2d0836913d627a42a7838904223adc693912d00fe5284a6881f905d605840a9886f0be648d428593cb1b5a1144992459b8b362ea22fccc890d6a152c43587791912062c492815724e6075453d948718e6167c2f7c38904311726291844c8a3b153c28e452386c6270a28ec92d23dd11361ae8013000e062c1ef800706ba004c62686d30a1a261c291844d17fa5a5cae48b73146e213c28b85eb2d9e165431a8c372fee30b43fb887f1711113628e801306ce261c02f898b089a05b40888b890b370ca481e444d8b4206bc0a5844c8a47001c0098c4d0a1a14740098a590da6062c2918bfd2b9220ec9c6877101ba30fca4393b3186d148e0d781dd0026) (q (ReplayFast.packedGroup 6 0x87408790691e4239a42e0805709ba132c803816b0212340413f8dc115622abc5568541156509ee0048309140209ec91784dd0b3241a432182a51c6200e41f8906308be41b2152c3ff20d909ee184828500123ffc00c8335054a38c4a978039146a39a4069821f04f63d347e842a586122804004801907ba09ae13a80a904d60a94018954320c50c260048fff0032087483484dd0996106c718952f007239a40698a5704f63c8490e816b20c6266418480e315ca2bbc1e68ada88370064054949c80133ffc6cd800901ae38c408c83df93f20e8e14b906c8013366c7ff8019082638c4004922f09ba41a410e8a0107be09ec069906d008a0e8a004c2851ffe006419a80091cd2044c02790af04ea282c7e8945301261e8c88887610f5603a416d837b304d00267ff841b0996006404a80d300122a54084441ba18e41a49df821d20c628044ff83cd114d104e6cd8fff00320464012826b850a0cd413a8fd1012209ac88c80b8880f02a483682ad08ce0e021ffc46308ce41a41f0c42d20c50f7e1c994c687bb073c834411b88c6046a1d6c2b91cd10436047810d0171046e08d8a008747117c8314381a22e418a1bfd06f1f4e192c7324369a58a418a170d1110fad073e231906c80330b8400c81cd1e41006600c8ac505c23c840e78ad307460da200cc2e1140e3ffc00c8f21037e072c56982d316960cc455140199ffe281c47388eb05c239a4089810f1b3638c401c80d330620064729436995fe0de481242e193860da417094012c9a154c1bf830320b60e041ee8ac913f62afc56080e3095e06dc73487cb05820ad415d83ad2dfa41bc7e88fa705a2082c338911b04d90f76b2683dd2d9a282a1eec3dd15da5b4c57243dd87ba41a426e83df0892038cbcd87810f0a1ffc43d93492be62b8a1efd6cd15e90f76257821d22f62bd21c0c4cb0d0e41a42e28569094603747ff821d141655844fd437f957627f456b86d32c8221e43c193bd10762b3c06e84cb1f790b861b489c315a62b141bb819311ce23ac79081dd28022bfc37f8a1b0da60ffc93082e110761efc191832b01ba0cf4551826910fe08449fa8645058e19ec590436993862a145419401068f5b34549421d823a045c08f821c818b08b4110822b20d603147c0430995122a1c1e68a8c860b2bb41e68ae2860752f455d837d15ad0a6e4fe80e3159d0a4e55a8ae9140e035c05a8e3084e70de450841538892054a10ece69245238c20dac0b1016e29aa0d5c65d0e25068e00985950b2e30e20c6c05f167d05fe3e08e7d050e3d620adc59118a6203c404877b10ce06ac2b0941e82a716b43a2877f0ff60872050d4a5014104161158f3a81ff0a4c7ea402da4ee440c023817e800f001c28d802c800f00b44a0800680cf072c197838b300e07142a7882f02b5001e016818d02a6001c03380ff020a068c1f08a7883471bcc0c5848714d251ec523886b01c21de4197889524e504160c6800700ce00b408281a316bd04160a986f3031a03fc5e380070bfe0a1406b8067005a068c0828a1c83470cbc14283870716063e1b883b6820b0cbc5a6866528f6388443583290ef22034586929527aa03845a292730972055c22640ff80ce00b40c68153000e03fc53c90a50d6a0dd48c7886110d6219c8df880d0f6e4d5494a866f01c20414209832f24e6055c0c78a2d225a0844b5983b6831f07cc1948308820b00b40c680ff02a629e435a918f10d6203494a80e10a9e22bc456815b143903fe033802d031a054c003828501fe04145af818b249e038419783690b3e091c1c189e313ce063c5d3807f2b2a4fc436c86452159063e0f982cf1d99041614281b481ff001c0338153090e165c003802d031a054c07f849501c103fe19780b10a9e13ac939815701fe0cbc85286b506ea3e5cc03815b165d03fe197927302ae165c0588013066a0e1c85286b5231e21844358869237e1de43d49355035606240c7837f0f8a1e7c337890b07060cd438e83b716aa19c413980ff161a44b410896b281ff07cc167829a80cf06340d18bc7000e054c0168067031617fc0d4877b10da03fc53c86b5231d03fe0c68bc7031606a43ba881902a61dc4ae4802d000e121c6388c21249e3bac36980e118fa153c276827d20560cbc1c189e313ce1a1c18185690ada580463087f7174e44b410896f1058a03fc0828345004248440fd86b086070cbc14283028347001c0a9818d005a019c0c581a314f2493c19780e10b3e106a0d1c007005a02c40d197c301c1068e0038153031a00b403382850b3e068c197836907060c0e10c816b048e0c0cac48ba6860707cc1678f5c848f153c0d3d2c51731068e003848702a5056636f894680cf072c50e8b5f0162165c3798c3501c2153c0338b4d0cca5d1c236896108d60f2c3cc84a9097212bc5a28b5507f6449c323843d0c6a2c3403281f306520b3c1234067850a072c50e80b103962d7c2cb90a50d6a5f0c1ba918f02b203844358b2f12d6167c3bc81a9034606240ab851d1f36275c387835b076a253a016c18d02a6001c009802d186e019c0d38b3d0316004c1c08c4b1316261c369924f2e4631143b887750b4257243db881917fa40ac383839302222e240f983290fee30b402692e3228a008413f836105c20c1418186ab02ae48d20d3c013186e02dc0e48013068e069c62243818026) (ReplayFast.packedGroup 6 0x822074d58d2b0233843008fa720d6418c313824d08566012049d06d0236366c7ff8093050a15440e7906901d20acc7d3972520d6078caaa823081d3366c0e79069023e002422d906f0c9603a4880821f043a41ac2fb84112aee20cc41c912f1006560425f8514843b087c08f8e09049a3e9cac08487225e122c3d58e6905ba0ad45a541cf9b36002422d847720c603a483782b31f4e1e4cb92906a81d3418c3008d9b0012116cb92906b04865fac8ac90e72aed024e0e780930d325c9408d40939ffe366c0e79069023e41b408d8009019a0a7c7e886950d320874734804f19ba024c93787a3222208ac3b087ab0d0a3e9c07482db14160af448d421d8236366c7ff82bf1f4e08ac4fb8257058208720e7d06d0236366c7ff800908b611dc8318601039e5c9483582432fd63abc8ac42279ffe2d2c1dc850c839f002423b90630c02046c6cd845b053e3f4432781cf20d61f748ac41cf823600247ff8d9b023a073a10ecfff16960ee44fe411d88ee418c300845b2b1a20f4420912f220e56048ac8fa720d609347a7411b8012116c7ff906d1f02180c14a8d9b005208d446f878f0e9656348378787222244bc08e8e69009e337408d8fd0823b3e047ff82951b3608d401488df0f0e44bc15f8e851f4d046e15982091f4d0436897820a811b2abc2568ab080130234718906d00123ffc14b810d20d2118c34a86990236545c8318601023a12c43438ae482370234718906d1ffe0a5c086906908c62abc15686990c1e1a5408d810b1b36050c01282bf01823e9c3ad822b220e2a7453781f70c8e0fb4831410d823604341848d9a821b12a408d810b011a38c48368fff052e043411384090836418c215906b048608742268e68844f0234718906d05c20e02086ce31004a41b47ff82971f0208d4539878d0eba0434734821d826a3c8208dcfff011a38c4836811b20d208742318a008237046c6cd8fff011a38c48368227055a550c831842f07bd089e08d8d9b011a38c48368fff052e00242db89f9155e043c23383ff1cd2418c27295170935046e0468e3120da3ffc14b80250232046c50089f920d2119c20382ab20c61024215906b0bee090c7198fa701370acc348408d811a09fc046952f00723ffc83680090b6e035c069809901360a9c1bf83dd20d2087450084ad267e280a046cfff20da366c11381f500863f442a8808d074641ac121926f05250e8e11380430746087cbe643a3a0da3ffc6cd822703ea3f442a88043011a09ec834810b24de39a434a82bf1f4e01441d182d908121ebc3d58751222201b40018ce6811b00242db80d3011a02547348113009e33743d191110ec21eac07481af05b60e945ec42279b363ffc8368f81005208d414a84ef0f1a1f7c3a9822704f63ffc23584091d060a4a113cd9b20da3ffc7c08295046a13bc3c788170f1a1d4c3ef802901ae0a9c04c80d3008a418c537906908da41bc346906b2fd6089c741841e8b230afc734446d9b360a5411a84ef0f121eb43c3912f08d9145600c8fa6886b55e40019090884b0f4c01a8eba87bb087c01c8d2f1a6204e4b308fd107ba41ac11682411f4e40f402c808b084a10d462a43dd8c9e04e421b854109ca572c02c868d091239a47d3906f19ba1f2430f437f8b6e083434c906920da545c12c906308be1a5451484b50d0e2e42106cfff007241b409c954320c61804b308fd10aa20dfc20484370a2a41ac7348cdd041a1e848888fa7106e1eac790957705ae05dc83782bd16950dfe09c906d09ca12241ee8e69273e09642a0868d00b20dfa2a0c0390272564229ec45f12450e8e88b83a320c600aca9d8a6e8a2b41b483585f70086025409780d5053e3f4432784d71f4e0afc34844d78c3a18f440b9808894704bca6a4495808649bcb308fd0890f5604495861e88db56047d3801902260b62235d06d20d229bc83187650d311136012810d0eb23a0a217c40907fe1804568829708361f7c08e844d021e210c83480911cd210bc7e84459a0de0eb47e8411d8062047423093ef01811136018971f07a510be21b82b920d63384837441f9efe39a220dc031052e119c56891090181104e15c906e87e304cc04543dfa0da18047ff8297006200242db84e507ba39a48a5875f0e963264343906e87bb00f402b849b04b2022a184c13d1e410b86834802502320a5c300846701821d6c3af91070e96456464c906b039f1a348374019856239a2004c00905c22ba40e7801909c241a483688b908be545c83140199b3600240e784e120d23ffc00c82e115d241b45da88b908be2a8c8318235008a10bc20f97d91f01073e00c82e115d200240e7813920d241b434c845f0611073e6cd800900320b8456f81cf07471044206906b06131d9483142939cd209ae0968f20839f09ec83440199c620b841498fff00320e8c55a401980120b8457481cf20d2042c135801885270b847188293156a0e8c7ff42e1ac9a0022152c2e10ead0a4e2098e3084ff04dc790427b82763c82004c0191ffe0024503821d20d209ec718827f2a5e39a4790829309922bc40718a8f0732072c1fc429389ca05dca9993fd03b909fe13d8e311ffe002450382930032366c0898e69012a034c02194c484f73ffc0048a0715d204646cd82a500122ba4203829280133ffc13d80d71c620f7c13d80d71c6200240328fff0032)))) (q (q (ReplayFast.packedGroup 6 0x154432780051c624504a9c40058aa23f447ff800900263e9c8368029043e0014835861d0bee01b4015811b1b3626947344005800a0a9c7d38fff0aa2000400480130052087c12c82571b360ee403482e11cd20b0483740058aa23ffc00480131f4e00a410f800520d601b4015802f1b3500162a88fd11ffe3e9c83680290c9e0024009821f05ae073c3d787ab0f5a39a43c587472222206c4a2809504de366c00284ef041e3e042e8804308b60362000cfa720da00a410f800120d618747ff80c51c620a5c00480132b09082e1058e690012004c0f0c1e11b3503160008029043e08c413580c50d3109ae118800100520fc412f4231800241ac7ff800900263e9c014821f1b3609840368093021638b473482b90d2101b67ff80090026154420d40699ffe0024009906d1fa21544327806c80030024009906d0052087c7ff80011c620a5c28682ad04b2366c08c80690f5e0b52034c00900263ffc7d3906d000238c414b8029043e143415682591b36009408c80510ea201a2000c0291ffe3e9c83681cf1cd2000412c8d9b00a208c4135809284633ffc0048013043e154462e82d6841b04bc34a4001a0da3e9c7ff81cf1cd20024009821f1f020a5428682a70412366ca97845b057200048374209852a002400981e185c2104a0e7c0090026087c02a81cf1f0209646cd811318ba0b720e7c00900260a5430182d70f5e1eb43c587471036552c0f0956d1b36418c2e8845b2a2d03a612a8bea81b7399c1458e5c8127026414f9418805300a47d3406d82265502014cfff20da01b483586990d221874116802901260314718829712320aac15c8cf91cd10316086820c81273ffc116906d0012004c7c0829512320a9c15c8e690057449478140299ffe01b4835822d20da17dc30e86991b3600a4049810b1172136c88b90632fd600aa049c06d20d61a6430e8fff045a00a46cd805120da002400980931c62046414b82df0f5e1d1c98140939ffe41ac116906d0bee187434c80930812134c31e81f5102e3f442a883ec8127010c7ff906b045a41b42fb861d012639a45e484a3050a0a7c22d81ce812708b410484948053366c83685f71ffe00240098f81052a00a45dc891901b61e3c1568113102e39a431e8cdb2fd501b67ff906d0012004c062842500da366c04986210d1a10c4834906308be03a4734906d1ffe109434690690c4210c48319263123241b47c082ad0a7a1024ae54093a0da3ffc21289190012004c34a906f086e607473482312b9600f4156406d884a246402882e120de1a34834811f05be1ebc3d5878b0ea244442778f8107021024049806d1c62000c14f8ce71fa110961428297052a38c41018f80818b03147ff441f807a597a015c02b1c65106e89281e288230a1406844078ad64dea1ffd1bb0af64a2a1f8c1771e410fb6327980887c30f8482f84111b250f86205840d1b2d0f7e0f78bf2875b11e406943a382f214ea1c0c6210c1e19221bfc45f07ad0c26260852d2a15042689a810885c34494ac042d98c4e0c54b4e42b5856a35cc1218f7a856b08dc11a8d968527180c87f84ee84ff10241f64227825a0efa10ec1ed21b2408205ec669221602f2104c45b08ee1e4c83140bd81220a4405f40938812441c3a88ad11b66418c2159068811f3dac81e40098412002434c402f928a39a2004d06d041241ac2fb8fff005e024c004845b021a38c414b8227011e41bc05e8fa7045a187408d8fd1057239a4105c10f176102f601e805904960872047d06d0012024c0178209021a38c41138fff052e41ac22d8ce1107a210c897875d011e3e9c116820a811f00f4004845b00b2092c118808b1cd2042c04780bc844f024c7ff842f07c10436836906b08b611dc0868293027217dc7ff845b04fe3e9c116861d02363f4414f822704aa2462113c29f056e089a13fc03d00b2092c269808a821b418c836906b1ffe41bc13f8fa7052608b4670810d107909fe09c803d20da3ffc02c824b0116102413f8293850a24c42a8427f8bee4d5c6708241108240f48838171084908c602b83f0843b136c04542098126498c01741cf9fa2046e3278037a86a6022017d06d1ffe00bc83480091f020a54301845b006e3e9c110800120de03a473482b91fa2193c334883d108244443c58ce70006237a074c117088a0b6489885d08003088414a86032b1a20f4420912f0f1655a400088de806f41b47ff8f81052a180c004845b006e0afc1598e691fa2193c87a8cdc806f1a54017d06d1ffe3e04004845b006e38c4156802f1f4e046c83582372a7e192c327906f05663f42017c02f1ffe0a54301800908b6088446f87870f1a1e3c888875d0e962f94074411b81263e047ff829504a62464119903d061a05c4bf640e9a296563422c4037a0da3ffc7c082950c06024c004845b08ee418c01b80e920d608dc46f83d70f1e13d43a5866d0e2a1acc3b940e99f0200dc8368fff052a180c0608fa70442237c3c3878f225e44443a5958d20de03a47e88ce7000a55aa074c2b92ae239a2060c05904a61502049c11b1b363ffc004845b20da024c7188025052e0464060875b0eae1d7c3a391110e962f947e880e90d2a38c414b80250012116c08c80c10ebe1d2c3ab875b0e8e44445f28fd10ba20acc7d3822b2ada0eb2074c45b052e03a483782b91cd2013c1598fa70456) (q (ReplayFast.packedGroup 6 0x124414d41b78b6e001cbdb8acd06ce143405a8553047616bc2ce87071c3e4b6c2df8def0952042c51196d115962b3c14d933520b20b82074c06d0182154c96d859d0da6042cbdb85b7000e2b3451585bf0d7203a41b38abb1076572414d88052d8e5be456540e994565edc566810b0a1a035c05a8e4d144624f4565406d81825edc03690c7272e16dc0038acd15aa16fc2c986b522f221848fb84dd15964cd42658ace80db5edc06080e90b6e587c0038acd15aa28ac2c6945d00d903a606085530b6e001c56a8a2b00d203a419482da8183004c0e790c7272e12a40e680c11526082c16e83030026427c3e581b72da22bd216ec013272e5edc3b185990aa616bc38383671c3e2ae411d80b505b90b86c2c880085bb0c9c0098e251bc605dc0b681f32dd22a9a105c0c10026073c86393972f6e1d8c0e68a9309ba2b8c58084a90b32154c19393690d6a0dd42658af507ea4cd41c787fd154e27cc19882110c6a1b3410c40c1839e4e5c86384a90182082c170849106f6004c19396cd075651c4560420b8e2a4e5c0e6859909da154cbdb85af0e0e0d9cbaf8e1f0476098c35582d105ba02d46f18e4b051e37f41a596d104150b760098a89064e1fe2060c1cf06da3b949cb81cd2f6e030416e85932dbe069600981a5150d0b760098ad915121524a2d40c1a72e073406041cf80265edc1c081cf0ec62bec571830505ba0fa45648013232a2a4cb558afa87d312e42a18367157202d435c8bc309222bd216ed7b70ec6004c57184b915f616341828b010d66202c31d8aa706621b1c1f49080839f004c0e7919505ba104cb668ac28827154c96d83ed05c10b7638a801302165edc1b380d704c6104c16c82dd3045104e168841300260fb454441cf86da5edc2108381152a10940098af9039e2b72212d7b708421634212842f8a860472212c3ed07b90e065118425245e13742b4960100262bec58086b32f6e1d8c57a84af07011096511836d0026109457c8a9530560b62212d7b70842137453b86c71c6a109425786b9210d109600983e12dae2a2a210c0130aa62bac1cf810d0d66115c03495f702ae0c8c5ba8a8888372bec9308ac2882702d470543f183262aea1f6c32706f65bcc9c843e195e6004c62043dd967e004c54843b99cde043c80a43818d8e421a1b4c5b7000d04362c7810c868f0cc40c142e18026073416fc3471505016e02d83a285bb0e7c7888ab285b7022454c42d99676004c54642d580262a0a160ca43002627ea15aca13002627d213dcb3500262a1a139ca51002627fa135c05f160d096e0c58b24849f3b5c78483011d9d08c637f90a883c3078450942298ece2a12113d6ed25fa19bc999420f86f609ca105c34d1ebd08260098a0b24c227ea074c007145601a4074832327ad07861be8a42839f164c0d2c549023b1bcc369962d243d03060608372821b164c1cf40e98a861acc2c784fc818b004cc1589f48183004c548837b064e0eac3e59799217a6192036cacd1b122b2a034c58f0d66150c210405588121922017c3e1005d006600c88e6805f41946ca840f20b900ae01e82048033004c4c34009845208b481b400180020844000802b05660004015801920da000401580551ffe41bc0048013005e0a7c71880692256418a017cfff0012004c15891011cd2418c01780698c020a5c0878c9922620b6a02ac0550422000202acf8120da3ffc14a802b0002015448c82ad20da3ffc301829505660024009806c80ab01a47c080551ffd01a67c0906d1ffe0a54159800900261434156906d1ffe0a543018009002601a4036c6910d2a0ac44ad80c11cd2418c6cd811323c101a67ff8235046e366c83580c10d2900ae000802b00da087c062824b0492366c1dc8069057639a2062c06d043e00ac8368fd10012004c0008f81051e180c7ff80e9018a41ba074c2d70f5e1eac3c5911108690316062824f057a0ee2062c21f1b3601a42c8406d8aa23ffc074802b1fa20024009906d0002043415580c505563ffc348869500da030481e83b91b360aec11f80691cd104367ff906d0c9e0024009910120c6180408682bf1cd233743a187a5222238c43a587ab0cd20b6c22d810b01ad0436880906320da1a4410187431c6103a6015906d1fa23e041478fff054e246402ac233065e40f2015c00104223f44004801320da00040158fff0aa214341558055018b0afc7348cdd22221eac16b82db0226045c6cd90690d1a04341ee40558056002400985510a1a0aac7e8800100aa40f4036cd311a5e1a4434a860f05b1015683780431ffe41b400086910d2a03046cd823f023a49bc13d94d91cd100bea818e30805700240098fd120da3e0414782a70a1900a634f963c800b0ad47a88d87047a3fea000c029043e00248368fa7002600047ff8005005e38c414b805520d600ac734806d01d2082a02ad06d1ffe38c410f80551cd201b412b8bea80db41b47ff8e31052e002400981a51f01015614b80090026087c02a8c5d227d00be7ff800900263e9c836821f005e41ac0368e69018a073c049812b03c1073e199825e818b087c7d38fff20d601b47348285052a25147c08d9b106a0da2036c009002638b40158113022e0a146cd893120d100be8368fff043e073c734802f1f0208246cd825b17d500be0498257044d00167ff8009002641b4014821f1fa2) (ReplayFast.packedGroup 6 0x1aac36981cf0dca103c6cf44558242004c2c780fd021617042c585bd25fa037440e91f7261617721efc58b0b7a207407e872d0b1e004c1f981eb12f24bf41cc80dd24ce124c6058372824303f4a9983de81d316840098483024203a21efc0fd0b921c1c0cd858f0b6a162c00985c51b5a45d42238a5114aa548440e91f704fb5b9c97e420fa2ea226a07ec28d0b1e162c009895312ae17e436985a929ca207c07e941d17f613145fb84bb0166120c355945906522ddc80e93ca81fb0a342c780130b1616a4a7288211032207c08586d312a617e44ab85b517ea12f42ff84ed0a9e1fdc5bb83df01fa2fdc05984830d821afc13e94c30be611541078dac8907153c91a90e902ae0f2c9b340fd8a9e168427685b512d6113ca9384c30cfe120c6e5936b0dae031c0cb802101fa01e4201954900c50f7e146858f0026162c2d494e5104220642ff85f90da62fd42a7881f0fe2042c2a385b717f20f7c5fb84e52d8a369c1e5866f21d25b2434943df851a163c009858b0b5217fc4a985f90b421b4c5fa8bf9097a255c80e854f23e2142c35583cb07be51622ffc28d0b1e004c2c594e5103e433494a8bfa8b530a342c7801312a617e42c58a430b8a16a44ab81c912a6471c43883230a9e16843698bf51e022fe4a9084b103be207440f945917ee3b548fb87f10d5625641e590e88b8b17148ba85a7914e52248d2449d8c76515a1f9c28d0b1e16d400985a707e63004627819b1e46207c8c2849d09da153c947917f0b7e1bc41ca81570c9a387224ec58f00260fcc62795f118910fce2d3858f0b6a004c2f8854f0bf2066c97e953301ba02b479a9293188220ac25a881d103e20a48fb87f10eda17fc6179279187202cc98f96c502460fcc1e58065093a11045f3850e8bff13b42af95371872111c2cf97bb0e1e16022fcc58f051a004c9498bfe8be3163c0099293283a311a2eec013187a02ac9908c2a8b4f0a342c780130b4e17262c780130b8a45d49498a5a8b8b163c146869b058116fe2c58f8c8b4f0e04600433fa75258e2146c1910b1e162c009869b067e1714146889b1056476c40f85bf12e90a362e2833f0b1e131414685c91056208440c881f230a151c0c8858b22de476c0098e1d23c6055c9e592350b4e2e0a2e4c1910026476c6df428d8d36163c00985b5067e17142628a53113a13b42a38555066a0ff4a3f8a5b16d245bc1468a5d14aa598c410901d10324f2c91a8a270b4f1aaca1e44c5898a32ca19fc69b0322163c2c58013067e07a40f6889b12e212f483e955d103e14348c281a901520aa21efc32325522f5219fd4010b1e0f7c2c5882b103e461438588210a12206440e85c50a9e0644274833f097a51fc8f191db02ae169c2d092d5246a142c35586bf0796217c31a97b28b4f004c8df8191066a162c2d3836d189e30e469686ff0da64f1c4088fff0e621fdc83686390ca644ca19fc0130b16163c27483df1056207c8c28821103220748df87bd0b8a153c2a38191186251fc8f186ff0da62adc8ed8c2f02ae1cc41ba8c270b4247bc96a866f0d561afc9f9832305e2056419f94c30be609a4bc843df8b8a153c2a3869b066a163c2c5801304e620aca3f881f1042296c8c288190b4245bc8f18a5d02ae1b4c55b91ef25aa1fdc1ba86ab0d7e289c3728331225a084431a83df1c3609e49f145c58d3620ac40f90cd03224a547f145c1aa0e58222d4c4e10b5116fe8c280f124f116b64af82ac8b3753c47854597a06a09047fc4591ad0e44ac0238ea48b1f072c1c5924d0b1e58c42a0458f83960e2c0e294a5065e601c245458d9ad63c1408c8dce8ab707e42f942718c9e43d4138455989da4a1a2a0d41d01c10ffe06683fe87cf0f9c30b42dd89760b72107c18923b5073e2a781ce83c3083c0f044c58792131229eca3b06b9130626091ba89370a5c24d4515802652f224cc56f09310efe03683be88db1b0423642d981c20b6227ec06d133513a62f88be089bf12bc4f644a7894e27c2262c96b0d11130651d8942897f13cc4ee44a38662231a24dce4318cd12561b394c483bf2f840ef448b820e02b49db44878e224fb2236c3e70a2103ce22784c52e2603cc4d5442186f61082235ca091522117e1be86d3108e5e1441d858715e6037422cd3b315d5027604e81c288af23ac009898a889b2a4c0098b40888b004c5644437850a325c45d4435a0b23254a7a4425967a004c54744218f96214c87791bf0ab61564ae34413989e004c58043e9820e280a1c0d17514b90b862c48e3c85bb161c05a915085b72b4c0728a8e80e301c4798429b9c4a3fd414b905484531994724420b9c9e398c17a8e5a8413355c6a982f51ab106de35c8a2a834b1a2cb52410d9e52119c798406da80201b2074c5c90a1903166ad8d50818344a4347406d86d20304a8480c12292030403680e12c9a282c0748a08818301b40db80c509d25edc03681b7018a030483b810d045206943b38a92834b075c26f805f034903164fa8a0b13fa0dec36980c5064e28242ce820916d61c1c2b092ad133906de03687492f6e2804505919506da2824aff837521390306504876707b901b60369149018103a6bfc85832ffa115a060c06d03b20384a84970880db030403685b7000e2b5a036c0c100da06dc07441cf82d644720dbc55325b61b4c08585b7000e16fc0db8abb1076))) (q (ReplayFast.packedGroup 6 0x2842a7892708a7035c21a435d8706601c38a845309d60d72229c59f070608640ab896b02d2028421a80a901a248f422984a917a2258c23e402d8e2a0e0cc0380a10a9e00b4275835d030e060c050981126c22122223c5370869103e1a2929888074a4c55c43f3acce079a1efcbdf0b7e29021e0c5f3014242b414080d703cd0efe0b196ee876f001c57f40a18a3602821b1c59f1d9503e607c8ca686bf162cac1433b8b425ac2199c5770ae251ac43741698a9e44aca68965f1d9502864a080a082475344a5c82ac818b39840628113023236aa050c123014201b46ba40a18a460284091816906760cca19ec46b16010cee0788ac716021b4c19d838b0396128a19dca09077e2a42199c00715f90286050806d1aea048a171c079030d0286050940d0a460d7a0ecc079042502860ec81cb05c607641c580a102450b8e0ec8363076d0766a06828503b22a3c47288e915fe1bcc36986b50a462b141be81932c8221cc43a87bf235e206419d833d23a64fdc38b82e30c9e164c0708ae906662b7c2a486e50bee18dc3ca41d987125034291854702460cbcc03807f1e4620744108211237e206418f94a10d9e1b6400f839b0de61cc435a866f0dca0b1431a82790ab64fc20b4d5fb024705a40ec812307822a945d380f10a820d8c1c1902b0a9e09d4a4b94c707e50f06a0683df06be0cbc1c4940d06c609d4a4b8007298e0b9c2a082190a9e0f021efc38930c6048ca068aa303cb4a4c553412393860d8c0368169024650341af81cb151e0794548412382d2270c1d98363065e50341af806d02460f7c580837d0652481a1f9c51d0783164415343b7a5fa040407d84e9065e0e24c03949705ce0eda1dfc8471076161c06e80e308050ede13a8021182e010c153439ba8fe2b221c8c3292d710cfe7c59051047236820f2d47f150506b6194919082d305a40f2832f07120edc036833f01e22dec5d386b5124a57c40ab839a82d30cbc1df81e5065e0e444e3838b249a4734c0381c502d203840d684e921a20d7c09183c12e662bfc1948068878328245708af30d720e3a091c12315890e461c481e507820e421cdd27301c10e461cd839107e62a4457e8a0908be2c02201c45915e50fce19783df151e2a4c369832923bd0f7ea3f8aff06fa0ca4821439b83ca0e6c1e0c0f10722001a1cdcac50722048e1948122871b161ca2c43818b0e2ada1afc0f1000d0cfe54b8aa528fe2a8a146c0e9000d089e10f8f051dc635dc115841f1ad5048e56391911591041611381232fe60412113c1231af208846bf41239b165fcc7ae40f18a82153c1af80f1024603a41468b4f0322162ca068b6323b61b4c50f97e12f3e2d1c58784b706521272078c35f0322048c146858b281a151c4238c7501e20cfc53e40f182460a34a06835f0b16211c63a85470a8203c4bf09185044e207c8f9435f824603a4598818b051a303c2a0882b104220642a783812fc20d7a1c0d1db1499048ea3f838101d24a4c0914381a8fe15042a7828d065e5034791881f230a4a4c8cb8c110702055c0ea9272870316fc527428d851a20ac40f9185071215042cf832f2e760862199c4eb07820d72146c5410b3e03a41998b3110561ad4949881f1ac60a34599433381d251fc2a0859f0b16153c415881f1042461440c91e302ae49e48f88b470d564f7c58783330bdd0d7e60384652f3e30945be86d30fed0a360ab832f071a0862078c1d5065e03c4939427d81c203a40ae94212f6a20fa113c84718c9083e1c192748247503459940e9841e54cca008227041e066c091854f01d2163c2da801313220d7c621882b0b421c1c6d684b5103a207c22391f70fe209f461884c5187602ccb6283cb0a16055c91e4227841e048c2a784ed01d2163c2db801307020e6c8ab84d514b6295406e8f23251e20742ae91f72dda125cada420f851a163c00980e928023002091c12322de03a42c78013283a3122091c35f0206083c1af882b103a47dc2c78013024650740558c3d097611241134123841e048c1afc0e90b1e004c4c883f2841f0a342c7801317fe1b845fd4123a2ae169a07ec55908064352074c5b50b1603f40cd80e90aaa048c10783df0e0e24142d08dad009a111c1af97ab097602cc40f87f108d20f2c28581611ea90d7e07e80e90246083c1ef858f0026066c085835f0b6a168438385550a6636b42c58a6725fa42dc286823b01ba197c61980b1096a377cc21435f8e0e14f49b1836706bd0f7e107812301d21554396858f00260fcc4c683c10b7e25d21e0d69523d9083e09180e901fa1cb42c78013041e0fcc2d0804d120a40ac1078bba824703f4a9985f10b8a03a42aa80fd0b1e162c00983c1187a02ac25a97ab0166299c97e881d103e20a428680dd23ee1fc43b6895d02460b3c0328b870c8e137a1e0c5c52132207c1e080fd230a163c0098a670a1a05742f143c18a7e1cb42c7801307e650544c640e981fa54cc074412182ba4cc2074c121021603f40cd858f0b6a162c00980ad0b8216f440e881f23ee1fc41ef870708aa153c2d08dad088e299c97e83990a1a08ec36b80dd305a02c479a850b0796425c1e080e9309e309a1e0c46f078103a62da84550242042c07e858f002617041ef87070b42153c29985b709ca066c6d684470b1616f44108819103e1fc46148c330a8a02cc07484691b92) (q (ReplayFast.packedGroup 6 0x232131c0ad098608c6343849e83975fc476c41a58da649120acc39302b24842046c1a5011a001c0468013281a14320d2c08d00260c62060c37d04624d4a046c08d018214340e58a8106f60ddc0d28ab8811b030404641d1870a0dc2060c51b018102360468ab503a20304271806d20d107460468ab50182098c54081d1099a2f2c55884ab288a2aba131c76701810236286808d0e5e2ae2046c08d034b4994554408d866a0dac0d2850d03962a04193822512760234b668ab8811b03049639781011908962c492ce83971a6c06041a58a1a151c93882e48183030455a8263034a00b428681dd039608942c281032a662ae44528aa8834b0b8455c81a504c50b860608ab513f20b84540802d0a1a0dec21096fd12320cc492f42e18da6030455a854704c6231401691b90a1a0dac5548379114a486c2c3893b09822aba060c9f904c61a1c2658309098e431c5578aad044a12e41e680c120f5098e182855323560b8455c83510a1a27e41c18a8115620c141318aaf2c560e1a170c3510a1a0e0c54082e106090e0e18281cd07050e1e8578aa887070c141a8850d04c64b0c9cb8ab9044a511455795f523722aa21a8cf39060b2ad41828319805a1432182c9f9156a2ac425a955f103a46fca008ab9060a57cc55443059562500455c89f9156a0c1454084b52abe208440c91b90da60c9c92181cb04490c16ba497932f0a19bc55c83772dda2aa20e5c1cb156a00b40e58ab5060a143418c850d155e161c2a388c5067a24ec4a5811d15710cf681592fd009a122a182c1cb156a00b4286830506332aa4b66947f15724a1449d430592d6231497e902b0915072e00981cb0a190b86c15826285871f2c3e991f723ca558a112c0e10a1a004c5594221a50a1b740f781e92e4e0e5cb4a836d28c9086e61b801315d108661948b88841f26444c388d312a603a496888fe83ab03a446941b980c231520dac921002623020d6c1ed2891069e8dc82ec831f33fc69e823d193504a6583801314fd048e276854f0dbe04a42d0818f066205a430c87150246069c3108d411a3233fc6818d430c06192c14a82210cce0d4488941a79a82346467f8d031a7a17dc14a8225193605dc67241238c5a189c091418f8436069c036854f0dbe1784026831f063a0d04b42818524e60ecc0c785b50ade333c0ee854f0b42021409e81b4834f34c40c7c54f09da1b7c094d46b0a7618ac34841238a6a1b7c31940f19bb23df42318f78809b058c91a846d0b4201342a781ad066203c435f8011001e13b46a497b281e3058c91a86ab0b4206b4198832f0646153ca6894b9009a25ac006812301e20d9c8828cca81e303c4094412382c648d435585a10a9e5344a5c804d12d6048c65681288247168409141298b6216cc2d78129179a2abc55c8ab50b0e1b4ca2c4145a8725c8a078ccff1ade32fa016c32f0d76063ca06802d034e03c456380a106e2051419e41b5a5165d720d3c453252e25040d381b5065a00b45048383070e252454883e528060cb401688ed014224ec1c18211225a0ec41a28e1b05860b146d8866f219d06d60d3802d16020284016893b14122a9416781f301420ca436992811eba1bd407041a7805a028419781a70d7624ea0d3c5b7034e0d9400041a7a51200b41c1832f129215042a780a10372069c0ea92c52c7a0d8c28781b502ae5deca03923c83ab0cbc1c180a10761069e2a0854f065e0e0c050818703aa0c640d341d5865e07520dcc541005a153c0508927041e06e405085650ad61b5c21a41b9865e0e0c0ac8949300e15042a780e92bae08641e0816b21ae38443378687145e2c3c0dc8b9c857f0bf479941d5870644b4ac49153068a10da0d6c54f077d00b638a802d035a0cbc0ea80a106e2483a0d6c453005b1c54016818f8716028419781cb070e063a016c0a10e2a00b413e81ad281e00b40709099103e46bc1e141ad835a503401680e10e2a09f436386b3107e055c9e59099103e43349cc91af103a14fca5982e114162a4c5718305249212f457a84c3210d06b6197940d005a038438a827d2132207c8d786c70d6652cc5058aa706520b3c7f940d78de613e2016c715014200b406b80f128fe2aa206bc0d70dde0284a06802d0806035c196940d005a0e0c050882b103e46149ed81572c6644b41748715299206b206bc0a10dea035c94441ada5260f7a06bc0a1281a00b448c81ad01ae0afc1da882b1db235dc40f830d230a3c2c17a93da857f0284a06802d123206b42a781d5088d035e050940d005a24640d6832f01ad06b60d68ab881af0e0cc03802d0142246438a85b72056252422c8e1102d60864bdd85690ada035c365968d0d8a182c77f86990d22016420782bf0d0e029cbe884e488b3153c223c18302ae4f6c8c2881f1e4500b622c80a1088e00b438a837122061d040218dc288b300b438a80a106e235d2223c32f0e2a0284016837129da1f0c04c82830bce59c48fe43e5865a4b821d8c537076100b6016832d07061c54050854f1292116422392c52c7a143c6cc83e4888f11641c1802d065a028422343b18762079a22cc383091a00b218cc93f0b3e0c641a289b8805b0cbc016445583e63b62229c1d5041d00b601681d525c10d761488fbe805b02842a7802d124e0284229402d86ba0e0c01687150b3e08640b58169281a38440f2435d86ba) (ReplayFast.packedGroup 6 0xa1460444c1850a24c2255c2850f21129e1429204894b0a14855449f8fc6023224ec2851ce5126ec2a808c892f0a14a82448d850a44e2073c0e70119122e142981a89070a14810447f850a275a236c28528e511aea25808c88d3324c0464465894e02321c1c3830119117e1428c9684070a141014459850a53f222bc2851791114e1429474888f0a149b14437850a45b2219c2850f39106685d808c83ef07dc0464207850a081a151c2a301190d9e1b3808c853f0a7c04642a185420232067c0cf01190a7614e808c84f309e4046427784ee0232063c0c70119036614280d885070a1414142ad855a0232154c2a9011907e60fc808c86e70a141b9436b850a0daa061c0c301190326064808c819b0334046440f94ce0232201c3932cd906660cc802087cb43743ec4201865e08048f443df945a03a44fb41c1812e0702060c19301810f4678e8ed1052a3bda0acc65b05c10046008815886670044199433b80220cea0d6c01103590f3e00893ce81fb004407e43c98022205204ec011013903ce00880f2843b004410e41db8022076a011c01100450f1e00886ea8223004408840538022014a1e2c0111e7d0d6600883588787004480e43c1802242b21dfc0111e690ee600883d08767004472943b180224ee2075c01101d50e5e0088b20815f0044057438b80225ffa1c3c01124f90e16008931c87070044b0a437d80224daa1b8c01122890d9600894c2867f004443743198022491a182c01124710bf600891f485ef004486c42ef8022212a172c01121b50b8600885f2804300440104245867e36141228f7484eb09d404642bf966e004c54442a780da004c13e8b89170e04845c042998d722a8213ec06d002609f45c4423184623492143c1dd1e2607742cd427d802602aca108b0684c7349467f82ef1a3d08c667f82fd1a8908a678982bf1db10886688913b1985083e68b828719f907560ea820f05e2126c748420f911a37b20eacce905160a441788dfe83a7354414b8d8a83a328940e982f103a106960d281d520320be482941d5834a0bfc178902c83a73f9470982891f8507466748e94834b3b1475482f31d61056e28285a4828333ac71b8ca2823b0ed442440ff9eb6375464880ff1c460bdc6eb40b59f260a5c6f2409f9f7237d2007c00f016a027c0ea80b5001e23fc08e898d013e234ca0e882b12fe207c8c2815b0d5608840a0415bae7648d20a0c0b5001e027c2db8991041e234c41588211032151c9f983230726601a08ec00f016a027c1109293132102de2c48547023902d605a8013013e500494988f0816b02dc05a40d18026232a05bc0b70026027c45e801301a245bc47840d1864e004c0f681ef2d9a232c383819b06c20dd44e840b78026027c06888cb0026499405b40d58a8e0dec6f840d1ad9a004c007822111e102de43e88f0816b004c47640b19db23c2c17b8f32815b22ac431409f813e01b40f481ed0035027e007801880e707b40f4967d1e86023200dc2a70f860232007c00f00360804050808d03da07a445d401b801e006c05081d080370cbcc03400f8a36028404681ed03d2003c00d80d11e85019e2b594b0803f00440f6809e803b3fd47e5828b20a9005e8af96850d4e1ca2008c3c7015a129405b80b1003e004400e8a3b01a602b400b96d10bb602d4046820700ce24141b281dd18d1019e00f80730e3e005c2d080ad0b620dac0338ef4816b02c400f80730e3e02b400b85a10b620d9c05a40b78792007c00b80ad0b6202c4039871f1b5a16841a580b589d23bd2058c011003a007c51d80d30bb602c4046820729d902c605680172da202842748bd880e7005c00f85a1078a3b2a00fc01f00e6263c00988ee80e7007c11884570a8e02c40398013119e1ad486140738162007c11884570a8e380c182807312ee235c6be8956816302b4a998231003e380c1828011003a01cc06981dd1b9e02c44bb80b311ad02c600980e5117d01ce2758016803f007c01680a1011a544403989e711d626c433280b71c9501ce00b83c500da0f3c170401f805a028400b80ad00220f1c00e801f01a22dc44758141000d007e00b80ad078a0f242cf82e4802f08c405880ad079202d406a8263002e263c4c189770d661824b008972802f004c00b84e9016202d41e380ad094a17b42ed86c302b5005e0588011003e007400b88ef0d6601ca0adc1dd1e65035622b80b582b623ac0d2815b1c0602b41e4960104c602d4070933d11b902d6050808d0bda176c05886c30022007444f841904c603544ca80b50451069605888ef02b7028404680b104fa279c21980e10bda176c3618011003e0594103929502ba2024745815b10ce0a6438b40b1834a004c11880b108ae50744c140b1834a08c40e980e10a82146c486818b0142023445780b119d9069611883190022007c00e801711ea01cc4758547213220840168819034a235a118c0ad099608c21a8c3b91c99074e18c835103a60a3401688ea83a70d44056859d03a651421a8c31906a2115c2ce897b06e223d446b96cd119d0dc61a884570026260c00980ad099a0c141e28011003a154c0e68a4924fe034c4bb8bc112e50d4618c8011003e007400b80e911ea01cc074854711ae4264410881903490c663808c8101590c26233839e860b221c009889c85cb130c23f42e1a9da0232155cdc30556))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c24382e905c107be0f786a305c1054e257815282370a2c08d43f3845a135a057c00f015d008e9338022873f4e540e6839f085e48bc2c185692c02004c577969b15150e7e917858309ba288c1b797b700da41a425783f3073d10be26e8a2306de004cbdb806d15d638d457984af20d10dbeb26836f00260e9415a8553232a401c4ec81cd141216641ba81d5114d0dbeb26801306de5b344fd436faf6e004c500837b00da16bc1b78a090b3a12444e98bbf1a5e416c7b88dc2855b53b415641f98422386c0fc801a86df164c1d286b5064e57fc03495f706ea0de41b79077056a2a54160436f914e0dbc16c43f3802610bc5754389808a10421aacc2900262b6a14dd40106d106ae1aa81aa849b33c469482951a1908ee0038aca822b045477e8e57022635a20ead231121246720e9c68709961a520e8c0e91531017604a805d004102d60ea81d309be125c2368453016a599cb3883730646002c0e8848b225902d60ea81d30646137c22980b50712074205ac7210e3e074c191846d0016125c30981e90d4610cc46d834121da13b411d852b2c8639b403f824d078a02d20eac1d309be125c229861303d20fcc0ea829b0d46093410b82e10ba60dcc39090ed09da08ec29588c30d21174e1f9829b0c26074c22984df03aa0c5c19185d32ccd0fce0e9838988da002c5f78323092e44b41a1838906d50a6e0e9832309be114c30981d508660d04b2183f3047643b20f1c1e30f2e205c30e85fb2ab1074e26f846d007a125c14d824904ae074c809863d09be11b401e84970536092412b81d31db6403c316900a8c7b137c236803d092e0a6c12482571b16074e31e81d31b4518f676d863d1c9604647d690890c6241fa31ec2971c8e38ec14b8639906a37a231bc835194918ce6458c8d0b0118b641a8f9c8c5737f41458e4a8c43373c79882971e090a6e26f829a893332ac6848d20816b1a6424c8690813f0a2c05a809f1bee20d46a5461f83360daa0acc62102b1185e12a933a89d7185c275461b94b203a44fe4483869a120a001c66904e22104001878b11bd18663918b6d0c2f168429146098c1635222d8c06d0142182430b80e90dc218642d8854725263c8c35a8c49103e20846b1881902ae052c5c6832927be1ba461886cf2ca9186605086090c2e1b84074806d0142151c9498f230d6a4a3c2268c491886207440f88211ac6492440c815714ba052c5c696fb27be18d445c8c308c2f4a4c56b46098e2a0284932836c865717b4195801316ee4f445c34605ad0e107c0c245ff801e0e0c154459b8b363c4a1fec5b507f917e628086c68173046405c40d795ae2b545668ad301ae2b3a2f9cf4b1d2e0c047ef41a7861652940d345f191b60c2c0e145ef9eba3a8c1809014854f0a9c2f6424f849e39c473c45ed94fe03cc54c44f78d4a5a1205fc0310142181427b87e10ebe02fc055c013015631121ebccff07ae34e2183c3071d450b1e16382c8870b05b405840ad815a3da41c290308b9339ec76c44c583360db224fcf891d860bd4814445d81420db21c2c3011d590dde0798ad2865701b458680f31711064ea1080aa81f3161c96740f386560cd41d2836d098a0cac00992850326172407c80f3070a1614b668afa81e7048c262832b06ee004c1d2800f070a161c07997f7093e60149e040f98b92064c26281af074a003c0368331010621fcac4864703ee0a7415180f9070a11740b0814a88bb4454b8d97e2870b1314b40832a81f30e1407c868d08b917762c790ec8327004c94285dd14160cac26283772f0a2bd434384c50656064c1bb83270a8e23cc7c186351f661d8a2eed6cd0655172619583350b911316a00832b002601b4b668afe858f0c44163432b819617740d78013074a003c036832706562a8c19895fb0726044457f81dd06f63c3a195c5dd24ca17741c98013019601b457f837b26d20fb457e8af706ce163c0f982cd1ea5032e2ee832b0bda17bc1b384c5002621f455397870fa6479406545ef802621f458045eda4ca1772262d5fb06561774009800f064e21f45808367019620a43ea96290222282a065c54700260e9400790992abe16ec57d85870ec6131457184b12f162bd40658a0a86570cac2ee81af074a003c03680e502220772195c5dd26d20dec93283a5035e004c0368aa706563c8c07286b51042077440c86e727be179e31a88b915c517762ee83a5250a0db22eec5dd002621f456445e386ce2bf22eec01300da2b122edc161004117261d2836a8507196c14145c597fa004c56245c18c0245522dfc19b073252521bec5df08a20df22dec2b7038d133600980e91895086e70b8dbd05f239320edcea31fd20be480a40f380da086c5668aed153a108495a40cb801e113c26685a3170a0dac07980cb0e0e13cc0ed4285850a37ea2d9c285124d02368e7808c835b06b404645ada92e02321e4c3c9011916a62d6808c8b4f26a404640a1814202321ffc3ff011916961428d5e8b230a144e74247850a091a2c7c2851465156e1429360843b0a1410e40ef81de02320b3c1670119008e011808c8ab35ec404645418e1a023229fcbd3011914de4ed808c8a6b0a149a14523850a36e228ec2851c7d125624a808c8a1b0a1470044f9850a35c2275c28525ad13a6142977a89bf0a147b144d5850a5062266d38b011908ee142823a898f) (q (ReplayFast.packedGroup 6 0xf9459d9099218a468a1f2d42112f9078e0368ad3034b16c456a412f834a04bc14b81e31d3504be097852687af0a3421e8a9707ab5b345534207a0b2011c3158e4b1c6202d476d8e4d07ca0f5c71d82070bb2183cbdc8e471c2e0bcc7128617049218e46a84047852e0a248368fdd016a42341ea80472f460f9a1eac29720da3b6c83f80b5211a0a247ee820707aa176430797b9211240bc17990550c2e09246d184971f590f5e02383d687cb0f5425583d7af46086a1d2c01305a20b341bfc36f154d0be625783f683c7078c17f82f11fcd078e75082f31d31038635c80e0825f04bc70a82f11c4504be17f82f91c19027e76d80b5025e027c674828b1d1238e472482ff144a185c6a7830d1bce08ac0f18e4504af095c253409f816a04bc76d8df919ee36bc17c82ff1bda289430b837f094e0c3404f437f84ae092404f412f85120a5c097420d80da2cf4542941d05b104be7ed820d1d2a12ac2748fd92c3a3b6c7eb8617025e360a106cedb1fae0bfc17c8fc91f86185c6c1812f094e3f641868d4707ca3e52097c21f04ae09247ec81e31f29028e05190ea82130cc410682c506d6457c084800f0d565a1c0b68171025e09e41638499001e0e74aa382b105720c84348860b072d0b1e36086bf02460b82162c201021104be084812f05510836106884502da05c4084836708a61c842e382c50a460b1c2ad432f9a82346414a8cfe858f0424097975709b60ae40a342c590920d9a106c00f02121b0435f816d06ce048c170828100e100b609f81b1005a03cc1d241098d8e0584162832f22ce1b1c221816d02e213b427a8373054609d4084820d04a10b16221816d228e0cbc1b982751b9e3bcc79887431e51094676c8f29273a35ac6858f2e841b1a34363916709ea05b40b88f2d1db23cc4794939d06fd0426163820d012a4624348845b0bf22f9c363916709ea1414858869509a65e9410f825107ae0b141cc8108825f1c7c22e869509e20b1c097800f058e048c8c49791070d13c622e86910c161a544228d6109e2423c26983310c9113c609782c688bb1c7c00786ab0d0219ec1c394e902e205b40a7845d06ce0a8c198938109334e74195445da9d2053c42285eb06d6148c2ad836109b6241a203cb8900262a8a026c4072375005e859801680231264453847d14b22974016889b13fa11740ee858b1426211c52194e50a8e153c41088192526296c2d08707009a1ca435586c127e60c8c1948a2705c60dc4008449988fa296484c881f219a4a544fe445d88ba500452e447d86d227f222ec45d13f911b60e6805288bb1cb414643f78b2a02cc53a83f702ae1fbc5b3427d84fa17b2221c68308b90d96350830506c9018eaf380630c4a6012182c1230d910bf617e8677060a1ce2035d06d20d2418c734806b1b35101620280628883282405b8a0a887b07445c4443b851a2b4cbea8acc87d34a4c5c540c1971a2c1c0608b7687cf40bc17c8ec687673f1474b82f91fbd00b60168a5c874b00b4510435f953e12d416184fa85db01b45df837306d607742c895ee83f700b452e80131415078647680131319032e1b78a0a805b078417680cb03f60d7c074858b00da00b415a81dd14b6062ca108367114e163c415881f230a06a4054884886bf0bb40658715005a0dcc2d841fb81960bb401689fc81970bb400980cb016e2822065c2ed03c20cd406583a5056a004c97e83e903c20bb419a80cb074a0ad497e80dd06ce004c007835f2f0e07ec4fb435f80260e943e982c323ca12b42589099140209cc29e88a683f70cd406583a5056a0e540cd800f29020cc4108912d0d9e1b641a282e7064e4a0470d83b1114e07ec32286c107cd07861d982c10766078403696cd0c3507861d981e106be5b34509435f8dfe0bb4079835f13f90ece01682ed80da1cb40038a06826715e42bb85750ace32d423e8633196e0c3431b40a781c22fea043c133010e110c05340878266021c21686988267021c323912a814f13b404393a70aea159cae24087810e3aac176803d014e11b430b80bf8932174c2d78c9d05fe32e2053c1e9010e0bb401e85310a52498c21d83b3053a04cc6828eb300da028475585790aea13cc03d8021014e02fc795841703b902fe03680be826715e42ba84f300ee04cc05380208767021c176803d03d213cc155807b04ee0082176c2ed0a5214c4220860f087a3aac0438207094e277c86942ed8a5214c42208db507663aac04382ab0bf613cc27882ed0b0517ee278860f0c7e06b21d9c5290a621104307843d03d217ec14e83b28bf7191c25345d38932331c17f8d3e8b5f0a5c24c8cc305fe345223ecc9d19720be465443b38d1a18fc68740bf9942336466b8467017d021e23e85310a520ecc0508755091a183c2208087177d0ece02185310a520ecc22086472fb10ece298852924c610ec09c847d00862efc15181e90af213cc1d985310a5210ec26e81dd19a102fe2768ca119ae337c6608091017d160e6628d2b05f2346a23ec4d30aea159c23e44d789da518224bc1190c61124667e8cff0b01122e6e381511ec1121e253869088675004003442f87b247b44da8b690d7e1144170439f9dca0e7a1bec5d706f90ffe26d83fe879f07241e74365801e0d920d5c6a7035507b6096918880bb07ac02e415983da05621adc1e705510bde1c9926705ee) (ReplayFast.packedGroup 6 0xdac09d84db099e32bc7b6411581fe0dac1a5809909062efc0fd85a5022a0bb46578478822b03fc1b5834300da1a5415c83f903ba0452097c099090603fc00784ed02821b0435f872106d60d141a1834b025e52e42958e6d06b237ac5e8805d0b2104be04c80d9025e10420a0c0ff06e504bebab81592781047604c848303e61a642608c8f08f103fe0b180ff016a10d407f80b5068a04741da82c50395047604c80ff016a0d1428d855b129d03fe09783450282047407f4141825e0d140a080990a36156a0a0ce81076a093a097c047014204bc12b86910572011c09783b50142086c27c81408437011c196812e828302840498620825f011c050834506860ef40a0812f09d212ac34882b30d9905061d68092808f0b7c10d8385053a05040238f0484370e140fa8dcf02830e1414e83450686086c0a084aa8437086c0548385053a0d1410381da85bf0e1414e8373069a2db210dc34d05be2db410d42df85be0e1210dc385068a07d410d4385868a0e1405642f59b1a0bd46ae4239866205a20e7c311038e0ac41ad415d9a3a33f417a8cc8811f178c2e2408d8646023c0ae83cf0a9e18144a7808d0a161c841b98238811b153c0c2927300da003c3088503223e0b1c942828d03ba36a409b813d039e10d4228808c879f023c0ae854f07ca3f1c365415d80260f3c194815c87cb023c036821982ae004c19482190a8e10f4bc48b06879f01b4009832904324af45c342398026110c9328007051a16c41948262811f40f411c83cf20e20bfc75d8f57011d0f3e30296870a9e43b474e4239a07a3e0417d8ebb1f0240f4219801301d23c840b58d9b0472504c58343c5840e3ffa1d6c7db01d90eae07682a887170aa41d68698844f3cc47978f29044e35ac4188ee282bb05745c34385870a3a4a1bbc06d03ba39fa1a3c56d193d0cde35f86c105c10caeaf48346863f2a940748ba686130d8c42242df86e60a7216cc2750885000e301864f000509f698a884084c72c3c0798b8a84bf01b41bb842484b736ec2308f3d208d094e198825e8443004c0368b3d230e2c92109c58b00c21c12106c3752d860bba100c0f300260b7a0ecc33127e1067e0098f8307561f4c77c91e515da5e2c8f68ae2828b01b45158bfb028a31120c9c3270026426441487d524a62a9c9308a9682ff004c5518a8f05a60724503414581d20f9205fc3412cd1027e0a281f11d5605fc04f80bf1a2505fe755852906d601b43aa8043098e4bf463c41459a0a0d6c7a48e7502fe0c0467d828b19d505060b6912c826701b409983f701e61094226976705b104ce0098007028a083205fc57509da050476d84851d5602fc30b8133052e08841848d1082c7080422141618a8e5e2c1939182814b0ae42de405d8d2a5d5c2678f6c8077002c1b9871f0e420dac30584d70076029402e843502c21c8438f803b014a003c69b83372b7e0beca75817f11b61a8c2f5843702460f120b0c36b007610d405283450696253c2c08437010609742389162814b067c84a8581014a079a02ec161129e002c1b5837300761c7c390843500ba451c0a7849c80bb05844a7800b06d60dcc01d87210c16003c21b805d08b61b2475e80851c2209f20b0c00b06d60dcc01d871f0e42182c00788db068a1a8c0f386c909da127402ec4ed2b56153c0b0403b84c6350467f83450fd5002e007806d014210c402e83670076457c131819304260a1c00581d902de094c276850702c305840b1860909c20e2a129c0a100ba10c41b3803b032607640b582130d56384419541d980ba10c41b381d90075002e02e803b0e3e10c41b3915f04c61c840054213886201741b3803b22be098c38f87210426002e00597cb0145084e02e84310076094c0b5800f04b6084c22e425b886201741b3803b22be182c364869f29f5094e1b381d9a2be166a0c9c31f086201741b3803b22be096c73a82630e421c7c84a800f0326076422e4193863e10c412d8e7500ba0d9c01d915f04c61c8438f90950c161b24a7485e10d3e053c129825d032605cc0448a39097d094e129831f801e10c412d8e7500ba0d9c01d915f04c61c8438f90950c160c7c364869f23610c7e280845d079e51ac304842f1359096e154843100ba096c01d425384a6562212dc36722be182c0078279072e561a118c329032105969bf828c807701741b38431014201b474984f72d0a1a9c391856d0b4217ac01d8165046106460368327087905961ce92f7063e0ac4154403b88623a4c0a8805d06ce5a1435387230b42059401d85eb0bc2176415495890c9213846ed406180c2064412d406187e22a1202ec4310886100c749834500ba17ac154405d8886100c74983450862054402e853900c208a4007816b05520e0c096840080c30284007806d04620efc97e405d9d260d041a2843102a20284036806104624bf418f816300ba0aa2118c1dd045101867498341068a10c40a8823109da153c18f853b00c217fa201c4310c1614649a786c717ce447c28282630886003c051840308bb058c2ed44318d960df6050894f11b6182c88f872101ce1a8c3648f470e42003c0368123058e56ac2a781852a2e10c41be85b50295064e0419498828b064c0c5814487ef01b41fb44538b8a2bfcb668ad28147425405182a885c7003c0a781bd05c60f221fbcad714565d9c56943e58322))) (q (ReplayFast.packedGroup 6 0xdc36580b5005a00d47e58d231eea3fd482a8eb50c9e00cc06984430e3e042411b837d20a1034e05a803720aa3fd400e8f75005a3f2c19a800b0e6641443d08237262d00d600e80351f1e0bec7634035803a00dc4a780b5017600b40868f4b1eba00d41b6833506823e141d3800b0e6612847c54035803a3a3401880b519fa00b47a580370d96253c46d80390e2a0d9c390871f1d0e028c069845b08f211cc8278f87006a18042e08841220e0f4c205837d1f15043600e80370d9600b417d8ea31d2e3324119864f021a110c38f8108821b02d417d8ea3046600b474b801d006e253c19a83411d7e0e9c8a087328213180c00e8037129e1b2c05a803100721c541b387211d0e028c069845b08e619acc06827c816b027c00ec031006e00b4151801d00620a8c26f80bd05fe043405a80310546137c05d80371d46042422c410d80620a8c26f80bd05fe0bcc05d8ec7205e04261b98151136e186205ac0310546137c05e82ff05e612342eb85d5017600b4007828b1d2e3f141b98151136e0e1cbb04031806e00c40168cbb197a37f4712810d007a498c70580811c8e392c08a8de90496597c7268109016904562fb864f0482187467998090236339c136874b08960654333859309b1043601880371c4a378c17d8dbd021305ac6e740bb817603fe04080a08177028401c80bb09be3b6c05e80ff09aa2efc184847f01c103fe050802d018304dc03840bd805a3f7c846828b202902ee050809f805a34dc04f8d4c806f00dc05d8171232602f409b81ca817b00dc05d812b005a0c2cb3a40bb806e05dc05d919302e202f42f881ca817b0cc40be803702ee464c01c81711db2072c6718ce5061a0c3c87b8ee30a76022c204842707f63cbcab3851f1cb102ee0bb8171006e464c2e44037806205dc6e74031805a02a40188037055102ce34f86c880af02841184037815200c401681e68063015c059864f0062024401e8037040a17d489580a9010202840bb80ff018102ce054803d006205ac01b965f211a3b1c17f8177018100c602b80a9007a020401b912b040a17d40598f311e52193c0188467017902ce02b8091007a00dc10285f52256597c0548081014202ec059810900ae02a401e8081006e44ac10285f501760434798864f014202cc048871521e619aa086c03701520204050816b02ee02340604109814200b4036836d066a09c41bb908d0d6a1332059c01300da02cc30d81dd021902ee931803722561a6409e8f051e52042c0098057006e44ac0548081006202ec2338e07027a3cc205dc09121f602ea02bc02d007a00dcb2f8fdf01523bcc0b581771d2e0bfc06040378152498c0168255018200dc6828d071de605ac74b82ff05e23f7c7e286a311b6015c084869880af05ac0bc8089022a43b402b9666822b05e4876859f0a150426aa1842d08ea11bc88a85810e3e5eea01bc0a904aa0304125821f0102498c08e900f1f3a404c30e864f021217dc08a8036823b047414480a904aa030410f9263025e422430e83272b0904be08e828901520954060824b043e498c0848be50f421e943a3874b2226173c08a85d0823b0a2404880a904aa030412592631f563eb42fb864f021250cc08ac64f0522116c23191172a8610248418fa907e64032084c291043e1d0c8058be522221eac19382d681ff00f4b2f83cf02d603fc0188467221a19a207fd08105fe3b02060c02d1fea3f2c14482a920aa498c82880c122561d0c82440c1a0aa17dc327821f04963e8c30e83f30236102422d9117201102d66778dbc80570954015409b805a1a64040809b01823f747df82951a6e3b6c05a848d0bfa3f7c2ec83b31d2e069c17f8fca8183020404f8edb016a12342fe85d901820a2c8468ec707ce0bfc0d39054818340540ed8ea3034e0bfc7fa409f805a34dc3f688648137020401682ed0ace341404f80b5041d0206016820720260d74705405d805a1eec67681f101520aa201dc3c30075015e2d0911c80770b1c91a402d822a0304084803b053a0a84050806d00ae01740828e11061a0c5404082b1005a07740bd816d0286332c0ae80ad08461822040c115018200ec14e805d0136041202ec12f02ee045401d80c1053a01741868d7680bb04bc0b881770076017202bc11501fe0474097817702fa0eec348839d0b6a07140e194a500ae15e41a3801f01021822097c115018200ec14e800b0136088a08ec1150182042401d829d054202840828e11062204740e481fb018a06ec0e7411d8562071208ac03b053a0cc400593f08183042401d80ff06ce028413481150182004c2f641158076028407f806d02120d9c1eb4109a50a03fe01d82d880bb0a740e54047ac3e03ccbda403b808e02d401d8434808f03fc023403b81fe00ec023c04706d500ee08a80990906010407f836b001e04bc69a837106e61c8473a80b5086e156c084805d027604dc197849d0686612c01d843f1e8a0474153405d816a0cbc07f811506d60104007812f1a6a0dc41b987210132156c73a8437090611e40a08147057201720a0c099022a10dc73a804101fe0dac007812f1a6a0dc424184790ab60424925808302e6182434c411581fe0dcc39080b501fe0dac1a2926502c6182c34c815d028204520b1c0ff016a04bc1b583450686499439086c909ae1a7c08a81410d2a0acc190414181fe) (q (ReplayFast.packedGroup 6 0x41546c88fcb1eea0914133864f0c0613bc203878f0b621d2c333400b8062028400e806d0646002c1338219011900c60408035013e137c020803103b602f414583e6806300c404f8033008614d40ff836b005a02fa020c03500620dcc04f84df1db6144401980430a6a0d1c1b5802d07663f7c74b834105fe071c9328132806b00cc28e803106e60dac383802d001e39d402084eb0a460dc42b2856f1a0e3504123828f092100ce040803106e60dac3838b6d09be027a018c51b0007000c07f803100da077402b803506e60dac383861f006607ec001802d072a4bf41b080dd00b2081c21d4059805a168c0f385dd0e45015e01981fb006a0b4402b8373006201b40ee828d064e58a466687d323ca5eacbc5805915f62b8c223876280b3015c018803303f600d419396290f9e20642a3806d03ba1b4c37686350135015e01a8373006201b40ee8033051a07ec001802d15a62bfc19396290da61f3c40c924315ee163c0f34035806201b40ee8033051a015c1b3845300ae0d9c018806d03ba00cc146801d006a0c8c02c8327157605140db8ad70652161441f8191156e055c1ba96452dd10166018806d03ba00d4191805706ce0074007854f0786061201ac057006201b40ee8033051a07ec001803500b20fda01ac05706ce00c403681dd00660a340fd8003003a01a420d8193066200d2034c057006607ec00180598b420074016835b047200d202bc03100da07741b692fd06da00c403681dd00660a340fd81af003a003c06e81bf00ae2b4c57e8aff064e1ad403486d315ee54cc08083bf0a9e40ac57884172dd225ac7da817f15d2494c1d484af08921f2c28993ae80af00c403681dd00660a340d28327006201b40ee8033051a06941b6833503f6000c00e802d06b600d4198912b00ae00b41698e4080af079455240359c4a364408c8ff48067023c018c02d006201c40504031803a35ac0018dcf1e0a0464a0081fa80070074016803500b2000c018836b08861c547798d6b1db24e7479884ef0c061e3c3a590a2806300c422d803500b2000c76c801d1ad600b47798033273a3cc43278292806300c401a8059000600745df83670d8e13d402b81cb00f619649a7860b04a101ee363854f006a0164001806d19ca072c0ad853280af00c45df83670d8e153c01a80590006007488f8187061a182c308822680630cd401a80590006007401680571de63b649ce8f31299e00c202bc03500ad016615184df06d6015e1b98bbf006f1c1c5b64003806a01b40ee919900ae116c04f803500da077400e802d051a00dc0b6800b1c22099c21e8191154e3f2c7ba90552d9a000a01bc03503f601b40ee801d006e061402c81bf06160c1c105811305ea35e201bc09f00ae033c0638037006a556c01685290a9e05ec363894f00161c7c46d838a80b3027c02b80cf018e00dc01a806d03ba556c016805909e6527c0cb86a300f61b1c364871f0c160e2a03dc6a30b3e5eecad583670e3e11cc7434059806a07ec04f8057019e031c01b806d03ba556c00783c900b213b42cf95ab0cea11cc03d836703365c542c0407b803a110c882871f060e127c6d68117023e06ec1044059805a003c3638367220a5b74080820c80af00dc04f803500da077400e8f7700ae01ec3638367220a253c183832302f602540fd828d07ee0b4c02c96dd2dd23c9a04ac035011f01b48cc81dc80f700d403681dd2332007401a806d03ba015c2a78185135a00dc04f802d03f60a3403d8095037606fca57856b0e420db4b388bc506c207bc30596e9061a209c18f81e5080d01ee2a780590a9e00b400782ef038e15b42a04059851a01b41ba805915a62ba457f95ff2d9a023a02cc375051a00740c283232dd20c4408281d11f062a7202bc9ad013e00d403681dd003a003c020816d03da002c70882ef04ce0f7c203843d06ea50040c88f8313a21d8a01bc09f006a01b40ee801d001e00dc4d68f7700b253a4020816d03da423c0058e1100ae0bbcb0b826707be101c21e83750322067a02cc037006a01b40ee86cb015a17bc03d817b00b202748cc80a303f6143c08994db1cb5028e00e96e923320c3414681050531027602c807b013e17bc01685f3015a1b2c18082350c0e3b1caa6864f0f0e4444137830d122e3a3a02cc07b013e00b42f980ad0d9600747c8908d1dda193c30184ef0f0e4444137830d122e3eba01bc09f006a01b40ee80cf006e0db4262805702da0164056407b803a35e46ae83011b4901661a0800f05ce0ec202bc01d00da002c708826700ae297c18f4037813e00d403681dd035e0d9c5b68703280207ec146803702da5a147494037803a01b436592350bde0c8c0bd83f72dd20b4c0bf8193154100d60508bbf013e028426f8edb017a0d8c0704033805a01c2018c01d1ad613bc798401d806605ac00e8037045202d400e8037001600d405d8031006605ac73a8039005a01b402c828719ca236c8af85eb06921414051838a80b300c4019816b00b202540e04059817600c4019816b001e05cc01b809d0b6a1aac05a801d001600d473a803900da423c05788db032e0b8c010816500f6016487b82230d9e0f7c203843d02c22a6a057c03302d64e0201ac031006605ac05a801d007200dc06180af02a2166a019c01d006200dc01981372a5100ce0198031017600dc6674033803a) (ReplayFast.packedGroup 6 0x3bc43e812881df02840da8013072603bc04d840730964bf4a9989f701ba0d7a077c0a1036a004ca008aa70136101c07780b7154906d6050809b1532101c415881f235e071c5c581b50a9602ea0dad2650369071e94281b58142026c2038b8d07d2028404d8407153220ac40f90cd036a4a545c341b58142026c21e8b07080e2a642c58b8d108e2ddc38381b50b42048c0b48191066e0a0400d409b8136071c3968368838f028404d801328022e3204dc0a1038e2a6451197b715362a742a481db154e026c36984b900b2132c54f83f50892032c1d284fd13a61bc401a80bb24561aacaf9866f10ea5ce434841db8122071e0508aa52f6e2a742c98a990b6e1ad40e38fb52db257dc54b90af154d071e05097b7153a2a640728a7f152a158c05d8bdd154d00f601c803d005902fe05080be832b00b4142801a81470284051405f832a041420680588033004c00c82cd00be2a9c073c331064e034a02fc223064e017a00cc0a10026088c073801915fe071cb6681110b89071e00980e715fe076c11140e78142004c11181c701ce104c1cd801311e21ad4088827503e20402073c0a10a8e004c0f980350d565b6470e8ac90b0e039c2dd85a110422bec40c83272c8e179cb1741c78446071c0ed4223814206bc051405f81420dec009805f04464da405a8d6707da034c57e8af702da0c2c2c781e28447076c0e380a10da60dec00993692d9a2bf42e281f301ce2ba45da85a115be2dbc57b41db84460c9c0ed4223864e0dec6b380a10c6a004c20382430c7608b456f84e1010a1a5c6ce82bd1afd076e050837b002634ec0ed92df2d121bcc2e280ef15f9076e05080190da6145c2a1854916e62bdc56f85c520564b8c13a8393070607040b481da838f0dec1938d3b0c6a21fa076d045209a119c6dd40a181da036c05041879ac2101422e40db8196036c0c340ed838e02843aa80ec844305bc31786cc8007000c245421b80060932035c00300d5005e0018016809b000c026421980060bda0fcc00303f1084e00191ba841f000c286420d800614fa105c0030b7d01ce001807281e3000c0784209800647f2103c0030675081600185ac8403000c2cb41ff800616a20fdc0030b4d07ce00183fe8013000c004400580060012011c003004507c600185368293000c0a441ed800639da0f3c0031e0d079600182aa83c7000cbf641db800611aa0e8c003288d073e0019266838f000c6ba41c5800659620e1c0031af5070600194c6837f000ca3341b780060b920d3c0031c5506960018fa48347000c833419f800641820cbc0031c4d065600190628327000c7fb419180061ca20c7c0030e4d061e0018f8082ff000c768417980063aea0b9c0031e2905960018cd282c7000c7fd4161800640da0aec0032075056e0018f9882a3000c7fc4145800637120a1c0031dbd05060018f9e8267000c77b412f80063592095c0032069047e0018d86823b000c1ab411b8006360208bc0031ca904560018fea821b000c718410980063e9a082c0031b350406001907081ff000c81140f3800639a2076c003078a0282070c29700d1036e14a806881a7000c81e40cb80063ffa061c003067e46ea05fcc2d01d22b2a05ec0031e3102ee5bb8013152d02e62ea85e1060902d6001905a815f000c7e840a380062f6204fc0031e1902760018cd08137004c1bf40958e124102047cf392802023a048c0030b3a5962047c47d0026032a046c441140d006e001801a81031024a54407b84060a7a036c60b03dd01a6001906c805f000c017405d800634ba02cc00320d1015e00180db1cbd011e0018f1a8083000c2a8403580061c92019c003055a2efc000d7b700060002018c0031e4100b600182ac804b000c1e8401d80060f12005c091004a02e2001c0030d3600c4050800b003a2a14016836728020802016c0310142002c00e8a8504be0db41ee80b724ca113200ec031014203cc00581e306ce2aec12f8547250a2b5cb6795c90c6a2074a03955e8017002c003801d250a110a00ec00b24ca001a005c00b002600c4050806d0b6220ac40f90cd252a00b459d83dd0b420d9c1108157003900b6415881f219a4a544108819002600c42d8854700160284036978902ae00b41b38c470a9e4994209814b0da644ac04694ba805b20ac40f90cd252a002c0098031014200b4a008144805b110c2a3978902ae00c4050806d0b4200760a581688017002c0098031014200b4036801d0c6a0d6c0198425006a16c41ee403580da00c40508425002602a41b382128067000c01880cd01521794050805f031604ec019873f00260284007806d000e3114371935a8067004c03681a303521dd48c28819103e1b9c41586b518950076009802d003a0d6c0018031019a02840368699176a03b434884cf00be19bc59c8425057e369c59a401d8066002c01880a1003a00d4020836d00ae1b1c0238da51f2208f48454057803a063c276854f205600c4001801d005a003c1ad810503720e0a020c01d001600cc01a818f006202840098003005a003c1b380610082015c276854f06b6041406181b901da0f1a02bc0130062028402e8b3a808300c40508003005a0eac02f403580620284009800300da101c135882b283a16c42a3816d10422e1c131923510324a1435593f3171900ce00580130062028400e802d00da)))) (q (q (ReplayFast.packedGroup 6 0x2d433786810d0e1cc4118855d091e02442708085017e07542568d9f201a090c90c40b5816a04d434b8635253d02d6234848701b5017606e805d24ca08f202ec0dd016a08a402e89af0339037605a8229033a2b1c08d9401022902d602e91b9158e06742b1823d06f20e740b9407f83ae004202ec05d0122500411e819d023e004405a8229039a2bf4bc584bd10525c443b68ac725fa0e5406e812701360cc403f894900b20504a998230828300440488afd097a0674bc588290eda049c04d881d280208f40f084890926139433783c10c8a1a4205ac11f0022500411e819d06f6050411880e32ac202d45634141823e06bc0e981dc823f500411e819d03ae072457e82290033108400c837b02810176a00823d033a0174114837b023e00440eb8afd084200640a0c327075d047e0ce940100ba08f4085839f03b901762aa811f00ba0ff208fd401047a1b4c0e68afd039200440ce81e12d9a0c9c563928125fa066ca99821915f2037411885d9077e12d47cd82c30ad658a4106411b80262b1ca00823d003245ea08ac1d3046208f4b69836e822709e400d40938db20bac015831c801304540a0800902c5017e2aa809080af07c40098af080670074019804300be024c22b80690236017c00880570226032a019c03300bf069400e81a3004a017c06d81b10121046e08f828b023506c601794790405069626d81a3803a036c0fa804082c318fc048415b89a602420a8c10b177d04fe09f81b1002104ae0a88d9f047e04aa004c00903490506120822f02b504560b08115045a05020bfc17f046e011a0ccc4e10121023ebfd819880c70c040d14011811e5004031940100220c9c0098a0b0da6089c503888510fa4a04112833d114d089ea0080110026282cb66822681db600c048400b854a002a050c25b01d901860508060815702840554011814200420f0c0a103c108f6050841281af028406b423b8142171211cc0a1084908d6050844c8467028416d423181420f82114c0a107b9089e05082c0844b028415a418d81420632111c0a10605052e050814a843b028470e41dd8142077210dc0a111a5082e0508ace83e7028461e41f1814230fa0efc0a11891076e050897e83ab028461c41d181422aea0e3c0a112a907160508950837f02845fb41b98142254a0dac0a115a506860508acc833b028456a419581422b5a0b7c0a111a9059e05088d0829f0284542414781422cea094c0a1164904960508c00812f02845ff408d904e098404d406381420044009808c804b009476d802c804b0494094816701363b6c00d800f004a0ae403140259db604a4007804503be051c263802480c7011400d809705060acc0ce83710632018c41341479db6049423b812902ce003c02281b50136006c04b85730af21a4c3068195029e5f9c18c8353028e05bc0b68cf51d2634cc658869f07810656349801b0ae615e40ca819d06e20d4c18c894f028e018c0bd81b8832b15cc2bc819503420b2c2ef980b129d06d600d80970afa15cc2bc856d056e0d3c34981952fce06842ef894f062645920b3c12502523b6c00d8167036a04dc04b828305660d4c12e816d03c506d623b869482cf3b6c0124129824a025c1c441259db600b4092847701b61854020809917a20872092c1250436021e276808722290496239847b0b023b6c1974103810a0242017c02f087e0242077c0a11582004c5fc40eb8112024204ac68523f20714a4680950db615a40df82e104f20bf206ac54f0b6605a413a81c0817f4b8c1dc8ae7043102ee2ac849504ea0e4c102816705d207e4b4740918142024413d80bf002603bc05d8ae1020603aa048c0bf01aa004c55e80bb017e0244094801315c20c9c11240bba50a03ba048d64d01aa02fc0098abd011e03bc2e180bb2f6e02fc0098091024a58ac56c4091812203be07781b5017d035607780bf00262b8c85780d4824b02fc0098ae0816b0e4c05a40ef817e004c0e38abd01de02fc06a89d306de0b4406540ef817e004c0e38abd024a04a45708393016a0dec0774125817e16dc09241c7ad9a02fea0080a1017e16dc11d40bf814204a4565858b017e09ec0e38bf5108e500461841c7814204a456580bf04f6162c9328c3129ca208440c8547252650746178c2b0e0e16840c886ab27e60ca45c098410295049606a80132d9a2af206ac0d5035e49940e340d5a4ca0284094801301aa27fc13d854707320fe406e8107017603ac25a8ae12abe1c1c105840f10520b4416e876d15b204945b680a90bba00b20e3c0a101aa004c09481b504f627fc0ee842106f65bf41c9809b0662074206ac01315c6035429280a1025221f413d40d5a2ea03520dac01315c503560098ae30142004c094827b06f64d2c5708707036a2b645b686ab064e03520dac01306f6108446c86d30176151c2c389c92cc650a4a37881d246619bc08880dd01362f3c2344129814230b40098ade81d70284077827b00262b7c07580b715c503ae0098adf02522b74050854f09da16d400988d901761b741d0855701d628fc139832306625f145b2809a8253004c0949265157904a63598013245a2b7a077c0a1002603bc13d8add039a158c0e6855300262b8c0ea837513b103be0508599200e09ea05dc0a106a9026e05081b50026026c05d940107a9026e05081b500265004553809b080e) (q (ReplayFast.packedGroup 6 0x29c054806300220a7c18880608023029c0f28145008e04cc15982b10d26045c087863b002101c60538133059e01c4159862101321a4c02181c101b1029e0538132815304cc031830d014f050c116804680c7018c09940a18726006204ec12f047e027a03ec061062207b203ac2bb00c1018e04f8241008d0186a79811d0031014e0b2809d18a9009607080ec80330064a0080d48033009411d86d300ea0744bdb81d301ba046c077807d00c6139c00c81cd00a500660e8859500320444030815280fb009411d81d10176006417c846d0251014e012823b01761204029832326ba018a03ac025047601d40fe811080eb009411d872d0da6006428a8075013601f407597b703a6037408d80ef2daa16aa03ec02504760064396851500ea026c3698553038a5ba4012823b00325edc0e980dd023603bc2d580e310ee1ffc108855f02c61b3203ac6d32dfa1f2c06e92dc804b16dc00c8025033200c2012c07501d20744085857f28020354012803301761b4c05b832700ba4a041a380630d820b1c35f8deb04f2259203ac01901d2074407784b52abe208440c85472802035405d958b016e0c9c031805d27e60f0c95b4025a80201d4031802501d2074405d80d500fa02dc02e407d8786153c02085a1246a4b5401d850b0d7e06bc6f582792f22005a03ac02501d2074484c882110325004ac580d4804b50042db8019033203543698075064605c40be83312502018c03e811b0b3e4954285816901720f8c012811303de072a03ec4bb071a5afc355923500b901d600c85b7022203540cc80a901a21b4c03281e7043e03ac10884a3097a5e2c1ba881d10424d2cbc287352c4a43bc8df850900ba16ac02085610ca21bec0d997c10e56399477040639586004c053404f8b42153cb74923502d2044c16340198062006409681351ba6079200cc0310372044403a823b017600640e8804f02da05eca00942101aa4a4c053805d02464b54103404f80c600cc08280d3019603cc027823f2246026c10881088033500401881b9022201d411d801901a901d60de807f0b99018e03181bd00ca040c041809b00c612a411d854500ea046c7a088211032142490640758382018e031807500fe40ca03ac0f10026018c041809b020601d403e8065047604840f381710c76039407784b11c0a46043f48ac310ae0282072c0bb089e03dc08880e500ba04c602080cd251503de07b808e8243020c09b80f593aa00b2078c0630106026c081806503a203c403f813102ee08ec0e3854510465e72078c0632066074405d80f50476020c0f3817102061514088845b01365e744108819284202ac050d2550d564f7a031c0830136040c03e811b00c608ec03f85cb21e216740c9805d0142029c35e83cd0d8e067a050c013064a4c8c56140638236020c04d8103096e018c19280f10242020c0bb816b209e44ac0504121823612dc05e40f18206046c25b81370179018e08185450236161c25b85b9103e46140e880e900c247ac08d810303a2048405380e9022212dc041807d00c6153c04185e902d600b420f850e80c712dc2a2827f2256184407880632f11071e0e393b301dd071e25882011c0903d603a807d01ea023a0e2c55301ca4b6c02e410b820e4bda045c10b0115066608581dc80230664008407780ee0042081c1030021033606680108383136c00841bf899e004209ac135002104ee09d8010825b04b400841bd89c6004209ec13d002104e609c801081eb03d400840f781ee0042064c0c9002104de09b801080eb01d400841b98392004203ec07d002104c6098801080170a240054095808202520d8c331065506be1b2934e817302e45e241a9801e030a051c0e90145069e0208558834b010424a419d8082103a0cdc0410935022e204808a832f10241f7419388120faa048c4c90121063e2158090831b10b4048418987b202420b9c41d0121058e323809082830f6c0484127884e0242092c4390121047e214809080ef01dc048411b837e004c55f411185aa04a206ac445024903460e28013119102ee06881b88153071c00988cc8147046c0c585b70726073c05d873f014602a408880d5086902ee1c9820505d209d40e080bb0236151cc208f9a817701041c981cf0175046e93285470b1616ec40f91850726046c0208419031206a40548558823708d408ad29300b9038626e80908107020c00840dd8de21bcc27e805c81b713440484097808202ea044c33f0321021600b804b274e445c30a94b5010a1534b748168810b4e9c0258615296a05a488b8647010a4e9c32c804b0c2a52d40b4804b0c2a52d404381e9032215c4110833e810b4e9c0258615296a05a401fd3d5222d005e01f80170c2a4e9c88b94b5011205a200bc03f002e4c940208084802f00fc0208017010b02140ff4017a68e168476a9235002e3a4a020c097031e1c1c00e820f008103063208bd6817f06ec0de82ee816b068425d81b4812f16842d180db274e025c05f80c1016a024406e840b032e03840c940dd82c603840d340b58066021405a40c18b46036c01980b503ea030205fc0db08be00ca05ac5a3177e007204bc0970152007204bc5a3021a2efc019813900b1017602e843300ba16dc07480a300ba004ca00823d01d208a42c594e5103a1b4c2a38821103246fc8fb8847012e07840c681110136) (ReplayFast.packedGroup 6 0x59c4006861122ce07bc0f1400f8002003ca00800700a6010402b85870a8e16ec41080a100322064015805d0722008c0fc809a805f0034010400380fe06e40048033005a001c0178003001200fc012813b025a003403540038066017435a800301a60404064816d0c161b14351892903c500be007832728020064020811500ad00b6007802d00ba0254000802f003e00f602980410702015a017c001064e011a009c001001e06e403f8013005e017404a803d0c6a190404d8329008a011eb66821d076e03e411a4045803e010469d8056807b1a04348402f802601fc0dc802da8fe1ad402b96d90471004e0098681007e009409d86930c823d3a010c02f02760792001c0af020a032c001810c80272f140094009810604dc0f280450d020acc0108177001100860f282b3007a00b4039860f08be056402a827700ee024c0104045827a1a5200fc335003d006604b801880770cd401d403f834e006201cc949003100ae102801880530cd41e14027aa660062012c1a50031008e17480188013002404d401581f609dc1644005802a06340c7800d2d96026c0068015031a063c0024015801a008c00a813b0059008e00681fb001a008c022802c8047008c006801504fe184405686cb261a00b409c830d0119008e011800d009d005600681fb0029008e0248081001a008c23b827f0bb25a140584023801a00b200fc06d002d0056016801b008a00e2006c00d0046009c237847508ee009430a804b2256021c0f481c102b6065ca00802b03ca017435a81990b6a007c03c80290b024d3c00a401f8b6a02fc2c081ab269e055400f83508057008c0138477004a00ac2c6402980f216340cc81bb0189009e013800d0027004c02e40278c2a012c02f800d22562f448b386c7269e00a4b7480252256020c01580270b6a0662013c025004644ac025808703d2020c01583a300b603f40cc4025af6e008e9d380230b321854025827f0049008e01f912b0c2a012c13f80eb274e13d4006805d00be087c35a8023064e011c124816d020205e408281092cce009c02880ff00de05343a7876f00c5011e0ae86590309008e006805d22561854025827f01d6017c0f4805728fe006419896e90cb21aa4011816304c9008e10a821706e206b40db8317004500fe01f912a801b0034042402b8c2a012c89583cb00ca020c075827f001a01740158047095201c4bc585450b1220845ea88190a121054290921f09860182023c08301d6096405e9411008d00ae30a804b225603ac0cb80790056017c0f4808f077e060a005c053095e0182001c003001501ee00180b480eb000c06b4071800608ca036c0030445019e001821a80c7000c0af40618006082a02bc0030369014e00181a0809b000c51540418006065201bc00302dd00d60018166802f000c0a74015821a041408c9014801b005c00680350c820052006c00d002e00dc0b0804c806f005c05c8041019e005c2ea800d16da019c0cb803722561904026c6810d2500de5b685710aee00dc00b85e10baa003400d820917c61a4c312862302ea495200bd7b7001a168c007804d16da005c1a3808900ce04c430a860d0282006c3499411014a011c0cc80bc809b003434c800f0c16030a023c4b3008d00d60068698802b03d4006c00d013600d435583292f6e056c0e084c30c761b9c1c7885901be015a006c00d006a003c1098703002a1b2430581d8802b1b040608206801b07040298041053e013402081f700a60a7c00a80350c260034237806100c6065c27f97b72dd201045de824b053e00540d881992bde527c0a4406381b6047c0c48173031a06040cc85b5016614ea030c0350102056a02fc05f0a9e065a029c035001e006c30980531ac2030a029c54f00a643a423b81e480a7168c02984ed0036010400786132cbe079406384770a16117403c800f042606a42b883330c5e061c348862922690036006815a802b168c2ba80870909003601a80410336441400a800d00c6182c0e18613009a006c066869105660182031c1af0425018604682530115014ea6894b906b5010e021957480070a6c001404f84ea006a003c2750031000e00180072be20172003d285000d005e2b4857b0321001e003941d0005004e35a81008023067400c4003886603a4009809b000606640084013abf6004c07480170a9e051c297858b03be211ca4080188023005c294852b0a5a14bc2a7801100be02ac25b800302f604ac00980e9028e062c0558f41103e4614b918135037e07cc6d3866f08d20064968940103bd004604183a30021005e2c5882b103e46bc00b805d009e49b400c404f80ba004c05192652526077a00bc013002e006405181db012d005e02980e90026005c0a381db012a4b440ef4017801e1684020882b103e46142c591e302ae013c00b850a80a7116c2d180ab0146006441588211032207c8c2858b01d2478c0ab814b24aa142c04d86ab27be0622023c4bd00ad004604d8003802204bc0018143045604ca008c011000635da01cc0992ae900469318010800700440019263026600e41588075061a027201cc1330006004410f813f00f604bc11f809f061a01f2001c01b005a4e7422a827905660abc158803908ca004431381eb043e000c305806d072e0154023831a8007000c18681710159011e092812700a50046099817f00e2))) (q (q (ReplayFast.packedGroup 3 0x15c7a0881f219a20748df94010082019c00c805d1b124cb400e804d000a009400f800e804b009c083802480330004a00802300821b4c343800b00b2024402981d300ae3d0441088190032041c98987f701350066000802300a6015c2c394010082019c00b88470031002e0008023000601ec0e9800a80230004244804100a601d450286ff0021009601492f70ada56aa011c00301960b4c073809a8037000400d804303c9008600380a1066200e40fc401d8002068a009c1510039003600084a50039000e00180308013000401e4003837201fc0168003001200cc0098007001a01740178024801b1c5435a81010042) (ReplayFast.packedGroup 2 0x14c02b97ab103a0044337839d002a0024003801a801300041ce94010046002c002806103fa000c02980572f562074008866f002a010436985471042206440f8067006e00d437f800928fe017400d8279007601345d686b906721b94034869d0e55003e91b802101350016000800b00b20244011805303a6)) (q (ReplayFast.packedGroup 1 0x1840058059280201040338053000600c400380170332038c070855f0ce61ff4284800d001d001e000800300260004a0080230016001403081fd0006) (ReplayFast.packedGroup 0 0x8023000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42022 : (runProg 6 (evenMask 217) (s42022,get4 s42022 0) p42022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h76 h78 h87 h88 h90 h91 h118 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s42022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R (R Z7663 u88 88) u118 118),(R u1 Z3 1)⟩,⟨(R Z931 u90 90),(R Z4760 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1827 107),Z5716,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z6972 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3954,(R (R Z7832 u64 64) u128 128),(R u76 Z182 76)⟩,⟨(R u87 Z1083 87),(R Z5058 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1992 u118 118),Z5852,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7191,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4216,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1327 26),(R Z5192 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2197,(R Z6356 u88 88),Z2197,Z2197⟩,⟨(R u109 Z3134 109),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4567,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5373,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2328 109),(R Z6809 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7703 u30 30),(R u65 Z34 65)⟩,⟨Z990,Z4783,Z990,Z990⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z6997 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4018,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R Z5082 u78 78),Z1129,Z1129⟩,⟨Z2044,(R Z6038 u16 16),Z2044,Z2044⟩,⟨(R u113 Z2924 113),(R Z7236 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4274,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 (R Z1412 u75 75) 91),Z5220,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u43 Z2222 43),(R Z6554 u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3203,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z665 u78 78),Z4616,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1617 91),Z5403,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2361 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3521,Z7526,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7744 u118 118),(R u65 Z66 65)⟩,⟨Z1007,Z4812,Z1007,Z1007⟩,⟨Z1887,Z5772,Z1887,Z1887⟩,⟨(R u120 Z2661 120),Z7025,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z273,(R Z4126 u78 78),Z273,Z273⟩,⟨(R u87 Z1194 87),(R Z5141 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2077,(R Z6170 u16 16),Z2077,Z2077⟩,⟨Z2989,(R (R Z7277 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z401,Z4345,Z401,Z401⟩,⟨Z1493,Z5276,Z1493,Z1493⟩,⟨(R u43 Z2244 43),(R (R (R Z6700 u64 64) u118 118) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3263,Z7413,Z3263,Z3263⟩⟩,⟨⟨(R Z772 u75 75),Z4651,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1678,Z5466,Z1678,Z1678⟩,⟨Z2476,(R Z6919 u16 16),Z2476,Z2476⟩,⟨Z3595,Z7580,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z7780 u30 30),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),Z4871,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨(R Z2731 u118 118),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z307,(R Z4166 u78 78),Z307,Z307⟩,⟨Z1254,(R Z5163 u78 78),Z1254,Z1254⟩,⟨(R u120 Z2094 120),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u60 Z3054 60),(R (R Z7316 u16 16) u118 118),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4530,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1518,Z5306,Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z6766 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3388,(R Z7435 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4701,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z5488,Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z6944,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7633 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7669 u88 88) u118 118),(R u65 Z19 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4766 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1837,Z5724,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6980 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3982,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u76 Z187 76)⟩,⟨Z1098,(R Z5065 u78 78),Z1098,Z1098⟩,⟨Z1996,Z5868,Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R Z7198 u118 118),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z348,Z4232,Z348,Z348⟩,⟨(R (R u26 Z1333 26) u30 30),Z5200,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2202,(R Z6454 u88 88),Z2202,Z2202⟩,⟨(R u109 Z3143 109),(R Z7351 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z618,Z4571,Z618,Z618⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5377,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2332 45),(R Z6824 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3489,(R (R Z7478 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R (R Z7722 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z994,Z4791,Z994,Z994⟩,⟨Z1874,Z5754,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R Z7003 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4027,Z247,Z247⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z5091 u78 78),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2049,Z6058,Z2049,Z2049⟩,⟨Z2942,(R Z7244 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R Z379 u16 16),Z4293,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u60 (R u26 Z1428 26) 60),Z5260,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2226 107),(R (R Z6586 u30 30) u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3209 u118 118),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4625,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5411,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6895,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3531,(R (R Z7556 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R (R Z7753 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1017,Z4853,Z1017,Z1017⟩,⟨(R u45 Z1892 45),Z5778,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R Z7032 u118 118),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z285,(R Z4145 u78 78),Z285,Z285⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5147 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2081 120),(R (R Z6230 u64 64) u128 128),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7292 u64 64) u128 128),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z405 u88 88),Z4362,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1499,Z5284,Z1499,Z1499⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6716,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z808 76),Z4672,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5472,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u128 128),(R Z6926 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3613,(R Z7593 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3877,(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z162 u12 12)⟩,⟨Z1042,Z4878,Z1042,Z1042⟩,⟨Z1965,Z5822,Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4171 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 Z1293 91),(R Z5167 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6300,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7322 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4536,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1560,Z5318,Z1560,Z1560⟩,⟨(R u109 Z2315 109),(R Z6773 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R (R Z7443 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4706,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,Z5494,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3656,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R (R Z7683 u88 88) u118 118),(R u65 Z23 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4773,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1856,Z5731,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6984,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3990,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,(R Z5071 u78 78),Z1105,Z1105⟩,⟨Z2018,Z5972,Z2018,Z2018⟩,⟨(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R Z7215 u88 88),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z357,Z4249,Z357,Z357⟩,⟨(R u91 Z1391 91),Z5207,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2206,(R Z6466 u88 88),Z2206,Z2206⟩,⟨(R u109 Z3151 109),(R Z7360 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4586,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1607 87),Z5390,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2336 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R Z7488 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R Z7732 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z999,Z4798,Z999,Z999⟩,⟨Z1879,Z5760,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,⟨(R u87 Z1186 87),(R Z5095 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,Z6072,Z2054,Z2054⟩,⟨(R u26 Z2953 26),(R Z7253 u118 118),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z384,Z4308,Z384,Z384⟩,⟨(R u91 (R u76 Z1447 76) 91),Z5266,(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u107 Z2232 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3232 u64 64),(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4632,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5456,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6905 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3560,(R Z7567 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R (R Z7762 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1024,Z4859,Z1024,Z1024⟩,⟨(R u109 Z1924 109),Z5790,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2692 49),(R Z7055 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4149 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1215,(R Z5151 u78 78),Z1215,Z1215⟩,⟨Z2086,(R (R Z6258 u16 16) u30 30),Z2086,Z2086⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7298 u16 16) u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4513,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z5291,Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,(R (R Z7425 u30 30) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z812,Z4685,Z812,Z812⟩,⟨Z1744,Z5476,Z1744,Z1744⟩,⟨(R u49 Z2495 49),Z6933,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3617,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z166 u12 12)⟩,⟨Z1067,Z4888,Z1067,Z1067⟩,⟨Z1973,Z5830,Z1973,Z1973⟩,⟨Z2801,(R Z7173 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z332 87),(R Z4186 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1310 26),(R Z5173 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6314 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3105,(R Z7330 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z605 76),Z4554,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5322,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u109 Z2320 109),Z6783,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R Z7449 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨Z1782,Z5502,Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z6962 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3672,(R (R Z7648 u88 88) u118 118),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7693 u118 118),(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4777,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1862,Z5737,Z1862,Z1862⟩,⟨Z2575,(R Z6992 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R Z5078 u78 78),Z1114,Z1114⟩,⟨Z2025,Z6010,Z2025,Z2025⟩,⟨(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R Z7227 u88 88),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z365,Z4254,Z365,Z365⟩,⟨(R u91 (R Z1407 u75 75) 91),Z5214,(R u91 (R Z1407 u75 75) 91),(R u91 (R Z1407 u75 75) 91)⟩,⟨(R u43 Z2216 43),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7364 u16 16) u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4600,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1612 87),Z5396,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R Z6854 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3509,(R (R Z7503 u30 30) u88 88),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R Z7737 u30 30) u118 118),(R u65 Z62 65)⟩,⟨Z1003,Z4805,Z1003,Z1003⟩,⟨Z1883,Z5766,Z1883,Z1883⟩,⟨(R u60 Z2642 60),(R Z7018 u118 118),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z268,Z4047,Z268,Z268⟩,⟨(R u87 Z1190 87),(R Z5101 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2062,Z6094,Z2062,Z2062⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z7263 u30 30),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z392,Z4327,Z392,Z392⟩,⟨Z1478,Z5270,Z1478,Z1478⟩,⟨(R u107 Z2238 107),(R (R Z6652 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3258 u128 128),Z7406,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z750,Z4647,Z750,Z750⟩,⟨(R (R Z1673 u88 88) u128 128),Z5462,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R Z2457 u16 16),(R Z6913 u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3569,(R Z7571 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7774 u30 30),(R u65 Z117 65)⟩,⟨Z1031,Z4863,Z1031,Z1031⟩,⟨Z1939,Z5801,Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4154 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5157 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2090,(R (R Z6278 u16 16) u118 118),Z2090,Z2090⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u26 Z465 26),Z4520,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1514,Z5298,Z1514,Z1514⟩,⟨(R u45 Z2300 45),Z6737,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3373,(R (R Z7430 u88 88) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z822 76),Z4689,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1768,Z5482,Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R Z6937 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R Z7623 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3885,(R (R Z7817 u64 64) u128 128),(R u76 Z175 76)⟩,⟨(R u87 Z1072 87),Z4896,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1984,Z5841,Z1984,Z1984⟩,⟨(R u120 Z2816 120),(R Z7186 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4192,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1317 26),(R Z5181 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2176,Z6330,Z2176,Z2176⟩,⟨(R u45 Z3115 45),(R (R Z7335 u16 16) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u76 Z609 76),Z4562,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1576,Z5367,Z1576,Z1576⟩,⟨(R u109 Z2324 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3456,(R Z7455 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z922,(R Z4753 u78 78),Z922,Z922⟩,⟨(R u43 Z1801 43),Z5710,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),(R Z6967 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R (R Z7654 u30 30) u88 88),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R Z7665 u88 88),(R u1 Z4 1)⟩,⟨Z932,(R Z4761 u78 78),Z932,Z932⟩,⟨(R u107 Z1828 107),Z5719,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3970,(R (R Z7836 u64 64) u128 128),(R u76 Z184 76)⟩,⟨Z1093,(R Z5062 u78 78),Z1093,Z1093⟩,⟨(R Z1993 u118 118),Z5855,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u120 Z2821 120),Z7192,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨(R (R u26 Z1328 26) u30 30),Z5193,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2198,(R (R Z6400 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u109 Z3137 109),(R (R Z7341 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4568,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u91 Z1599 91),Z5374,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨Z2329,(R Z6814 u118 118),Z2329,Z2329⟩,⟨Z3465,(R Z7464 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R (R (R Z7704 u30 30) u64 64) u128 128),Z35⟩,⟨Z991,Z4784,Z991,Z991⟩,⟨Z1869,Z5746,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6999,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,(R Z5083 u78 78),Z1138,Z1138⟩,⟨Z2046,Z6042,Z2046,Z2046⟩,⟨(R u113 Z2928 113),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4276,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R (R Z6566 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7375 u16 16),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4618,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z5406,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2363 109),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3524,(R (R Z7530 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R (R Z7747 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1008,Z4849,Z1008,Z1008⟩,⟨Z1888,Z5773,Z1888,Z1888⟩,⟨(R u120 Z2666 120),(R (R Z7026 u64 64) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z276,(R Z4128 u78 78),Z276,Z276⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5142 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2078 120),(R Z6186 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2993 u124 124),(R (R Z7282 u64 64) u128 128),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4347,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1494,Z5279,Z1494,Z1494⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6708 u64 64) u128 128),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3318,(R Z7414 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R Z773 u75 75),Z4652,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5467,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,(R (R Z6920 u16 16) u88 88),Z2479,Z2479⟩,⟨Z3596,(R Z7584 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3874,(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z139 u75 75)⟩,⟨Z1039,Z4874,Z1039,Z1039⟩,⟨Z1959,Z5810,Z1959,Z1959⟩,⟨Z2751,(R (R Z7127 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z309,(R Z4168 u78 78),Z309,Z309⟩,⟨(R u26 Z1261 26),(R Z5164 u78 78),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u120 Z2095 120),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u60 Z3067 60),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4531,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1547,Z5312,Z1547,Z1547⟩,⟨(R u45 Z2312 45),(R (R Z6767 u16 16) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,Z7436,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4702,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5489,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3652,(R Z7635 u88 88),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u65 Z20 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4767 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1849,Z5726,Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z3984,(R (R Z7848 u64 64) u128 128),Z190⟩,⟨Z1099,(R Z5066 u78 78),Z1099,Z1099⟩,⟨Z2006,Z5954,Z2006,Z2006⟩,⟨(R u87 Z2833 87),Z7200,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z353,Z4234,Z353,Z353⟩,⟨(R u91 Z1387 91),Z5202,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2203,(R Z6456 u88 88),Z2203,Z2203⟩,⟨(R u109 Z3145 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4572,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 Z1604 91),Z5380,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2333 45),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3491,(R (R Z7482 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R (R Z7726 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z995,Z4793,Z995,Z995⟩,⟨Z1875,Z5755,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z7004 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z249,Z4028,Z249,Z249⟩,⟨(R (R Z1145 u88 88) u118 118),(R Z5092 u78 78),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z2050,Z6062,Z2050,Z2050⟩,⟨Z2946,Z7246,Z2946,Z2946⟩⟩,⟨⟨Z380,Z4295,Z380,Z380⟩,⟨(R u60 Z1431 60),Z5261,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2227 107),(R Z6594 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R Z7384 u16 16) u118 118),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R Z696 u30 30),Z4626,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5417,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3545,(R (R Z7560 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7754,(R u65 Z71 65)⟩,⟨Z1018,Z4854,Z1018,Z1018⟩,⟨(R u45 Z1899 45),Z5781,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z7033 u64 64) u118 118) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,(R Z4146 u78 78),Z286,Z286⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5148 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2083 120),(R (R Z6232 u64 64) u128 128),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2997 u90 90),(R Z7294 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,Z5286,Z1500,Z1500⟩,⟨(R u107 Z2269 107),Z6718,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R (R Z7422 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z809 76),Z4673,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1731,Z5473,Z1731,Z1731⟩,⟨(R Z2485 u128 128),(R (R Z6928 u16 16) u118 118),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3614,(R (R Z7596 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z163 u12 12)⟩,⟨(R Z1063 u23 23),Z4881,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1967,Z5823,Z1967,Z1967⟩,⟨Z2759,Z7152,Z2759,Z2759⟩⟩,⟨⟨Z328,(R Z4172 u78 78),Z328,Z328⟩,⟨(R u91 Z1296 91),(R Z5170 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6302 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z3076 60),(R Z7325 u16 16),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u76 Z602 76),Z4548,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5319,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2316 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3397,(R Z7444 u30 30),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4708,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,Z5497,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z6959 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3658,(R (R Z7643 u30 30) u88 88),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R (R (R Z7684 u64 64) u88 88) u118 118) u128 128),(R u65 Z24 65)⟩,⟨(R u87 Z968 87),Z4774,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1858,Z5732,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6988 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3991,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1107,(R Z5072 u78 78),Z1107,Z1107⟩,⟨Z2020,Z5976,Z2020,Z2020⟩,⟨(R u120 (R (R Z2889 u88 88) u118 118) 120),Z7219,(R u120 (R (R Z2889 u88 88) u118 118) 120),(R u120 (R (R Z2889 u88 88) u118 118) 120)⟩⟩,⟨⟨Z359,Z4250,Z359,Z359⟩,⟨(R u91 Z1393 91),Z5211,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2212 43),(R (R Z6478 u88 88) u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3153,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3153,Z3153⟩⟩,⟨⟨(R u45 Z634 45),Z4588,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5391,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2337 45),(R Z6849 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,(R Z7489 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z7733 u30 30),(R u1 Z43 1)⟩,⟨Z1000,Z4802,Z1000,Z1000⟩,⟨Z1880,Z5761,Z1880,Z1880⟩,⟨Z2626,(R Z7012 u118 118),Z2626,Z2626⟩⟩,⟨⟨Z262,Z4044,Z262,Z262⟩,⟨(R u87 Z1187 87),(R Z5096 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2056,Z6073,Z2056,Z2056⟩,⟨(R u60 Z2958 60),Z7255,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z386,Z4310,Z386,Z386⟩,⟨(R u76 Z1456 76),Z5267,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 Z2233 107),(R Z6616 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3234 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4644,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1654,Z5457,Z1654,Z1654⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6906,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3563,(R Z7568 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R Z7764 u118 118),(R u1 Z92 1)⟩,⟨Z1025,Z4860,Z1025,Z1025⟩,⟨(R u109 Z1925 109),Z5794,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2693 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4150 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1218,(R Z5152 u78 78),Z1218,Z1218⟩,⟨(R u120 Z2087 120),(R (R Z6260 u16 16) u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7301 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4514,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1509,Z5292,Z1509,Z1509⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6731,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3357,(R Z7426 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z813,Z4686,Z813,Z813⟩,⟨Z1754,Z5479,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z6934 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,Z7610,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3882,(R (R Z7807 u64 64) u128 128),(R Z167 u12 12)⟩,⟨(R Z1068 u23 23),Z4889,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1976,Z5831,Z1976,Z1976⟩,⟨Z2804,(R Z7175 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z333,(R Z4187 u78 78),Z333,Z333⟩,⟨(R u26 Z1311 26),(R Z5176 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6316 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z606 76),Z4556,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5325,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2321 109),(R Z6784 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7451,Z3452,Z3452⟩⟩,⟨⟨(R u26 Z894 26),Z4732,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1784,Z5508,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6963,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R Z7650 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7695,(R u65 Z29 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4778,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1863,Z5738,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6993,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4010,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1116 u30 30),(R Z5079 u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2032,(R (R Z6028 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u49 Z2904 49),(R Z7228 u88 88),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z366,Z4256,Z366,Z366⟩,⟨(R u91 (R Z1409 u75 75) 91),Z5215,(R u91 (R Z1409 u75 75) 91),(R u91 (R Z1409 u75 75) 91)⟩,⟨(R u43 Z2217 43),(R Z6498 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7365 u16 16) u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4604,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,Z5398,Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3512,(R Z7507 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R Z7739 u30 30),(R u65 Z63 65)⟩,⟨Z1004,Z4807,Z1004,Z1004⟩,⟨Z1884,Z5767,Z1884,Z1884⟩,⟨(R u60 Z2648 60),(R (R Z7021 u64 64) u128 128),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z270,Z4048,Z270,Z270⟩,⟨(R u87 Z1191 87),(R Z5138 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,(R (R Z6097 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u26 Z2964 26),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z394,Z4330,Z394,Z394⟩,⟨(R Z1489 u30 30),Z5271,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6685 u64 64) u128 128),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3260 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z752,Z4648,Z752,Z752⟩,⟨(R Z1674 u128 128),Z5463,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6915,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3570,(R (R Z7574 u88 88) u118 118),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1035,Z4866,Z1035,Z1035⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4156 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5158 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),(R (R Z6280 u16 16) u118 118),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u107 Z3042 107),(R Z7307 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z476 26),Z4524,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1515,Z5301,Z1515,Z1515⟩,⟨(R u45 Z2301 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,(R Z7432 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z823,Z4690,Z823,Z823⟩,⟨Z1769,Z5483,Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z6938,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7628 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3886,(R (R Z7822 u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1076,Z4897,Z1076,Z1076⟩,⟨Z1987,Z5842,Z1987,Z1987⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4210,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1321 26),(R Z5182 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2177,(R Z6334 u118 118),Z2177,Z2177⟩,⟨(R u45 Z3117 45),(R (R Z7336 u16 16) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 Z610 76),Z4564,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1582,Z5368,Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z6794 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,(R Z7456 u30 30),Z3458,Z3458⟩⟩,⟨⟨Z925,(R Z4757 u78 78),Z925,Z925⟩,⟨(R u107 Z1815 107),Z5711,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z6969,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,(R (R Z7655 u30 30) u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u1 Z8 1)⟩,⟨(R Z933 u90 90),(R Z4762 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1830 107),Z5720,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6974 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z185 76),(R Z3978 u78 78),(R (R (R Z7839 u64 64) u118 118) u128 128),(R u76 Z185 76)⟩,⟨Z1095,(R Z5063 u78 78),Z1095,Z1095⟩,⟨(R Z1994 u118 118),Z5856,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7193 u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z345 87),Z4224,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5197,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2200,(R (R Z6446 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4569,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u87 Z1600 87),Z5375,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R Z6819 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R (R Z7467 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7708 u118 118),(R u1 Z36 1)⟩,⟨Z992,Z4788,Z992,Z992⟩,⟨Z1870,Z5752,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4025,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u88 88),(R Z5086 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7238,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4280,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1424 26),Z5258,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2224 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1625,Z5407,Z1625,Z1625⟩,⟨(R Z2381 u78 78),(R (R Z6883 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3525,(R Z7534 u30 30),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,Z7748,(R u65 Z68 65)⟩,⟨Z1009,Z4850,Z1009,Z1009⟩,⟨Z1889,Z5774,Z1889,Z1889⟩,⟨(R u120 Z2667 120),(R Z7027 u118 118),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z277,(R Z4130 u78 78),Z277,Z277⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5143 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2079,(R Z6198 u30 30),Z2079,Z2079⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7288 u118 118),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4348,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1497,Z5280,Z1497,Z1497⟩,⟨(R u43 Z2247 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3321,Z7415,Z3321,Z3321⟩⟩,⟨⟨(R Z775 u75 75),Z4656,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5468,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z6923 u16 16) u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3608,(R (R Z7587 u64 64) u128 128),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7782 u30 30),Z141⟩,⟨(R Z1040 u88 88),Z4875,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,⟨Z2754,(R (R Z7136 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z315,(R Z4169 u78 78),Z315,Z315⟩,⟨(R Z1280 u27 27),(R Z5165 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2097,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2097,Z2097⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7320 u16 16) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4532,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1549,Z5316,Z1549,Z1549⟩,⟨(R u109 Z2313 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R Z7440 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4703,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,Z5492,Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z6946,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3653,(R (R Z7639 u88 88) u118 118),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),Z4768,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z5727,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6982,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3988,(R (R (R Z7851 u64 64) u118 118) u128 128),Z194⟩,⟨Z1101,(R Z5067 u78 78),Z1101,Z1101⟩,⟨Z2008,Z5956,Z2008,Z2008⟩,⟨(R u120 Z2872 120),(R (R Z7201 u64 64) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z354,Z4236,Z354,Z354⟩,⟨(R u91 Z1388 91),Z5203,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2204,(R (R Z6458 u30 30) u88 88),Z2204,Z2204⟩,⟨(R u109 Z3147 109),(R (R Z7353 u16 16) u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4582,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u91 Z1605 91),Z5381,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2334 45),(R (R Z6838 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7484 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R Z7728 u118 118),(R u1 Z40 1)⟩,⟨Z996,Z4794,Z996,Z996⟩,⟨Z1876,Z5756,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R (R Z7005 u30 30) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z4030,Z256,Z256⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z5093 u78 78),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z2051,(R Z6068 u30 30),Z2051,Z2051⟩,⟨(R u60 Z2947 60),(R (R Z7247 u64 64) u128 128),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z381,Z4296,Z381,Z381⟩,⟨(R u91 Z1444 91),Z5262,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2228 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4627,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5454,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6902,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3546,(R (R (R Z7563 u64 64) u118 118) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R Z7755 u118 118),Z87⟩,⟨Z1019,Z4857,Z1019,Z1019⟩,⟨(R u45 Z1904 45),Z5782,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2686 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z289,(R Z4147 u78 78),Z289,Z289⟩,⟨Z1212,(R Z5149 u78 78),Z1212,Z1212⟩,⟨Z2084,(R Z6236 u16 16),Z2084,Z2084⟩,⟨(R (R Z2998 u90 90) u124 124),(R (R Z7295 u16 16) u88 88),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4366,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1501,Z5287,Z1501,Z1501⟩,⟨(R u107 Z2270 107),Z6721,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,(R Z7423 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z810 76),Z4675,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1742,Z5474,Z1742,Z1742⟩,⟨(R Z2486 u128 128),(R Z6930 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3615,(R (R Z7601 u30 30) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3879,(R (R (R (R Z7793 u30 30) u64 64) u118 118) u128 128),Z164⟩,⟨(R Z1064 u23 23),Z4882,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨(R Z2760 u56 56),(R (R Z7162 u64 64) u128 128),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4182 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1305 u90 90),(R Z5171 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7327 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 Z603 76),Z4550,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5320,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u109 Z2317 109),Z6779,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3399,Z7445,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4729,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,Z5498,Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6960,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3660,(R Z7644 u88 88),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z4775,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6990,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,(R Z5073 u78 78),Z1108,Z1108⟩,⟨Z2021,(R Z5984 u88 88),Z2021,Z2021⟩,⟨(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R Z7223 u118 118),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z360,Z4251,Z360,Z360⟩,⟨(R u91 Z1395 91),Z5212,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2213 43),(R Z6486 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3158,(R (R Z7362 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z638 45),Z4592,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u91 Z1610 91),Z5392,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2338 45),(R Z6850 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3501,(R Z7497 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R Z7735 u30 30),(R u1 Z44 1)⟩,⟨Z1001,Z4803,Z1001,Z1001⟩,⟨Z1881,Z5762,Z1881,Z1881⟩,⟨Z2628,(R (R Z7015 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z263,Z4045,Z263,Z263⟩,⟨(R u87 Z1188 87),(R Z5097 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2058,Z6074,Z2058,Z2058⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7256 u64 64) u128 128),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z388,Z4312,Z388,Z388⟩,⟨Z1466,Z5268,Z1466,Z1466⟩,⟨(R u107 Z2235 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3235 u64 64),(R Z7399 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4645,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1663,Z5458,Z1663,Z1663⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6907,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3564,(R (R Z7569 u30 30) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R (R Z7765 u64 64) u118 118) u128 128),(R u1 Z100 1)⟩,⟨Z1029,Z4861,Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z5795,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z296,(R Z4151 u78 78),Z296,Z296⟩,⟨(R Z1222 u23 23),(R Z5155 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2088,(R Z6261 u16 16),Z2088,Z2088⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7303 u16 16) u118 118),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z455 u75 75),Z4515,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1510,Z5293,Z1510,Z1510⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6732 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3359,(R Z7428 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z820 76),Z4687,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1755,Z5480,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6935,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,(R (R Z7611 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3883,(R Z7813 u118 118),(R u76 Z172 76)⟩,⟨(R u87 Z1070 87),Z4892,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1980,Z5837,Z1980,Z1980⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7177 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4188 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1315 26),(R Z5177 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2155,Z6318,Z2155,Z2155⟩,⟨(R u45 Z3111 45),(R (R Z7333 u16 16) u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 Z607 76),Z4558,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1572,Z5326,Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6788,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R (R Z7452 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z906,(R Z4751 u78 78),Z906,Z906⟩,⟨(R u43 Z1789 43),Z5708,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z6964,Z2522,Z2522⟩,⟨Z3677,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7696 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4779,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1864,Z5741,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6994,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1126,(R Z5080 u78 78),Z1126,Z1126⟩,⟨Z2038,Z6034,Z2038,Z2038⟩,⟨Z2916,(R Z7230 u88 88),Z2916,Z2916⟩⟩,⟨⟨Z369,Z4270,Z369,Z369⟩,⟨(R u91 (R Z1410 u75 75) 91),Z5216,(R u91 (R Z1410 u75 75) 91),(R u91 (R Z1410 u75 75) 91)⟩,⟨(R u43 Z2218 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7366 u16 16) u30 30) u118 118),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4613,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5401,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2358 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3517,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1005,Z4808,Z1005,Z1005⟩,⟨Z1885,Z5768,Z1885,Z1885⟩,⟨(R Z2651 u56 56),Z7022,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z271,(R Z4122 u78 78),Z271,Z271⟩,⟨(R u87 Z1192 87),(R Z5139 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,(R (R Z6099 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u26 Z2965 26),(R Z7268 u118 118),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z397,Z4332,Z397,Z397⟩,⟨(R Z1490 u30 30),Z5272,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3261 u128 128),(R Z7411 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z753,Z4649,Z753,Z753⟩,⟨(R (R Z1676 u88 88) u128 128),Z5464,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6916 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3589,(R Z7576 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7776 u30 30),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),Z4867,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1953,Z5805,Z1953,Z1953⟩,⟨(R u113 Z2725 113),(R Z7098 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,(R Z4160 u78 78),Z300,Z300⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5159 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2092 120),(R Z6285 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7308 u16 16) u88 88),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u26 Z478 26),Z4528,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1516,Z5302,Z1516,Z1516⟩,⟨(R u45 Z2309 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3378,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z827 u78 78),Z4691,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6940,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,(R (R (R Z7629 u64 64) u118 118) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3934,(R (R Z7826 u64 64) u128 128),(R u76 Z178 76)⟩,⟨Z1077,Z4903,Z1077,Z1077⟩,⟨(R Z1990 u118 118),Z5845,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u120 Z2818 120),Z7189,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨(R u26 Z1322 26),(R Z5185 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2178,(R (R Z6346 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u45 Z3119 45),(R (R Z7337 u16 16) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z611 76),Z4565,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1588,Z5371,Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z6801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R (R Z7457 u30 30) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z928,(R Z4758 u78 78),Z928,Z928⟩,⟨(R u107 Z1818 107),Z5712,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3683,(R (R (R Z7656 u30 30) u88 88) u118 118),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R Z7667 u88 88),(R u1 Z18 1)⟩,⟨(R Z934 u90 90),(R Z4763 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1833,Z5723,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z6976 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,(R Z3980 u78 78),(R (R Z7842 u64 64) u128 128),Z186⟩,⟨Z1096,(R Z5064 u78 78),Z1096,Z1096⟩,⟨(R Z1995 u118 118),Z5862,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7194,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4228,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5198,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2201,(R (R Z6448 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u109 Z3141 109),(R (R Z7344 u16 16) u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4570,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1601,Z5376,Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R (R Z6820 u30 30) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,(R (R Z7473 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R Z7711 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z993,Z4789,Z993,Z993⟩,⟨Z1873,Z5753,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z7002 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z4026,Z244,Z244⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z5087 u78 78),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z2048,(R Z6053 u88 88),Z2048,Z2048⟩,⟨(R u113 Z2937 113),Z7240,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4284,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5259,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u43 Z2225 43),(R Z6572 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7377 u16 16),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4624,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1630,Z5410,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3528,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7750 u118 118),(R u65 Z69 65)⟩,⟨Z1015,Z4851,Z1015,Z1015⟩,⟨Z1890,Z5777,Z1890,Z1890⟩,⟨(R u120 Z2673 120),(R (R Z7030 u64 64) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z283,(R Z4132 u78 78),Z283,Z283⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5146 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2080,(R Z6218 u118 118),Z2080,Z2080⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R (R Z7289 u64 64) u118 118) u128 128),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R Z404 u88 88),Z4352,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1498,Z5283,Z1498,Z1498⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6715 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3322,(R Z7419 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z776 u75 75),Z4668,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5471,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,(R Z6925 u16 16),Z2483,Z2483⟩,⟨Z3609,Z7589,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z160,Z3876,(R Z7785 u30 30),Z160⟩,⟨(R Z1041 u88 88),Z4877,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1962,Z5817,Z1962,Z1962⟩,⟨(R Z2756 u56 56),(R (R Z7141 u30 30) u118 118),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z318,(R Z4170 u78 78),Z318,Z318⟩,⟨(R u91 Z1292 91),(R Z5166 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6296,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7321 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4534,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1554,Z5317,Z1554,Z1554⟩,⟨(R u109 Z2314 109),(R Z6771 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3394,Z7442,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4704,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,Z5493,Z1777,Z1777⟩,⟨(R u113 Z2515 113),(R Z6955 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3654,(R Z7641 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R (R (R Z7681 u64 64) u88 88) u128 128),(R u65 Z22 65)⟩,⟨(R Z960 u27 27),Z4769,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1853,Z5730,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6983 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3989,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,(R Z5068 u78 78),Z1102,Z1102⟩,⟨Z2017,Z5970,Z2017,Z2017⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R Z7214 u64 64) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨Z356,Z4248,Z356,Z356⟩,⟨(R u91 Z1390 91),Z5206,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2205,(R (R Z6460 u30 30) u88 88),Z2205,Z2205⟩,⟨(R u109 Z3150 109),(R Z7354 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4584,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1606 87),Z5389,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2335 45),(R Z6839 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,(R (R (R Z7485 u64 64) u118 118) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R (R (R Z7729 u64 64) u118 118) u128 128),(R u1 Z41 1)⟩,⟨Z998,Z4797,Z998,Z998⟩,⟨Z1877,Z5759,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z7007 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,Z4032,Z258,Z258⟩,⟨(R u87 Z1185 87),(R Z5094 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,Z6070,Z2053,Z2053⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7248 u30 30),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z383,Z4306,Z383,Z383⟩,⟨(R u91 (R u76 Z1445 76) 91),Z5263,(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u107 Z2229 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3226,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3226,Z3226⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R (R Z1650 u16 16) u64 64),Z5455,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6904,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3547,(R (R Z7566 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R (R Z7758 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1023,Z4858,Z1023,Z1023⟩,⟨(R u109 Z1918 109),Z5788,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,(R Z4148 u78 78),Z292,Z292⟩,⟨Z1213,(R Z5150 u78 78),Z1213,Z1213⟩,⟨(R u120 Z2085 120),(R (R Z6248 u16 16) u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2999,(R Z7296 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z437 65),Z4368,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,Z5290,Z1506,Z1506⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6727 u118 118),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3352,(R Z7424 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨Z1743,Z5475,Z1743,Z1743⟩,⟨(R u49 Z2490 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3616,(R Z7603 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3880,(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R Z1065 u23 23),Z4883,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1970,Z5827,Z1970,Z1970⟩,⟨Z2787,(R (R Z7172 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z331,(R Z4184 u78 78),Z331,Z331⟩,⟨(R u26 Z1309 26),(R Z5172 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6312,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7328 u16 16) u118 118),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z604 76),Z4552,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1569 u78 78),Z5321,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2319 109),(R Z6781 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,Z7448,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5501,Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z6961,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3671,(R Z7647 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7688 u30 30),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4776,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1861,Z5736,Z1861,Z1861⟩,⟨(R Z2574 u118 118),(R (R Z6991 u64 64) u128 128),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R Z5077 u78 78),Z1111,Z1111⟩,⟨Z2022,Z5992,Z2022,Z2022⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7226 u64 64) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z363,Z4252,Z363,Z363⟩,⟨(R u91 Z1397 91),Z5213,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2214 43),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7363 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4596,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1611 91),Z5395,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2339 45),(R Z6851 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3506,(R Z7502 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R Z7736 u30 30),(R u1 Z45 1)⟩,⟨Z1002,Z4804,Z1002,Z1002⟩,⟨Z1882,Z5763,Z1882,Z1882⟩,⟨(R u60 Z2636 60),Z7016,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z267,Z4046,Z267,Z267⟩,⟨(R u87 Z1189 87),(R Z5100 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2060,Z6082,Z2060,Z2060⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7257 u30 30),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z390,Z4325,Z390,Z390⟩,⟨Z1477,Z5269,Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3236 u64 64),Z7401,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4646,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1672 u88 88),Z5459,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2435,(R Z6908 u30 30),Z2435,Z2435⟩,⟨Z3566,(R Z7570 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R (R Z7768 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1030,Z4862,Z1030,Z1030⟩,⟨(R u109 Z1936 109),Z5796,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R Z7062 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4152 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5156 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2089 120),(R Z6266 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 Z3037 107),(R Z7305 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨Z1513,Z5297,Z1513,Z1513⟩,⟨(R u45 Z2299 45),Z6733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3372,(R Z7429 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z821 76),Z4688,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1756,Z5481,Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6936,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R Z7614 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z174,Z3884,(R (R (R Z7814 u64 64) u118 118) u128 128),Z174⟩,⟨(R u87 Z1071 87),Z4893,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1982,Z5838,Z1982,Z1982⟩,⟨(R u120 Z2815 120),(R (R Z7179 u16 16) u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z335,Z4190,Z335,Z335⟩,⟨(R u26 Z1316 26),(R Z5178 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2175,Z6320,Z2175,Z2175⟩,⟨(R u45 Z3113 45),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z608 76),Z4560,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1575,Z5363,Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R Z6789 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3455,(R Z7453 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z921,(R Z4752 u78 78),Z921,Z921⟩,⟨(R u43 Z1793 43),Z5709,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2523 49),Z6966,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3679,(R (R Z7653 u30 30) u88 88),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7697 u30 30),(R u65 Z32 65)⟩,⟨Z989,Z4782,Z989,Z989⟩,⟨Z1866,Z5742,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6995,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4016,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R Z5081 u78 78),Z1127,Z1127⟩,⟨Z2043,(R Z6037 u16 16),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R (R Z7234 u88 88) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z372,Z4272,Z372,Z372⟩,⟨(R u91 (R Z1411 u75 75) 91),Z5217,(R u91 (R Z1411 u75 75) 91),(R u91 (R Z1411 u75 75) 91)⟩,⟨(R u43 Z2221 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3191,(R (R Z7368 u16 16) u30 30),Z3191,Z3191⟩⟩,⟨⟨(R u109 Z664 109),Z4615,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5402,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2360 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3519,(R Z7522 u30 30),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,Z7741,(R u65 Z65 65)⟩,⟨Z1006,Z4811,Z1006,Z1006⟩,⟨Z1886,Z5769,Z1886,Z1886⟩,⟨(R u120 Z2660 120),(R Z7023 u118 118),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z272,(R Z4124 u78 78),Z272,Z272⟩,⟨(R u87 Z1193 87),(R Z5140 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2072 u56 56),(R (R Z6100 u64 64) u128 128),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2978,(R (R Z7271 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z400 u88 88),Z4340,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1491 u30 30),Z5275,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2243 43),(R Z6694 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3262 u128 128),Z7412,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨(R (R Z1677 u88 88) u128 128),Z5465,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6917 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3591,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7777 u30 30),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),Z4870,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1955,Z5806,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z304,(R Z4164 u78 78),Z304,Z304⟩,⟨(R Z1227 u56 56),(R Z5160 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,(R Z6286 u16 16),Z2093,Z2093⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7311 u16 16) u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R Z481 u12 12),Z4529,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1517,Z5305,Z1517,Z1517⟩,⟨(R u45 Z2310 45),(R Z6764 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3380,Z7434,Z3380,Z3380⟩⟩,⟨⟨Z830,Z4692,Z830,Z830⟩,⟨Z1771,Z5487,Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z6942 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R (R Z7632 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3951,(R (R (R Z7829 u64 64) u118 118) u128 128),(R u76 Z181 76)⟩,⟨(R u87 Z1082 87),(R Z5057 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1991,Z5846,Z1991,Z1991⟩,⟨(R u120 Z2819 120),(R Z7190 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4214,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1323 26),(R Z5186 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2195,(R (R Z6348 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u45 Z3121 45),(R (R Z7338 u16 16) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4566,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5372,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2327 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,(R Z7459 u30 30),Z3462,Z3462⟩⟩,⟨⟨(R Z930 u90 90),(R Z4759 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1819 107),Z5715,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6971 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3684,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42022 ok42022)
