import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s33661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 855771899660582926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2089183)) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 9371846801737359360040) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 11409817642) (lf 59928551710789) (lf 59928551710789)) (lf 9076870068535266164902)) (node (node (lf 9731956875) (lf 13087604776) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782310) (lf 116011631378500) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027448525) (lf 114360350015526) (lf 14027448525) (lf 14027448525)) (lf 2089199)) (node (node (lf 10268893331) (lf 7527028265980833103888) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 828737101985349640) (lf 12416524441) (lf 12416524441)) (node (lf 1630359) (lf 127557308317776) (lf 1630359) (lf 1630359)) (lf 17114816699))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 116560715481146) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 127552879132686) (lf 13893181639) (lf 13893181639)) (lf 876647)) (node (node (lf 110512261243017) (lf 3342697) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 9298167921729048674362) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871693) (lf 936849888300892216) (lf 130305886871693) (lf 130305886871693)) (lf 1925227)) (node (node (lf 26939175854093) (lf 14228414548) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308986035) (lf 14161362986) (lf 16308986035) (lf 16308986035)) (node (lf 14027399313) (lf 828760191729549360) (lf 14027399313) (lf 14027399313)) (lf 16846332147)) (node (node (lf 10330573028832560988168) (lf 92369177608216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998078618) (lf 8707908112678497615880) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15101272265) (lf 1139548161054703836))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 139651399532616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527523827993837576) (lf 9002776801278559600660) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1597603)) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9372081006510169096264) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 936856485370658884) (lf 1695823) (lf 1695823)) (lf 68726792233005)) (node (node (lf 114908697059465) (lf 918844288233209928) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819308723) (lf 15839420524) (lf 12819308723) (lf 12819308723)) (node (lf 121510330671253) (lf 101167015591986) (lf 121510330671253) (lf 121510330671253)) (lf 134706416615636)) (node (node (lf 119309428072601) (lf 8264898033328603856920) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575583) (lf 1062937482385784844) (lf 12953575583) (lf 12953575583)) (lf 2056413) (lf 17114603713))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 6862945487022662680606) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 90170691289124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906676933)) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983303844) (lf 950360685840629772) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 9002839860469435924516) (lf 1712209) (lf 1712209)) (lf 139104127590573)) (node (node (lf 12013756563) (lf 102264245534736) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675349635222) (lf 765699906710355976) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 974919) (lf 8560226100085774745656) (lf 974919) (lf 974919)) (lf 1693418338862694456)) (node (node (lf 1302559) (lf 94568603549726) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 7674674273965792755724) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6241820749) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 105564659515436) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 90169483231246) (lf 125908377215173) (lf 125908377215173)) (lf 12986944728738600517712)) (node (node (lf 92919001325703) (lf 3440993) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128457) (lf 7527172396562072010796) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458639373) (lf 1098971778305130538) (lf 51132458639373) (lf 51132458639373)) (lf 7047258185)) (node (node (lf 10671497359) (lf 12483584058) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605737) (lf 129757338665068) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858284177) (lf 11408900138) (lf 114912858284177) (lf 114912858284177)) (lf 16040960233)) (node (node (lf 10671546515) (lf 7084387473004291375120) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 101164197019656) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 129757942218856) (lf 5973385289) (lf 5973385289)) (lf 2072701))) (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 109964048269376) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 747685509006147604) (lf 13893165191) (lf 13893165191)) (lf 1990885)) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 7822320312737077985344) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 12751994942) (lf 121510062301325) (lf 121510062301325)) (lf 7449960491)) (node (node (lf 44533509398543) (lf 15033172035) (lf 44533509398543) (lf 44533509398543)) (node (lf 3825623061) (lf 1728560) (lf 3825623061) (lf 3825623061)) (node (lf 942163) (lf 936849882931986480) (lf 942163) (lf 942163)) (lf 9224480056519836713138)) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (lf 761931) (lf 14093884496544902398014))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 1324080283297005574) (lf 138552156323916) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595147973) (lf 1098959680723877908) (lf 128106595147973) (lf 128106595147973)) (lf 7852597349)) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8265096221399022469198) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 6789149506826970382372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13429788191944442740780)) (node (node (lf 114909770817677) (lf 1008918479804039244) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819308711) (lf 5239505895649074839560) (lf 12819308711) (lf 12819308711)) (node (lf 8117540287063797563540) (lf 129754318340146) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 974963)) (node (node (lf 7969822190145161576596) (lf 9297996766251510611992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 91268860657676) (lf 17114325179) (lf 17114325179)) (lf 1826971) (lf 139654889996480))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 7822284265248361283614) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 936838893184614436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15369543845)) (node (node (lf 7527046280383705464964) (lf 900827137522073616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129753983254668) (lf 936826793389326350) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750412361) (lf 127554355527716) (lf 53331750412361) (lf 53331750412361)) (lf 1957999)) (node (node (lf 117108257235091) (lf 113259361976336) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543145) (lf 936836692550746120) (lf 4362543145) (lf 4362543145)) (node (lf 1777875) (lf 9003074058645175894072) (lf 1777875) (lf 1777875)) (lf 8523849851)) (node (node (lf 10551960982613777399822) (lf 112160789856286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526433) (lf 114358605185036) (lf 12953526433) (lf 12953526433)) (lf 15101305037) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 116559775957036) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311429) (lf 9529851918) (lf 125907840311429) (lf 125907840311429)) (lf 123709890896033)) (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 7822284280641524072506) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827885064449117683724) (lf 107762877497392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15638257865)) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132547092496) (lf 122606552743972) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556937) (lf 101166478721066) (lf 123709085556937) (lf 123709085556937)) (lf 1941737)) (node (node (lf 1237127) (lf 9298023783451228373008) (lf 1237127) (lf 1237127)) (node (lf 105015911276715) (lf 114358336749576) (lf 105015911276715) (lf 105015911276715)) (node (lf 794713) (lf 134156257230956) (lf 794713) (lf 794713)) (lf 1711436586065690716))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 855771900063236116) (lf 57729259987013) (lf 57729259987013)) (lf 1990887)) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 12550774955) (lf 8265069192104676802624) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 15839002732) (lf 130305886822541) (lf 130305886822541)) (lf 15906726059)) (node (node (lf 44533509398537) (lf 17046986878) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852154901) (lf 134154579509296) (lf 7852154901) (lf 7852154901)) (node (lf 1728659) (lf 13153894448) (lf 1728659) (lf 1728659)) (lf 1024117)) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 81373255860236) (lf 69823216705567) (lf 69823216705567)) (lf 679963) (lf 17114816751))) (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (node (lf 1384615) (lf 138552290541646) (lf 1384615) (lf 1384615)) (node (lf 119311039013061) (lf 8707691946493453205524) (lf 119311039013061) (lf 119311039013061)) (lf 7315693637)) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 122606285029384) (lf 59926672416805) (lf 59926672416805)) (node (lf 113813078204559) (lf 828752495148138532) (lf 113813078204559) (lf 113813078204559)) (lf 130307900154029)) (node (node (lf 936836693155233932) (lf 83572547584016) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16577405095) (lf 76974940848136) (lf 16577405095) (lf 16577405095)) (node (lf 729171) (lf 107764488110136) (lf 729171) (lf 729171)) (lf 17114783987)) (node (node (lf 1269787) (lf 9371846792941266337816) (lf 1269787) (lf 1269787)) (node (lf 2089151) (lf 9395634188) (lf 2089151) (lf 2089151)) (lf 2056395) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 8264979106917989695528) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 91270202916902) (lf 5302214667) (lf 5302214667)) (lf 7449927719)) (node (node (lf 1171471) (lf 900827138058944536) (lf 1171471) (lf 1171471)) (node (lf 12819193999) (lf 1062965520469164052) (lf 12819193999) (lf 12819193999)) (node (lf 44535388905489) (lf 93469628776486) (lf 44535388905489) (lf 44535388905489)) (lf 1648386740300070990)) (node (node (lf 116558434312338) (lf 139647641436176) (lf 116558434312338) (lf 116558434312338)) (node (lf 466985) (lf 738665108900970504) (lf 466985) (lf 466985)) (node (lf 1777815) (lf 129755123646526) (lf 1777815) (lf 1777815)) (lf 8523833459)) (node (node (lf 88521357615247) (lf 138549069316126) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 134149814779916) (lf 1630403) (lf 1630403)) (lf 16980353229) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079192) (lf 105565599039546) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 7674674275065304383502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15101206689)) (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 8265060181606887161914) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323595) (lf 134151156957232) (lf 130306155323595) (lf 130306155323595)) (lf 15638241449)) (node (node (lf 13892837519) (lf 13423370312) (lf 13892837519) (lf 13892837519)) (node (lf 11215908654132547092496) (lf 1044957720103157796) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556881) (lf 127554758180906) (lf 123709085556881) (lf 123709085556881)) (lf 130857723298000)) (node (node (lf 31337759285257) (lf 9298077826646756917264) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 134149546344456) (lf 102816351084699) (lf 102816351084699)) (lf 729113) (lf 139105067245805))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 113263120072776) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 91269397528596) (lf 57729259970569) (lf 57729259970569)) (lf 1925315)) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 9372081002112122585152) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707800064226900869260) (lf 936853186835775550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846250155)) (node (node (lf 79724190736521) (lf 864783498371137576) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852040213) (lf 14161576004) (lf 7852040213) (lf 7852040213)) (node (lf 102762089264516544363790356) (lf 15972810800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525)) (node (node (lf 119307280490633) (lf 9371657641756916432920) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691405471) (lf 87970325856268) (lf 106115691405471) (lf 106115691405471)) (lf 104576584825608356753915930) (lf 2089213))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 139652204838996) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 129752305074196) (lf 128106595131529) (lf 128106595131529)) (lf 16443580645)) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 1004403881100640264) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 6789203550022498926628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980484301)) (node (node (lf 10134659219) (lf 9371630615761105649680) (lf 10134659219) (lf 10134659219)) (node (lf 16577454247) (lf 78074452492296) (lf 16577454247) (lf 16577454247)) (node (lf 680007) (lf 130854232637496) (lf 680007) (lf 680007)) (lf 2023655)) (node (node (lf 12550660251) (lf 9298167903037351002136) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 97865930522636) (lf 35738356228145) (lf 35738356228145)) (lf 1810525) (lf 3227913))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 9298023796645367906344) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772278987) (lf 1071947981517602854) (lf 15772278987) (lf 15772278987)) (lf 15638257831)) (node (node (lf 9961593089371192508422) (lf 10603487262) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 122607493185586) (lf 16040583335) (lf 16040583335)) (node (lf 12396644407632502259728) (lf 101166210285606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114718439)) (node (node (lf 1237015) (lf 9371657637358869921808) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 6789149491433807593480) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 127556503011396) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 8191075032088930599054) (lf 105564391079976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 81373390077966) (lf 55530505183301) (lf 55530505183301)) (lf 1040479) (lf 3490073))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 88521357598865) (lf 138549740404776) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747322053) (lf 882793497424855054) (lf 117111747322053) (lf 117111747322053)) (lf 1826975)) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 9298077839840896450600) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 882798996190953514) (lf 59928820162629) (lf 59928820162629)) (lf 1908841)) (node (node (lf 87420906365063) (lf 11544059948) (lf 87420906365063) (lf 87420906365063)) (node (lf 130853293572238) (lf 114359947386960) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858316945) (lf 127554489745446) (lf 114912858316945) (lf 114912858316945)) (lf 1958095)) (node (node (lf 10671562903) (lf 7600815242275805528080) (lf 10671562903) (lf 10671562903)) (node (lf 106115288604825) (lf 9127198728) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023575) (lf 129756331606096) (lf 2023575) (lf 2023575)) (lf 16846315707))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 123157785346106) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 129751902421006) (lf 15503794375) (lf 15503794375)) (lf 106994141370981130044981282)) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 9371954898024021098554) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323589) (lf 1044936279357980728) (lf 130306155323589) (lf 130306155323589)) (lf 7449976939)) (node (node (lf 44531361898509) (lf 14228676692) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 14966669354) (lf 16308920467) (lf 16308920467)) (node (lf 15101206673) (lf 11945787440) (lf 15101206673) (lf 15101206673)) (lf 16443662515)) (node (node (lf 10330573028832560971784) (lf 94568200896536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998013082) (lf 720654015100207116) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101272217) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 1026913085091496068) (lf 113263388508236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877768) (lf 801722100888240148) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8929278100447367282850)) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 9298113888429124780108) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 1098992669026058320) (lf 61028331806735) (lf 61028331806735)) (lf 13429788191944845590572)) (node (node (lf 114909770817679) (lf 954873085252239432) (lf 114909770817679) (lf 114909770817679)) (node (lf 12416606375) (lf 15839518828) (lf 12416606375) (lf 12416606375)) (node (lf 134705007206549) (lf 8707691962986127622194) (lf 134705007206549) (lf 134705007206549)) (lf 1135041812513980628)) (node (node (lf 119309428007049) (lf 7379472332187444281368) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200686117023) (lf 1098966279404814348) (lf 140200686117023) (lf 140200686117023)) (lf 1810587) (lf 2072801))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 9371702681051725103134) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 828752502127525924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906676901)) (node (node (lf 112711552835717) (lf 10939924496) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 14161117196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 104464611000356) (lf 44535523156041) (lf 44535523156041)) (lf 130307497500845)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 87970057420808) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 581655) (lf 8707800052675719594040) (lf 581655) (lf 581655)) (lf 1693418338057388088)) (node (node (lf 34636696870935) (lf 102265185058846) (lf 34636696870935) (lf 34636696870935)) (node (lf 175926222979120) (lf 8707691942095406694412) (lf 175926222979120) (lf 175926222979120)) (lf 8389369941) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 109962706092076) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 91268994875406) (lf 117111478853765) (lf 117111478853765)) (lf 1585320401457348696)) (node (node (lf 110511187370119) (lf 3473761) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999369) (lf 9298059827641410191404) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 101165807632432) (lf 59928551661581) (lf 59928551661581)) (lf 7047258153)) (node (node (lf 113810124972175) (lf 12482797626) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 130856850292846) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206735) (lf 6789203553321033809962) (lf 15101206735) (lf 15101206735)) (lf 1958125)) (node (node (lf 1237139) (lf 8264979093723850162192) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 8560117987306438590472) (lf 34638576115739) (lf 34638576115739)) (node (lf 729173) (lf 130857453863016) (lf 729173) (lf 729173)) (lf 14020088513050675347548))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 112163071557696) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 765699907515662356) (lf 15503777927) (lf 15503777927)) (lf 1876163)) (node (node (lf 7379454317793767399558) (lf 3342701) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736881380184383522) (lf 8265042170506912530496) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323533) (lf 13154648132) (lf 130306155323533) (lf 130306155323533)) (lf 16040960235)) (node (node (lf 26939175837705) (lf 15033983072) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204083) (lf 1826864) (lf 7852204083) (lf 7852204083)) (node (lf 1745107) (lf 1044936275599491120) (lf 1745107) (lf 1745107)) (lf 2007157)) (node (node (lf 88520954929289) (lf 112160387203096) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244511) (lf 7674485122781442850828) (lf 35738356244511) (lf 35738356244511)) (lf 1007709) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368224616482) (lf 139651667968076) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 110514274869385) (lf 97866467393556) (lf 110514274869385) (lf 110514274869385)) (lf 7047258181)) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 9371900865823608832078) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 91270471270436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906726093)) (node (node (lf 114909770817673) (lf 1135023667417153620) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819308695) (lf 720652915320127496) (lf 12819308695) (lf 12819308695)) (node (lf 9003002018649834406036) (lf 134152364916786) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040503)) (node (node (lf 7969822186296669536392) (lf 9371783742546483036184) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325087) (lf 8560036924712169029644) (lf 12819325087) (lf 12819325087)) (lf 1728715) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 9298023791147809767454) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 1044925284241702948) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9003074085041038983332)) (node (node (lf 918828891648401546) (lf 1008913528579162128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819194023) (lf 116009215361044) (lf 12819194023) (lf 12819194023)) (node (lf 44535523123217) (lf 129753378816036) (lf 44535523123217) (lf 44535523123217)) (lf 1648386740300103782)) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 1044923083607834632) (lf 4362543129) (lf 4362543129)) (node (lf 1827033) (lf 107764890763326) (lf 1827033) (lf 1827033)) (lf 8389615731)) (node (node (lf 10551960982613777367054) (lf 113260301500446) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624272032) (lf 127552744914956) (lf 106115624272032) (lf 106115624272032)) (lf 16980386013) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 123156845821996) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 936826793187737614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15101304993)) (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335497) (lf 8265006138411358617658) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 114359947362352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638257833)) (node (node (lf 13892706443) (lf 12885450816) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381414440) (lf 1004403882979688484) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027432137) (lf 9002839863767970807850) (lf 14027432137) (lf 14027432137)) (lf 15906709713)) (node (node (lf 1253401) (lf 9371810759746200797200) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 127552476479496) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 7674728344649111994430) (lf 6510288921) (lf 6510288921)) (lf 1711436585663037532))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 3020234789) (lf 138551351017536) (lf 3020234789) (lf 3020234789)) (node (lf 57729259986953) (lf 1044923084413141012) (lf 57729259986953) (lf 57729259986953)) (lf 1892547)) (node (node (lf 2885804043) (lf 3391859) (lf 2885804043) (lf 2885804043)) (node (lf 11611234443) (lf 9298113881832055013440) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 15973220462) (lf 130306960629901) (lf 130306960629901)) (lf 16846282987)) (node (node (lf 10035389073414974177288) (lf 17046683715) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825508373) (lf 14161428530) (lf 3825508373) (lf 3825508373)) (node (lf 1744981) (lf 13959299120) (lf 1744981) (lf 1744981)) (lf 958549)) (node (node (lf 101715631349909) (lf 138548666662936) (lf 101715631349909) (lf 101715631349909)) (node (lf 1432213954964701214) (lf 9002677717688710758412) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 1007691) (lf 17114816703))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 11342766215) (lf 139651802185806) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035269) (lf 9002839851673342902292) (lf 128107132035269) (lf 128107132035269)) (lf 7315693605)) (node (node (lf 9887797121270329483274) (lf 3539325) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 59926672416781) (lf 1004392885984198664) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 11006246948) (lf 131405532717199) (lf 131405532717199)) (lf 16980484325)) (node (node (lf 936836693155233928) (lf 6198790635077291409424) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819259559) (lf 8559919828922833928200) (lf 12819259559) (lf 12819259559)) (node (lf 729159) (lf 114361557975096) (lf 729159) (lf 729159)) (lf 2023667)) (node (node (lf 3959676955) (lf 9298077831044803428376) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 936825693676109836) (lf 17114325151) (lf 17114325151)) (lf 1663131) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 9371783751342576058408) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 11141382182) (lf 13893214411) (lf 13893214411)) (lf 16040927463)) (node (node (lf 43432789811215) (lf 918841536568459288) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 122606553661476) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 828753594659766310) (lf 53331750395921) (lf 53331750395921)) (lf 17114718443)) (node (node (lf 954846693886673028) (lf 6198817656675055681552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 466969) (lf 90169080578056) (lf 466969) (lf 466969)) (node (lf 1728711) (lf 130854635290686) (lf 1728711) (lf 1728711)) (lf 8523833403)) (node (node (lf 105014166282395) (lf 139648580960286) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 9002947933666353479692) (lf 1663171) (lf 1663171)) (lf 1135030266232471756) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 109963645616186) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 9002839848374808018958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8302034753247350751392)) (node (node (lf 92919001391241) (lf 3211625) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 9298077849736501100602) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 11946688562) (lf 114912724082829) (lf 114912724082829)) (lf 128108474212521)) (node (node (lf 7600770206283894702214) (lf 13691543628) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 122606686961702) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 129753781469226) (lf 14027432081) (lf 14027432081)) (lf 7852679219)) (node (node (lf 10330428896601853558792) (lf 9371900831738748370960) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 7674701293364533772296) (lf 138001260109995) (lf 138001260109995)) (lf 15101272277) (lf 16980549869))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 116561655005256) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 6567806583544469602324) (lf 57729796874249) (lf 57729796874249)) (lf 1925283)) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 9298077857433082495048) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1044939577892864062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15772246187)) (node (node (lf 88520417992845) (lf 900827140340645946) (lf 88520417992845) (lf 88520417992845)) (node (lf 1387139474911428628) (lf 14966882372) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 102762974726248130400632852) (lf 16375513136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980628)) (node (node (lf 119309428007061) (lf 6862945483724127797272) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581247) (lf 10738565132) (lf 1581247) (lf 1581247)) (lf 1827037) (lf 17114833089))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 127004935774343) (lf 138553498501216) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013001) (lf 134150351650836) (lf 119311039013001) (lf 119311039013001)) (lf 15638241477)) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 14161084424) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 97867541135396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980484269)) (node (node (lf 10403094675) (lf 86871082516496) (lf 10403094675) (lf 10403094675)) (node (lf 855785096216887446) (lf 81372987424776) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 679959) (lf 134152767569976) (lf 679959) (lf 679959)) (lf 7852597305)) (node (node (lf 12550627475) (lf 9371954879332323426328) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669808) (lf 9002812825677532119052) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6510321749) (lf 3293449))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 7600959370658021179432) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197963) (lf 93469226172458) (lf 13893197963) (lf 13893197963)) (lf 16040911047)) (node (node (lf 9961593097067841052682) (lf 10940039198) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040386703) (lf 122607895838776) (lf 16040386703) (lf 16040386703)) (node (lf 12396644407632368042000) (lf 8560118003799113007142) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16040911055)) (node (node (lf 2080579607) (lf 6862945479326081286160) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 91268592222216) (lf 3825541145) (lf 3825541145)) (node (lf 2023647) (lf 129755526299716) (lf 2023647) (lf 2023647)) (lf 16980598971)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 765699907113009166) (lf 42336097181701) (lf 42336097181701)) (lf 778271) (lf 3522841))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 936836692953399310) (lf 125907840344261) (lf 125907840344261)) (lf 1843297)) (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 9298167911833444024360) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1044928582776586282) (lf 44535388872717) (lf 44535388872717)) (lf 7047274569)) (node (node (lf 9731956871) (lf 13087637548) (lf 9731956871) (lf 9731956871)) (node (lf 130854635782286) (lf 122609506451536) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573321) (lf 129753513033766) (lf 123709085573321) (lf 123709085573321)) (lf 17114718439)) (node (node (lf 10268893319) (lf 7822176171160722800656) (lf 10268893319) (lf 10268893319)) (node (lf 105565532782744) (lf 1044909887320358920) (lf 105565532782744) (lf 105565532782744)) (node (lf 9076798002143725928598) (lf 130855843250256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 138550948364346) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 134149948997646) (lf 13490512007) (lf 13490512007)) (lf 1892581)) (node (node (lf 7379382255801213173892) (lf 3195245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962468488) (lf 7527172407557188288576) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724033677) (lf 1062950677867495480) (lf 114912724033677) (lf 114912724033677)) (lf 7315742763)) (node (node (lf 26939175854089) (lf 15033172003) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 116010825220144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8265082710607389065360) (lf 1098976173398310960) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16846348531)) (node (node (lf 88520954929301) (lf 102264782405656) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126002723126591642) (lf 639588116121894924) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 14564270233) (lf 69827243663423))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 116561923440716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 828743699055116308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1876069)) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 9298167931624653324364) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 1099008062188847212) (lf 61028197556295) (lf 61028197556295)) (lf 13429720636300764741676)) (node (node (lf 88520417976457) (lf 1135017070347386952) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416606359) (lf 16376291444) (lf 12416606359) (lf 12416606359)) (node (lf 134704470204565) (lf 104465550524466) (lf 134704470204565) (lf 134704470204565)) (lf 138554908639444)) (node (node (lf 6789122479188201341064) (lf 7084387477402337886232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 90169349013516) (lf 1564859) (lf 1564859)) (lf 1827019) (lf 2072769))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 7379472335485979164702) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 11007164452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443547845)) (node (node (lf 774698310208405636) (lf 9664225296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303820) (lf 14966423564) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750412365) (lf 107763145932836) (lf 53331750412365) (lf 53331750412365)) (lf 139104127393965)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 1107989973884518550) (lf 10738532360) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 974871) (lf 9002947957855609290808) (lf 974871) (lf 974871)) (lf 1693417238545760312)) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 9002839847275296391180) (lf 12953575609) (lf 12953575609)) (lf 8389369933) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 112161729380396) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 93468018163726) (lf 125908377247941) (lf 125908377247941)) (lf 1585320401457348688)) (node (node (lf 110512261111943) (lf 3490145) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168335525) (lf 9371846803936382615596) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 1310768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7047028777)) (node (node (lf 13892722831) (lf 13087752250) (lf 13892722831) (lf 13892722831)) (node (lf 35737416605713) (lf 134154579869812) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573265) (lf 97867943788586) (lf 123709085573265) (lf 123709085573265)) (lf 1958121)) (node (node (lf 10671546503) (lf 9371783738148436525072) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 104462731952136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385241) (lf 134155988795496) (lf 5973385241) (lf 5973385241)) (lf 1711436586065756268))) (node (node (node (lf 2483101701) (lf 3326257) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 113262583201856) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 87970862727188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876131)) (node (node (lf 7379454317793767399556) (lf 3162479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736873683535806474) (lf 9298077853035035983936) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960629957) (lf 13959954512) (lf 130306960629957) (lf 130306960629957)) (lf 16846266603)) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422855189) (lf 114354779979824) (lf 3422855189) (lf 3422855189)) (node (lf 1728707) (lf 1098979471933243440) (lf 1728707) (lf 1728707)) (lf 958579)) (node (node (lf 101715631349911) (lf 113259898847256) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956091) (lf 6567707499954620760076) (lf 69823350956091) (lf 69823350956091)) (lf 761883) (lf 14093884494345342271550))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 116562057658446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455614601) (lf 8707664924895688933396) (lf 114912455614601) (lf 114912455614601)) (lf 7047258149)) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 9298167936022699835476) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 8560036937906308562980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15906726061)) (node (node (lf 720655664502898824) (lf 1144037463741677664) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577454265) (lf 6124949611188743929864) (lf 16577454265) (lf 16577454265)) (node (lf 9002984002601856041108) (lf 9003074055346641010738) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 974951)) (node (node (lf 7969822190145161576584) (lf 9371810764144247308312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551866527) (lf 93467883945996) (lf 140200551866527) (lf 140200551866527)) (lf 2056403) (lf 3227907))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 9298113863140357341214) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 1062939682751217700) (lf 1663051) (lf 1663051)) (lf 7449944167)) (node (node (lf 918828891447050372) (lf 1144021517400522768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11476983951) (lf 116008409235476) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 130852890460196) (lf 53331750412305) (lf 53331750412305)) (lf 1648378493627318350)) (node (node (lf 83572884127876) (lf 123154966773776) (lf 83572884127876) (lf 83572884127876)) (node (lf 532537) (lf 1098966279136378888) (lf 532537) (lf 532537)) (node (lf 1777863) (lf 114361960628286) (lf 1777863) (lf 1777863)) (lf 8389615723)) (node (node (lf 86441664369572064459407374) (lf 116558836432926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 129751768203276) (lf 565315) (lf 565315)) (lf 14832804045) (lf 3440913)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 864779649745617040) (lf 138550008840236) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7822338331541218279556) (lf 97866064740366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123709622460577)) (node (node (lf 92919001325701) (lf 3228003) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160359) (lf 8265042167208377647162) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114897932) (lf 127554087092272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 128108608430249)) (node (node (lf 10671480967) (lf 13087801408) (lf 10671480967) (lf 10671480967)) (node (lf 1369121227708629008) (lf 14161313828) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912724066449) (lf 107763548586026) (lf 114912724066449) (lf 114912724066449)) (lf 1941713)) (node (node (lf 31337759301653) (lf 7527172381168909221904) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911211163) (lf 129751499767816) (lf 105015911211163) (lf 105015911211163)) (node (lf 729161) (lf 9002947964452679057476) (lf 729161) (lf 729161)) (lf 16980599029))) (node (node (node (lf 2483200005) (lf 3506491) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 139650862661696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 1098966279941685268) (lf 57729796874309) (lf 57729796874309)) (lf 1892515)) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 9371900858127027437632) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 16375873652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943819)) (node (node (lf 10035389090457605750796) (lf 17047249022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852204069) (lf 14161477688) (lf 7852204069) (lf 7852204069)) (node (lf 64327135043605) (lf 15570108464) (lf 64327135043605) (lf 64327135043605)) (lf 8389566549)) (node (node (lf 119307817394325) (lf 139648178307096) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575611) (lf 738678309214519308) (lf 12953575611) (lf 12953575611)) (lf 614427) (lf 17114718399))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 123159530176596) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 104463537258516) (lf 114912455598217) (lf 114912455598217)) (lf 6778560549)) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 1004393985495842824) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 1044925280483147812) (lf 131405532684431) (lf 131405532684431)) (lf 15906676941)) (node (node (lf 936836693155217544) (lf 7084234350616960499728) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16577355943) (lf 720654014831771656) (lf 16577355943) (lf 16577355943)) (node (lf 974937) (lf 127555697705016) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 10671579283) (lf 9371873814539030609944) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 1044912086343614476) (lf 17114325151) (lf 17114325151)) (lf 2056347) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 7379562412976084877352) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 855775199403425830) (lf 15772262603) (lf 15772262603)) (lf 16577798375)) (node (node (lf 43432789794823) (lf 954870333587488792) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040419471) (lf 122606687879206) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 11140464678) (lf 53331750363153) (lf 53331750363153)) (lf 16040943823)) (node (node (lf 116558232961156) (lf 6862900443329807499280) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953443865) (lf 8560027915313891016712) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 134153170223166) (lf 2023635) (lf 2023635)) (lf 17114833147)) (node (node (lf 88521357582479) (lf 94569274638376) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 9003074034455920082956) (lf 1613893) (lf 1613893)) (lf 794719) (lf 3424537)))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624741008) (lf 112162668904506) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 107761669537806) (lf 1630279) (lf 1630279)) (lf 843877)) (node (node (lf 110511187435657) (lf 3228009) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 8265069188806141919290) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871749) (lf 12349341752) (lf 130305886871749) (lf 130305886871749)) (lf 15638012073)) (node (node (lf 1187857) (lf 13691805772) (lf 1187857) (lf 1187857)) (node (lf 7718002739) (lf 1004403883113906214) (lf 7718002739) (lf 7718002739)) (node (lf 15101206729) (lf 130853293113386) (lf 15101206729) (lf 15101206729)) (lf 111830139851395719213236274)) (node (node (lf 10330573011789929414664) (lf 9372080975723843518480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855786745484361882) (lf 8560172030501967134728) (lf 855786745484361882) (lf 855786745484361882)) (lf 14564368585) (lf 16980549853))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 774711505958748292) (lf 123158724870216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877828) (lf 6789167512429386874900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1990851)) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 15772115115) (lf 9371900862525073948744) (lf 15772115115) (lf 15772115115)) (node (lf 8707854107422429315212) (lf 1062953976402378814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023324234301610)) (node (node (lf 114908697059469) (lf 954870335869190202) (lf 114908697059469) (lf 114908697059469)) (node (lf 1387172460663029796) (lf 15570985064) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 134704738771141) (lf 936856480001851440) (lf 134704738771141) (lf 134704738771141)) (lf 138554908754148)) (node (node (lf 101715631349897) (lf 7084306412609045069848) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575583) (lf 855771899526365196) (lf 12953575583) (lf 12953575583)) (lf 1810643) (lf 2089185))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (node (lf 128107132035209) (lf 9003074038853966594068) (lf 128107132035209) (lf 128107132035209)) (lf 15638241445)) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 14966390792) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 101166076067876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15906480301)) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 738678308946083848) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 778311) (lf 7674728341350577111096) (lf 778311) (lf 778311)) (lf 1693418338862825560)) (node (node (lf 12550627467) (lf 9372080980121890029592) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 101164465455116) (lf 175926223028280) (lf 175926223028280)) (lf 6510321741) (lf 3326217))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 7822320299542938452008) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 801734202898137130) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781927)) (node (node (lf 9961593097067841052678) (lf 13087522846) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040583311) (lf 1728672) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 104464745218086) (lf 114912858317001) (lf 114912858317001)) (lf 1958119)) (node (node (lf 2080563219) (lf 7084306408210998558736) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 8560036922513145774088) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 130855037943876) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 8191210140627843104910) (lf 113260972589096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 87970460073998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1843423) (lf 3359007))))) (node (node (node (node (node (lf 548875) (lf 3522847) (lf 548875) (lf 548875)) (node (lf 123705863954585) (lf 102266124582956) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713432342661) (lf 1062937482520002574) (lf 112713432342661) (lf 112713432342661)) (lf 12986944728738600517712)) (node (node (lf 110510650499207) (lf 3408225) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 7379535393577343860780) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162573) (lf 1062942981286101034) (lf 59928820162573) (lf 59928820162573)) (lf 7047274537)) (node (node (lf 113809185431687) (lf 12482723875) (lf 113809185431687) (lf 113809185431687)) (node (lf 130854635749518) (lf 127558315409512) (lf 130854635749518) (lf 130854635749518)) (node (lf 14027448521) (lf 130853024677926) (lf 14027448521) (lf 14027448521)) (lf 17114718415)) (node (node (lf 1253527) (lf 9371702673355143708688) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 97865662087176) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 134154378182736) (lf 6510288981) (lf 6510288981)) (lf 9372081034555501134010))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 7674728318260832927758) (lf 15503843527) (lf 15503843527)) (lf 1925349)) (node (node (lf 7379454313395251101828) (lf 3244397) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 7600959383852160712768) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306960662733) (lf 1071957877122252856) (lf 130306960662733) (lf 130306960662733)) (lf 8255299691)) (node (node (lf 44531361898505) (lf 15033720928) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825623077) (lf 122607894986800) (lf 3825623077) (lf 3825623077)) (node (lf 696403) (lf 12348489776) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 84122774184073) (lf 105563317338136) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 6789041407241773760524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 761939) (lf 14093884496544902529118))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9932505108) (lf 114912455614661) (lf 114912455614661)) (lf 7315726437)) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 9372081008709192351820) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197523471) (lf 747687701318516772) (lf 61028197523471) (lf 61028197523471)) (lf 13429788191944845393964)) (node (node (lf 114908697043081) (lf 954875284275494988) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577405107) (lf 1099008065611399276) (lf 16577405107) (lf 16577405107)) (node (lf 9003002018649834406084) (lf 114361155321906) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 8264979098121896673304) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325087) (lf 747674507178983436) (lf 12819325087) (lf 12819325087)) (lf 2056415) (lf 1843393))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 7379535385880762466334) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 855774099891798052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547813)) (node (node (lf 918813498284261508) (lf 13087408144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 1098994316951322636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 114360215797796) (lf 44535523155985) (lf 44535523155985)) (lf 9298226494919463764140)) (node (node (lf 5704458261) (lf 112159850332176) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 855771899257929736) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 9003056044246666379320) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056315)) (node (node (lf 10551960982613777399830) (lf 109961766567966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575585) (lf 107761535320076) (lf 12953575585) (lf 12953575585)) (lf 15101305045) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 113261241024556) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 828740400520232974) (lf 117111747289221) (lf 117111747289221)) (lf 1585320401457315920)) (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 7379562422871689527354) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 104464342564912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13282128667113555558440)) (node (node (lf 10671480971) (lf 12885426211) (lf 10671480971) (lf 10671480971)) (node (lf 35737416572945) (lf 1004393987374891044) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448465) (lf 9002812842170206535722) (lf 14027448465) (lf 14027448465)) (lf 1958097)) (node (node (lf 1302679) (lf 7379562399781945344016) (lf 1302679) (lf 1302679)) (node (lf 11585104751532957843482) (lf 107761266884616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288969) (lf 130857722298476) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756252))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 10738630676) (lf 1646665) (lf 1646665)) (lf 1925351)) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 7822347334334842257472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793800333) (lf 15570567272) (lf 121509793800333) (lf 121509793800333)) (lf 15906726091)) (node (node (lf 44533509398541) (lf 16913031292) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852154917) (lf 127558314950704) (lf 7852154917) (lf 7852154917)) (node (lf 1990867) (lf 12751192112) (lf 1990867) (lf 1990867)) (lf 8389566549)) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 6789068428839538032652) (lf 69823350956063) (lf 69823350956063)) (lf 1007699) (lf 17114816759))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 123159127523406) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 101165002326036) (lf 128106595147913) (lf 128106595147913)) (lf 7852630117)) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 9372081013107238862932) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 93469494558756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127639725)) (node (node (lf 936828446616682632) (lf 1144052856904466556) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416508055) (lf 630578717843881992) (lf 12416508055) (lf 12416508055)) (node (lf 9003002017000365523092) (lf 104465953177656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800691)) (node (node (lf 7969822190145161560200) (lf 7822320290746845429784) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564831) (lf 828739301008605196) (lf 1564831) (lf 1564831)) (lf 1728667) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 7084387486198430908456) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 765703206855852070) (lf 5302231115) (lf 5302231115)) (lf 7047274535)) (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040419495) (lf 14161182740) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 134151425392676) (lf 53331750395977) (lf 53331750395977)) (lf 1648386740300103758)) (node (node (lf 954846693886673028) (lf 138548129792016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825541145) (lf 6125057697579801018376) (lf 3825541145) (lf 3825541145)) (node (lf 2023641) (lf 127556100358206) (lf 2023641) (lf 2023641)) (lf 8389615675)) (node (node (lf 88521357615255) (lf 123155906297886) (lf 88521357615255) (lf 88521357615255)) (node (lf 1614019) (lf 130851279847436) (lf 1614019) (lf 1614019)) (lf 16980353237) (lf 3522833)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 139649520484396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 101164599672846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15101272225)) (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 9371846811632964010042) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 129753110380592) (lf 114912724082885) (lf 114912724082885)) (lf 15638241481)) (node (node (lf 13892706439) (lf 13423108168) (lf 13892706439) (lf 13892706439)) (node (lf 1369129474381381648) (lf 14966620196) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206733) (lf 114360618450986) (lf 15101206733) (lf 15101206733)) (lf 1908945)) (node (node (lf 31337759301641) (lf 7822320286348798918672) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001528610987) (lf 130851011411976) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 9003056057440805912656) (lf 5973286937) (lf 5973286937)) (lf 16980599021))) (node (node (node (lf 4630683653) (lf 3244351) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 112163608428616) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 90169885884436) (lf 44535120437257) (lf 44535120437257)) (lf 1990891)) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 102815948431499) (lf 9298167925027583557696) (lf 102815948431499) (lf 102815948431499)) (node (lf 8117504253868195217548) (lf 882809991307231294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943787)) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852204053) (lf 1062965522885083192) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632900) (lf 15838576688) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213)) (node (node (lf 101715094446217) (lf 7084261376612771282968) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575611) (lf 765699906978791436) (lf 12953575611) (lf 12953575611)) (lf 1007643) (lf 9408965512754617893054))) (node (node (node (lf 2617368583) (lf 3457353) (lf 2617368583) (lf 2617368583)) (node (lf 11342766215) (lf 138552693194836) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906181) (lf 114359142055956) (lf 128107668906181) (lf 128107668906181)) (lf 15906709733)) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 122604673695752) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1098968476816900132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906676909)) (node (node (lf 3422724115) (lf 7822104113566684741648) (lf 3422724115) (lf 3422724115)) (node (lf 12819161239) (lf 639585917098639368) (lf 12819161239) (lf 12819161239)) (node (lf 729111) (lf 129754720993336) (lf 729111) (lf 729111)) (lf 2089207)) (node (node (lf 10671579275) (lf 9298113859841822457880) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 6789203536828359393292) (lf 1581121) (lf 1581121)) (lf 9224371956932425629850) (lf 3211529))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 7822284270745919422504) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 1062940782262845478) (lf 13758980235) (lf 13758980235)) (lf 15638257863)) (node (node (lf 9961376916589078724614) (lf 1135014318682636312) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819161231) (lf 14966587440) (lf 12819161231) (lf 12819161231)) (node (lf 12396576851988690042896) (lf 1044926379994775590) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1958123)) (node (node (lf 116558434312324) (lf 7084261372214724771856) (lf 116558434312324) (lf 116558434312324)) (node (lf 4362543145) (lf 747672308155727880) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 114362363281476) (lf 1728663) (lf 1728663)) (lf 16980599027)) (node (node (lf 105014166282383) (lf 102265856147496) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 720657313769357326) (lf 46734412161093) (lf 46734412161093)) (lf 778319) (lf 3473689)))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 1597579) (lf 1597579)) (node (lf 1008911880453030032) (lf 113262180548666) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302198343) (lf 114358739402766) (lf 5302198343) (lf 5302198343)) (lf 876645)) (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (node (lf 828755251310133384) (lf 8265096210403906191418) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713566560397) (lf 855785095008075832) (lf 112713566560397) (lf 112713566560397)) (lf 1049465172316979368)) (node (node (lf 9346855575561) (lf 13826023502) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824083) (lf 1044957720237375526) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 134151828045866) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 10330573028832560988180) (lf 86871619387416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078634) (lf 9002947931467330224136) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14564368537) (lf 16980484317))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102818) (lf 138551887888456) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135164195684672269221896) (lf 93468420816916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1990819)) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 9298167929425630068808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898083468) (lf 1098982773421408318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941613)) (node (node (lf 88520417992841) (lf 927847087293972544) (lf 88520417992841) (lf 88520417992841)) (node (lf 1387172460662915092) (lf 15571083368) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 134705007206597) (lf 1098992666072973360) (lf 134705007206597) (lf 134705007206597)) (lf 138554908754132)) (node (node (lf 119307817394313) (lf 7822176175558769311768) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114341567) (lf 936836692819181580) (lf 17114341567) (lf 17114341567)) (lf 1810635) (lf 2089153))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 1892519) (lf 139654889193596) (lf 1892519) (lf 1892519)) (node (lf 128107668906121) (lf 765702107344224292) (lf 128107668906121) (lf 128107668906121)) (lf 16443613413)) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119165653132) (lf 950340894631034892) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092016033906830) (lf 8560118002699601379364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104127590605)) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 747685508200841224) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778263) (lf 8707746009480191049784) (lf 778263) (lf 778263)) (lf 1693418338862825528)) (node (node (lf 837756402512576650) (lf 92369580261406) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028272) (lf 7231952416195958210572) (lf 175926223028272) (lf 175926223028272)) (lf 8389402717) (lf 3195149))) (node (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 8265042157312772997160) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 828755800662409258) (lf 1679437) (lf 1679437)) (lf 15503777959)) (node (node (lf 87420906365067) (lf 11275624488) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465014505614) (lf 1826976) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573325) (lf 107763280150566) (lf 123709085573325) (lf 123709085573325)) (lf 17114718415)) (node (node (lf 2080563207) (lf 7379454313390888255504) (lf 2080563207) (lf 2080563207)) (node (lf 12953526425) (lf 93467615510536) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 134153572876356) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 8191210140627843072142) (lf 116559507521576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681115941660810297348) (lf 10738581518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1827023) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p33661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17042e183a09e2b149c397853a9e2704140a94f118e960eb47514e7f83ce3a041f043df9cfe0f7a787c7810e021eda759c59f1d8116ee2e185bb1d653c3604e8dd29e17373c45c4f09811e020c0124f0786da3c1639987609dc30dfc7704f038e963a52746c5f50b22177c7464833919a20ca780c03b01d13bfe75588b69dfb107c43cc8d710f2159a77dc7510eaa190a2a5c59f0a95210e42288429df32374432c8b110c93bde36c851b09753bd639887609de71ea4756860a879b180c1e68da29ddf37747774ef18a5e175a777c3c507420e8c1908ea89ddb01c45c84eeb81760092774c50f09b93b9e2b084429dcb0fdc6604ee38cba08fa770c1c9039a00f47704edd8c063b72770c603077a3b8402c81fe9dc3180c1de8eb51cf207540124edf8b1e13d43044edd8772368a76dc109043d3ade41d884111ae223c3fe888d1d6e079a729c52b1ca53b66752817b1122079c403c845100d3b5e64e8cb5066a319276ac5e90a32186a769c8891da322f43fa4e8f87ba1dcc0e9883b11ae3a3a767c83b1082235c44787fd111a079c2d6860a9d073a0c0f34e7f9cfe2352766c6030796368a765c6031d930f2c73d4ec78efe1df43214ec5808605b400d80ec9d8714bc3be87289d8314ac2f6854a9d7f354c1998ce69d7b14ac2a54ebb8806151a75cc52b0a8d02b6447888c815702ac00580ac9d6f155c30546f98ede1e3a379c6f30df2190a758c5f91d613a3e2fc8e8e9d6b180c1de8eb3831e07ea758c60b110a235c747c7fd11aa3a3a748c58d0a4e3a42757c3dd111a223c4204ead910a3aae46b88d49d4f0f1c3018ea69d530af43214ea7831e368a752c5930c153a8e3d488d511ae3a8641d83dc9d3f10842344e9d919a232a74dc5fb0756074c0f34e9990ee223c468878e90e321c4429c8cd10a521ce45e88729d2f149c2c3853b1ba2368274ac5f90ed239f43d48e939196233446c4e918a76067c3f9c871119a1fca747c1e70aca1ea2746c78f0c16372e6e588ca9d1716dc3c74805911e2012744c3a903cd3a1e3b08e85911a223c4604e8387ba3a063fe8e7f91ae20ea73ec7690f1d39ee0c18da29be717f46f94e7983ae07ea11ac039046939de2f684030a9139d61bc85990341204603d867f902223143ea467d8cfe19f42c24e738c6e18ec0b083249ce3010c0764e6f856a190a736c8c11cd7223c3fc4e6981720392733c6650a8a1d12732c65b1bc21a7a731c80b118e209c18a4e618d6202e416d82be86230c446fbcdf7101503be06185d681d703ac00680ee9cbf05740b64e57845e395a72ec6650e79396e3548e549cb301842c24e5782ba37f272ac0b30559394e2f3854a9ca3175c05d849f01d92136441884c9c9f386c4044e4d81da392e25084b30bad392621184689c8f0574722c04302d9390e33a86429c8310940124e3f87da14d41ff4e3d8b3a161271dc6cd0c851ad602586b4913b22d444e4e3983ba076c0124e37876e0e723efc8c70fbd38d632e8244903f207c3e7824c8497088c338824a9c67094415247cb8f960022718c045096203b2717c045048b08a41224e2d9c220c5a20dc3ef0962106a6cec2291b3938ae256849d0bad1fee0d087d38fa61fea714c5d10975389e351866d0d86188c45188c51125389603285849c470fbc20d4e218d860c4c70fcdf7114938763ef8df7918e209a455c2291bed1f463e888aa9c3723144084e19845201343348242902b228c36247cf8f9e205244bce190d4a208c31187d1112d13561f8806509aa19ec2164e198d4a0aaa70bc6ad0d5e175a70ac3d90625384e1898e119022231441242618c8600941308643004a1d64707c19106c5383641283149c171c8c39e4e0990262076463881c9c0f0fbc0268669082d38161f7804d0cd21062701c2230495206e462881a897f15c41b144b9897e16fc25c4e0188ee12ea454c8a90fc7220c3f14dff8fc2212e45a884a9bfb1c8c192423d845208f26fdc229009a19a4120480d916a20326fcc6bb018a0afa6fbc6670e460c940078244912b1f3c44a86229beb1b1440d88c5114537ce2f3859b0c3509361128057049937c646b87fc9bdf159c40088bd10f52e863918740973b2e745d0848b16a52d6e19c8b5a88d701542354ded8e961d8c1f08deb917622f441f4de9917e379e45888569bcb17f42d0851f0c352dd6138826516e9378e2fe84ff08e613626dec5ff1b79378622b84490b09377e1d28ddd8f0a1e0c3214ddb9b5208046ecc1d7004911ae337824e88cb11ac2b684648d6b0fbc2a2866508351ace35a86b30bad375e38f87c50e7937562d281ca9ba716940e64dd1910e373e46688709b9b075c0634dcb919a221a6e4c46f091d371e10989e48abf15942af87a89b8b17fc210847309fa13626e1c2b1060937063bd8dbf85620e8a6dec42109b936ee3bd87a09b7311cc25a4db78c021d5c3c087b705ea0e8a6dac7810e4e0c926d9cb77170209d45c24db18ffa235c3f84daf8bf6074c3b981e91b5b1ea4402888f11bd21a63ac8642839f1aec2eb41c5839e15c40e244fb886e0ff427d839f9092231c434439d873e17541ce4dab8d4a1b0a6d4c18903aa08026d3c36d07b9369636786e10c85368e0ec81fa9b4317d42c385db0c15367e0fd81d502d9181e2c98606817702dc05d85d69b3b01241224d9b844208d26ccc04301cd) (ReplayFast.packedGroup 6 0x240684e9782123b0a72ac47309b11f86128835a893312642eb400980121f82718c42108c1376e0548dc7807a01042a44daf8322017c2c24d9f809215325bac18b0049235e2fb8fb2919b167c7524897844a225a27dc3ed09f51fb627587ec8beb17d476748c78bea3ada462c2dd1c6122f63018dda9177180c6cf48b583a63d02459c1d31f0122c62ed8e96915f0ec46d748ad8bfe3ba2452c5f51dbd08d632a82349143088c72a489384de2dd2235c27708d5223e1038dc683d317ec0f4424984460922307c5f50c1d0ab611282ac855f089415742ab844a0aaa1fec3ed07f90ffe1f683fe88030fb420044cb8bee132a29dc5270a7514de29385368c1b17d430647a98bf21ea20f6c5fb03d907962fd81e483d717ec0f547ab8bf21eaa3d3c5f90f4d133e2fb84ce899317dc26444cd8bee13322dcc88f0b71002645a80088fb322d43ec47cb918e1f2a424c8c71091202e463880a9107231c452485d916221722b3c8bd0acd220645e88ba8e3b233438e47cd919a1f3242dc8cd10b520be466882e90f7235c43d483191ae20c241cc839115d21fe41c88a090db20e4436484f9072213a3f5c8830fd51f6e44187da8c472314311487d918a22b23f2c8c50fc91c76459871c8c47224c31145b9910216e243dc87d0b711f3643f85b88acf21ec2b340098f9a00227e1c74b1e6f1dcc0e98f369f8319bc127c223049d079e2fd81e69f7f164c304c5f50c113ef600d83249d7716742f68eba8f5b17e43d64f518bde3d4276ac5fd1da939e63018e789cf7180c73d4e5b844a396a798c667174137f61178dfc9b6b08bc6da42438452090a209c3ef082510661f784188e5314bc39441638a62058a11fc229047d090611482408c3717f430d454f8a56153a2a4c52b0a911536295854c88fb0fcc23e441587de105220bc3ef082d13662ff84d8885b0fc421642bf845a0afa26dc5ff09b5135e2ff84d689bb17fc26e44df8bfe137a3dbc6010f6d0c96117832483ff180c0ff41f98c0607e26d1c6031b4507ee30181fa83fb180c0fe48538b42214a761c3c71e611d463a88ec29cc308b47304df9845a37e26d4c6031b513eee0c081c69f7301040514fb7831e0f3c100c60304013ed621185849f6707942da84ca9f6310842848468891b11bc2464173802e05ca303c5930bea068476986069f5f11cc25d47fb8ff622427d6ceff0ec13eae12f86809f5300ec05148cb8bbe1da43a588ca9ea314ac39c8f509eef059c7bb45478d1a151a7d3c5ff084216127d1c33706723372752c1c9039a05a4784488d878e063c1af48578d061182429c5fd0bd2144430d47f9908a23423fbc41f1b9210fc429885a8feb17d4752888d1112223c45e88c10fea3dd22a3c52b00ea16641bd8fa30aca15840d087f70ff222c44478857118211043b283f50e56151a081c0ff020600927bac59906f601d43468f74879b060c1e6460b8bea182a465c59111953e963b78e8c9e8305ec7a04fa38a5616641bd868d1cda1d8c2b188bf118222c444788570ff211040cd83f502ca1522736c59906f601d434681a11cda1d8a7d0c4730bd213fc25a4f9f8ba61af27cec5fd040e39ea7cdc58b0e5e232e3b088b9119a232c3c74f9991721d727cbc5fb02f6079a7cac4e91e8d3b8e1148ee29f271de43bb86429f23140c25a4f8f8b8617543d04855917a21527c6ced303353dd67ba81a09f1704240a94f118bf21dcc7884f898ec622dc46ac8d70bf223543d44eb19d623e1e2ab85551b593e1610181830c0604240a981f90106023c0ea8dd89f07052425a47ed80e61fb27c0c5910ee60ec47584f7d8c063df27bfc0c909253df61ea81fa9ef7217c4284f7981be009229cc5270a7121de0d088770fe93dde3998e909cff17ec73f47fd8bf60f8441d883f11ae22f43fe88bb03ce3dd62b287629ee70f1465d4f7186ee0f823f6cf57026e215445e87ec9e8f107c2214f21875e1d2c1bb85fb02f616647a38f209edf1cac2a54ed98bf63b627b6c17b033d152e29585ef0a953a262fd8e889ed702747b4c52102a53a263a385651d120d7a7b3c06f03413d96143828105162dc27b1c3710ec5374e0c38dd29ec3061c2c24f5f830e071a7aec5a5013a05540a980b501da011c0218f5b88c63d662c081c69e9f22ec43bc8bd1e9d211644788768fdf21143f7485f91ae217a0d1c03b01c9066e0d1855703353b262fe82071d913aee2958eba9cef14ac73b4f578d1a1654039841f09d6110a7aac04701c93d4e42183e29ea310242a34f4f907e0f8a7a6c3c7031e07643018da31db608027a5c2ed06c536ce67b828b1b653d26446888f10820f8a7a3c8d7107622dc3f883e10ec60a240d04f458a0e36f27a1c6d90be21e827a0c76f0e963cda741c5fb1d053cfe73e8f3d8ec20d761ae88ca9d030eac0bd83dd1d023a6a79dcda71e363ce674e883c9b6f0f240ec8db71e613cde1d88dad8bf236b278fc5991e3d3cd678587609d4717e47514f338ed23cba798c603031e07641004f2f8e623a32796c5810afe0d7a795c7571e1f18047874f2988e6175a787c3c91e1d3c9e0b480249e4b16446d087331d0d3c8e446888f1082369a779c5f50bbe1da47794f218ffa23540f385b70f513c7e0cf8e6d0ec10d7646688b886b70d6c2c1835c9b5b36b40f34f1d830e167c0e44f1b8ede3c66398878e9e2f)) (q (ReplayFast.packedGroup 6 0x426a8c0cda9031a080445e85d3085213620c6c581031a13648bfc47b004945f626e84db0b02174c1004e778b3a39da8bdc6af08f945e63418762a2ef010c02385488207457c0818dd9a2be07fc0fe818d1bb145d60808105004945ce0488085004944460229110a2e33e04151516f8b26182a407c87f101d450e10491429fd70fdc2ed8dc910b63faa8b6c77321d145ae2e884b4a2d307640fe51678a2a11928b2c429020e13628b1c6370e8144be04f912ea21f1d2c8875161993630bc1968c64a2bf07540c481faa16b42d41fe515d8a4205527e9c1d51fa5456e15882e4a2b31a3c03d91578fb6227a8aac1d50bad3a1e3958e86a2a700ec073515189ca453e23784cca29b1cac78f4e9182ce3a428a5c2b10739428e2d090a2a2931dec1d04431886214da7f4c18d1fd1451e08481fca28b162c2ca89cea2870f048a0c10903fd44fe1e081fe9dfb17dc77e513d8e5e3cd228fc51f013e1684234513b91021d8a89cc11903f93cd679a8536a26f11f42eb51358e623e92899c5df1e793a462f18e909d331cbc74c853aa2631b043c8512f8d3a14842324f3d8e623cf2896c731119544ae36d82e8a24b4494896912b1a1144b616182cf179944ae1648bd0a24b334c8928ccea2530b0c1688d1aa24f0b2c69b5125858a2f12891c6310e8105ce0058172a243012488fc667048944762d5860aa2371eb47568608a233178429d51178cee19d42c251158cce1d02880d1011969444e36c86db01d143a68748608a223198c16e8244a21f176c82e510d8e9643e2885c7330bc241723fcc7f91cf944263988fad8ed23eb43d451078ec244167428608a20716644408ed10ec615940cf485d87ee2172880cc9b065e319287fc3b71b7d43f615882dea1f70ae432150f98b161cbc2f1905ca1ef233c78d49d78e661cc44eb4f3d9e7a3c6a87ac81d104d43ce5d18b5502562ff2878c4210a0e11a2877c5f507b9374e05083811ba543468688460a1db1f4436250eb8f8e2822874c8d51109439e1bd806f033505de2f886d9096905c60bb800f02e143963978760a1c71cbc3c750e18a36053a86fc00d0149437602280e4a1b702fc01250d9811a009286bc11909bd43563a583731e493d9e1bd8f66a1a7140426d50d18082388a867c3f30bad43363978e8ca0c31cc483050cb9d0a3682864c5db0c11431e39a86f88b07160c10050c584ba0092861c6631c5d43063a587608d37094415046958d2a1a6c32150bf9cd6068285ec7070f6d16d607985b5099942ee15e83a2826703cc09950b981e6079285bce9d0bc61e3a85ac84f101d42ce3308416a163145c6f950af885a1612856c0f3200521762f08dc910ba14da785c5371e161d72855c5e92153145c30d5065a0ca0792853c429022e378a852c6310e79428e34e851d08d1428623b84bca13f230484ec0ad0c15426e390873ca13303cc60250978db21b4c20b5095816a0392849c8810ec142463c087b6a11f15fc234508d830e0732845c42109ad42260448185038d421e2d98492a10b11bc43d50838b060722840c5d3097541fe07981e8a0fb107c75b45398bb6161c27783f70a7141ee20c8661097541e61009077821e045401250758a0211cc7f95049a0921e826dcc5011b7120563118814915b1c0c456507384a601aa838c09b038941be04d81cca0d7180c2bf857320d541b61908728a0d71edc0f985d6a0d315b42c081caa0cf19a4711488b90ca222a832c5630995418e2728eb68b6b16d40f2506186e61d8282fc0f3115d417679a853aa0b7011c20b50598e06135a82bc4c91df21e9a400ced11001415605a80e8a0a7373c29d5051831e41427e6c1671f9a413a828c3cf03f5413e2f181671e2941360c7875707a60d7a807c3f502ca1522222c5970e56153c1fa8445201e10fa825c563034141262e884bca08f147410f504584b21d64340504380820292820c75707a61eda81fc059014940f6052903b802e05b281cc865100540de0b38e90a06b3e4c2eb50338b26059c7f6503186e6067c817c5650ec140b6020803b09713d5625a80b51ea940ae02180e48fe71fcc0cd502988ea12d2813c5b70f51409615d83a2a0470dcc39981671e3d4086321901f88f21bd426b501d8d8a220c44d501b8ed21d2c3d3501983b2080280bc03d0149405600d816ca02700ec25b50118c621cea400c80110c6235a807c5630eb60682806c0150149402e3b990098e961ea2269c6b309a611f2803c3f71fe1401623b84b69de71d2c7795003883e132a800c04108293ffe2b882009ffb02d40764b7583222dd27fdc6bf0e313fe646f880503d53fde08684da9feb04340a94ff38e06136a7f8c5db0e5e36846e8cdd10a6d3fbe756860a90eb17543db485d90ba21d27f6c5db0e663f5229cc5391b9e3fae44386088b7316e446f4fe9831200927f3c74b1fcb1da43d44fe38ba6137a7f0c665082d3f7e78585368e8b11cc26b473f8e8a18a439f43118622366a7eec46f09953f6e2da84ca9fb319346cd4fd78bb61cbc7eac6091ba214ea7e9c18902c521c6438843e9fa30f3c7e54fcf8cb6105a7e6c7f303393f2e12883069f9309441b14e0f84ae383a7e3c0b901d93f163418e329f670fd4395854e9dd33ba40d04f81809a3d0633482449dd33b44444860e9dbf22143074ecf8b32183a75bc46f09913a9602584168013) (ReplayFast.packedGroup 6 0x3740124fbb8b3e05a47dd529b89c613bc5274fdf8b163f7a94cc29908a6013a94bc10504ba49ba94ac6270c5e1a7a949c18102c5420e2b79082a5230614035528f8a1e3fd2946c22f04560d82938c18724e20732945cd311a7614d46234f598ada3d62937c42500d5499604e926f24c94a2602c803b014d3c162c58f049243147430d47658a4e17843e640819242248c012407f80fe0004040475f8ebe15543b252878e06422a74ac74b0bca1cc474a514f9df2453a7efcfdf0ec94a160c3809b25070e040e64fc987a21d5c0c383811f913cd62ca85e107ee1ccc79a5169879645a293ec3ad24f94a063a583af1d2949fe3818dbca4fb1d2c2f0872f1d29442e2cc8167221549ee0c79279879e07fa93bc56d0c3547de286861b0ada15c426c85d303f138761388e1c9dff1d2c77f510f8b22443a748c7351d213f362c68fcc9ecf16647b350078b1e401a269c5bf09a53fb62c88fec9fab176c7ea51278d6247da6ffc3371bfd3fc616191268e3b161c7f845298a521c723c9c6650f2547160c191c4822311ec0884feb81723faa8a2c59922893df60c78f7ca09f16348274235844208d276ec1831db949262cd92489ea316747a852638ee60eb48044835871a20d4419880511b2498a8bfc4dd09b610a48bf4edd840a3b7271ec52b1c7949d6274841f0991134e06084d29e7f1d2c79f52739aae364419a8ceaa4e315bc1b0526f8c6618ac5b7869ea4db1ccc398894aa4d7236474e878aa4d3166c2f38eb8a4a71454929526787de18f4315859f0e7a3ae2928c7870bad069e0d3858496df1484929489396de49444498ccd04f62df2932c3ef07e21694233526383a649861d8925f8f5249762b281e6a4b7146c0bb4395872a175a92cc6010a5a0fc47b0c7571ec1495e3bd85d6a0ff0ec483f52558a0205de1f783f302ed494e1f783f1013a1694231525196de2e1466a826919ed493e0b38922a49b063c1b1524b86f2067a718c5071c6149262f385489faf09441e283628f27151420c478d8f1a16ac3c94ed98b223f5a591c5ab0b6e3b6258bcb2b162e2c8a923c3b71cc1106e02386610835491637e86f70c85490e2518e06a48309441b04a7994ee1cbc53c446b80ae47ba111c22308d548fe02e80a2a47b051c072523b845a0afc31c8024962f0b0c58b5239802203b291bcb4316560b4458b51c9808a472291ac2950e3148ce32e9231808a0902917c14504350aae35482aa95cb2b9458b82cf16552dc632c869e964f074c7cb4b138b2a2dc2588c65d05362b6601f824081630b140584ad7962e09ec56e4ad395b22b4c588827f15ad2b4e142827915a52b665938b1304f62b62916c45d014d43160d98218963b0acc8624b1b8db61e824c6c97907562632587cb0f164e2c441338b1a961f48b45878279163948b6136826516252cbe35282ac95ab2b5458d8ad704d22c4256acad504ca09bc5694ad595aa09ec5874b1f8d461b1258ccb2f16322c3c13e8b1e963309c41328b18965f2c44597826b163548ae128829ea453177c45952278bb622ca912c055241d488e05982aca44310ec347521b8bfe180c05a921aa43f386c701521d8d520ab290dc13923f54866336868ea42f0474073521580ae483a530ca6f14c229ce1d78a72a427015c12752119c360922907c671049d48363688642a41702d408d4fc180ae3f02904c67123dd481e306860f0b52154c26552058e9622ba901c5910c1d43262c390c89d63177475852018fb220a28ffc68f23fb21fc40c51fb80b2046a6ffc33319dd33866708d6704fa34b266bc2870502335a067c03307fa37fc06751f9805a366a8fbc66305b21f1437340b1816247c2018c0311b3547d6703841700820a9a8f9c4551c0d47c6354831521ea0ab270ec05723e1034618a8e1d01a147c633791ef862a384412751ed8c3a188436251eb909e1f728a3c3c1228d47a62d182111da9479e20f84e90995451e1049146a3cb046476151e3841e0faa8d1c03b0272468a37dc6fb084e135a8f0c5ed08e6140436a8dcd881a12d2088c1111b9940d62f89034a3bf116432d8041083104ce2738132a3bb163c2748608a3b7163c3074e278c8e389a8ecc8dd11be219405684c90aa618228ebc59f011e05ac0e351d597a2334c16a8d36a373010432d8459082d3fae16b804501d92dde2f785f11c452dc62778fea96df2dc413e827105122dba5b8cb71050609ac5bb4b71a3722dc28e9c00f01cd47466748beb059e34d28e7c03d015146fe8e791bf179a0b2c5e251bf859a46fa8e7cbed19d60b2468d51cd84d609c466951cb803e004c07651c98cc609027eac5871fa9471e3f78890a38b08140fd51c38cce08fa8e0cce717d20b3c69951bf85aa333a66cc2c3058e0b1466c8d4322222f5a8dec0bb205544168828762a37702540448024a37309dc66351b7803605d28dac0bb22ee03928d9c663047d46c60218174a35f164430551ad8b5218228d5c69d21e146a62ee8608a34f1e542eb51a5808e468e05a80e6a34302e4073519f845608a4151519d8092153a8cdc049009a15228ccc403225d067e2cc819ea32f07fc2e9858109bd465639191938cbe1cf28c8c59b0bce463675c918d1d79463e75e8eb902ba4636025816ca31717042e183a2a3130ac417051878a421a7423451858a42381a77fc7690ec23bfc3d351839f26))) (q (q (ReplayFast.packedGroup 6 0x4b0c2d68e82a05f155c817535d8e0e4dca89dc5652275424e9ae836d21264dc452f8f1114494dc61b6873127964e5c513535da1261ef49ae8a5b0b221774305889110864ef4512535d86da1794398935d272e0ea451185910c163a34444876711024e4c3b04e5d8a92397475e50878d82032c8439130a1273cac1eb90930c0a1f22849cf2b277e17943989281212629746f9859b0bce4d9c49089710a1629049b88a5285c70ac4171535d8e620db49ae83dd107e155c9c053bfa77e296c84985e70b360db43de936714be24844b792b9075e28fc9d989b314064f361e28381193d4e4e3a39360a1274f2452b873f21261cbc65a5093a126162c39993931449424e9df9092a7971d2c1d787691d45424e84993c98e7e1cc465a509394ae424c39793c78e7e32d2849c73321254f161e28cbea127296c84993c38f7a297a849c36d21254f063b393608e3b18149d4871ca77f0f5c30293b8a77b0eac6d353bb86ee0c3c1f04cc589ca3f7238ec6050e5e1c7466184830f9233143ab83c90e1642429dccf2b0f914cc63ab83c926614ede1fb93b6a6f311bc9bc53b78b16178429b53b5878a3f2a9d9c30f27631a3446a53af814246aa7dac7591f694e2e079846f27154eb616b9310a757371c0e553a98f921c3c9d3c757274b0f2484853a38cc2104a7efc72f1fbd4e860c3838103953d667ac84d6a1270ebc3a592bf07ba155c849883ea73f0e0483851318bca44c29cec5e50df14e6e1d78e94959b1cc43998acca73303c4956539786da074c1d593930aae3a0a9cac46f01e64de29c9c3ab03a60db46d38e83270220fa82fc74b20bd3c2e2c58f0aa7231d2c0e983b10ee64d2c80488d911b620cc440875d06560e329c7c36d1e214e3612882a29eff0b8416f86bf1efd4e2e0f5903926f14e261d193878d7611f29c2cddd0bad4e0e1d78fe6a6e30db42ca85e501e642b4431937127032204817537f85520e3a9bec6e921214dee397926aa6f3139c26550ad89e211bc8564e538b36394a282c5a1084214142314e4187e239029bbc74b1de94dd62cd91772679434628284210b4243446f653738eae0f443db480180e203cc20f88011ce94d1e1bc85990e960ebc9a34f779eee22e29b8c86110ce3a744038f190b6e07929b7c50b26db1c0c38c52a784a24a9a9b5c72b24d14da634e87189d33059c74c53678a4637ca9b2c22300aa20429b1c30907c5041e0838024a6c31c043db535f8e723af29aec5e525851b8639c86e10f414ad66f88eab2569484603f805524221f52083cb7504ae0214083842900d54c0e37f9302a6b718b431f873ca6b3011498250a58c4a42929abc3791d014d5666e8d41065a313a4ecc9d915423a0455b53538c5618f439e52518c7a18e41f99250a6a3162c82e534f89be1c3c26c534d830e0d8a8aec36306b61d4c19249bf813a45724abc9bf00e6255a833c04d20cd4d2e3a5877307623e229a4c04904854d1e3b088b71be23aac8138f969feb14247fa534580924c4a9a1c15d06494d063ac87531b494cfe7039268a67b166c7298fe124914cee35882be892b08a411682de892312442d48494a6733aac80453378ade15c41b04fcf88a63f3a99ac15d07414cce3318242a6631c1c84852f58ade15c41af528d8ae215bc1b0928d25e94cbe39087869e3f05ec78f532d84a60a8a995c6270c6e1cf2994c0f309954c9e02c80a2a4d71da4935532586e60dc44e0532386b60d8c0c58324a4d749ac7f353218ad6175a3bfc6011bf202e42eb877f057d4c7e12882fea63b1c8c96c531b8cbe19842a75319884a11a298bc06d02a54c5627291a8a627198c1225311817203a2987c10d02a14c3615b83a2a6171c2c18053098dfa1a02983c25905494c163338242a2131d2c88453038a1e136a980c65f0e754bfe3a592c4a5fb143c97dc7031fed4be62ff84211c79442e1b9910aa5ef0ac41804fdf8d1a17841fb8fdea5eb095c01252f38e061372978c0bf060d4bbe08b80249d0f1d2c74352ed86e21d82975c25106014ba62c885dd0e663742973cdcb0df14b5696a88c8a5cb03c493fc50724fd12fe2b784bea5c70ec480552e187760faa58ec307163a0c1296fc6c10196124a943c507250d4b762c8860b111222047689030a5b7017405344819d3a373c2f2858b0e5e14dc24087649ba313bc1fb8dd10c114b66333873ca5af0e741a18300a5ab3aac7f34e9f8d821e323c5c3731d3d1206240878aa5a7426c39e83210741458e3139162a5a30df471952cf84ba01aa130c2bd05760982966c5dd22dd4b2e1d8916c9da73db4769916ea59315bc2b88fd6a58f371c0e3435d86ba1d7a962c17b1e6d4b0e1ee8e83107a16dc7bbce9d1e313a7e88585651eed37b62d085051d3d23561d788d50aae37b2955d2ab19393ce679c83e2a5730ebc95c92b79be23aac95b52c1861a0f8a95fc3af1d0616dc7514e7f83a60eac73f52bda55e32c2843c5ab210d4aee1928364a5730de47504f778bc23dda46ac74b075e0f8473f883b0b6e235286cc5a10a0a108423084690082436295bc3af256b40242db8f96a5673234958c6191a654abe30c8d829b630eac0bd8b271b6239d2956cdf11d5607a42db9008a55718646a952a986ba1e2a953c70107a20c1a952c7310e662aca951cd711a360e246a452a187e214b42c2529fa536139451c529d81ae) (ReplayFast.packedGroup 6 0x1484538877f02a605541d481d1016a37040764d97845e08b41ce4cc19b42296255ec3791d0226745138ab98f720f22554c0f1263d22b61e489a925721ee4520477f82f62af238ec10d11590f261e4817314651bce0b281c487931c743bf91e91caa2aa4397853302e61bcc514873f07921a344fc809b273e059476c843b17310f2628d858b0e5e2ae450c8cc10e8e1d2c51a878107921edc37f870d145a13a46cb4cc1a1961d7255cc58b0e5e178c43988b9110e1d748ee8a2d08e604343a59303146921ce3b790b68de71c7428d877f23d239540b9891512222aa42c5872f0bc614cc04e85a5030e3c340e3873f06ce05947ad8f15221e1d1c6e78873146a22e4467875f0df21a0c50c84650f0241b420286f295531dfc5548173145d2ade36e82e89553061c8eb859f250a1c7428d85ed24ce14ac8f481731caa24444fc85df0e622aa451489991172230474e80ad0df2477450c8a2d155b17fc23991e10df637742eb91651c712aa62cf85ed0a5639dc201809d27ae05a423185791c8202ec23b8ed28e3b05cc38e8a2a951f04040a9471d8e3a1dfc2d187bd0bca2a3c0b98187250a2aa455b8aad14512ade04e8f0d038e0d9c0b28a2f20fe43e2557c41f09c610fa556ca2f13f228d41fb868d0e963c2a554ca8f02e64a923bfc1730efe269a547d3670e3b39546608aad02e628ac0c385df0b2205cc39f92a527a62c347d288870f92373c3ab871d0a4202742d28cc3038e3e9c27281651e2a2aba38eca8f27521c745548cc2951f2a448038a8e9567198432f8eb8955b1dfc0b98e55134e28ac2c893d3110a221c444885f1d3a22042cf85df0b221cc478d8a19250a27e4976907f0ac21d1c1e490910dd21bfc8318a2c8eff05cc757877f156e1ef4757817315721d2c75781730efe2adc5568ed50b362acc0bd902282df010c0b74fb190ce201c0f24aad9d5e05cc3bf8ab7155a148c6f9878b15653abe1b9877f1caa148c6f9817b02e63a445174e5582e628c2593c5031ca91dfe0b98a330c0a4ee42cc93d3110a37c40b98605032633042ef817b14322c9c0e988b30752079451a80f10eae4d842e085cd0baa1c0428d830502a203843bf4cc19982177c0b98a2b134e45bc4438e9d06e63c6c50c93a919421f24272878107921d5c85e8a2c998333041c2809f0e620d9c2ef859102e628ac4d3916f1d161e2c442888902ca28bc42f88810b3a3abc3af876114321a0c3a385610e963ec451a8a2d07924df4831507f8e9628d2379c75707921bca757c59d0bbe05cc4d3916f110e216c4428df102f6074c7e181e5146a03c49e78ff50b8205340a98a2d0a9203247574cc186ce1cc42ef81731456269c51484ef02f645bc3038887111201b474e88811e363a7c3af8a19141210e49d481551986330406e8fe08de71bcc8484f5b8b4a177c2c890f9227a441c0b283f509c23d6a83ec8db11021d7283dc09b02a926661b8899886bb1a341b8835c955313bc5545017881e12da74cc5e31d313b4e28a8403096d39660328e589d5f0fd42708dc89d17177c7694dad8b16439261ac5ad1d152b3e28d8154959b295c51f83f714912b2e88e9008958f41ec25b45198a3237ca561c5d5279d2b062f190c6957f146c25c4abd83ca0684078931695771fc473a4a9b881a153a15bc2b707492a0e0e9907e94e307ac4eec0f102a5275e05d847c93ab027c0aa49d3a2ee039a027c40b1b8e45dc8cd804e93a3138c83e49c984a21d5c1e88362933b16441d7874b02f64adc591888514e236b24cdc59127a5200670c84b882e720041eb81730f912666346875e92b3100c04e916682e726642f4899b10022664858873f10a625644eb89c925722b3c560899d0e66059c0388c3516da05cc80b499992b2275c1b688012126266456383af25723c444e98a9b13a21cfc5618733278927462d1909310022b1c1d785e712422aec9d993cd150525664eb8801159a17a4858873f12b2266e2d190a892b3214c8589145157e1cc41b68517198625640bd8e9113362af427589dd15952566429895913a213ac4ea89dd8e062a724ebc8011d5e49dc8f4938093931cfc1b6880113ba275c1d78f11197e0f144e4538193664ae452f52779d5e424c5244eafa6ce4f2255fc36d157d2b364009093158b0db49e58a4a957f0ebc8844aa18f9e483a54ec5e909fe49dc3a24a958b223abc9e94a858b46186a4ecce390bad20063de88011e562a7455f89d90b222a141b68a2503a64ef47408e83193a20fc4d98565070222043b1868d14052a164008a9d21261ccc3958a4914ae3aec51f49d986da424c1eb8aa113b22a540e993bd0b2a3a0c41f8565110232743b183810d1a2a1255fc8011e560eac5124a9d90023cac9cb8a249533190c3658475057a1af254ac72b158a2afc75d8acc94e316b430548018f7a424c39892c3272e0ea454c8f2b0eae2a541d493c107524d844008cb513171cfc2e885c1213610349ea480189c2146c280898b153a03cc40089c71f924e045384a959e56424c3de8731272e4b0c1d48a99152a4f069e08e8c952b0ea454a93610a264f1c9ebc5d10b823aec201909b27ab197c25a53d38bbe182a9e8c5df220d2a667958a991d1a1d5c9e051078b22441a9e7c70126e54efe41f88810ebd20060bd8800a72705ec7485381861e1fb2961c73106da0f7441f8881205e)) (q (ReplayFast.packedGroup 6 0x25660188a311572323c4ac8107013a16940c381c702ca3c341b38031160728bc51a8733221d25660188a2b07923d4408385ef1daa374c1219265013a16940188a3513f22444581895914312c0e3a585dd0b224b2c5819390991f00c45144c759c7240940124b038d0613948788a2c95530044010816c8fa702ec076410787921f4c2f88031134e16640bd8aa90bf61f0c36c8a310f7228d43a58fc314321dec0838bbd145d041e28d8915122246645148107145a13a420f91db1606159c44441078a56146c2ff84731b7212ec2eb840f01b2076c08347d380622ae451a874b1456269c2cc817b15520f243e98a31259a22244408ed104a20dcc86a8f6d03421d8c3b08a2f02ca01b4341872b0bde0a8c633cebd0a9e16747034c0181e23f2a5dec5db02ce1ccc96e4b6790660e3a565c6611c452aa601889bd070a2ae41e489a713f228d40bd87c30e9628c47368f25145228bc2908ca1155228ac73b8ebb02ca1cac78f49bd86e60dc44de4aa98b3205ec01883c90f8628c496684e5111228b476881a100da3fd2551c59f04a2276e1c09271053e271e0ae87fd809205d23c9c0e120b51dfe025879288670a9414f8699048900c61b6843300623c2c3fe4689916e2b2c460443d8cd21062219c3c90f8610cc55c8a231e222972219c0310ffa2ae404d877f0b2a4a141c0939f0b3e059466083af1f8a3da2018cab90ffa0f243e1877f138e00c452e92b9136100c621e843313b61a241e28251193e00c465c91db0e1e22149cc830693b710f42198595136a05ec8774433875e0ea43418595136a05ec5518885111237c442f8ed11cea01b4219843b251e276c52982b11552235a551c60f259a13842748a4b14a611cc97d49db84a20a8c9478a53083e13a48ed88851be2217c46b80f1263e05340a982bb008a146c076443d93b63dcc2ca89db1ed210f24edc3af195e10f664e8595053a4a3c4da8a53083e13a48ed9033111229644408855220617bc3af843d02ca3eca4e3cab907921f0c5b389db25723c444e349db95463a044ed4b67957238444ce8f11134900c66478263085e1e2408e8435087613bc65b8b6701220a4c14b909718ea319c65e82d10d9238744538c01101a04e40188bbc9c23289c74089b484930c5470882489e2b20e440c4eaf8a62175a539c3ab14e53a0e2a48fe11d7932ee38a81528ffb0f243fe8ab906da1f0c5008cbb137e281265dc3af0f722812652c3c51b851ff61e48ab90efe3a0c3e183770d1a165475787fd14ba1d2c46a8763061222dc5098eab078a0ac43d68c9f0dd24b5a3feceaf06ee1a342ca8789194a3da43fe8309142e0ac41e292d70e1a32ea757c7c3075e29741d783770d1a1e246528eaf192a1c5c3868c9309d213bc5298a4b08e63fda757c3af07520c2450b82b1195e1c3496b4e8387921f0c55c83770efe1a342ca8f151d0629749a58a228ffb1ff475783e09d07165434683771ed2289c0e98da71d0644ec41f4f698e963d743b185ab213d3d763a58f889e2b2ae4769c3ab075e289a653c049047932963468ca30e2e1c343888ca11916329c65284e909de0c2435186c7114621f437789dd875e26fe78a83dc91ff01d46d8477f8efe1f4e3e183c88eff1dfc4ee88ff1572374c04e85a51ebe059476983c914ba1d2c1d787d314aa162c3998f0520ba22dc2d5933892b314842d2809d030e071c2f78ed51f7614ac3bd89bf1ed602d40128e4100c6118c2348ad5080615146f08f5d26821e823e9c5ef1daa02747dd9265124e1f4c01281011ed123fe4ee89590efe2ae42d2809d030e374c78681c706ce059447f8cc1075e408a78ac5911e29408e3a58591078a2d9c7b480f1191e4ab445b88850ec6368414489fe998316446608a59110e176c399905291ff061c6e99265013a0f247a88fbb23ae090c3e983c51ed20404012822b045a23fc449870d06013d6e15882fe9dab16940b5804e93bb28f455c877f13ba026c041808f12b20f242c88919122e29044fd8e39075e3b5478ac83b10822b2e75580ad15953b567b88309078a370450549dd9572277476a4f0ba50a0e049644ed5947629041b68e898e963c924eec77f030e2ae44ac859f250a07341b38591148227ec3a583af13ba182c2d58ea293bb1d2c44488911102210c3b183e105120f145b349598efe3a244ac8a23157229747698f1092b31dfc7448ab912b2061c786836713ba176c2ee93971e221cac52c8ebb149527761d581d3118e4ef24acc591013a0db4513874b075e3c9451089dd0b5617748048a1d11b62564440917893bb0ebc2c8860b110a4ab429089dc9da70d9c0c38f0c9d5f21042d6909c9d130db455c8a1b1e22290254bc8c707b922b61d583af152d1dfe3bf83c90bd63794456477f8efe26c43bf8ab92572297255ec26f24491dfe55e877f115a2ae475783c506da3a22757c3af13693a2664f811d070a098c04f825116ce484463a4e5587b2323255ec77f134a2ae49c789b49187021c3e9c191252d1dfe4568ab90b220de44ce877f22de4b343078cc10bb216b452584e10b3a3aec73b84030e56059478f8f6d0fe21f4c6f888c30ebe1a0c2328461013e371c2c0838502da0574744477f8b220de44ce88891da23db43bf8a7182ce29623bfc59106f20f2455e88891da23db40b285ef0b3a15242058e7702f6068403688851be2) (q (ReplayFast.packedGroup 6 0x14342d8539f8cca416a9ccc6590e7944ee006913aa723056c0ef5385876e0faa2b3c1870acd4e062ed85dd1489159e1078566a27702fc89d51058b2244129bece190486197423351d58e624f426f2c20b1bc9471e8e381349947328c8ea53618c9610e403f91eb07f94d0699982e50479432646880ad21914ce601f93298cba090a98bc5310a5605d2981c63d00260c940ba908306bd44fe0c18205227d4b1e2cf816b258d4bee0c19142a443191c3379220a513192c11183fd1092204a842c1bd01453fde27692888ac742147fb44438aae158c22152f1a5e20afa0cbc5970ac6065c221404f8b3a013a977c26d1c054bb635c82bea5cf352c67783271ab54b761198c64a59b480c75692629d230dac74852b78b320de43b052978d621ab41d1528580ba0a3c05451f799a2337c1388cc8a3ab3184631828718d5421684291d5059e2fb2842c2d505a22f427fbcceb14fa4752651cff704fa09e46514ff7992a0a046454fb18cfa42ba220c85f1be21102786c5dd09e618326f7c5f70bba4212402c15b02d91d0e295852f0e851f362898407096a12dc388803b08c913162ac84c50f9916d63ab87b68b63042c8fb820b0b7e170c26c858103f116be3818ff68acf0dfc78641ed8b5e1ea446d88df0ace20142d881ec8b5f16dc2d78def03d9133627685b5110a3ec4266513388720ff27cbc2d926253b7e2c891329cff083c9424db18756074c2c88db11f2e39fc6f881311dbd4a3e1d792ac9f0f074c3b98f870c1d16d642f8df10b691336306860f0b521332944c5df0c1949de1d791ad89da3f6c44291aca3ef082c8fb44d38ba6134a812c1db204914de2c38536a0db1d4c836527182724a228dac52b236940c62cc9030831b06240c647f789c61fda27dc02f09f5499623a86bca4c3177c97393d2a4bb1c8c3a1524b83a63aac6f8877324c146b607984ed235a183c2d685a90aa607a481c9328899b155c2664fb18b5a1832266c0f31f621332908c4f523b546b6276860d1fb622128bcc7170e2212e28b3c5c50b09453636e85130975451621184609fab059c7ea513d89da03cc2c788a5083e221465e885f11ad44766f88eab0f561eb42db925c8beb0ebc41d88410bea3aac056911d0abd44ee172933305bd29f61698bc4930b26140388a7ca21f0fa46684a9ba23e2a6c122510385a227d2609cbab0256304a878c0ad27a5031e15d80c68fe31fc47688df1111243c287cc0ad100a43c68b785ad1f2d43be2c98e8a9fb7217c6f880f303d607a42b18fdaa1cb05ec0f550d38b264f4a867c65b0e311a262c88688a1531a5c85450cb808a4eb285ec70d060535862c88d6084c30f141289175053e0d6c15282ff0642197413050b78ae20d927b8c3091ee142c62ef8f1aa1531a44321509f88ee031a84ec52d219d39fe0bd83791cfd425e36e84baa12706c41524aa789da2a9a83fcd911a3e0b1c69d507b830e0e0492050658c5618f43a0506381124e8282ec5df1cf93f5e1c08fd6a0a71b6428984b4a06714bc3a05025863e4a4a811c08b1ba93fde08685031feb11cc26d4fc58dca1e827e1c17b2495372e6e587908a6f176c29b4ef586da3bd27d9c5130e313e261b9912c9ee71a742304f6d88e6434a55cc52b0bfe11cc28086fb15713ca62ff8f288b67217c6f885b70b6641927b5c40f0a913d8e23992869e3f17fc23985010df636e436a86cb127d3ba627a80711dd13c2e73b8e571d753bde73b8ebb02ca4532778c049053d044e08992ee9d5f097c1834e859092226a2dac0f30b6a158c2674e1188e613f48454d6186e63db265ec8031be2219444291ad099531a62ff86fb127d24e627685dd0c1222146f8885f12712ae68f0938492b3140423986fb0bfe108480f893f0daa10146dc493f8c863774778493988de110607990648793108438e40318062041c4ac83c923d228c21e4cc690882041c65e8b03085e0f244ac808f0be2146c36c88690972174420c86650f4111060838cbd01362c0c1e489590062061c22081b7157210bc28d86d910d205dc25c847308ee23342068635127224fc34f868d06e213a46b04ab981b2245448888cc88830f24018810712b22c0c65e809b0b3e01b42f88f1d1d8215241b3872b088231a4434c5f11ded11061fa8869157216543af8de9088121a623a84730b8a0fbc295841d083e24fc4344c69820e32f404d8c68997b256408391e9006232f45184cc18e6643247428998997b041c4ac8cbd0a3641ec06f80e1070210ce1288432997b256428d8c6902a921a60c3859f081a16143a9886898d30f244ac851b02ee2c0c2ca85f10062038406c80df0f7224444fc8a09047a28d43468233272228643bd8c69145a17fc2399165004a38e47574c6989d231a25b3cb6711b1323e12e9290960732f4083895923d200c41e48187191e02742d28f0d038e0d9c0b287b9160628c265ec031020e25641e485f10a361b640c391d70b3e323c04e84031f76118c25a847712223902650c577030a3baa55ac2470dd20c0a53bc4270b0925661e4803112b21f0c5184959806228ac01881070c0a25646508591079213bc2ee92e90c12222444087b9156a1d2c9658cb915223c2c53b4cb98d1a3d8a650c0311456177401881070c0a25641e4859f250a1ee451a874b09de32841b889f899431644304888911021d8c55cc68d13f1) (ReplayFast.packedGroup 6 0x5ca490ca0910a62a2c49085eb0bce2a1c50a4a8d8f7a285a490c5a312412a2e76589e095130db48944a87941a281c93e8a1094cb29943de8a8c94cb1f1c50489c30b461f0c545817314ca42ac5448e9507520eb473d8a8693871ef49f08a8d27c2270c3e38a0906f23c4454387c302e63a9c532543f8e0e509aa1ac11922d14f862d087c714121f0c28e87bd1be6186c4d18a15142e0de42cc8a1102e63eb44f083a90b7547fe43c886f276d47f68cd911ea2ab14c48aa513381be4f820e7c1cf074d3aa67548304a07b00f481e508b816a3662837c20f20dd3d0604d821a9ca333ec13e8cf28fef0fdc3fb4ab9809610520ddc5ed157106a60dd81a90b0938fe00f802303be427271ac5072115322632c873b117718c434f440b8b3a3ae475e840b117532168e1919d0479320e2528fce98ff011c7284c7d8cb6416a62fc199005601f2615c3510b090936337824c909f19b4427424d8d1e47f4126407980a600bc328843727be049c03c4bfb8582513a5e0c16d16c3167c75c41af835e0b1c646484fa3fe088a327c045087b0b0411e41af9c6a31fc63e8c830ca210f40d78c5f0d7e0b04a24864f052e0a645b09435190a213c5e08bfb2899193e6448651085e08f411f8049007e19746158b61190a00dc4238e1b0c9d2fee44d8c2b008a2fea71ac1af18be1afc16094351782011488f8c891c5e1974a1f4037806e38fa63ec1af18be31be02682c11e812fee4248bfa8c9f0cc463e8343044631ba21ec1af18be1afc16094351782011411e82c1035e317c35f94351782011488f8c890c9e512c5b0843d1b3a19743348c8519062fec426889f289a51125fdc02f08720ffc899853308fe05d400d8e70887b0b040d78c5f0d7e50d45e0804528962d84615884f1906381c21e84af1535213e0158263058206bc62f86bf286a2f04022911f1912193c71a884d109e227c3ee944d18fe06645fd8439190a513e32e8e2ea89b098c146829918de321433784390d1d38d601582c1035e317c35f94351782011488f8c890c9e38fc21c8e351909512e0d78c5f058200fc5888c85223e322463d8297288931ee16082cb807e08f20d7c2d1059631ea02dc05b035e028a5fdc07d00fe014c08e909517f5512616086671c5e50d45e05447808242caa22c75b18fd510ea1c9441a88232325dbc73112dd2ed6a218bb705862ed2a21c2cf058a317aa20cbbb058a3202a1fc75b190950f631b86e6a87725ac0658a44a8730b040755437885e0292a1ad43505a60b3463d5435990e0b1464b4bc197722f041638bb6a86708440184fb184ba3ec2a18c20b284950be83b88bca85b37ec2a6542b84065092a14c3cf0b753f5e0c38fd68fff0ebc88e455f91b21ffc3b9855f1d354676026919ca84f3df42ea9040a84b042493d5019843e086c0c19018a8473fa42c243df875e0f7a267c41f09d6133a96fc46f25bd508627692cca83f162c7d6c72f0e963eb2a0ec2b122b604ec18241078432041aa0dc20928213ade77c8eb6a833042408191771b8e05323c8c20907d511162458790809f0594027417982f23b320cec4eb2005065e2228165033606743ad8196a82f17bc2eb541583b2060c10181faa827060c1e5901890bb1654397885c9a7b0fdc69e5411821245a2824c5f10dca4122a07c4a5234950363339348a81708bc115835aa267192c89953c78ce21aa49e347ad8e961eb2a04c3770d1a1d2c88254078bda100c25a535187aa04643db85d10baa137c2c082009f1b0db43a5873326a13c0e2f1872f1e050f7e3b483df2011182e7c6860aa80b37e435880ef057d40c63989030a80714bc19254019bd23d5a536c7310e6629b29ffcbb9023e2d8a03cc84f0fba01e27b0c6011ec1275e4eb85d68593318463d82c917714ff6399896aa7f7113402f842ca7f308ac11683029943060465051298e963c127f8cd271a6606f40968b82999f333c8948ff11a11333e6698ceb058e333a0fcc1d703f141f63a5907d25c54fd69fa8c4ea7ef4fdc195833519b54fde66e832f1a814fd67d18d5aa7e7009471c930c8deb1bd484543cd84060f329f8c1c1035a16122b0c85f1d563adc2b087a6a7df0fa464648358ee6074c1d88834a04f07648134ef38b223bca925c769075e1d2c1b68ea2a04f0f2c6e04fef81e249ea463c5911fde498a2fac83b0bea231c7558555204d3e1e7c3924b1109160e2c187b6a7db15dc29885cb040212d425d804720ed4fae1bc8f10a7d30f2c10053e78daa190a9f2cdc71d054f8e2f38dc726794c6e06d80e300493b6e0c78e549bdf13948d48def110939560fd8edb0401273e6548e55193922861db82be903f207c4504997a636153c75e84b10b3a416a4c2cc2f196a0cdc64e495792ae261403a806f132d255e4ab89cea7c3196c20c52238d4a488a9efc483086e0ff29eec4c309ed4f6e654838919014f6636e84b8a7af11649d94ab181ca02dc0fc4aab955613ac55853d5802a003405353d198ca32341328c729a97352c61b8cef0662336a6a5cd4b18960cbc62d4d4b86720cb46a553cd82462ee29e5c3511cc920860598e5b01f21fac41053c99032208c9e3c24f000a0ab29e2d1a52346118a9e0c18f0b6a175410053bd87aa1c1c9dcc11922f94ece32d869ea75b169472080250116118a89cc3c122711fce0ea81f88b63059c3f9904e8a1b))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc0098023003e006449184e109d22464897890106f63a2c0d0816500da39dc232894981021a0c397875e924723c4479892f11ea24ac0bb8943126e2524395872f12463aec4a38918929323c447988f5125605dc4a188ef126e251c48c863d0c56252439e8eba9293004c011801f00323f540404947925e266c4448ed111de177c3fa890106fa4b244a6924f1ac1250e47888f3125e23d449585df123e004c011801f003251cc040872f11fa494c107891909d2477476c888902ca22041bf90711332240247ec8f1125e006400f802300260204397892b02ee247c473899b01e613b444285b31d1923d63e388f391e624521efc30d07bd23ce4788177125e23cc925893491e723cc3de892a91e723c449b81770b22245449793d3110a3aac9c18f2b126923c647887c5122923c63e181770f7224ac49a88ed875e215e1b689be82ef05dc48688ed11fa076447a88571d4e082c478859b129923c648f94651ee6004c00c80a50c7a18ac39d861911e223cc4b589471286139c77648f3923a23cc48c48f591fa24dc76488ed925623f40bb88ed11ea3b7448648f582ee24344a48ea707720fbc009802311ea063c7619353129a05b42b7854f07d23d2c8c5494d87de004c011816d26a615324a4c8ef177a248a4a2c16d0a9d23b647688fc9273060c8a048ed91da24de0bb890c91db181479588ed0f9223d62f78e9891db3cac49a874b0026008c00f8019122a02041b68f2491d725144a148a58f7e4ea242bc5fd07e614b42f592568f7702746ea476580da1a0c7a345f3a3b61ffc44245558bba11bc8ec85610f4e22142aa86088b0f40648b444898a6a3162220c5270b0e37ba0bbc8f5125605dc22085df0ec911062208177123e122447384ed0be61d963e2892e8be723bc2f98fbe8913509447e88b30f7e24d2220c177123e11045b784890b22246427487bf126a1d2c3b292cb25f623f23b2c5dd0bbe247492d892e8be7221c74e90b0891323d44954441888223d4244894902ee0e1c01185f3030608141e0837f0f8a51cc98145f391ea12244758177123e24dc07987bf240a2532244c177123e239c24487bf11fa417c49a4489923e239c276817710ae47142e187c524ce248c864892e888323d448f84410b4a12240e9892b0b221774459893924b223b2244c8f51256122422085a50026007c48f846f02ee17dc1f780230c5600642c89315110e23f43018183254217cc75a85c303a21d940408dd71d710f0e1e191c48be71dcc3b789350f7624ba244c177040a23f2220c47f11ea05dc48f801f003214942f9820528c6046c47e8013003e11fc073846f07de239c27380f308822eac613888509122464452892a8be711fc47a8525123e0fbc00f80191b2a17cc0f0811b11ee23ac47484e51dc917ce6ca88f502ee247c3e287bf129e14cc23f85f30b16149c1c3852d11fa180c92881d11bde24aa6cac47f11ea14940bb89231b2a1f1493385c31d6a23f26cac91f003e00640f0811b11ce23de273909891eb1f1c0bb48f387de138c1fb8d950e5e24ba478c3ef11e623c447b88f509c61cbc1fb8d94928b1cbc4a24b0385324d2242bc3c102ef05dc48a8857123d1e3e397878e90af3d847d688570b3a18140098023003e006404085db213a231c46889350f72431c49748578c0a10bc477837910ae1d5c8e3821911fa36c458188e690af16441f783f1126a50841d68f690a42215a7b9c3ef00260fc400c85a11ee61474a374fad87de004c1f88019125623bc2d08f730a3a0de423180a31d0223f46f285e926d53d8629683f10b4a2dbc7b09421125624d43e19465125e3eb448e542191ce508449a514184064502a30c85b1b9105de48a9477123205dca32936b923a1ef49b541778f7a05dc9b5c9351f5a1f0c4974fada4c6236474e83ef0026008c00f801924fa179473e936b010105de08e85fd070e004c2968023003e0064a3088ef0b2e247449a85e902ee0de41d69251125e3eb40ef946b010151961f7801307e6007ca3254779232247c48a892b09d24b3449a91350f7224baa3ac3d502120c129ecc51b01c24f62a39c5ed24cd51c62cf85ef0a9151be0518462a8db144c36e9406a8d7082c28c54698a46082c6f95467a492448493453c18c0a08627ccc3d327811e3e3c78e9d1f311cb63968e26a8cb17a428b84b528ca12da7b9c3ef07e2168428e8f72a8cb1b7407253f79d3a3c6a6e8c5871ba14b9e9fb92e6a8c7074c47e5461923a47a4473494f8ee61dbc4a7509d815a36844954e998ef642722c6c58d1d3105de28b817690e736b439788731171517e2cf8548a13b180c0ec909ca8bb179c933533985364ce2a12c2092849471e301818f25413e562e685c70b091bc62c78f948ddf471c30446218dde1884378503786e640daa2dc5ef1d7138ee0a480ea8c931b5c71d40378c9210e401b525d8cce4972a2cc2972609515e25280e6a193177c86490c6a8ab04845a54f7b883e0fdc2378aaf1ef6132a756c77320123ab48d75453a7a615547f2545196e609bc665544f88d211942038e40a89b1f0c50a544b823241d2a24c31f0741099e1338d2aa57f05ec95f4fc382ca3f0aa22c5d309694f861e9818f158639529dcc7531d970c841af4a8b8d1a3b9c65c4a878b46081c8554a65823249ea4e1c3cf277124863e38a6513862a344908a090f86) (ReplayFast.packedGroup 6 0x44d48644a6d8c86097c99143db9e7229b41d485d507b53ce61eb8a6d0f7a08626dac731216d2a7e2cd8e5c94db1d5c1d483890eea1e043be87670b8229b46da8a9f0e623a0439f90b706ce0e0479c90c793da081c746ce8d14a93ce63c087670bc643348638f3921931ef44f74f39840e080c511896d1e360c3c79c50c793be081c50050b786da356a85ac30f1e912a7e1c4873107561e043be83a90eae29b46da83890eea1d9c2e08e81153e43343de8a22953f1e043b38e8d0f7a2a7a6dac187268606cc1af4a6d871233ec53685d51efa1e044f14a6d8baa3df43ba87810efa17041d58db526863a0439f8a6d19693a062cf8e5c9b6b0eac2ea8f7d030e1d5c1d487750efa17041af83650702061c64d93db1b6a32d439f93530e7a4b6432c865f0b3e3974963816918ca32bc6588c8d05da0bbc58e827d220536d63958a6d2202167c70c8eb89a8b1cc46ad4d2f80924ca267ec7b31a9d2e3632f8334906308e416f82e10dc6039a1edc3d710610e263ab87750f0228941eb877d0baa0f441c4932306ce0f6c5018fc913663a044f888318f7a3b6a1edc75707a21df43c0838926460d9c3ba8a250baa1d9c5c6896f061e0f6c4f8818f03f608041b281151b6a4d0c0078cf5188e20c47c38f73170609dc69a48318efa1dd466991cd067234d49cc8d3a87b70f5c0f083ab03a60f6c654883b042a20c40c3838d06360d925c6ca2518aa27c41d58b8c98ab063c0848200971b33f4697826504e209bc6718d6f171a00fc7b9438987a21dd43c08a2507ae17541288a0306d242d41a78343071227c41d58d45216e0e1401881b318aa0cc49cb50b78eea1e0451285d507a2094485a834f06860e244f883ab140625bc1878d2e8713280c100810905da25bc1878d2f1a460e2468450b584a2280c6a783ab13e2063c10081091a4e4276187896ea10b14c4a01506f879641e2836c1f70286086a830c1210629417e090846aa0bb1944351848b0d89414e116852f0a5a1ac43318642a03309c47e04fe38aea15dc17782f306c53f56150826713e92b2e29585730ad22b2c9d1804108d13efe0fb82189f5b0a1c1894f87807e0a5c8424f759c362af27b9c29926513dae29585730ad2119c23484a520cd1ff629585310ff93da60208aca9ec31934135866f0d1d3bb621c8eec9c1314bc2958e089e97014c092807a9e8f2bbc0cc8ada89ef15a4990439f87fa0e7c27b484b824e120c4254f138ce2485477ccf150dd9390e02b84c3132b485440b87eb01f1260621b848513021a744ca42cd9a6e2f441668d089bff16fc26b4c5b8bfe15cc26885d697c722047688f7497bf2f845ef8be2866b4fd46ff8c37066a316a5efc48317bd382632c8740872f1f3c45342ad8d52489470482ac872b0e5c1ca486b805204b403d484b9bde10dc425886b27b932463a98e42976b324c6488c9518c22ee42428435129d0b265da82c88beb1cbc9db455d875e17d2262c55d09893bb601792889dd300bc9b04ee5816a44ea76cc3ab1f0d3a7e2c88f689d33165c774494f8072253a480c5e512013a2e0f093c09ca3166c9f14def8ca24f7a53ec2d114f937462ee8dd0880319542004dd7858e488a6d9c13d281d1bd623c86f49b2b00fc9424d618e3e4e6267dc78902e5134e2e584d299ef00fca2c4cf385ba4722062c0c5270d333692a817693b7276c0b84b1da7f22c72664c3c525ad331e14e9298953717b454d4cb98b2a32e2613c59920c1301e302929e956f038455b4c038be2414a5d9c09f230d2ebe0428f12937b0db44de4bad8bce4dd2200c0390801133e3d38ef9099d2eae12e929c9717097c1b14b858306475c0814b7d807642525bcc78320d92dbe01d80b9247929a68e1942c929f195485a82349293194c6cd49478bda3daa139c273128e36cc143828516f9251e1398b7919e60a2467d427384e6251c13782711715251e1398b8104ee34aa139c26d04ea09cc5c24267928e099c8fb826d04ea33524a3c9471ca209e41408cf6928f332466382871999099e132826b04cd250e30185d70aee07ea49bc56f216d248e116800d003e02fc6ec491f847e08f4313800d057d24665d78bb306562eb2480c4e725bd23f60c7915c91ef18f419248f5885e10b2479ca6b0e5e29a23d7c70726a1160e1ea870702324d443d7858291e31c1c0c183d502324d44100857f1fc523be056921091cf05d4012818511991bce397905c8c0f0dfc0c3859f20dd05de47981770f8e24aa2fbc58b0a4e17dc20f91fe82ef164448f88f311ea247498a888510be24dc0bb860711de0dfc3798919215a239c10793848de723cc478892f11ea247430388ef123e1cc41bf8591262a221c6e78605126e004c011801f003223dc04088fd2232083c04e86f291ef24bc3988591262a221c74e92670b82170c74f90ff1209181e2c8891f11e623d448e88f1125e4c54444888109ca179449b817707de004c01183f1003e00640c9817b11ee248c48c8521225e24041bd860700da118c232859d1291248e0c9894691ef181447a891d02ee078448f83ef0026007c00c811b11ce085c07380f311ee2e8c601848b0e2a301a47ac8f1125e05dc0f0891f003e006447a892b0bbe250c477817b1246046c473821701e613b489e8c050a262462491c8f1125e23d449581771286266c4448ed1110223bc0bd8591123e)) (q (ReplayFast.packedGroup 6 0x4546272915111161832a4ec04d08c9136626c81769b3f3e046cf546f845608b417f4f7b8b12138c7bd53d9a7b2214ca3750978bd2425a2c6c7690b19526e0bb9174a9331c0c9064b1b8b86175458d53af8b4a4ebaa4bc6db22b53d067a093a0a8c71b74a3150d7a4720fcc86b817683f7063c0fd520d89fe1d126dfc1d9079636fa76dc11928251fe61e78eda856f06445ba8e39056d14ee3fc853a9fbb107c271885f1fb91b8e371920ca92b17a427f8faea82f224ca0b549381320a8a926c75707a649321eac3d5287e457c0bb8dd8a9230a44a47c3d5060d31c66388c9504ee2d8aa46c49b0952175aa45c2e128060b92a44c2e126b20b92593c10b164d425e28b9096a90f1b7438c54858c321c628a7d14f2035520e128838101360a92a32c1e1042a33ea23cc4790d793a363e28a570f7e29643b487c70e623a328d0d4651b7540e68d082e0950742b481c8a82a90313c45c8419f9da2067aa3fc5d10ba60e8287fc5d10ba643faa3ecd5705a233728f1c3bb23c507fe8af907703fd51ee17a814ea8f333f49e7484d831e21327c2d2230ac5088611093ce9de3146c7c2426184a24b243f0809b063e098477893a0818f036423b81dd0202031a9f3c6cb27cd44ce1b683e290d31b642f8851b10d244cc25a5477a7b2386455b44df89be05da9b4c51326d151be7028ab6a6c70dd49b154659e620b82a31c0e122b53de606c8f78a8b31294174542d8782040a794c5e91e5100860108011036605b271bc22d045e38daa10cc0906722fe2a0bd12505be27d2a07c03f2665500e0229328a7f308bc1148d4a939327244d353f589de476a92bd25722e6054a9edc3cb27b54f8e2438bdea7bf042c28793dd879e4f6e381917c988b311469683311a41182e2c9860aa78333bc69d82cf17e14ede2cf81b727c94e8e2cf935f8a5645dc3e95071a6be339a45dc62911750e0e107838320e13f061388fc0a733002c00a80eca2b3015433791589f8338b47e053878ada15bc340525787e6495a9bac2c51a314dae91c8300a6c31fac415461d8c3a187c376535f9a2e0b0c699535198ca4cfe64082c319194c8e1f883f309ae05da990c29924654c0e6938bdd05a6355a97dc3f107e605dc2879058a4a302e492852df81720afa96bc22d24714b2e66e8d110586349a92bc3f124ae05da95dce2d04954a8634490c0a4731c0c0bb9244a0cb1b6c8c44bd5803a48e25e5cd3b17e20b1468f4b538cce090c1488f73045241948b18f3116ea32441b04b4d969a09c41378b52969b2d341448bca978f2d3c5e3827717a94a7e6938c470652348a5e6c5d10df63e4a166c2cd179a4a7c1628beca53f346c5e6c2d3058e2f3294cc01b001e03b2944c52b282d496e31f875324b60092942c32306c9496e1918728a4b318c43ac92baa4af143c26c41b9802200840ba41a783724c5c0d35255802e002c0ba5253817248ea6ecd0771bb1420e12888fc9a17167c6854c97830e1f84128915d06c605748414c879c364892636c1af190e31b464b5251807603b2643c1af190d31b61618c6c956300ec5be8ab09a1f11cc37d4d0b8bde3e048fe945a988317bc2a74c3d858a310c624832b188930ee61d8c3d1a260cc46854c3b987631041948d0e98770cdc1958c3a9cbf1f840248e5ea49f47f475c522384a2488a91ec16103bd488e14f9223028a00ec7345223853e0bfc0a28b7c9c9b003c0b08e4c9f7b1ddc7de92eca3ff445c34f51f78cfa445c13351dd8036003c07251b7801a46da592c2d316494766313862923a73ef415f51c98cce38ba8e3c2911dc544de09881251825404631290108eab338c40291368e0b1c143aa93a4a38b01bc4d451bb8bd22a123bec77d0e3e1eda8b4c01b23a534ae8c38d2b1dae395c8b44d2b9a56461e64e8c9b064e0cac1948cb518ca50346175169993a31941998c2ea0471dec7e2c5f11f8934ae69589851bfa003c9824d2b80924d0c314824299bf06148114cd599be09fc1428cd499bf34ac13d8cde9f2311cc7c85141870646ec0e24f9b8bc61da41bc874b1f3544f605d8e708dbf1b7c25e513b8bde4d7a54bc1d307562a5a88cc18f079e41e2881d2691d4a394a825c59710aa3b44825843e96ab440c094813116a9440e5b1812717f943d66498b6902562efa33fc0770cfe4892866c64d0506366a863c277218d43262f884baa18f00a49b250b7869616126ebc2c7024a375c87a83149b9b17442e08dcc903f19bc40f503b866a4d0c9735015a7b6326a7bec22b045a0c0279cc00b20753cbe36e80e1097535d612c836299c7003480a4a93a5b24cfa3d8cce325cd08863d882210f021d9c3df8f2f0f7a2a4a67ec7bf19f935ce89a89b099fb08843d8878114321ef489a8a3099c706cc6a54c5386fa1a6a4e4c167145d21361be89c88f631dd411087bf14651c1e1b981670e66314a200c707099a29421edc65b0cb23ae20cfc373033d0e2600780a684433ce41ed83890eea1df43b385c106da4b0c39883dd107a3a7478c85e319fa08840d981c11cba431a110c77507ae0e241ed836d19fa1d9c1ee883d1d3a3c642f285e30e621e3441f88810f621df41c2826307a21cc41b6875f0c8e35d46b9873d25b21a8c336866519c635ac11083ed0802211c4268623113e1d2434785951de93ce61ed87b319510f6e1c485d507b63df43c08cfb13c6) (q (ReplayFast.packedGroup 6 0x420253fc183040107f610f81fc94f73d1c59a497f887629fc53d84ed12fd336e66d8d7908762e3a66dc435086e2e4a625cc4b19b60ca461b4c4b864e0ccc62542d59b06339c16a8be884d309a45c150c3a1862f42a82c1271821427684e8a32a9ff5414a7f50ed845243b2a85cd4719ce0cb462b550982f63a42a11c6032845541e7f48200aa0b04c40958be8982b0d943a992388e4b1c943c34bf9981230541968bf8a9c353845c8812916b153cea798bfea47f00fc91f550396ea0d82712c7890d850356022804d0979034e069800301a9018608d80611c495406014807aa8e34454a388384a9ff2d440978b90a9fb53f45a8812116b153f6092812b175153ee35194b080c3018408d54f9826232b210ec1f7043953de5a28b390a6a2bba9e3c81b278d53d67098abca9e704945b254f1a9e22e4c1428d54a9e30a241438b88a9df0b446c4405b80ba00ec0a3805aa9db53b45b9828919d153b613e827b17255146a28827b04ca2deaa75cc6505a232c2a74c66d0ce2340aa73c1bd1961203e4078234a9cb10bc20b445b8872116aa71c42f086e31f46bd54e18262049460f4ef98ce23be491254df845a377497654dd829232c26fbcdf710d50ff622c84b881f3014c09380f8849f19bc34788991136386c424824f00020ff2742c4351d0a0ff2a6dc2c1262547b60908e1ca1db199c91c4fdb80b23f6a70fc6a521da4f2258fc12908d60c5470f91ec929309941688653163e228c4538e1b101a483c00089489d0b3a1490c51578522500a125ce1b04953d860de821e9b3719343378f611132226c70d880b049e00046cd445b805e192c7a591572431016e02d80a7089a116c615522d8076051c91651718cde1a3c43f93c890d7049418a47e380521f8c3ed886b0199033e0578123019d3f6e0a080a690d7001443540cf886a121432580ce9d43198482d4e7392ba268403889fa9c1b10bc2924a73813e44bc34e917094cf14d44ab4a639c3638324e6c64b2431271601d93269383139c7ed8ea09377507c50149b9a83e29224dbc9c100e229fa4bece730bad25e67698a19076228d24bac3ad12e922b6456897d136e0eb4531897900de26e24dbca67137625d24bec97d136d22b64e28a73115a0ebc03a89b8938b25f44e683b113891ae635c87868f1f1d2c3b4878e9247248c99d54d9a2d612e425a85cb237950b6104942ca9af0b046dd87a125da333a99ac16d100a4cd2a6ac1af1961534e23a8df9114251faa68cc8d17760b3c632500d807640340724acf808600f456754cfa2be420aa66c2cb047a01240e24791877a1e42a1ec6292879532e2cf8e8ca99308cc1858c60a3fb167c7c091fd16c12e2e3ac8b8aa96f33ac1938d48886706c42195407a7fe501a770c20503063b82986d31d231d29d62cf8a74a48b38e40128ddd261929d6a5b8ebc931f14ac922497d94ea25f403a898e94eb01c40378a74a97b3774a5e540182b24632446c753064222328cbd40113314086283902125f13a062cf81871d023af43a9872306bd420e1e0837d210507fe1e781830b7607fa89cc3c1227204648cb54c797ba349c1678cdc9aeb1d646ba4deb808e12d20cfc37907ba37ac41f8565033d39560c481d51ca937061e282b1229637041908da529123e3a7a0c3810b3e3d0478e426187020f1413054a7963637028dac6db294e1b6c6dd50c39706047c608506f83b241ba859d0d7285d3ece36e8fb29e2b19c41278f150dd522568e1823d0b3e367a41bc2c105860b1463290c317751db63ad8d348ed703ac2f691b48e9b42cc17443b38eda1dac1d9874d0ebe1e3441b86471129424e0d99092a98b146c36c8718a987143c9ed5133861a44caa42d4852155530612a936aa95f4bdc9b5870d04720a827a7cf4f0ec107fe963818303fd200ea57880283ff0f3c0ff54bf875e3d72a5ed0fb07454ade341806d271937ae1ee8deb256d394681e8e50937701c403989ba9803300480154a1875a3a525c2c203170915562728554a8af011ca2b46ed8ce21bb28bfd32322fd380606c8e00a247189489153db82324f6a7dec39b1f791b7e2f886de909700bc425545582764252534cca714d1488613b9220a1af0fc486b50cd805a43325bec13916f931561e78c548e8719643a14def805e37ba517ce8d145d4ffe2cf94a09907011c64146f58a0e1bd2269c5c509a5065e2ca8196a7db16f49f64c759b2e31d20f6c5f903d9213e13b884e994315f4650455f8762157a42ec4e310b943ce87993ff024a5152a5dc5e70b360ba417080b913a552e63ac90209c83390423454858dba5212a5bc7231d01491605d89d2953348e47578ea8939737749228a989373272c1d589b8a96b19f49b554b3879645f2810c57f0ea64082a58c4c31e2507760ee8477127d52be4329002a95b3e04a335419821251bca0c536784224d9a3d7c7570f5d45f608c87030a1645f2812c169204952ae0b58187079e07fc0c1816b02d206cca17825d22b952a636c94078a2651d4a034e018a36380253bc5ff0eb229daa3ac4771cee100c28981692759400e2379002a1af18ac31e90d6a14f1c04a3a44df87e20fcc26f41cf9bba073c3214f29a14e38e479454a785625222a52c1770a1e4c8a754d2391d513cbe28d8f2ea947097c324500389c6400aa50c16b128d1b8e2f692650dc647f2a4fc85f2005) (ReplayFast.packedGroup 6 0x1e4a6dfc4a328b126ee4dd8a048f2736fc3c98edd0f7e296c52e82b11c6e26c26dfc7930f7e0df477b8f670e9607648a3896f1dba26cc6df8767056243fc76191e519922ef40788a510dd23a348a884cf149251b451f4f6786ce44b277bc1d9228e3b744da8a5f140a25c44cd888911023b447b38565184d39b63a58c269b5b1d2c3b48dac8f271efc158879306fe26c452e8a5b1c6f0d9c2cc8cc90dd243ba3c9c7bf06fa1e4c5028a0306fe3e244d0479386fe0edc158839d0f7e0d9c3c98a5f13e226cc3a5817b1cda28fc6648343068a0d1c37482ff21aa03c474692f91dee29448a88a489b5b1cbc9548dac8f270dfc1db82b1073a1efc1be836719920c7c1a183210dd20bfc3c993f313e51e4e1db8e370f264fce2c890ef8e623bfa3c9c5df126a26d487793f302ca29c411d873d0f254fce4da93f312e151be01e933496d7264413e827b16d508ee0829175253a08ec87e53f380de1fea15bcd97047208dc98e94f121360adc1af4f9f854e1a6415ccd970e2e1c3438886932646190ca5e8ddd05723e7a3c9c2b12316153c70c8792a313365c9f947fb8b2605ec3fd916e8f27153c75e90fd231219842ce8792a8cb395c6fe838903954506a399141280d50be96b8718a47f0b4c6994389802e0e228a0d35b1d75262e2d284d90a2617b42018ebb247e12dc4c5946d0ed540e681c82e887830f046ec48f7a28223dc97a4df58472190a157c6a51bea0aba1dccec3022a063c1dc8dbf05624bdc2e08783073a097c128831f0c9250bca44919d05c1506667e870120814fb60a584608e9b381c3a6514382ca3102377c4f30ddd44c610483c1228650648a34dcb8bbe372a4c4c59f226125d64ba8988a7b309bca7a4e1384e2384a92dc47729a5016e149805a9b3709ac6cd523f87e64f6226ccccd24b5063626c818ca30313648c0445b8512116a86bc64724314176169905c9d530a3c91f49c582722712750c4b11d41190632090d68dc718bc3714755a62e1d52473c8e702d92a66a378a989c9b51bc75441dd803a077258ec01b1c99260609689808a5b14b49f644df89be2c729ecd3ff28e9496e9ff94a8a2b309dc8ac4c978702325a0d3c03d034d45462ee9150a17714649ec507787ae51925e3c63d24b52d365a68bc69de3435c7784a9f8bce2a7a7d7c11902ee41da3c2c78521753d56892933b0ac53716a1589b089fb11cc27e8dc51eaa3ebaaa8d04b1111553e2748a1e8abb0ebc2ae554d92de27c41d8874b116646b445785dd14a203c4aa5d0751491552612f93e6aa8f1b74070851b1e8d44e638191389d170f5c745554581e21ba49da89f4aa8712bc63f525fa4721c622d5c2fd0e31157641d855d1be23aac2d685ab24bd54de4d992ff13e150662e1857128313a2e7458cfa8ddf177406586eea7cb28c467d89ee820f07840834dcb9b96266a5fac6c117e940de39990369fbb3f7442c4d93a7ca39cc03989a88fef0f141d345898b121fda5cdcb9b2002364a9f2c19300de39ca9c9c7690ee628929c5c83f25813f9620f90ad271621942b288dd1fc944c60d893e4a17f162c77a501394b23c44510478f8f1e4b02749c5e51de9378e2cc8ef49a7f074c50c45b186e616c264ac76918c33a4c80d4873a086404a02fc05f1bc521162f195368393061c1c081c88f1f44c441e44318b320de4560887311a2159485f41958a4e178c79f872f0a76438c3c781951192234443c884508612fce4da81710e0d2e7e98e87e096cf2fcc5cf812b1a7d26465b18c95050631824bbc77316cd25564bb896b12aa4e4c4c84993932626264c48976aa831c1c4d94a6ba86229aa6ecd15f1bb154ce1eb953292eb0ebc4ba50b7869a42da810c409204154fe3e387c3146554f623b80db212d54ee38593228fef17843fb498987622622a9cc5e51eef165477ac7690e963ddc77a4c999f3627b25b6ccc3193204c45b651319d3a44c2941c187250554de2f28a448a77162c39785e30a7554d64d989b52496267a5a4c129025e2d225d2c12d17493a4e74990e29bff186c2c08dfeaa6726cca32899ea1c7178c8715531936a3c0c4d748778b320de40bd8876aa5f13c4520552d89ba136c2b685bf0c3554aea268cfb13c13cfe2f1872f0b163cfaa94c42f0d3d547666d951caa4b1894a924c2b869e30aaa93c66305ba1b9aa92c62f0dcd548e0f98218aa4344440aa551f9a2a30fc29a8d1eaa3b36045c884391aed2ea65d4951d2a3d437e01f82428fe70b145f4418983121fca26cc3f107e613625d4d0df1751547e60881231a65437e5e8812917d1005600a90deaa3b04bc0908c1eaa370e541834f0181723c02a8ccb1516520b3c5714bb197622f9c29a8bf0aa1f09b41388d54a9ff53fc5c18bd1025a34caa28cbb106522f62134c26928a233d2a7ec2e1141153c638f92d8851753c469a8d2705162e0aa76d4ed19a62e0c1418d34a8e35384a878b8288bb0a4422e803f25b5503610c8cb08d934c14026940d28e11b1e005801501c9187e363861f0d91430ea7e90c2aa2f1a8c78a522198460b1c6065153828a454a716ce2d1579407632392210d4a4072a8ac04523ba05b454d551381720b5c86e55118ca2120c362550faa0a34caa79d4f31919384e7099018aa1b0514658550185820392a22c5c3288909a6a28826919a5420602a95009c5317047144f478b86)))) (q (q (ReplayFast.packedGroup 6 0x254e8a5832125ee528ca0e4929809e16642ca89b10ace28f240ad3931252280c40a89f6925316441b891071eba1a3451f49258f362d8247ed18d231e062c1af48f7a84a013a457c5ed16c1213682789b48f83003c011815d2a051cf6086949a8e0f17342e391171f2516c62cf8e1923364c145b0404f8f8a013a200d19b22ee0ba21edc59903390efea058a6c856f1d4c1b142139da22204818419d86e64422027c7c7033a296c0ce8213056e26cc51283bf14be013c20582b921aa063c1de8e8d1aea09443f0908306c6006c007815d064615bc72e85ed01ce0674497892d009e192481c82e5047239ba1dfc19d14b60efc67e85b5009e0674426896f0dd210044f842b7842606740278953056e296a15cd54d14bd0ade5128a5f0e960adc1de8205192d0ade4b788af13e1084e109840b270a16c410b4213876a013c20581871aea4e14a05819d04c60b041eb892f056e25cc746873f04721ccc5bc86430c920ae43508d3b1b1a36443238e20833b102c027819d0e0e179c2cd83bb0fc24b84109918f263a1c8c34d83db0e791c1e47b8e8d033a013c20587c10e7e44e4109820d07ce1f8418d817117e61c1c4d28835133d23de027819d08164e1410983b50f820ac412883010dd21cfc7468bf30ed2318474648b5986e339429a8cee8f4f381425a82dd158d0e3e0469318871b05a40b142b792e60e3415b8b78871b167c81281871aea25cc11c88fd0572095c8499062833b0e343df804f08160e3c495896d124e29743a58731077a16c451187a7136216641b98c271e7a3bfc45b85a90bca1ba442f8a471f961b74a25936901e2293c0ce8a3c8f4f0ef40c782051dc239e48af859f0f4e3a340b2853a871f1efc1c6838f116a081471b48b5871e0e341de94cf009d205696a90b08f4f502c47b81c8871f16c41c6c7bf05821e9c4f78925125229743b4874b0e6225ec51183b103a622d497189b111b2236c4198e9d11020e341c786f915821e3418e86a50bca3a3435f8a47228228f42ca875d0c8e1a1440a47a787761efc4bd8e37030e1644027840b281635d44cd888511120944755888106c645743a3875300461a2c3b487a70e621ba43ae83010d060ad46fa869a92f7013c20583b51ece0ac48a58251064252ba4b9c18712e61cfc812897b054e025404481b123121704740497b8d32358476582b892e72de419a81b11f3d254e7e4804e91fb365c11c82372489013e0278a030f8e23f2499c9a10b264f4c44488811cda281247ec04f0f7e28047998a048e93254c4c3897325fe25ea343cb6b14450ee64b7893312e109ce1398205134a35cc4d9427393de4aa44f8404f8f8e013a09bc96120a225c2027d13904e6085c2d8840b07761a1c1dc896f1366296c03785930e960dec5de8e8d009e03c408c8a5109da480c444889111023b443f790c10ec6439c09b82711f462e247548cf8809f19040c7940b040236a42e185d311fa097445e874911123b445f190e7009e28fa3a4d2111e1a28fc3e68a488b631d2476143b988160eec89c8273042e1904343940b1266306c4d8932500de16642d887311cda3a3477f88b911821ba474e8e6b0772439c51181651e362e242f280ab1cee291a60dd12d0d0d1d2608a810f0c82102c1dd818f1716502c446914b063e1d22499c96d1f122542139c6870f7e44e4102827324521d2c49989f114b62894457c8b3115e177407880f321dd24ce1dd840b225a27bc51183b11a9d225e440937684e7102c1dd818717161a1ca0582b122960c848c58273125e296c324874b06e252241708f251c322d84746427388160eec89c820504e609748a5831f06420ac40c38b8b2816225c495896d13de19243a483710e6252247728c1b194a03cc3818a4e912f102c1dd9139040a09cc12e86870776452c18f83210816061c5c5940b0e96266c2c8888511123aac440901b0dd2329477287490c56004c398935304861d8466b875c8e930ac4324802522b60114170427385624bdc17f870d0e063b948fd82728d0f1efc89c8a5f14ba1a1c10b8ef70d151a1e3df8a5d14be102c1dd81871716266c2c8888911021a1c345d135144d1a1e49a893328160b041c382b122960c8432483710e625224a458d671a261d846b4868b0d0e1d2444b537786e24dda954d13513c548a64b0895b12de25b49148970a25b0dc48965147940627dc502922913bd44e620592e09a9f0dc46a74c6b98d6288a883c371221143beaa58a509dbf1d2c1b88ede98d70dc45b5460b8bba441a0b3c1670c151e4e2ee8eac88171f1c3e2840b284a0dfc3c987bf0b76296c52e89b1116a27ba2ddd1350b751e4e3c98a230f2628941bf89a50f7e31aa205c7c7081643bc1be8a00a1df0df4205879313ee44d43e28a0288171f14205505192a24bfc4ad4f67803a0044114822d092a039c36e82e088171f1c20545bbaa6e297a205c40b0f260d9c52d896d14460dfc4d887310b321efc52e874b1e7e22d48608f3d1d1a27bc45f85e51bce291ca258a4f1eae28f4a3685d307d24142205c79306ce0dfc3df8f67144a297c4b789b30e964b144f883e9031e26cc3a58f251d1a16441dd85bb227229442769203111222045f190c1147e1cac2054f6786fe1e4c71bd135134a31ae7c48a26919725c45db88ca96d728948968a26932326445b58b5d051231aa3c9c7c50f8e) (ReplayFast.packedGroup 6 0x3a340b8873f2a8101be3df87c500dd02561b88e8880df0ed40e7804f142a01bc1be809513662ef41b98e8d03ba03ac4b9930283bb0df429d4095839e24bc49683b514da0dbc1da837d030e4ee496c804f039e28543f092c9063e07747468733116205949d09063012a009498982bb20fd07769648251030e4ee496c8f810a9a0774849436f86fa013c0e7853b142901be0e7896f14be013c50a8a0304660c2c2aa89b300de0dbc379910f05960fa45c046f3839e280c52f855513660dbc4b7806f009e285475389f10ff62ef42ec8e8d190a53222aac04f039e28544b78a03061608cc1bf8555009e0dc43a58f25221e22547464555809e28545018233299a0dc4631435d8b3e0d720e7c7bf039e155434dc37f23c51a1e385873d0609073e0e786871d191a2e1de837f040a0faa2aac04f0aaa1a2c3df8a168d17073c7468da1110e3a743794555839e3a343df85550d0f36844438dcf1d3a1bcc426455586fe073c74687891b42221c39f872f1b9e3a74458853702ca0fd43978ac125161afc169833520fe544c5f8453b8d360faa219cd2707723374388827d1aa90ade3b48554839f013c3df81cf0a7509ce303837d076a4b243f08c532456253419086990d2604fc72640ebaa2a03aa0e7c2b704e6073c3df837d009e3e043c48e37030e167c1dd82510fc24574205c15d263a153215bc04f04e6073c11e91b3123e0114166427384e6073c1be87890f7e38dc0c383bb04a2325c15b893284e71efc0e7878908160d9c1bf86050d0e10cca128789009e073c1398563199e03ac36391dd017217b491d82bf2056103c995854e84e7102c1b38789039e1efc465837f0c0a1a1c21981e10bbe1afc56088d1015a1a2c8b782728d17063c1de8603009e3ad449185d50e2a1c2c38891250ed641c455880eb0ada13b4a76874513f910ce3c485ba88171e2402781cf0816158c66780b9057e18dc995903a8817073c3df86bf16d61a2a0e7c789009e18141da81cf1dba3b0c2058f8108660df44a9897b100b0bb425f4433809e3e0476e941b1d4e0ed4534823d2366470c771859d001e25142f6843307d212fa219cec305f61c648f285248817073c75383e9039e22347618edd28360ed40278ac70816158c667909505da010c25f894688171e2435f919315823aec468840b21e1073e1da804f039e0df440284330f1224a6964892895831cc43c649d98e2a5482402c1cf06fa27644024a6d86fa4e124a9cf8111ee17044a941dd9f02471c34c84bf1b3a07724bdc39d23160c7c4bd49d9876a1a6e027869b1f09266e29585ed01be27624b9c04f26261c4401f92d08867073c1be83b50f12013c0c3859f277220144b98f8125b215346cf843292e720141da81cf06fa061c9dc878912670df40c38d750b3e39fca05804f1266158c075899b14d924ce2cf87150e161c448c99323054e4f9c05081b1288e1532402c3b5039e0df41f5469b8e221a6a0e7c7bf039e0dfc1f4893312e6164c9e988891102013c4028a69059616745b280751cda2902402c367100a23f6a7593ee900b1c442ef893312e626442c9806d27a61fec444889713e5073e40287bf009e24cc4b9837b039e08f48d980452605073e40287bf126625cc1bd81cf077351f469341cfa70a0ee440287bf126625cc1bd92cb0b264f4c4448ed1076a1e2402787110d62073c373865f19c223f466a82890506443a47ecfa3033520161dc83b5009e083ca6688cd18da061c8eb859f211a4094a0587150e162b045be830483bb15242a685c30cb24b4a0e7d40b0f12146c2f681dd246e158c70080df25f62dd49dc81cf1cba4bd425f831f04ba3de20e7d40b16ea4ee42f6852b100a05b499a815d1b9a2e2c0e741dda8161e2438594a503ba15c425f93b92a91077636586d5281623f4318832127720d6c12e818b1ef217b48928ae503ba0bb45ba8dc721c123f62f6940b23264f9c3ac88fc919b061ca0592fb05762332560c73d02a10ee61da87bf009e0ee40c3859f15824ee45348ac696d71da46e54ac7809e2b1a1dcc7890c0a085c49983b912e60dec1858c8a95830ed40c393b90f1217b4a05899b15812b1e07587890ac6464c39893c0933751cc4cd4ac18b62013c536d3ff14da2a8e2b18e69199d29b6a39859f030e502c29593e723261d6453b88af06c63ec42588ae49337501c8c98eba930f4fb4233497ba63a25124b9d12d136925168ce894492a73c5c98e854d1b3e4cd2494cf81173e397c2a648f79f02493a40ac57f06c514ee7998a168817164c2c789a886bb05ac9d5423b9e1651920cec51b290d013e205804f0f8e1f1452d404f91ee1efc11d804f08161f1c52e87c7125227bc51183b10339013e027840b0f8e26c2027c95306ba013c1c181650a7620524a9c7bf08161f1c52e4815a99639fa205c40b009e1f1411d8815144a1efc52f94250f8a54da40ac23b0f7e38dc205c04f06ba083c04d8383154639fa1aec35d0f8e013c3e2892b14b6280449487bf06e21cc452e90c1116e3aac11d8a231e7e4b8c746913113dd0d761ae823b009e50943e287bf081616ec512440b86ba08ec3df8e3686bb1f1c11d804f284a1f143df8567228e31ac1ae8a5f13e20ec440a435d8bbe3b7c5208f1b0e620d7211dc40b0776502c027938521fe452c97e831f064205dc4a992390e1608ec8ad8bab1eb5)) (q (ReplayFast.packedGroup 6 0x1556816944e82f3153424d8a0f12be2484504944d0f7a285c1da8179141a42ac543857113463b340388431140d05e63a5872f24fa17dc0bc8a068a9b1f1c24dca13093613360378a088937257c5098a0f09da480c4428eab28f2285c24d9263140d126e5079479142e257c509849b13c213b4901888911023a9c3a5836d1e0a102c508449b899a49dc8d686e9142e0eac9d38a06886701c490884f52aa1102e509806f1426102c504821f0936282450685dd0b22240c0758a151b6e10ca075d0251d8603ac7d7440b942601bc504821f0816126e503938f226a285c22cc7b91429102e9ff89031d8640947d743b594220ed420584590416257a22ccdf30a460ed44af440b881654ac875440b93c243ac50883b5289a257c10889a326ae281c1ea8f2b142d0f569c1934711b61cac7688fc31ca50ed61da89e10816179c0c18207258e116448183d488b3102c10385e703064b1ca26878924ce116450489030781116610389210b2a51345438a171d262832205d44d0f8e28244d18599081628342f287bd08673bd450b440b8f8e2824205843313460de4505811d0b36179c2fe852b0a22100c75d8e7729b2063c32f8fb5151a24144818f11140e076477744338f8e102c490811d0429102e3de8a17076a27844d18595289a1f1c50483791e22281ca598a0f09d63b0c7368ef501e222dc2d4949e876b43ac1cbca8d071b492ca2643839076210442f80ad240d0dbe1638d191a3e1d6c6884361999e53f21aec5ef0dc10b2e1a6834707390ae60348c2a84e708b487d423b872e380a0eec7590c6218bc07581870b3e14ac11d8d0b03ba097c1b1836104e63ed488b85851faa10ac15c839123a50ae631a86330b3e17bc2959125199e3a845b085490f3205a477542738eb2061c12f836106c62c3c13989f50d263f52139cae5246e2c5c1c88e6083bb097c1c0823b1a16167c295818714ee18d431986310c5e17bc0ee827305720b2c56a8b19036e11642a442cb8c5e18c431986350b3e14ac0c38a770476342c1c081dd04e6189407589f515ca2c5c73080b9204a0f1454c917522250ae668585ef057227d45728ea112490ae62f78ad50db24eda139c5fd246e27d456a8b19037a1c5c8548a0b1426283c2748b0483bb0e0411d8d0b0eb203ac0c3859f0bde14ac7da91170b0a19ec21581dd04e6158c4fa8893014e53149db427381d608ec1c0852b0b3e061c7da91170eb2161421582730f2a0774075823b0a56167c0c391170eb21614215867b0c6a18cc2f780bb274600940b48549094a1c620eec0eb04760e04295859f030e3ed488b87590b0a10ac13986350c6617bc3cc81dd1d4202ec793854883bb03ac11d83810a56167c0c38fb5222e1d642c2842b04e61e6468585ef0db207749db941684e7342c31285ef0a962d840b481b71d4a224c4fa86d90c6a18cc2b18f79154508ee3ac86350c6618c431281870b3e17bc29586db047636ec2a58b610f4205a49a185c71f2a3ed433e842b1d4a0d8498d838126920ba211dc6db009e1d6431a86310c4a03ac2f7823b0af209cc1c086c905d20b2c1a1835d0572486c02785fd0c06167c31a86330c6218bc07585ef215246d472b8e831ebe038410d435d85960d0c1a083070c6a18c4312923885970ba41c094890b92061c3ac825f06ca0e3431a80b90c6600942bc86310c4a0bc491c8c8f011615e431a8633004a323c9db81bd08fe2bcc5848b0b15ea252457b42738eb2061c139825f06c109ce12f82730db61d6431a86330c6218bc0c3859f06c60b2c34990a929160e4472b94650396051478e42cb8eb208ec2bc9308857348e43404273847617bc2bc8631225616c434990ed208908ee36d804f0b3e14ac0c38a770eb203ac2f78fb5222e19f42c2867b08561c643ca87c304e60d8c1b0823b054a026c29282b905ca0e4472b83cf1e810ae631a86332636126c0b09288847714ac2cf81870cfa1d641b083630b62522417481dd0722038411d42738b3e061c29591170eb2161433d86db0f2a1c64215804f0c6a18cc31880eb0bde0e04364948905d202e40ee80251b7e05a42a4420f841e04840948be0841f30640978ba683bb167c295818714ee03143ac86350c663ed42c285d71d0610ac0618f2681d7167c2f79177233644ac0b585ef1daa061c2cf835d0702152c1bf919b22ee4ffc3cd87c30f72158c07541cf978a33ac2438ce681d728244fa8a13141a285c50585dd09de5022037c1cf01d60df43e28a0300de4fbc0278a15061650944b7406f839e1f140378a2501d60dfc3df85ba81d71f140ee806f009e073c1078273077a285407582510fc214ec84184bf1f02102a139c20f039e01bc51295370f7e297a107c68b0f7e073c0378a2523c60ae2037c7bf0f8a01ba04ac3e911f901be027806f041e0df40e78095076a24a4075406f839e083c1be809501d601bc1398a6d041f073c037804f142a0774501820f059608f48d98ee3008a0fa4166814d05da31c45a682d31961083e0e781dd1406013c50a83e925b907760e7804f140607741658ee3051507760e78a03009e28541b88432812b01bc1da81cf06fe083c2b3940b012a181c73f83831d1a4bd48db892f147e0c7c47392e9159e292204ac06f039e07747468a5f012a280a0eec04f142a0dfc10794cd076a502c0c3902523ae23343438c6c81d7) (q (ReplayFast.packedGroup 6 0x41fc1b78d570eb6362249dc3e7231524d65e5928b17620b1461f85351a291db683f876d1a4d24ce70d93c6925f4a2c5d882d318b235ec29a8d909257013c49281789253360c67382d11a650e360e9838c924b32c463282d11919248e1b989b092433ce48e747078d6e131a2d4c5a903cb01bc0f2401380261c1a48fc013133509ce0098272877f004c1df41138026044a48ec01326350f0600983c0922b004c6ec490d80264082482c01329bd240e009950291fb004ca1148eb8026541a474c0131b81239e00994bc84c3004c13041ff802607fa46dc01329711b8e00986e291a3004ca5548cd8026272a465c0131e5122f60098f789163004c9f3489580264462446c01320f1215e009906e909b004c5c2484180263242324c0130c9120de00991728fff004c7f447af802632823b5c01318e91c7600993ac8de7004c85446e180263c7a36dc01312b11b26009893e8d2b004c63441bb802606ea345c01325191a2600990d88d0f004c94e464380262dd2320c013206918fe0098e388c7b004c8c141038026040a31cc0130d2918d60098f928c67004c784462d80263bba315c0131df5183e0098ec68c0f004c6ee45e3802622f22d7c0131bbd16b60098da4898f004c3214025802600920f2c7c70d3626c400985e30c0e00843e387311cda22e474e878d0d7e146c0f289ef041250b475a80df1e8d0796398859906e63bfc73688b91d3a39f42d385ad116e37c43a585f902f621e42d78a4f098e0792303c7c714b517de009851b0bda14ac55645e38f8e16ee0378a5c8b5301bc3e38a468acf507c51f44fd8bc64dea266cce929de34d2158c2b102f1126e4f886c113d102c609780b08593013c16443a798760e9c24a42c9859205e21d3c33706620e9a24acc3d12310fce842897c87df0fbc1f98d43066235a21f9c3ef066e0ca46a643f185da05321f7cc5d189a0cac62843a799b234821cbc6db02f1008601080e981d224420dcc5df0b223bd2010c1b9004251e47998930837324b40dc802111f60e5c3dc8930872f0db4116822f271e24243bd81d9074e0ea44df41b980421ee40dc42e18b220ebc95041b991da24c2010c2e1124e1f0c114822d02ee0fbc01081b90b36179c1cb43ef845208bc9ad8d4a872f1c5430d42e185c208bc114935b25cd0b86114822f05c24b9a172c36904660c2466842e1845208b43cd8176847b08b41148495224a05e20bbc2e1199e05e2074c22d0452013c0bc9125199e18b431d87c50dce12c431f919327f22aa445781b881cb408c0bc40818b8245aa011c013045a436a00fd1b3047a011416640199cae4d0c39387a080270fc40bb871d002605dc1f983f10c56006482c82450e2a126a00cc013003e020466680e702ee00642f785ff292e190471f8795003202042f783ef0026008c5e08c40810324bc072892b0b220204486873124c102060bb933101021f24072d2fb010200640bb83f307e251742858df3269e046410a4081810201bc02786390c561b9c8e5892b00320fbca3382e48103013c00c817707de004c00f85ed01020394281953b1f21020600c817707de0fcc2f68566803313341cb84fd123a006407481770e060fcc94380810f9224ac2d485912646138430488871d3a4e742dd8dd1274e24f22ddd3a7127516a600c85db0bbe252a1cbc01924d903a6495808125f605dc1f9928709fa03a47469007123903a602781790c7a18ac00c873b002618e400f88e911d613f407486e71282032c5fa4081925e006626685a90026008c00f8019126a020449585911b4222240378881072e2452266c1770a1613322d4c77526ba05da2b3c501096d0b962b18178859b0b3417281788a9b32741958cb489fb05dc28084cd8e064c8a24dcaa302f1116616d8fc687bb1e6c39f41af835e32c4640883719190b9e17391bf02f10ed623a8e1709690ece1b5859327a6224442183dd111222044438e9d0bbe309c39883b31e31065e2c9807109ea4844444888110aa3b440cb90c0872f1d2c783438d876225dc8054179871a0e5c504817913c20ebc1d583b5142d05e60bc8e9702f20e5c504838d140e0eb450b81090e023e621dacf2b140d0e361c683978f8e01bc509438d872e284c3de838d142d0e5e504839710ae285a1cbc459072e281c5048ef3142e36dc96189e0872f28241cb89a3076a27841b6840b142a1ee49c78a168817177c54b43b5a85605e21cbc39709c228241bc83b5152a28521dac59102f2241448187b9142e1a248058ead1d3e430446e85d90b5217742ed86830e5621945068a110db2531475d87a10dd2282c6e69275179a283a1cbca090b223c8c3074179872e284c0bc83b500de282410d840b1422176c3d791e5142e231c50343b5872e284c266849b072e284c4af83b5141a13cc2c891a91122210c44287b9142e4b3450384fd13c20ebc94787ff2776551227ed43502f1126e1cb83d702f228543e4849b19f6509c4f043b5872e284c0bc895f076a13f450584f50a0232b227ec39707ae05e4708849b0be21b6427e449b8dfe1f221dac397099a284a1cbd0eb02f20e5c4f083b5142e4ef430c943e876b0ed450383ad071b0e34a2643b5872e27848f28178871b3c0c1da417982f2159c50b41798a9a28240bc89e1071a126a0bcc567142e126c0bc820713461534504944d1f360ed22b3c7bd0935) (ReplayFast.packedGroup 6 0x109c33184b7120a013446541bb845a0114865863f0bd206ec36d8e050dc1342e37284b8969300bc6854b3780aa204455e43a58c7e0e92592c693260d2b865708b25166d1c1e89b8b488ce719cc3834c99852e31ea57dcafb226a27ba57dcf1115f5309e79f8afa8a3316644f887a3112e309c7cd89ed1dea06e42f289ef0a3227a2613c9f11b7e309c64c4dbf93e206e44f74c2786f227c478889e312b61e8c44b87690b3637cc855870f078a27a44e7878f0562332244bc3d713e627c40c98219042a0de47cd89ed1e22278c2cc874b078a225c1288731184e3d3c77f88b90dd23a749da8a0d0f1a04ec61e8a7c912f0f5c4f9837913e23c444f1819304323e6c4f6859b0bce0f142cc89df112e4d8c1588ca50642463c8c98baa912f27c444b883e95f71ef44f94af985ea05424cac057132921ce32c91fe80bf017c43980a480bf016402f4af3856a0c02193caf315f60c9c57c4d9f8e4e1e1a054c42f015133560d8821e99a3183c3db4c138c06251a5a7c3971b7d2b26522896b09e6139c56442b7946a28cc5158a31056e28b2093c12902462d3a08fc127023d2e96609813117490a0e66a8d9f050633426dfc71f232536de53b853124b1129e13d894e8933129c24c4da586860d041804d679ace0c126cfc28919a9305617d8c149b3b324c5df81211809363636b94b50c9135d631593a4849b191c1264a978bba2a5a6b9cc4d1e6135a69c78a5c9acf0d241814d6191da289a6a7c16900492f4e1d58e8e93ab14844ea416382c6009208fd1371826047c5e94d4d8d6e0afa6a1c3c70745347e0ec83cb2291190631784750c8123ae17988ea818f031c636cc6d18a9031e06386d91a3e31bc55f4d1f98de146c06386d90be2020412dcaf70f41031e063825b0a3604246a6822905de350c3ff82f911d6178c2e185d304a6254c68f84b49a8703640eb909e818f146c11481091a9a031c00d81d71129031e12d86f7018e042415f8875879e0bfa063c51b0212353411481d90796031c475425b821208a428d8d4d1a8621d4104825a90eb146c0a880d910e9096e28d8229021235346a1825b1ac203646a788749ac3146c084825b02a2353e10587c89a9b011401f814e9a87347c12088bd8cba1c6243ac18924ad096e28d81091a86096c3808719292225f212dc0df01b212cc250870b0452198c365862b1a3e1ffc084887504b61ecc084851b045222f400b808500d641ac92b425b8212146c1148603051e054c0f987b3117a175c12d852f116121d643a88ea9a87042428d814f007e266c380948f0e320a3c68f4d218d02131a68fc66304821b72689ca3309fa28d245ec60322aa08a401288bd009a12da685c64b1d09247e325843922b117fe55986e68bef17b48f0850f08e6459437d85ff0c0e17dc48f901699c32a7c18f918f02da464c98e8945a2ee0b9a160c2c112892506160894099b30b0496f4cd7858250f200fc2c1003d3216160925286bb0b04642417986ba05e2666c2c11ea91006200817884e709cc0bc419d833a05e247bc2c111ed2a8e1608aa2994f45340bc47a78f4e05e2652d14b02f132867b38178923b24740bc4c919e5e05e2647d03902f1322e6df8178809f013c0bc474d8e9a05e263fc2c12a4931d6160954298e30b0482a4c6daa8e05e2635c2c12019068e16081a298d354f40bc4c6385824942363c2c10d8d31861608f0095b30b0456c4c5d858248c2629c2c124b529ce1608a7298a30b048fe4c4d8582342a620c2c1205524161608904987f0b049af4c3d858252b2474c8e902f12c6e58d8178986f529c0bc48e791ce05e260dcfb302f130668da817897eb525c0bc42e385c605e25f9d4bb02f12f86a42817897ab42ec0bc4bcda8c605e25e2d09702f12f068d081789763522c0bc4baba91205e23e9c2c10fa52e9e1608ffc973f0b0494c4b8585822f525c0d47702f12df6160939896eb0b049904b6fa0ca05e25b5c2c123b12c761608fbc96230b0489e4b0f858246f2582c2c128cd2bde16091c8959f0b0486e4ac785822df2560c2c123b92ade1608b1c95630b04a024aad8582488a554c2c128a920c6418817895370b0499d4a9985822dba324c64902f12a561608ca6951b0b047714a6d858238ea534c2c118fd285e7bf8178942b41240bc4a138582470a508c2c11c5d228616088a0941f0b049764a0da5ee05e2505c2c125e1282655b8178940f0b0454d49f58582447a4f0d0fd02f1272e6528178937f0b049a249a385824c4226fc4df02f11a1e343817893370b04588497d858248ca4bdc2c1212925de16091b292e70b04890495f85823b124acc2c11ce1254e1608dfa929b0b046fc48ab858222aa4a5cdc302f116b62d681788da31b440bc46cf8d9e05e216ec2dd02f108de11b8178848b0b0412242d785ae05e216dc2db02f1038e071817885b30b640bc42b5856a05e2159c2b302f1036e06d8178847f0b0411f424185820902366c6cd02f11b7636e81788dcf0b0437340ed858203b215fc2c1057d0ba61748178847308e40bc46d78dae05e216fc2df02f1035e06b817881bb03740bc49499f8a05e2372c6e502f1251e0c78fb481c303840bc49458b9e17242ea80b7237a068c0e24941a5e20c0249fd02702f107e60fc8024927b2c8459482c316291db6a6b80b902ed1226945951f058e12246bd436f8eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc3de8703022e49fc285952d1eda137426d85bf0f86049c0e7837b08da107425f821106ba135c1a289a9136a078c4d744d7868a26aa25fc703022e3db43de927f0a1654b426e84db0b7e11ec3e18127039e0dec1df915300da11b420e8ac5097e290451d83af24fa13f450d86c1056112fe25f897114b213c42ca83f710e217d225fcba903c625aa1dfc11724fe1c0c7b681270f7a142ca9684db0b7e1f0c0e7837b2002292451f8acd077e08444b784f11aed0efe4f8835d077d0dee4c4835d06f627c41dfc34513650dee1ae837b13560d144f4437b8bca0efc1bd834513510dee1df8595068a3bd44da41cf824e142c38181170f8e1f0ca9684db08da16fc26e8429083a15b47b6927f0f7a28ac51a8a2914661d2c0e789e503c628bc4c48ddb134e4b149da8a1883c716543a587690bf2179429385f510de3aac43d887903c63f9a0e7c50b27b906ee2e98fb6824f17f43de8703022e3db428584dd0ada136c2df85d12a5a1f0c3e38127041608440a7927f03760d744d3837b039d0d761bb83bf06ba26a44da89b30b2a1a343b494be86bb3c8452088ff17c6289c41f9363056106ee108820b03760d741dfc897133d0d761a289ab135226d4a9c89b2868b4d5c95c8a27276a28120ddcfeb037617f40e7ca2b146a28cc4f289a70bca4bfc50c82b10d8230fc6d68a2e83770d9c91589f8824f142c38181170f8e3db493f812703760db40e741bb824e142c38181170f8e3db493f81bb039f258c5158a2909a227e20ddc1270a161c0c08b87c31eda49fc3de81cf0a6606ec1d4917d06ba135c1df82b0837726ec25f81bb068a13460399480884f27c452f8a03213a4ec451f43bf8a0a0efc5258a051fbe29021dfc3af0ed212fc3c7834486bb27c452f8a4914062b3451f896f075e13c40398b9a839f049c2858703022e1f0c26d847b0ba616fc26e84270ada3db43de822d077e13441d4917d09ae0ac40e789f1075e297a0e7c505075e18b45258a0514b20d745598233039d14164f9895b13d21da43c744d79da6278c57d89f089a3049c28581170f8649fc3de811f097f25944ae897112de165434687691eb90efea1c89d30562404a1a2c9b9149506ee2b38a40824f142c381811709b611ec26e84290afe15b411681bb04a20e049d087c124560124012411f823e2e44093870716ad06ee2858703022e1f1ca9684db0ba63edc10a411f823e2e9209bcb9517060b445b94117821a06ec09b83bf0d621c0c08c8117017e0d1436986d50cbe1984a1c93c124d24ff43e392a5061a32343098215061a142c2d1861b06da3fc45e843bf8ac62a8ca1c80471f410d163e187c7068a50e43738562868b0afc285822d0e8a17a454e84730afe109c10a8695120a131c1cc863f0e524ffc39f4137877e0ad4381850b045a12fc2828753045a1c0c1df84bf0a160ad428286290f860bc415881bb02320bb4086811710e60d142c0842109a20d941b1872306ce0e0409b8bc52206104c131804f042a0ba4027850b0f7a1c440b88748826f013c28587bd007604da1a2c11705e20bb4116850b0e060ad41df84bf0a0a21cc158804f0376046408687bd068a135c01d829f070204de344821516ca53e409b4873817e08b401188158c864a12344c04f042a323226bc71105d10d16381850b09ae17442df920d045a0efc25f82b50a0a1f0c17882b103760464176810d022e02fc3de936f05460a847308345126e0d9439486431b8e0f721a2c38106ce14bc3148263009e02fc2fe822d06461c8c1a280230d12440c2c2803d0082185c3a4cbb5102a1d246544815a54a25545e1812f19851d26a998ed3185e146453844bf884e12fa282c649098e1a6438c44bf8d2641121dfc2b1056a013c0dd811905da0bc40868117017e1c0c1168505077e085428586d711b6013c1c284bf1bfe0d8a1dfc50b0dae236c1cb811901e21ef42fe85a3030e0d946cf8db7210a19242c2832303be316c30993d1077d1d0e4bc89de8a0b02fc28587bd0bfa08b438c82e90f8614142d181871196184c3a48743102a15fc90691a303960d1c6a54815830e0d941b18d9f210a3e9c9f888bb18b6058419247438cb21d0c43988db1f4d1d260c3908b036620543a24505809e08541748fa90a161f0c38c804f017e1ef46f98a9d1b3246942828c890e9225044568957196e30c429a8cbe92832d7c5b1826516b91d263a48b6d14f254cc4ff89f7140639cc21848cb8a16168c855861b234636642df8f588df7344c517469f92de25c427e896a877f27dc502920513bd06ee46586fb056a142c38180bf03761b6c3e38719117a0bb4178822d11b64ca470c9339001e141445d869f077e49640c3838491971c0c285811705e20bb445e81bb017e1b6c38c86fb056a08b411b82990d26008c263832306b51bee2858703017e06ec36d8719117a0bb417889410c5e1bd480f869f0b0215fc14c83628db72a6c16c41bb8a161c0c45e810d022e02fc15882bd03761b6c37d87c30dcd1bee2858703117a08b446585bf0b861bec31648cb85621c0c285871913361f1c3e18117021a06ec15e88bd05e208b4465947f263a1b84024804d233a24bca7f896a9197046408681170e06142c37d928709ae1a5434f856d0b0218fc14c861b0092072c10a48bd8cc622f2370c24529b622f236dc22d0e8a17a4a4a84730ae6) (ReplayFast.packedGroup 6 0x1b7429380aa837704540058061150e145c08e8ba918d651c208ac00b00c217a428b85a1022a06ec0eb800d0022003c20387cd03ea513c23085d3094200fc2c093e91999075e08a800b00c2145c0eb811d2a022ea20ebc1d71f6d07d600681f4868f2c8459482c7168106ee08a800b00c217a428b869d0e2204741a3897d154606ec3e6411580c22a1c08a819e868f0ff408f41f58022003c2aa411598d21b7400585a100c2047428b869d071e32842938025079e36a2005c061023a145c0fa81f700161b7463484cf1942149c08a85a10d3a0e3c9b4802505f60bd4418936b0646305208ac061023a002c36e84cf194207dc0f881f50a2e14b430b8061150e047436e8527207e328463485fd022a0bec38684d505ea0a942c28831068e305208ac061022a512c543811d0dba149c81f85170bfa1c6428c8693215d149e07181268a331b7428b87190d320474650851902ee0ad4420451985220c0416b94fe80170184543819f023a0184005897b03ea07c40fb8a870bd217f411e85191546449436a86cb05da02fc54d8115216614c430b8711054640fc18f947f128e1b2228cc11d00c2002c4bd81f7150e145ca7f8ea90a32002c28b82f50dc1146698582cc8017145c1ef806103ee002c08e800d099e0d848928ac7271a1c2497544cf80c22a1c0cf43df808a0f7a1b0c2cd159e05da165c6310c4a5302005c06103e207dc165811d001a0bb40088361150e17a428b85fd033e002c5638acf008e4e3434986990c5a0afc54d852d0769002e28b800b07bf00fca7f400b8f8601843e38a8702e21cfc0cf800b023a158c9e08711254a4e34a49830d20864ac494584b886c3018454385e90b360d848bb840f1b8e466c0cf917927190d862958061023a17a42fe897b06c20f7c8928b051c560b321efc52b0bfa175c4a6811528921daa1b0c11d12f6145c0308a870bd2174425b8403207e53fa165d44b00c30d840308f63023a0b2c08b84cf0a2e045c7b184730bd2146425b83df2249146623985171ec6045c28c8f6d0bd225ec5638047008a12d4838871119b514662f4870b1b7205dc1efcc511c090d860308f6313ce1f1c1ef80611ec61ef43e18a3f06c228a21efc061023a045c7b186dd02ee32841ef82ca899f1b74650817707bf17a42398bc501c6145c3d3852b0dba36e433485a30bfa526483a87030b02044c5f0816923fe0a6c14c906886c30f7c52042cb8f8e1c0c10a8a9c80bf11cc2f4805e832b1d2c3b485f90b2e0652119d21f113101863de87c7046627cc4f28061271e278a030c7c704662794030836d0a321f1c11989e5061a04743de87c3077e23ec4f585fd184e27b44c589e709d64aca030c519023a1f1c11987bd13ca1f0c1df85a3078a145c36e82b1194a05dc1b68731263a018469d81291b0d08ce165856701e614643de8a350ed204749028a1906c2145c3988233099e08544d38df3191a53e40bd8fcd145d133e1e287bd146a1d2c4888517030e0e047eb8b8b277215fc46688b10a4e1a6451487190dd2133a119c7c31222047428b85fd033e27e42828233232e33bc514898b0e7d0d861e287bd146a1d2c48885170dba31a41588ca5059a0d8418f832101c6247412e8a0d26d61ba411c8669099e067c38e8a28859714643de93710ace03cc28c811d0f7a1f0c1df836d0e62168c03092c1107620f441f8df11d3a22048178c35217101861e287c30bfa1b7463482b1194a05dc98e8c251ab62d1416580608acf14642b387c7249628b22b3c7bd14a514663e18a510f8627c428c80f30f8e04743de87c30bfa28fc52f8853042a54fc08e83af125a4ab44c588b71512295a293c0a12145146628c87c313e1146627587bd0a2e1f0c079953f14be48141d78a25078a35b21dfc3bf2a6512fe16689bf224912e652684eb147510c63b7837921c610c446981311ea50efe83b81ce833f02ac1df87c30a321f1c4de8385094e12e466e872b0e7e12fc119946902ca26844fc87bd13be067c1d78a048a3302ac1df87c30f8e26f41c284b919ba12fc11981651342280c4fc895d09f7084c9c544bf866a492439f40ab877e1b7405582e88973129c73386651c164d52253c33525ce05c40ae919081571f0c1df804f070a129c0558403097102ae1df8a09015612fc739895100ea259225fc3bf1412364c055c3bf141202ac0278385137a2e22253c3bf1412129c055804f070a26f428b847f0c0a354c66e8d511712195427d8e73086e4712253c04f070a26f41df8a090f8611fc21784bf24923ce47d48cdd1a4e35442538b88897f013c1c284b982e21cfc19a43bf8bd2145c2fe8e190a0a1b745c084b9096a500c9ac85cb24d212fc2d083be897f05c40278385137a12fa282ce190c9e25dc25c44fd87361ae226bc2f30e3112fe0558d511712356c5338c4e88db2c545a082d116510efe23284611f5215fc6d7420f841e2f3c60781231a510e2602c802286f736741bd8ba3025e2ff21bdc12927990d765aa8c93180a04945b443459b7a0e248bf41cf8a3227ca093c23705d1045e28587bd0e06045c93f84dd09b654b47b6856d0b0210a42df85d30d7611ec3e1812722a6073c286820127b6081c05283a9057e02ac11b8dc705d21afc5d4869e839f073c093850b0e06045c3e184db0b7e3db4a96927f0f7a0dec1df8845068a279c7bb89f2868b)) (q (ReplayFast.packedGroup 6 0x168c3cd81e485870b7c0b782c28b47013c2d381770bd20b7c0279439096250e42d18335115e46dc62042c385be013c746841b2516547c16188b48bd31a6c16f804f0b46169e1f481ae8b474b9c72383348a6b2c0457585351619163650785d68b1315b42b8806a8aff50e40274567809209022b1ccd72601155635886630dcd14b6296804e8aa712aca1c452d8172068a00fc01f05bd14663898064891b13942464517818a45ec0bb44fd878a4c7a27dd3d328a6155c7fc44cf8dea14ac2ce92f914ee1d4c48686f31c6112e62018ebb18063d4439b8475098d1246313864088fb4d0416f4431805e247a216cc53009d109e010863c88131c9c27e44078276422a1fec22d0ce50f86450804e85bf449416f43a1878a365c30383a10f0a0c8426343d5845e1c8c26343bf8c761b8a174c2c71c3d0b8e138917085ab008447442cb825a1f8a0f4cd9711cd075e2988ab6832b139c1fb8195025604947ee8dc88377073c4cf419f900643920cacf7b0242162208ac17b075e4ad455d40658ac60ba2030c25105964dac324823902ed017e030805f022a17940dd8065217e179451087311d2a4a041d48f9d13d901960dd8195023a045403085a300be1f0c00585fd0a56179c0eb8cfb0c36142c38a851d03d205ac171819f17e649a4549931d29e2429439082d5131e060c2c293fb085a019487942e3987a2a8a0f4c5e724922eb499e8e070ac610020ebc5e70376065402f811500c21f0c10381e903ae29d49cd82d593c63a541d48ca483d31da41b6878e83af01840d281b302d6081c29581bb032a047402f81150bca168c3e1800b0bfa075c0f482e305aa53c464742e3822a3a5402f42d5875e278c1588fd7175507a639586bf232a2d3c935858507523cb20ebc061036636d408a41bb80be528408a419f801614747038c8e832b017c08a80610bca1cc41b68e951e7e4a041d483ad032a4d9c4ad8ec912c106564b5893913d904561eb87c306da1d2c030805f032a295c79a9129147e22dc6f88eab24c6289476489f1075e50cc804896f0b6e04540f492e514a106561eb87c306da1d2c030805f0f46002c2f3936712de0654528850b0e0637cc103938f13e228941d7819f255a03c49da8f45084d067e381883b116e21641f093bb14064ebc51f89890b2a13c45c88763025610e43418ffb092106563e1806126ce25bc02f8115271e289208acec913e20db41d789c080c3017c3e187a3001617f403081150e964ae488581cf14ae51a429585e70b3625bc9c78a2503b252cc1e58a510f0a139c7538ec30c32043c4e9847d0bae1e0c0ca8ca5187a17fc4944195a31e4b648ca82d505c5045602f85e51bc6018602f87c313661da42f2836d0e623a5477a8f191e7e4a041d68553119226bc4cf89a51d86217ca3494b301e225449bc89ac80bf1f0c005805f148a292442290bf1491017e02f851d1be61f0c0058a49022a01844d5411580161f0c524891b00be166c2f3852b0bfa0de41ea8f1113d228746f2894703b23b0c4b3810f0c5a274c3148ab30812397493481650cce13ec171405f8f86002c524805f19f627a408a89ab06f23c447538a1c822b33ec4f48a370b2a0db488483a9075a39ec50e405f80161f0c524861900be0186103924b13d1017e0058a3713560de41ea8f1113d2287410583c712ce01c48be8a431ca213ac5c8400b80be018400587c712c5017e3e387c300c228cc08a806100be06542c68a2e832b018408a819500be05ec3a587c71e6e286448885f7145a16640c9819f23321cc47368a29116e22e477e8e9d0b4e39f20cac7c700c20654517946913c906563e380610f8629ac08a85e90f8e018402f81951bca27920cac195145104563de87c7146a018602f81930f7a17a428b87c307ae018408a81d714be067c0dd81cf02f600c49ab8a2704a229cc3988e91148229642cd88f7077e0ff4467878d14fa051409d938d0e1a4ed21fec37911023b443af92b71ce90efe1bc8d3310ee0f8c21d93be83af1f0c3de805f06f21d2c0dd92bf039d06eea18811580c2017c00587bd0bd21f0c4b7897106f216643a58f9b12d6166c5db88f71cda3d3c45c8e9d0f1a1afc53e9177154501863de800b0f860184634805f032625bc4718971077e0de42cc81d70ffe442447183a9075a258442b831f1949018602f87bd0f862f5410581cf00c24d5c5e68a2680c31ef402f87c317aa082c95c81ce80bf1f1c02f800b0f7a1f0c03091e9150e256c4b7924b12e101863e3805f0f7a1f0c03089b3136a54d4105946b215654c42b883a9075a368c4d240618016254202fc9a7001647a44b1400b80c21f1c5438115134e045400588530a2e01843e38a871452214c08e8071195a2d94275805f1459045600590ab0ae2214c28b8df30f861ef40308a871d9a04540dd89b5134a0eb4a9841bb995a512c25c8f9b0862289a08aca5f13664fac51240ab808e5402005c0ab03760ff408a800b00c22a1c08e851717520b5ca3880a5002e40f426785190252334c6238339065a34ec2038d228a33339c62b8339065a361c2038d46899f2fe4a108c25080f3b0c6fe40ab83761b740058061150e145c0558407099e5384a828b82899f002c0dd86dd00c22a1c0558177051e21d2203c26302ee34cc60f8d831a2e5384352828f0536340440f8d8087fb018454381bb03af) (q (ReplayFast.packedGroup 6 0x71c1f481ca86ff007c25584b10582013c58b83dd127a0ed476e83c31c961e5c6cf42c18d36013c2e188eb07ba0b7c102837f058123ae2ea85c90b9e170c1cc8ab0872302e48024095809e02541c848e98f02283a1f9c94d07e633621c8c17700ca02e402783910eda17c44ac8334872305dc474839107d60e641cd80650172013c2369237045e0cd40ae804318822564012869b028a04ec23f8c7502e217b475c856f0b120bbc84885a891d305dc032804f19b218dc81d48e795f21c62469c03f29b5233e387947a91970bb40a748c997be12149f18d5e916b1a9417148b18ae614bc69048ad87020a82454c5dd235d21c6438861e914306cc7234897813631ea44ac02f08724d9225cc7c700de288a0cbc4b912c2002c2f6859d0b3e286c4d287b91446289c0cb837900de286225cc00b14461b6448487c50a3612e450d88950ada167c08389e3018e2c9c5048a1f09d224a244ac7c5001624242f68895192231b42e8847513c63d0c4018106912b1f1448487b9144e1b6428d84b9143628642f6800b144623dc1b689dd13c624a49ef954e90f30bd447544b98b3a12e42018691228921de05780f690eb34fc4f2416b82d6353a438c8a901a521be1e78af28f6f056c8d843ef8c561eda198c36d06e6269a194c3ef06620b4c1948c4486630cc448c48598d3605c242bd38f1409049e06e8126907f017c50242839eca0a0a19bc7ff11190ca641f83370652349241fcc490656310a198c33117b60ca45f24331866e0cc45eb483d817e02d4173483b95ee0b3210ec143043920c632f8e610e1635d240fccab19662d946578c8d08b62ffa401c7390e6e077426347fd8c860d92197cb73170e0cbc5cc47f39a4e0cac69147e39b7600623e6c229045a05da3e0d3890bad1ed60328aa31bd650e23d3c03f2939044e089917e8f330114638479192ea26344c944278e421e3c213406ba4de01ac33b93b28f1f07743a047878ef6283a3c2c7950f0d1dae2b7856d1f551d26381811909b90af611682bd1ae910ae21592908e3b002ca1c471398ba2b645a8470992de06e44b847078f021f22371cc4106691b56006824082cf176c0b346d3955613d4553438393fa13b41c191328d9336247768d7a8d77312c9aa46b79a622e0c69a8eed19e91aae35b86ab02ed1ae65998b15065a2bba34fc05f12e119062cd85e7231e1c8c72b8a9e8b73016401245a383a61dcc2dc92e2897f3a3454844bb8016419a233c6470cde0ba21b1c3630a56119c334903286c7119c1b184bb009a3dca25dc46718de119c334852b20ce08a4297923918350d8e34f84bf06c63dac32043638d3e15d42d185cd0b7a1e8425f804f0a56119c83382290b9614c42bb84550976247402e83630016306c3da87c88b471a7c295846720ce15cc2ba8569094611a435c89530b460a3c8298fe30d011ae6233852b0dba419a34fc4670d2b1a7470c45a38a562c841a3841b0b45147e10a851f0431195e17582cc8c8314ac23390670b9616f465344bf98de119a24ac29112f9119e24a87fd08ce00fc25f89f529b6326457086570c822b7c19b8ae6897f14bc29591150ffa119c01f852b097e4ccc14b869529ee28ba34ac36d166912fe24a8467007e08a429882cd097e022c1598024897f013c2b9856908ce4ce42308afd0296411a233c4bf0ad215cc233865d08c61ff424a852f0a5615dc1228a8d198e37543a0852b29ee29ec4d744bf8ad215cc23184670e2615a42b984671c121ff424a82cd0d2a14c42978325097d1a56297865d0d2209ca344c69d1519195e5708af1066e2d1a320c6bf05a62b8457683371661125624a85730ad21904027864f14221974233809f2871190602285730ad21904233869d26f919062b98569267211840a380450452173c29888950ae615a4230851d04362bf22d1cae3058a2ca225fcaef168a0cc459944958a26172c2b985bd0ad212d425b846308c2266c16e43c18a5640ca1d3c52b009e2ac43df86b885930e9c61d849505920b1469283291a590b261d3865717c9007e02783c1059219043e28cd723260b7c00f84bf1796198c122837d001e168c1d3893b064919ce0378a5a8caf0e9c48c832917b5190689386b105920f0402787c50e221b9c32f863d809e4f048e8875b07d2531a316c33502ba4b9a164c3c1009e0b2435887c50dce198c30bd4d1009d181e3cc92888bef345c3f98d328beb17d451b84f512cd17d627984ef12c917a6122804e859317a41e082c88bd3013ca6d803f13b2510a2d1c2df009e46740268049126a3a321e0c04f0b462b1c631870b078233cc14783028783013ca1c85a3028a2e1401d8c6307820f722d1c5a30f8a549c355804f287201140768ba71fd61c5454783e70609168e0278b850b461f1463f8cd70bd250e43c883dc8bd31ac422c84c700862e322d1c04f0f8a168c888865f0dce1ac42fa45a3809e50e42d18043174e0fa465d45a38f8a0df40278cd718fe50e48888b9f0bd2168a2fac3e926a117a63e3911100de352c1a185e907320e8432b88931401168e1928d4a8aff365418143dd8afe05dc1ee85a28aff013c0bb85a30f3624f416f8b170afe197c8c9909b1c96335a2bfc04f02ee1f1c49e82df162e170c2ea85a7161e15fc258945f042e06ba2bfc57f05bd169e2d381770b461e6c027865f26561b9a2d3c7bf02ee) (ReplayFast.packedGroup 6 0x10ec03f87d70fbe034a2a1c263052214162988d04835f064c28d847f023a31bc44b85051af62afc5ca82631dd206ba29dc205281912de13692ba89670944682442d85da3412117c2ef1a09085e1b7897318b108161f48d570f8a1f1c3df842d0f8e0fa46ab828300de085c1028922842f0a0c1f38d710f7e1f1c3e28d3707d219cc037804f12da0c2c5008217045e14ec7eb94f10e623642216c69b0b7619cc3b48dcb12450ed61da8d908723002c2aa42c38e6a361a077c79b01de1cfa0f2c1d7058503be4b981e505be1ac43cd865f0dce03bc2a28543057b1c540eb842d096d03be4b981e505be1ac43cd87150cbe1b9ca8c8ae5047a0af4666839101de170400593cf0f9103be358865f156203bc808860e872315142a18390857b25cc0f282df0d621e6c385865f0dce002c15e87c88943086ca6841e592e61e6c0f28b17127a12cc85284a089671e6c32f86370d5a1b2c58885430e751286010879b0cbe1b9c259897303ca24f458b84c70e422c3c2d3879b03ca25cc32f86e7094224f42598b17098e1c842eb8b0f01761c7c00587c91e1e429c9c841e58cbe08b435886e7106202e4620800b03ca1f222a6c575116110f69108c10877701144bd41af97f631bc6bc91111b12011421e82631a6a0eec6c0854d035e04ec0a28c212a3a2e4c0178def23d63d2a2a6d11117f6362469a82c72a2634621ddcbfb2222362469a82c71a32544c5fd8149195d06be022843d04c631bc5fd8af7222208a40d780b9195e32ac65883bb195a2ebc24180250b1a32644c2854d02ba326a2c6ccad023a054c5b282f505da22545a48c78877732ac657811d027a051c40f8b6505de2254639434182ee0194a1c800b0b1a02e462095011a960cd40238341077602047a1944507e6249410f8a7f05ea16d43e443f3843624921ddc065017211b491b8c411a9650e4005858d09521db41dd85d507320fca1ddc4a901720eec383948c8b1b019466780b90dc60fa61f482828aef05ec81b4535879e2452298c055049114b644593f489ef05b44578174897300ec05a85b8895b1c7c3a044ab852e437a24ec8d11006152a24cc8591881124610c80c7043d10261c085b087d718c4314863512910f962b7908e87c3129402389a281df0afc997894d01dd0f7602f8a59136a54244f943c38b36179c1588ca5064233821dec29715b10eee4a6858c81f703ec00280fc876b34ec1698bf087631cdc39c84c6874f05dc1668c5d12fa199c1b7437fa66e0722160cbeb26ea34d2141c283074e075c888916105820a0c1d3924703ae007c255804f15fe08b402180b918820dfc0a9873d02b614c47258e61229211fc47485a8874f0a0c0278925008a4b841be843c86ff0b04141804f06fe249492383eb074e06dc73083b10f36197c84d946e8763013c14182c106fe249492383eb074e06dc00f837d02e23aec49043a785820a0c027837f124a02542968d4b05820a0c11686b1003e1e6c41881e486ff0b04141804f1932013c05c83eb07c2189c01d824485830a0c02794d5267e44446324283809e5104027820d03ae5344331801f085a0a0c38a82c105870eec78b42c1896e01342f44283809e0834a6886db001a536a106ccb1191a0b4c5dd41dfa0ce214c70241d7812a05be02794db007e25dc38892d0812b02540b782df00ca1ac43cd865f03ad05be04a816f0f3646520b7c92b009e0f9c1f4816f003e50e45368177028a24a405c813701da011c0ef820d099a119421d828313f5083604a87c5041908be4f784b9076229720efcaad009d05be02782c102ee48dc23681df07360e64a468c7508fe0fa43df87c70f8a08bc177870302de1c3415085a9099a24a40bb80b9034604dc232897e845f1f1402782c102ee025491b846d03be0e6c1cc948d0e32083632c8e0a841311d416141df858205dc05c804f08da48dc1f483e7012a1c8c117894d19b2283c16185c302c2077c0f88209227e08340378aad0f6a068c09b87170a26133414189b712b90b0e31385d7092217b439d42c1812a013c3cd84b3096212ac1608e61162e24f41618e4b076a1efc99742c39cc20f7438583e703e20c12160c04f058223ac0ec83dc8583025432f879b07ce4a5c0ebd0a507a905be3868266812b025400f804f02de14ac2f681d707ce0b04301820905860b7c258899700862c3c75c897b0baa3ffa161c1d705820fa41f38095003e05bc2f6804f11d60b0c75c8571100a0802160c16f012a0f7416082c3809e23ac00f85ed0a5612c424e8ae50586175a160c09507ba007c0b785ed1d7215ac16082c38f2e0e6c39383a6858305bc04a801f0bda3ae42b5854f009e0f7447582c10f8e075c10b83e907ce14ac24c8e4b15622014a37814e83af025400f816f0582013c0eb84b129a1075e2f6854f02ba3914a68416f812a0dfc1e1816f07d6491c1de83dc82df025400f83c309621284259837f1d1a0b0402782c307ba39841cd88eb15fe075c2eb816f0a690b0e1f28095003e0f0c25084b306fe0b04027915f058623ac730839b12850f0e30b837f85820fa40b883348583025400f82c1096612b41e142c1812a0dfc16f82c10f2e1efc20442c1812a007c160837f009e2b94a8c8e2b0787185c8bc863c86ff0254160801f09420dfc73080b9073613dc2bb8e4b0afa0f0a2bbc57707871a6c02781a31882)))) (q (q (ReplayFast.packedGroup 6 0x3e431084f9062e02cc4ee83d90b6a346a093c0c7019e015c2dd8294818f01a46bd80cf172a1c5c6c4870f1a6e363c22d8c23028632c2034c3b91b12085c02380cf172a015c11580351a6e0a241ff806908d61c641f482fb05f20bbc380834f068635c42f1839d25462982034c0cf172a0ee46c48d370512085c02b80c7023a018c0348067184608bc2908e0719d600b45be8126845f2e545a1822e87ff033c5ca83b9042e015c01a80c7023a2d0c6ab83ff00d2019c235822f8a0a33ac11781768a0b381c83383e51c7911aea6e821687ff011c1158e1902ee02e401286430c5a1ad49cf86bb0f7602544de43b9842e16ec0638217008e196c5a08b4300ae0ee42248457006a0ffc615870d0cf208ac235801b031639941ac8841060a03b415a446b8d0e009405c83a687ff097402b43d7850a09ec6ab8ceb16ea0b5c4108d1a842f033c02b8217052b232c1664217818e14847038064819f033c0a58cb0819f033c38c950d035f4ce403240cf80ae0bbca8682cc80af34140678b952a1a031c68280cf172a015c6bd91b91b1234dc138866f006a0474032895308d6085a02bcd05035e36240678b951a6e015c6118139027e050447382cc80af09c4325866f019e2e5408e805720323f0440b881907ae1fac43f868f086a360c0a3814b17da00c443b41af9a0a033c5ca80c7023a06bc6758d3702ee01941328c631cc608d20d7cd05019e4ce45ca40d181a20c540028aa11051033e067826f1a6d033e01a80c7023a06bc067842f052a35ec70383b91b1210ec6c194dd00c90ee60638e0718fa019214ac11d086210dc6c487171b0506be02a802f005a35ec6758953049234da067c11d019e4d946c440cf823a34dc59b8504806b031c1318d37006a33ac03280cf1b121a6434e871720b6360c6bd8655007206bc5ca8437196204ec6118f4b0faa1f5c70d884907fe14cc1dc82951a0a2af428243b99aae49cc5d094b6835f00d40d740cf806a0194a8680ce85270a4c68240cf8d06033c611803500ca05dc05c8d37018e2e5415183b905de363c22d8d7b0a77011c07643b9819e308c01a8ceb005a34dc13181279bee3f62067c0350b76019201ac11d024e033c5ca80351b120ee414685a91a0900d60678b95006a0b345f68d3704c6031c08e869d0522381c6828d7b0e2e360c0a7843705ea42046c78f750fa90ee60678b95006a0b3469b80c70d060a941768c23029e148470388cf0bd1033e01a8bed018e027c14d8e071b1235ec658813f0296308c0678d82824f00d45f68d37024e2e54147829b1a0a36248f68217984604fc65841278472049c01a8bed1a6e098c063811d042e0c6441487d90772355c29d85431b1114ee29d837300fd0ee61318299051a3624682853b2101085e01a8bed0472049c063811d06da355c14c828d1b12341429d90c6806b34dc08e8217006a54345ca83b906da355a1dcc26305320a346c48d050cde01548f74217842e54345ca42178b4e362408e82171af610c42dc8d04842f185c2d380c7023a381c21785210e32085c1dc8c22842f362469b82631f82341414682ef090a00ac10b45b98b4e362469b863d027a308c38785b88c7b00bc2d38d890872185c69b8263023a1c6424282fb1845185e2d38d37023a16a4682828d1aae0f646588d7102920be438c45a99b1210c46378d7a8b4f34dc13180c7023a1a744cd829118fa2e546828d7b00aa00bc38687171b1e360c55e8437102114163868d8e806b00d469b8263023a169c14d82910a0a2e522d3cd37023a098c18c88290fb21f3c01a80d7047201140638d8906222e5429d807f06e6169a29dc42f0872105c6bd4311a2a632c201acd370f9a098c063811d19d605dc03280b90b5236243268617062200e401680351af62e5462c81470136027c41b813922a62ae40c48df30a75185e2d48d8902ee019405c8d37018e318c07683b9172a0a8c0238c2305de17a66bd85b988b6363a2d4c17700ca33ac69b8263018e047434c869d20b635ec32a80390622318c5ca83b918461c5c6c18437090b0c5c9008f4a877334dc13180c7023a0ee418c8829101a12146758065046a468c6bd8b95219a362434e8c7c890b0ee469b811d04c60c6441487d90b5208140638feb17da121409f8143172a360c2a18d89087601fc84083731a0a0a346ab44859a6e047413183191052227409380c713aa1d346bd84850e2e1c3c0a08d891b1e2e5421c89cc890b2fb46c18155090a0a6c55284351b1116a62dd82cc8b4f355c14682231a090ee606383b9059a05dc0228ba6877334dc13180c7023a0bd46c782ed1a0a38b45ca8c63027e0504032829b11cd031e08e800b0a36360c0638ceb0b4e2e5401683b90b5214ec0c98d3702ee09ec117870d0b7216ee09d8cb08b73363c6118053098603ee03b87d50fb6386c3f2887d1056485407d8621062e34141d785b585d635c22d4c0c700c90ee6063806503c2031c67585a7172a00b4504851b1b06047469b81770b5209ec09d8c2300a608bc3868d8f1eda130c07d87e90fca1f3c3ec8825242a01dc18b8d0506d60ee414a89fc845f00b46c18d890e3210ec3269159045d16a628d8f8a8b4f031c0d7d50d00c9031e063800b1a6e06bc29d458d9a0a298c55e457584de10b20d7c1930a36360c23f811d035e03845c08bed04c6026c5ca85431b12) (ReplayFast.packedGroup 6 0x362201bc0370966014c5ca8d3700b604ac5f68125184600b4022803512f6014c5ca8d3700b604946118cb101a6081427092af20d9034e69b8053172a091c374802d00b604ac0ab8bec806f014c5ca8d3700b60494611812b17da00b437480f71a0a034c01b815785ae0c02069c03512a625f40698798806f014c5ca8d3700b604946118cb101ee341455e8813109204ac5f68205005a00dc62c8407001641b201bc045265238649ac8d891af600dc6c840f781ee081402889f881ef014c5ca8d3700b6049461182ed05ee35c402886e907b2355c1a18cc9254627da02dc051006a257401a820512c61c5c69b805b1aae0f646b88053172a014401680351b120a9417b8c2308b635ec32b84a52196346c059943923e101a617682cc80b7014c5ca8d3700a200b402d8299051a341455e8e1b104a01a202dc051006a2572029c205005a34dc02880531a36016c682815705360a5c6c48d5701ee24cc412836d1f5903de0168053059a03dc01a803f12f5055e02d8d0501ee016469b80531a361aa4166802d007e014401a8fdb245a10bc22a8d891af6192c12782e308fe1e6202dc02d0452014c16680f7097200fc69b8051006a2d045a1828f1d524b6c02d85a5030211346ab858505ee0d546b8839d25460f6453740f780a60b3468d802d007e014401a8b411686308c0598ab51a0a0a3c96d845d00b610bc22a8d891af6192c90c889910360e9c90e40539a6e014401680f705ae2fb411a8d050ce208bc0ab8c232426048405788130fbe014a0abc03500b2055a11ac02d05ae2fb401f8d3700a200d414792db08ba10bc22a8d891af6192c90c887f105a41841768c22845f00b407b82d717da34dc0288671045e417c611422f81ee08bc70d88251a6e355c02882f11c2a35c2117cd370ce24bbc6ab40f7805a266c6c480f7052e355c117875b1b2108be016803f13e90666016875b13ea364207bcc7b0059014e029802c81a711fc3644053819a034c019847f23e635ea028c02d00a200d4a8980531aae06643748d6680a700b402880451a6e066413186e9006a2d045a18287050a09b46c48b951a0a033c75492db060a16940c3844f06b21612028cd37005a014c5ca80f71aae0a1c02840f7805a014c5ca84ab005a06646118d3717da04840298b9501ee00d432e8d891c3a341402e81579f0e32c207bc26318f5014e0cc8c231a6e2fb409082cd04c600b40298285051209bc0148d571b12341432e867905d62c0c11f8c590332308c5f680af005a08a4374804f05620ad426383431ae200d44728d49044e055c3e587e701ee07843c8877d0ea106660168199172a08bc69b8575059908be69b82630512500c6c44199805a098c0cc8d37016a08a425c822f042e3622117c03504c600fc9938059014e16945a08b43050e09c46ab8d0505ee06f48af8c2b084247ea10bd403005906660168d37059a0bb4682827100a34ce46c4402d99d601440168199042e2e5402c806504c62d045a1922d1b1209ac140822f1a09085e13d8d36833300b40288ceb006a34dc0bb80651962085c682867103322e5401d8a991b66468c6bd847f046a253c404842f1c3640fc9778293837a355a0ccc2171a0a32c4028883d00ca05dc0168ceb006a2d045a181991882316419c8d91065a3524363829303e229b4560948d073637f2149c065006a482c10283f309fe29b210bc05105da05da0ccc0651a6e00b46758abd1c9e085a01ec4a5008e31c2016c051005a2e5401e806503320a4c028802d172a00f403282e719d6362401d803529ce40fc2178aa31b350b9e14e8199a9ce271201ec051005a2e546ab805919d652dc199802118b200f40ae802309720b9a016cd3700a205dc216819900a20194675827b1b0604c40168035166e10dc6bd8295808e25ea0ccc17719d609ec6c1813100a20bb42c6405199d6308c0328d3702ee01445ca802d04f60a546c184c301f621ac4148825101a21f430e91f881f734dc6c18c23024a02e43748b41168603ec0cc8d570622341459b94b1087610dc3508d891af60afca7184af093e546a188cd371b06308c26181250dd200d41888ff528710c4691a898281f7360c261812500a603ea14acc231a6e01445ca812519d609ec016805300ca0a540c980770fae202c18b8216852b308c69b8051172a01940bb803506220a520ccc0350332310462c43179a6e308c0288b9500ca00d40bb831187c235ec22d87171b110a562708035009e32c495e821e842f433411a8d89190635ea028cceb1a6e0a5402e8d0504ca014490788131016085c032803b02ee02e401a94571af62a8c11a4295842e019401d81770172308c69b87cd19d600d401287171b1209f43368311014a515c6bd8ac1046a32c414a81b118b10c4613e864d006a10bc2898455243231844078d7a852b2d045a188091c36484c6828333045f016c6ab421780ca05dc69b8c230dd200d46c181290986085c7fa8968842f02e41884127885e1dfa07ec3451305033e4be82d6818f19641ea40698b520c5202bc26f00aa19fa01acd37019e2e540348d7b018e360c21b802f00ae00d408e81271846053c07e8b9500a635ec6c18437005e3624232871905123d2c17c82ef0e021f546b88d1b15021f940598485075e03da07ec0530e1a363c26183d71e961f543ee87db0fca21f4436882b01fa)) (q (ReplayFast.packedGroup 6 0xa0649f89df049e0994502824714020d9c61b872b05c109b600f82b1049e099450282471402064c136893f13be08641d783c521f22c8c65288df06d61eac64f86e91b4909b61238a01049e0994502826b8372280a132c7b904ca50644ef4265849e0db450182471402102c79589f6849f007c4fc4247803e27e43de883e846b34cc5c184371a6108be21c8bea842f2e3c2458b50841300ec01f8064840b00b467a827d199507de2e181d9156107d600f821929a1034e00f87810ef61f22034c06906a60d2406941e580ca33640bb41d7803e48ba0ccc05f07ba297a027c2d30e2e34d403285211c0e34c40278a3708722e0c0a5820c809f019423f8487009e461407d40f9803e28aa07bc7bd012a017ca97409580161ef402f8a4a8093007c51e8a31019a27bc3d180f714020ddc34688d50092025207bc01f14620db400f8a31019a27bc07b8bd3144503de00f80cd13de041c4938260819b042406680f71d86288a07bc01f1e2228c2066c01f14620de46e24049803e041c1848049124e29740668a0080930c2402488ed1409012600f8107013600841308381290648ac3888bfb009103369c78261144502561d78e9f012a3d749a587691446296c15883c52316306204ac01f124e041c3a585570b16165479b8a55147a288c81288c305620f14343918b0b622782021cd5d1ac6122c5ef401f8f8e0254021801e809f122c1698d30808703340218283028a025402792d10c9d033604a8bfb009d025607c83b701f20a0c021869b009e0fa404a8f1728fe03dc97386bb00ca05c42a28f8312bd010e02780cd07d2025402140efa24610ac0b540438d764b9c077806500862a8a0b7c953152a284c49740cd8f8e0334027864f003d055e67994d4819b0334027828302ae01145549513263d055e3e3801e81f7055c6c1406f836a424c0d2867c803f1f14037801f1d1a013c637925d138e05bc497401f809e1f140378c6f01f203ec4df897706fa1cfc00f40fb809e08141f4873f01f5007e00f804f0592079415e406f83321f140eb806f14b6013c3e2931d0e620ed20ebc04f07d2033407c8f1725ea23da0ccc7c5009e31bc07c801f137e17b42a7931d019a0af41ce40fd85a60002024c001059a012407e8b6b0489055e91f8be882531d6c091cbeb05a634d207cc0f90042013c1f48283024605dc032846d246e025435d92e7017233644ac8c410932283c31b820902921514a22412387d208140278c6f009209144fa862901fa4d0c1928b6b00360b3483f80ed0912281c74640fd8092091431389f501f6336483f87f3058e34441958d0c81f74c0c1da87f306560b4c5ec4049801a003c0228049059a4c0c15f8637064a4a7c169945081f3013c1f481d702de03de35d80d381de4b9a066c3e7050502be36c817680f71894318878e80d30d241a986ba80a307646a140378f8e1ef401b40358c6a183c3e4402da39a34d41328ce8800300b401a820512c60004016803500be1ef44b840378d3e258a000c205196200b401a8963005a00d44b680371a6e00b40008d8f006a01444a8870f0e1a1c0c6c1830912ba25a427484e512ca259c2d280a103ea11946378aa280a300d40c9821e806f00dc0008d8f006a1c3469b8d89051209c413e8051172a34147548cea806f00dc016803500d2259c4ae896d00f617d427285a5014246ac4b4407b8002363c3878d8280d300d410f405185120a1c1498b94806f014401b8035043e01a469b803505120a1c5ca8f611aad01a6016803512da064c23f895d01422e547748d7b080625ac6d088871b9e1ccc29b4051800201446c74037805a00046c78035006e0144346896480a71c244b640379a6e00046c7803700a31c346c44037805a00046c78035006e308c4b2821f0436258c0fb8d710e1e0f646c18d57087606f45ca403781e21f3401680011b1e00d44b2821b12ba149c4b6870f1b0613a470e89691a0a0be48c0402d8002363c387802c804f0114013402d805a34dc6c1812f17da04a46118131172a002c8d1402d8002363c69b8d830252308c0988b9519620bf46b88205006a3d8410f821b1aae0f643868d89050e27e405084d50e921b4a013c2f502ed00060138001006e360c028802d0dd200d438c899b052225f45ca895317da45e44c08d7a804f00dc028802d0dd2341469b802700a601a45ca8e2d00f635c41ec8d5705321c6203dc07b000200b401a82f107760b3203dc069172a341402980371b0600040288c232962390c3548003015e346c07d8bec80d334140138001005a00fc4cd82971b1206646ab405b87b212da029cd37000200dc6c1802d006a04bc09483df17da25ec61140279a6e00dc6c1800100a200b401a89531af6009c097812902622fb46118b950e261e64938897d0c8a11fc217824f1b11009e016800112a635ec01b8d831a6e01443748719117a266c1208b95004e10dc59b4001806e360c0298bed000204bc69b40018002016c682400180a62fb40288d37062a20a441387cf0fbe483c00080050199016e02d805300d1016e0298bed006e360c028802d0dd200d461180af0986048c4ca8d0500b62e5469b886b26c203e202dc229007e0a3c07e4053806e1ba40298b950e3200b414d821680a700b469b82d71a3600dc6c18051026247c418a8003000a20a441287d9126601ec682843b22ae) (q (ReplayFast.packedGroup 6 0x5da1dbc2071509087638c82f50599007e00f821c874f007c248439b803e12821cac01f10e90e1600f95228663007c1984383803e147a1bec01f12c50ade00f82b686d7007c66a4363803e4f92083c01f020d0d6600f8742869b007c7df4345803e25e2195c01f1ca90c5e00f8f408613007c4e442c3803e41b215cc01f2549086e00f821a8433007c10c4215803e0852127c01f145907f600f8a1883cb007c51841db803e269a0ecc01f1465058e00f891282b7007c4874111803e0e1207bc01f13c9039e073850b00624db2073c0310a16002c3818117059a039c7a284210b420f249e240e7822e1c0c11480e706060a4412740e7801600c408b82cd0e06142c11480450226006c08680e681a70f5435d40318e2200c2052c8930546091a018c50b006237b409a800b01ee029406940f79c0e5472052c50b006237b409a8ea12a3900c6285800b006200ec38580a501ee468c8b48ca122fd03de285871d014b04e40a2952c8063056c06982d9007e1c2c36b80310a16002c07b811121a2029481f842909b904460058e51003e08f42858df3042a044401f87ff099d03de069803f047a1c2c0ad83970a16002c07b8df30bce06f40d581b11312394c66f8e35263a174c23d816281ef034c385815b0dae0e5c01880370d7e1ef4285800b21a21cfc0ec805f01ee297c1618a5883b3142c11e803f03b60a5c0ec41db814e01641a241d9803e00fc3de850b04860a3c37d83a911b64d320adc8d3022e4492018c01f0f7a142c005850d0e161f0c069866302b61b9c56c83bd07221abc37a809b23ea136c582813f0ac62f2c01881bb11e5056e069870b0a160b641e4930f021a08442bf40d3822e0b7a055c01f07b6269a029c01f00a6258a01ac01f00160c2401a86d90f9100d601a806b98de019201ac0350016011c2528c6f02ee02ac18b806b02b61c6406981d903aa0794642862f27ae04240a981f304ba0c1a069c01f01a5056e00f8177016e35340ec80d280d700d40558317048e31bc0bb81fd02b60bd4035415b98de02ac0fe80471de2056c554892480d7170c2ea80470f5e05dc05b8d4d05de076c31f863300d6224a0adc01f18de00d425280ab062e07f42e185d5008e1ebc195824702ee02dc2e485cf00161c6432d82b902b64e44319839902a606d486291f725ce2dc46f0871f11990ae638c81770b92173c1a681db0c7e0e6431986bb02a601ac0e082b8869b17242e781e5247a0c1c31793cb0d750cae0bb80b70ba617242e785c305e60e5438c81e5272248f431786bb069a399218bc0ab18de05dc18b832b028a0bbc38682a28657007c63780ab062e002c01a8309016e174c09d832b0406170c25287190f924da43b688690efe3d02195c01f02ee08640ec8d4d1fa10c5e6378924815700d405b80aa86132b0c01a41fd8f9a12c411e40d38432249201acc6f003e0c24195823d0e161b64365866103fa002c18b9125006a034c3e482550f66282a1aad3871c910cae637830900c907f6184895303fa128c03241fd8612254c0fe831795ca0194a8c8e2a83fb0cac184895300160c5c00f82df017e38a436c800b0f921ecc0fe84a086570c24714832b02021c2c00f823d1c521b64330800b0f9200d43d98eae8657254c184800b062f034c66643098612002c18b82290cd20cac19cc6350c1e0cce00f87c886571bf418b89530d2612942588718862f0c24258800b02ee02e40698a0e861312c4184846d062314ac1b18e04861312c424f84af0bae31bc91b42fd996a319419c8c2e85cf007c4e48c3317ee30b47098c2883c303e40f0813485c3007c51a42d5813a04d2164d51d057b119409a4293814204d2141c267048d0a0600f87f884d72fd45b782b1078a329461b832100c24d62132c01f0061098638a951c825300040949302849f4a5445d86790cba131a0fec01f14fe07f20f0c3f7145d04d600f813513ce09840f0826b147e093c3de88f127c104d609a8a1b04d609841328a3d147e0db4205426b8f720782132c7bd03c30784520413583c2098452087bd0269078613081e100be28f20f0c2610c0a0782130c01f1451078609a938f143504d609a81e11e56099209ac9e703b204d42c187b9049e28fa09ac01f147a09844b289e70b220f2c2c380f1023228e412784ed147e480c3bd8d1f127e224418686ef0fde28dc09a86d91e8603240328d7304d9099600f8261147a29044f38965043626742ae83af13524eec1e282470702273a130ca4104c2530c51e88ed13cd098674b8a41003e28f44f38107075e3bcc51f877b04c228dc7a1872b06da0b82130c3af0aba245c3a58a390b221774603931521d2446c44285b30dd2098407882471ee2272a127c24f13ce099400f826b27c22902135c01f147a177c4638f4d1435099651e826503722902132ca3d04ca28ec2cf852b0306180c48b8a390eae0f4c7d8884d249a25941b383811fee42d41234265803e28f43c48a390a66099450d83cd12ca13b49d4873f058509963978fa51479093e3de805f1481087e00f821e848f093c12389f704ca215a123c01f049e09945028247078a09ac13689df04320ebc654426d803e3d32135c24f04ca28141238a0104d623b44ef426b849e0f1413582471402505476191e512ba03c41c1426b849e09945028247140209ac1e2826d1342061c1408b8b05a9) (ReplayFast.packedGroup 6 0xe052807f0006002c30c851d026a381c0354003806601fc0018005094a144c03ec13500d72d9465784391955001603f8037000653cc01980450e2a000438790cb18e201ac217821718e632bc1198cb2800700cc03f8003094a144c09a8005003f2e0c1028d34800b01fc0198003094a144c09a8005000f001ca898b7e800f544c68c84391a290016019807f094a144c09a837d0e1e0f4ca74847f0e2a000415482c705d209e411986511af1000e019804500fe1c54000870f219601ac2178217000633d46838d0319e20d3c35194e921ae191c11282c7080e226444f887f1872206c43e87db105a2cbc15586eb0626001c0028773075a188c62f874f1d45000e0018d351a72191c4274003806e049400f86a50005007e01b81251a3234746068c710465000e02a82c70476362c6108abd2a2e0ab449993d91026000c3ea881d00fa0aac0c983ad003e35ba11dc2c705c5085e5c18b7b17262dfc32382c7116901ae09a8e070a4a0df41e984c10d4653a477c8b8316fe1bb441c82c7279100ce03f871500021c3c270806500d600cc01b823f042e08ec69a8d39256608ce351864700aa08cc111423b80aa04ac5dd8beb17de186432386a3157a08cea8b88130f46220c7128332842f2e4c5cb86470cde085c026823b0e9a10bc119921884771a8c337864708fe08ec36242178cde08ec1244033823a146c2908e07026a0df41e9824d17062d445c7821700660342126c055241234d42188d3080d701fc38a806500021c3c091824d026a09fc21c806b0a36013c7038be684ff2e0c1698b5080d700dc38a8001024610e413f812b00d62f9a13fc06b1a61093600081230c8e10bc290803700d608fc337868f1132226c70d8883044609265c18b8f16a241745cb423f96f633d40958bc8833b087c106407f85920924157832f033a01fc07f8c6f05bd03fe0a7821d0cc22b2c38580bf0d621b9c08687870f361e7c062824d029e087405f8a9b0d6208f41f28355098e1ca4539823f073202c657285d680ff0924157832f029e08741648249055e0cbc0ce82470546381c833859d1c920f94217804d054a053c0aa823d023a1c2c7cb864901620d3413f80ff00fd09fe217811d1c820d4403fc219032601fc3ed827e86a30c8c7e9434d836605b40ae8ce3069a1ff20cec035033a1b74a3d82cc865f0b24197803501c10cbe01c82a3222200e41518feb065e054c15282ff070208641c28c54865f1c6401c82a30592381c833859d07ca19a48cf8047016a0cbc72042e38c8e0b8a197c5ab102a48e2157c2c9006e51c4a7f80a5234a0b24a7f9471016a2314000847f006a0b5c13c82af1a6a33d4699901d1a110abe0988d011b02119c68b427997062dec5c9846716fd0926164800b0492093670380a484931f0c00585fd059210bc2d084690ae609e408e8247014a01340ef8613055e04ec7f5832f000229cc1248b8316f62e4c70e8b5884930d3c02a82491a6a34241268c10869f33d46058dd719e10cbea9382dd0d5a1f4a157c2c904f20294026842f0f86053c13d82cd0e1602c408e86e1055e09fc3ed82cb2102340213fc82b04fe0c5469c42af97a214c45e4427f902e20ac912831519e902c65c18b91172e2dfc0588b5084f70bd438c839105b109e6164803728e253fc00591a482af2dec5cb8b9129f62d620a6c15106f600da08bc14d022d04e61f882ed022f43cc01b40b382ae4d4201cc039016605140a481171c320b2208bd403007101e631583328073091c0598145027204ec0a4803929da040c1348679022e000409a8b71276609e413d807519ce302403c8ce484f32dcc5cc832f11422d6a01cc2470166051409c8ad70276045c0bb826929da040c1778679069e00040a4811d085e09e456d8b5916e62e445cb865309860d447328b8f090600e41cf42798cf20d3c123827b19ce302458a8ced10964f2c6724139816604ec1238145022e05dc13494ed02060bbc33c834f000205245958b291a662e0c6088d3910964f2c698411799e61c44a7641038206045c5c1827f19a5045e142827916e5040e5c48cdd04f6349a059c247191a02cc679871104f902ce646824700021f341f98b65007604e40a38bff195a0ffc38c8caf0dd20a1c1388647193a31cc17c834302061c0c177811729aa320480a839d0166287c51184e5055d0ffe00083f316ca051c656803b0f9a091c3868cb307fe033c49293d101c20bac8dc81031956120c13289e887ff00043518147195a04e45ff94d51902038472d91b9104632ac3e8951087e73234123827b05123194a018cae87d304dc266843919c90f9ea878d0287bf05dc05c80ec84eb0a1c13a8cf487b73554693827119f1081621c8d30805b00b41028d0284fb319413e8cae87af35446a984351aa90986388826087a72e5c6be84391b150df65bd8cff0872340a0fcc521026906260c481f883bf37cc0ef40eba67234bc0e5408d811a04d2029c421026900de01b947900a60f4ca3c837d12e225b40758951043e2674753895a81d751e41be836d12e21d2c1e9896d11c623b4792895b01d625aa1e9d47906fa25c49c78960879b168409a43c99a2a345c21b843516fe34644cd83bb8e2205da1dcd31509ca518444340439192010a08bc5231be61f0c3de826513e627b464a89f08063045c01840e7808e0192018c0e70062))))) (q (q (q (ReplayFast.packedGroup 6 0x169410c888d0a421bcc26b40df81b200d455f40d983c2012610094d5040207cc0248feb124901260f980df04020364024824d024501260f98201005e05dc41d8c6f0f420124040424d93ea2492100c6d903e6001c01d80ed08b244440178b17127a1e5c05d41f3841a53440f8c8d3000d04e609c80a4819b07c40f985e2806703e427981e4805f1e7c2f785f1019a419c019824d04ca00bc09a816f086a03f65f380fd1a6105be69a80fd17d500be01980cd0f3e0934003816f0bd60994106813f059a13842e1809f013a00bc10c84d7040109963cf85f1019a001c0b78feb028a5352126c0cd033b266c003416f8f3e17bc2f880cd20ce00cc27085eb006e50e411f8135033a1e742d2816f13361974231842115921a742b3892e82df00dc11f813528721384833819d0b4a119423080a1084205bc564423f89ea13c452340cd8f3e1e741a080cd00ca07860a28006819b1e7c4924033806603243cf80650bde17c483380330f3e03342f580070f3a07840a580c904190786064943b125e0dac10640cd8f3e00cc06480fa8093051c00340338be200cc024943880671e7c2f885ef00ca419c5f385ef019a1e7c07d8521006617c40f040cd806e1e7c07d879f0f3a0ed438b806517a20c2c1238007052e04a2019c5f1006600dca1c830d17a100ce01985f100931e7c0248c63000d0126024814929a900ce3dc85eb0bb217bc01980cd0c122214755824d177e09942f785f10a42143c09a826904ea08fc52c92632822288213aca4b24c6504450e423f8a7237440b2872b047d09a64f689e9162627aa066c5eb019a27bc1268264819b17ac06687b914b909363cf804f81f6052c027423f8bde17c43cf806520ce24ba11ac20728520eda0ecc4ed1959066e0ec819b02ad08be1e78ca88423084401b4205806e0844199419b80be4f0a0abd479066504de15a803c81a71a4c34c80d30c5902de3a9803f00360c8c2558902816b0f6c13a83e71a6901fe0bd8193020e00dc1b98e9880d33b44825900f0335016e1d487e106b1015e2d2813480ab1b6c36a82d8807b1aac16f8177007a0154181830502ee01a43664055a3462b1c368403d82ee18dc31d862f000e192201cc2a1050500ce2c8858b14a900be2c0857112a6266c2304027991a2d941448cae800f00cc0038027008e12c47508661083614ac2ce9439170a03b405b802f007215e42118449047e29a42f3853f0a820cbc88883350686352a01cc033000e009c25894391d42106c2ce8bb3007100be38a8006804f009c0038261026a14840174027800e009c017c7110591009e00385530065001e00380270066015c02d8495003e015409a4027804e00bc01984a52871001e019805700b61254013802f006e001c01e84a507c210f4092807e80b700cc01794390066009c252802f006e11fc38b8033000e1ada02bc027005e00dc019817707c2015c38b800680af00cc013802f02ee0f8405c8055026a007ca1c8c410952311c1a080572492517c10f892480af1964669832d1742348a02ac033004e00bc2899438804f00bc01b8001006651c405a8055159e25ec1b08137008e009c0988d311a7237bc176884704d2321c67a405580ae10bc019802f006e51c405a80011a662e44494830b058e310468b8c5705ea36141768d0100aa2af440b88190fb621fc62f90d71aa62dd46c04057806600bc01b9471016a04d402b8acf1251015e0178057006e00cca3880b502622b3c09b4057806e51c40198295046901260008d3312520b1c7f58d16805f012401a8033007244bc0174049809e00cc02480570e321a7401c40578066015c0bb804905de09a402d912f048d016e05c853a80af0124027803318de0b24897897c809f146c2908049806600bc0238e0707bd00be09a8033000200bc0058523046a0b4416383c9009208bc7f58ce480933fac5b9402f826a00cc01c82630002013c28d82c9046a1c34168815700020b4409a8263023a012421b802f1b0a24a45ba82911aa63404716837900ad012609a82631aee35f467286a3052233fc02a8ef91e2a13a4024404f826a00cc01c8263023a000402787170e1a08d416882c7079208141178d771afa33943518b750522354467f805b296235ac1788c1c845f00cc21b8feb12510816168826302af2dcc148815702762d92027c033059204f40a4870f103d00ce0198205000209fc1268277026a09e455f804f0e2e08bc5f3427984ee04d41268205000209fc07d8235086e0b4c5f34277840a019412682a90d120b22126c033049a1484126820500ca254c019814f0d3a0872126c20500ca00d47034205840a0b7c12682ab24860aac09a82050e220b0400f8277087209e2155c24d0553148401942a38d2204d213ccb51058a2dfa13bcbe7058a3452126c711040a0b7c63782c884930944001423f8b821ab431a85fe847708f471580a5009a18fa119cb3f167610e456e422595b62ce421c8b3c842f094412342058e2200cc38a82c9029e00d417680fe825704ac5dd41238be21e1c3d04033806e430c10b82cd05da08fc000820529fe1c5c01982770245085e01b871529fd0816a7f827f0e2a000203fc001026e0b1c8658b7e800f047416494390aa6144c000813505a20b1c00383e880fb144c09a4005823a50e2001c07f0066000c290851b00720a8c703814900f9) (ReplayFast.packedGroup 6 0xda18ec5fb0b4508b6116887886270e041bf42fd884e426a174c00d183102ce059944085c7017c199407b80f64292169c7210f090b462ee848c832b17840ca42cf801a126a163c00d1635013e2de804e80ab198c02a42c58aaa0b62160c00d07d50afe0068d0a855f003450a42ad801a2fd2155c00d16dd0aa614490c88543003437340e5801a039214cc00d127d05e60068178852b00343674289801a1b92053c42f014d0a0e217841284ff10bc20c4279885e105209ac469026909de230813484eb118c09a426d8a0e04d2135c453026909a622a813484cb100c09a425b8a2a04d2126c5090269091622b81348127024c09a4241889604d211dc4490269088e223813484031a7409a409f813e04d204cc099026907de202813483eb1a5c09a41f1889e04d20f7c45f026907862288134810f021c09a408b811604d204bc097026907762ce81348347109409a419d884604d20c8c021098d05d631b83be82df00345e0414f8ea621ca096c00d0665048e1318c9d023f0a5c083c28d0532000a07fc717132103f628e81348137026c01b40cd8ed21f0c0cd40bd8a2204d200cd4790666008400c80bb03fa28bc91382e0817700341354019a8f20ccc006802104d651e419981dd0b3e17bc0068397004202ec395945b0a961e8400c86350cd21ec488040bba8f20ccc00683970f1200842c8800103fa058c0ad82e120fa0e3441a88b30c8e1a946d5831d0bba228c07c862309b21a1409a409d801a18d4091402f8f8603f4006809d20ce013470c828d04c63dcc703859d085e005401786030af208642348af5160e2b4411183970e1e20645848b0b10fe435a017c0fd001a0274833804d0cd22ddc70c828d1ee6381c2ce8311045200540178c670e6e02f431a83b10b5a033405d838f24de36cc07f40bb802a08a4026831120ce381c3348b77013a03f47b9800d0f8602f431a802f18ce0ec439b85ad0b3a0fd40968421088e03fc06480bb023e0094083814f13de267c4f489eb0b2617741dc414f83aa1acc38c412d8b3a11a4290898f01fd03362c08191019902f6833804d0cd22ddc0178c6701fa38647b9809d1c0e16741888229002a108c724904518263ed41c18643069606440c5812d022e02c426980bd0c0d04b600682d71b664c7a017d067009a19a45bb809d1c0e16741888229001a1ad46718f39005e3ed431a8bc7024716b43d0411f931e45a43ca918c81fb381c34a80fc81ff0ad416640fd802a38cc70c40cd8afa190c0c5818f01760e0c05840c3823e02860a78036813b005402690671c0e19a45bb809d014102c61668023022d02862ce93a10b610276833804d0cd22ddc2d88e070d3a027483386b5009a19a45bb85b1009a19a45bb8311045200341cb87a10b8e01bc31a409da0ce01343348b770b6201266e98e06802b010400a80490cd2419c7038b77014216c202ecebf18ad012600a8041001a01243328fe11c46008402e86cf10050176006805c809300341cb801500820034024805d813a323a024c015200217bc9db854b0fc64b9a00ad1b90082003400a803f0092105402e82b302ed017602e80b122a60192058c09f018501760068c8e809300548dc804900ba02c40a280c3848e044465140b1802a00fc032405d8092091c00a91b91f7201740888266809300fc00a8041001a323c2f7803f002a0104006809f082e3f843a686291b760514880934305f900fe0068396802b00341cb8014805f500463340159c0e01043348b7723e6419c18882292372005439b925e802b167411487a118ce171c31a816d02b23ed2006c03f00920194003800d04120912006c03f00920b340328007001a00bc33387a10f0e02c47a88c4d002902c601f804900ca199c01f8049059a00bc3d087870036001c032820919322c740ba83288093012405c8007001a068a024c007007e0824006802f02ee0d1c4cd8049287254046378477180602ec9ea8795052e0dba024c03f005e171c12d403f807e03f435882bf018625340248007005e1e5c4699519016100fe02487150bee0b7c3318007007e090400686d90f8600dc11f8293019903f600388d300921c5416f802f05762b94a8c877b0db21f0c07e81f707964f6c3e040fd809200341cd40498db2012206ccb6321ea04b45dc40cd843e5102027c5cb062212d2024d439001b0124388800c809301240f080490402003402782df15ca00bca8c87971562033409a91d1238210d406f80d9029e0bb4082823b01fd037e5f38ce5059e34c206cc04f001a1f0c3cd93c123a203643ad94c681b3003416f8ae5005e54643cb8ab1009206f413681f4819b1484066804f05be053c17680a4819b013c16f802f001a2b94a8c879715620aec11e8049027e024c043863f0bae1b6493f8516817f07bc066404f83e2003606c8065001a199c02780bf0a4208743d3814f013e090205fc0d9033a0192027c0d900ca037c02481351c0e03f4027819d02dd003606c82cd00ca1f34024802f0f421e1c0068c6f01fa02fc09a804f02de197431a86930481013e21a804e817f0364166802f0f421e1c00687770ef201943e680bf0cba18e412040bf809203641668f8f005e1e843bc87770f0e003400d812300ca31bc3e189870b0202fc100c14b000d02fe16680bf003600343e6814f013a086438c82f31119048e3e685710b42)) (q (ReplayFast.packedGroup 6 0x4e3c07fd39713e50366014824681474e9c0044029814600a45b240cf96962d8c01b812f16d100a60148c7304de3232059c0d9006d028e051802927a102a605c921681474ce40594029816600a499c8c8d01460bb4085834302f1028e64680290166098c08b80cf16ca0a1464e834302cd00f601d81870c86028c06b4029805200f41a181ae807b02cc33c802904c600f40b380c71dad00a605982ed005214640a6402985da00a407f80ec8053097411592dd056a0bbc17580b905da00ec26f8643016619e411582630152196406388412a5200a41af40a98c5a0d0c6a581b7015200a60f781f1005103b61ae81528167323413e807580ea098c0d0819701da33cc331812101660bb41de811682430b640d740ed81da065c0d0807502420b5c0d7c349006904860cb82cd177632bc64682ef05da1c645ff81210d1a07e2076c197191a098c18580b305de083405c8719008a0cbc0764197832e32320d0cc8d00ea0d0c0cbcc7304e232ba0bfc71506f501d603a8c8c82f70f14004417996ca0a1464e4167806a0d248c3410b85ee00d203acc9d050e32ba01ad015073a0022014caff15fa30aa004c029006a07f451189090012064c5de8a2100ea00343dc8a27133a278c0c78251079e0a0419585d5058e49640bc8737076248e44374075801207f401a8a231216241c0c9819b1d1606e41d94029848e00240fe8375005201d401a8a2302ce28843fa85d90bbe17742a3819b032e2872014c0351446002401484e11d9e221442f826d143e01f450e846f0bba221c0c981f9042a05ec1d4810b03f649ec38781d101e2509c8a884cb144e1e94262417b806a288c004802904da287c0c981f9042a46b411789e2805307f401a8a23001200a407881a113c605ec08581eb1be22214869819b0f722674513410b93c600d40fe8a230012064c08587b902fd068601a8a230012064c0848119042a076450f417f9d16066a014c029006a288c004819302fe0854276927b2132278a0bfc035121200240c9817f0432063c1e781a1000e0d1c06e85e303464b3a0d0c093010e178a0bfc03503fa0024511859324f6054c4f1806d013e05ec12383750ff606842ef87f103361ee4085417d843232b201ac7bd144e017c0fe4019879e300200ac10d02f900260048a23002a1ef4513401583fa002402f8a22801326940048605002a51e4513803513c6086c00c8ed30aba4eec123838104a242340e2859f13b5006630280350032278a01ac03503fa0d042ea9479144e005400389090e9606e41b6819b1e4a0b1c510873910061cdc91c8295056a11e201ac00903fa287c2769203111222042c89479144e242454481b906da28840cd90c111a23dba00ad47902fe288401a81fd1212289c00a81b903350056468859f001a17bc2a5913b093a152439b82fd24720a5415a9265002905fe0fe8da111122204a3c8a89144d00d601a860513c6002410d87b9033633ec0fe40358c0a002410d8a270e9605fc1b381b703860e047928a21035e28742f68eb30a9216c403d840d006a04dc1ea9160835f13cc30591d50e56152c0cd417f801218144f18a270436242c483874b00da34ac131829304a2325c27a9211075222144448ef3235a44749568df11d5621540cd87a9001a16dc353877103ce110c7138f13007e31da0bec053049a1372085c34513c5015638881ae808707e415e400980aa002410189e3144607f4a3c8d608053287c02992f2801300244f18027821249ea004c04300aa288c004802709c213940a9810d143d009e6568717004e09241234009808601545118b65000e242c4838a1d01c2045c1968037177603c450f84e104b600a48ed858f083e221465e885f11ae479c0be817f08e2002202ac32304222a142f587bd144e0b8c0fe404380860c8c03682d50136091c02184e11446163c02a8a1d27ea222444088551515015619780438086015410891ba80ab07f4021809b048e0b54041808f00da288c0c382e51a5606dc346810b143e13a43788cc11bce288445f805482172424239810b13c633ec0cd8359801a0384154410b82160622172c08f013605140de82e526662002172c2e504f31b7403240559d661cac4cc40438136091c16a808f143a010c5118211150a37cc2f582790336015425f873507ee1cfc6bf405586d23f7c5104043943a026c12382d509de07f41b4835906c2023c04d81bd036211f402e80551c32010a1b0ca1d09de32b21acc2d5143a13bc0a28cac86ab199413f435180ae0b540e3434f85aa054a1a6c26d00a609da1a5c7ff004a068c8394347814200dc0848218865b0cb408680a0868304647db411d823a50da053c11d014d087e08e8e0c81470474051411b823a046a10dc11d0435085608e821e82ab047410a403782aa00da0a8c151006d054e0a9803684b7096c01b424d849a00da049c093006d07e60fc8036813f027c01b4087810e00da16ac2d5006d03860708036865f146c01b432d8a0600da194c50f006d04f609e80368287050c01b4149829200da09dc13b006d0c8e29180368283050401b414b829600da0a3c147006d02460488036821b043401b4109821200da105c20b006d02160428036820b041401b410b821600da06bc0d7006d037606e8036828b051401b4083810600da101c203006d023e04780368203040401b413f827e) (q (ReplayFast.packedGroup 6 0x1d411d88fd0436036203ac057048e038416b944504ea068c48e929301b205e4081404fa7ae07c48b384b4805b004c144800d00421c6437b83b100ea013c9ac8bab048e0bbc016404f801a01d407180db00160a2400987190f72008402780af05de0bd417980a5011a0a4c0eb810a809f003403a80e301c20a240098795001617c4010804f05ae00d414980570f5e0af409a849f0af2068c2eb891d0f6e075410d81c6806b3cc41988215193a00d467b85ab01d901d6009828900ca01bc10e80c3013e33dc1498331041d01ce00985f10512458c132902880df004c14482bf1c320192031c2151959004e009824700ea1cac1b8800b00fa0cbc280868d0ebe465c46088ef149d004e00985f1001a018c005832f191601cc05e945f00dd02f60398063051200342938717065e01f401080bd1e7204749c640bd801a0a2403280db02d6022499640738026018c144800d0a4e01cc38b80750f2a0194005832f01620e0435d82a70f6e06c4193948c816305c40374073a62e1ae2037c21522c1018e197807500de33dc1448063001a0b5c2f880b1097a11cc2e985c5214208dc333801300e61f0c0e4407380420224012929302d2448c3a093fb0e3e069a037c07d00c6003416b80b102da0a242f884bd08ea11cc2e985c5214208dc03980750cce004c05e8717019e01bc0da81c125261a2a037c21b030600849d0806f0762064492a812282db035405ec619019d02c6006823700c60b5c03980750cce004c1448021092e05b4058827f0a7a002c00682d7017a33dc0ba81c9842a0cc464e4175801a0a3c11b82d700e6022418985f10436180c05f91a6817b4e8406a40b1817a0784132822304d20354058821b0c06060c2568584816342240e38181016105b603a812700f9057e02b859f04fd048e38f88f50b0901d603e8075048e1ee4346832f0a021c5c69a830f05c2093c3a58f571bd232e203ac00b00ea01f206ac215019d01d6197828900420b0400985f1001a01d46a58c8b0a4e13dc00b80210e2e19ac04e8255014d01d601082c10be2003411c809d1e86018c144825505ae0abc1fa87670f72004c270878908fe165428092d70e2e01d40f282e1049e1d2c20f80d506ce10cc1c081da81ab0954592806d087e214475587a907520d6a03ac26306da0004001861f052e228c6ac824b19f1018e00984e10be20a240068789004202bc03e806300ea03943dc81c31f1e002406a815f047209fc15780db00161c5c3878595024605841b68d571aaa35046ad8d511ab2089c38d83ed1c4d05860f28a2f05c2176c4598fed0e9645b407b816507523f4c19b4123824602ba0afc5f1051202bc03a81c301aa018c03e84e1001a090c9948e190dbe0384123800b0d1a34d418781e5198228ba03ac289001a2eac057816d02c201d401080af0cce018c89186350e821c7c0068237002617c43d787172482048e131828d052e000a077c215193901d6198812280c7018c2cf859b015e0cbc38b8215066201d4091824680c70a24031945b094a0b32031c5f1001a057c0b680db094a1524077871700c503be010816b051217c412680af04a64c12031c063015e057c0068021051217c4126930502da036c252854902d602243ca80ef07621c3c0ba4063815e057c0068021051217c4126930502da036c252854902d602240318409054905b614482cc82bf057c0b0c289001a0384166415f851217c41268331015e4c14091c00b042a048a009c01300f901ce2f882890b960c4425e401382da004c0b08dfd073202bc2ea807305121c3c79882cd094a057a0b6c01302da1dec3bc877505a505b6009800b051205b42528497024e096c20792890c060cbc10d80651c320ab46fe8317002e072212dc0130cca003413f800f009a096c6fe416d80e600840b680bb210905b6387832f0026002c144815f1e620194a46860304362bfa0afc7230be20a2400680210e7215242008e5702ba05b403d880304e64992039c0130e46002c2b4856b0f2a01cc3a0859f02be005c0078161291a0cbc10a81c9823a033a0afc0130f2a15ac2b48dfd02be5234156415f802637f439180730e8214f43ca856f0be20a2400680210ba60e641c984bd015e038c48e930504ae383c7b9870f270e49941d8407380261e542b585690cce02bc0398161073237f2039c289291a0192009c5f100420b040728325002601f4039809d0e2e1c3c3b5401380fa17c414487e31d7a008416080e5064a057c00780171e86171c842800b001a01cc04e827f00261d6433e82af0b0a038433d80a704860b5c0e48da50549072608e8297269a07241618302814f029408e88ad014d01ce00780170e2e003412e82390cd2091c15780e1014e01cc3468b9284bb0a240068c8b0cd5096e15880ae849b466c4a24249808a485a0f5c09703d508be2c081ab02690836158817683fb027c06c41fb821205420f7c3cb194902363ff8da90bc602341a541eb8116009200ec2b3242d004600e8011242e08f20f3c2b10011076604d80d8838b0ad435e41c38b7e17443d041af853200220d0c66315b1065e4a5800882f306cc10a413189ea293a095c4a329c9033e646812b16c902ce65680cf016604c401b4167813e00da090d4e501ba04820a6c17709620b7a097c1a31b5e04d2090c037013e0244a72410b8e560ac4004817105ce) (ReplayFast.packedGroup 6 0x4dc026806f003a0c047be83070152005c29f853d0566008c2fe80a7004a1c442004023860e3df4180804b1f5e008c08980b3020a0174132404b8a8a011ca7f8109062e0d1a00bc217048e006c09b804d003a0c047be830700ea02a414f82b3002e012c72980c3048a167c02780470179013e7d780230226086402781048097012c7d78023022604140678df301660994027c04f1959033e0d9815481870acc00d8ec11ca602cc05fc0470e220192059cfaf0046041410d9217019d005e00d8137009a01bc10b801d06023df4183824700ea02a4159800f017e028472980170bda3af4759856d065608643a280b30236038205fc15d02b221041b240a98082477c14e83890c5a15140694075848e085c00e8301056628341838f7d009a01bc00d81370e32153405282db0082016401f86dd1ed253940ee82410526027c05480c30af601e42f3861b0062055405f80750e4a175a061c681029e131a054c62b0d0202a2053c52b1082396200ec3cf042e013400d8247003a036c0a682f1014e030a06dc01b003a0294026806f01c60bc406d80c281c7029403782df01b7011c050d4e504010076026806f0036010400e806505be0bc406d94e501420a4c0aa817e81b7006c13c801d805a0104026806f29ca468c04f801d06050346023804105be0bb406140a1813e0282057c10f05660c12054c62b19a101be33090ce80b73a9c004404d809a09a4135801b271a091c00d804d04d209aca76404d8036012402d81490099016e00d806f008e013638a80648093006c64580af00360124023804101510126026801b0092016ca7286651a960cd47e7804900ca051c1a180a48183079407b807f03b502be00d80af008e0b7a057c04902ed02a628c813880df012402d404d80960124026801b0419016e00d8c8b0055013602581270036013425294e50c524d0c880404d8096012400d806480931984095402f868a03da009c66500265392015c06502ee011c054401b8cd2013405780c7003603f4057401b8092016c057806f2322006c026802b005e3864198800b03361cc490b809d1aca0a5c5b3406f80b602bc0ef8049005605543098669009a01bc2fe802f1c320c441148545261a53c4995909b1fa6031c1328031040204bc05f802513ae175c0608ba8818f002ca72405b897602ba015c0af0976012419880af03be3864334804d00560b7416b814502760384a72820104c60004001828d171234446938dd7182d00ae70c8263023e00ac017819b0e62012419880af03be082c70c8669009a01bc2fe8263062208a46ad8d2725562f74a788e0b2136002c3de94e5013e04bc5c480c3059609ec41583a50632016c96181ba805700bc02480af0cd238640cd87310662098c118868305224ce45c4875f117220bc74e80c71ca6382c94f878d189e33e49558bdd090e00ac068870d1ab1031e0b2833e817b03541a340af815e01240178e190cd20ccc19880c71c16036c82680bc81b7098c08340c78662098c0838d45033502c60cd83330e1e33f445290410012086489a8362815f012433484ab015e47cc19880b0817b086464e40b181de0cba057c6691c32012402680af00c6027ca72817d01c20e9c0fd40af80920cc433484ab009203bc33484ab1c320a3c14d8263009a027ca7280e108fe1b741668719000233e46938b1f05ea305a024c02d0091029ea3880e0809338641c08e190cd20134a72820120ce01242f38e190cd20134a728293005e066c0af80fd150a04d410890690e62027435a8d868093012470c8669009a5394149802f0336057c1318731014e0db410080af01620a3400140b19ab61ad40e540af830608bc10d81f8814f00bc0cd8e190cd20134a72829302be08a40f2913500120e049d086b516f2029c10082a4814f095c12c863f04e616bc1a981e88093012470c402f802600ba04ec7bd0062023404a805f09ce294a046c0f909ce093a044c21900510206123807d842a00a203dc2bb001101d6062917b059901ce0f7800880df0f342cd827e805b002c0ab8013805a01cc009869300dd004e0098073051200b43188625285e0b32039c013005a343c1448073054601d2039c013005a0034070800b009e01cc03d806280e70034071802d0c4a004c1448f43010209fc0398e190d2601d637e871880e73d0c2e385cd01ca00b4318862500260a24057903b25ae1c6434986770cea04440d48eb2805b002c00985f105120034010802d05823d0c0e18f8f013a38a40408359082219a432d80db03ee02bc38c936d045a01760278035843632b2016c013051200840168035057e0aa423a83b106aa0134032403580260a2403987190dee0a240098073001a038c06d80e1005a17c4005802107620d54a2287b926da013c01a800900ea1c8c79893431bfa017400b8343014d01d61aa8595004205841b682c907ae33dc05881b72a1500d63ca8719001a0084158829905560ba40b780350fee0e741d2821b0f6e16ac17c80890b124222039c0210cb218d438680730512003415a926480e7008432c800b005a003407180db01c2031c1d881910e3e1964a948b5320f602c2027c4eb026100b60058289001a008401681f504020f0403980c7076206445d8806f0e3e0b5c07080b1051217c4009800b0402015c01081f50c6a01bc00680e30f5e013c06d80e11762)))) (q (q (ReplayFast.packedGroup 6 0x3e400182e1005e1dcc97188d91d62079419187c31be6066c2408a2e807300b401c4041910e216c442885f22a23314374841d0e3209dc35f83f505a100f6016800d0336177c3b78dcb118e1b04525403981f21394127400f805a00e2001c00f000e01040018221007a08643e1802102f603b2010c02d033621140cc8a2f03b615dc07b4003805a0104007800700060084198807904160424a3c807b0b2244d40cd803f01020b8407c85dd1f6e46bc7438f8e810344d40cd803f271e26d45de8fb714b2174c2ea8f8f07621bdc0e2407b9ad2079203cc041043251e403c805f136a4d5c4f9407983b60b8497f80f68083080c108805900f20844007800703ce0884023819b0166006c02040798422080c007800700b201e4110820480f3079c06d803f016604ec5d882912179016603c819b0f72007e016801f005e00e607c82e10f26079200fc02d06da01ea001c02d0072080c10880590102066c3dc80030d061a4c1238371003e01ee9c78a4b14ba2a5c4f9401f805e0b8474f81e4800700e4040800f000e066c01f86fd0e320524007800b00860004112807b0466007c0e081ad0cfa000c1be8b4d0d1a09bc5ce88708103016401c8211040601e203dcb250516091a03cd1350e6207949cb89ee80b300e410880a906661bf406d803f0166052438c86932805011e3c483328083010c13082c902920b3201cc03901521bf40078007001600f410c87c304320cc4852819b24d206641708a2f0612443201ec109010100e6a3c803d0cf200e201ec03d007e01047c786fd0f861c640a18fb70431010612f802d007a003c37e800700161e7489187950f8600fc31780390e324e1c1948549080208643018754807300f400786fd0f861c5c1a3813b007100f637e800f000e002c8528333041649a40cd83dd05c200bc0554039860e0f3c10c400f8106003c01e8039005a00fc0a281a105be1ac4150865f0cc24f04199803f24d2066c15c872f05c6296201cc00f00b200f4388803d001e0104023940f0071011e01e800f028a0baca0782de808300f4007804104be503c016803d028a08f4324852f0dae1b3401f808305be079c15983330bfa084410580310c26031425380e507aa175c05386ba808300b401e803f027e0bfc1628038807b003c0a282cd007a1bf41778041008e01660de811080830b34177820900ca08f432e899b07fa54a41598087016e009201ec14b028a015438c400f828a052c01e800f00821c62007c02d007e00f4007809f010604fc0cd859504a23f447e5830307520b1402c8711007101661b38731221203fc170403d828a042c0a2803d0e160b3201ec297053609440078091010a051411e82f306b600f41598239020e009201ec02d001a01e4162803c801f0244042809f028a08f409f814b001e042c14b828f02f603841ad807b00b20092085c70b00c9003e01680db001e0a6c1478719058a0c0a007c02d00ca0b7c35881e705421a64037800e810704fc9538701027e052c08581ab037a020c0df82d526e60f443ab85d11f2a2e2c7f988f48217091c09f87011f321ef404440fb805a00342fb91c1058a03ea083c0b72471040e0ed8cfb133d02ee1e68276805f0e1c017400981760022077c38709390146028800881db0f0c00440e7870e0e52072c38705a5038e1c3864081c313f400440df8742002206dc2ad0011034e9dc800881a3329400440cf93960022063ca0d0011030e9988008817f0e1c46840bd9db6002205ad413001102ce155800881531c1400440a7870e4e42050d3b5001102666648008811f18fc00440819d86002203cc387115501d63c1800880cf0e8c004405d8642002202cc31f0011013e1e380088097025c04c8080808f02d412340418536019201ec1290769008e04780910112091a00ec0890432059c123401780ae0b5413a4013879a09d2007d1c101be10d48e8400b809a006c007800b0026010406888928027002c009825f0eb2013438c806f0d02067436e94e48027006c005800f0026224c026806f026e0644297801d05be005c1838059029d005e00d800b001e099c4498b19009a1c6403786dd1c46539400b401d8036002c007826711262c64026871900de12c420d82db29ca0c0400bc1dd048242da009c04d00de006c09b822b098e002c38c803f0ea6004c2fe86010665004e026800b0e321b74009806f1c4653940ee801b026e08ac263852f001e161412094ec802701340378e2329ca077400d822b0016003c131858100ce04d41ab803d03160b7c1c484de8017003c026806f003604dc0058013005a46e471194e50a56091411d8017003a08ac26388410046190c15983ba804708ac29582631cca3e543008ad302220d0c39488030665007611d8245003604dc56a87110f9a05dc26383390566190c2c280790e3e2ddc3d0401780260134037802d29ca0a8a009c01b017d002e0058013009a01bc00d82a30e22039ca724013801e098c026806f2a5208ec122801b002e04dc26393d70e22019402380130c36040c29785fd022221049f840178e221f32009c4af0bce388a007c04d00de006c09b801d1efa003c67e83ee801f0134037824700ea003c00d8013008e019436e82830401004e13f8200801f091c026806f00ea005c011800f0096028413280130665012e0638200804701d410b82470036) (ReplayFast.packedGroup 6 0x3aac0568f0d27a6246c525819b24c60022006c02d001a0c6c2c8800328f20074860875f0ec2292c341874709e6177478688871122216c74e8843002a007c37c819b007e00940108022804b51e400193971b4e27cc1f183a9031e0c3c1af8365051a091a00fc17b01a10076016800300220c6c30294790e56009c01e801d00361cc4399938f0336296400f803f1f1e17bc5b08280803b000c9738d4b02f24402006c02d0b22000c3029479003a003434187630aca1d2c4988a4b09e63c3444288871be220bc42d8e9d002a009c74d89f3006e04dca3c8931004e1cac39887330336296401f8f8f004900dea3c872b0462006c3988733033629648a1833a801b007400682290e5651e4013803d003600dc01d873314b100ee016800328f200f400d8037149613cc302803b0086167c10a89b5195a36c410f8a6513e5010ea2d8332807700b40019479007a006c01b8a4b1e1a221c74e81dd28b642c40cd4037805a000c30292cd118e08fc27984ed270207741a68a42804f0024398819a801b0074016872b00061814a3c80110e621ccc0cd800d007e3e3c0048137271e296400f802581de0a0200ec59121821d7c341802d000651e45258f0d110e20bc00e819b007e008c01082310679008e016800328f2292c7a48f0c804300b4187806502ee091c05c921700764e3200ec605002f51e4023401580060034843819a800f00b400281f2800700b400a8003002e001c01387bd0f72066c1b18cfb0bbe27a400e80b100f100762c8806d05aa026c9fa84ef048e22241bb868d10aa3b9c882400780060074003820101b1001e003801d0006010c00d8029191a2d946578c651cc6433200ec0070006007401482470046009400d80210149009600e80031955008e0018cab005a012432d803701ba5392010c0030092009417d8152803b000c1fa801d0d0601aa00ec003003a32b438b8cae803b000c21b8b64802f00b400a8017004203c402c8a5d148e017c4f783af003a008c4d8819f021a293a012c02d00de0482011c02d00ee008c00e8015002e016452e8927148e00840788003021a04040828a4f2536009423790031f7621844328a5510b623742f083f7091e032403f82e280ef00b40108141003a005c02c8a47000632b4086929a8047017c02c8023005a007400a801700b2297402f89ef148e0084078800300ee0ca409e8a4f2006219446e817300ff498c06d4077800601da00ec00303f200740498077806e001c06e401d805a07e400a801700b2297402f89ef075e249c01080f10202041401280771362022400e90e5048e468c5d388070402238402187ad00f71ba40054077805a005c02c8a4714ba005400182d503023eec1a88a5502ca17847c6405f8212008202cc021002a000c3e1805f033633ec08489f2804300b400b80030042292c52e83230f8600c46f981510336294c52c80c910ba01fc06c4021800649ec00b801500be27bc00a805f000600a41238021149e0ca40a9806d013604544d84021805a005402f8a47075e000c014824700fe138c20f80590dd232b412880210abe1dcc0e9883326fe0c0a02cceb70f59008638780a0802f00b400a8003002e292c02c8a4300f600844f48029048e01fc27485f31db201da010c07b004101fe00181f9013e054a03dc0f1021200b400b8a4b123600544f483af251e221427d819b240a002202cc10d005a0ca400b8a4b12360054001815102a600ec0368029048e026c04289ab00b204544f44059831a062200bc003002e0ca402c815300f300a4656824709de027a02cc10d002f009c00b85dd002a27ac529805901e24a3c44291ae80b3000c00a8029048e1774459805909de17cc03bc6e90141009e001802680b307e400181fd02a5005e03d80168043000c93d401780f203c4001801702a2181438a800303e60b3402c81e6802f01e4078801709ca11bc2ee80150006032401081f9028e4fd420f8885110e217c42d84c91b92124c37483f907f61afc35187cd00f601fc4cf810301ea01da03fc02d1d56181403f89f3059e073c04092630752065a040ceab2016002203dc0031fde01e62728003007201ea00bc4e50bba000c03c80f1007207e416a80370192183401c84e50bba2214443885f10b633146e4841d07ea005a03cc4e508de177400180810b1e4fd420f8885110e222442f885b1102132403c80871b92124c1f683f70106051c0518091030649e2051c003010201e400a84e527ea2214443885b0bba021c6e4846f0926020c0a3841f10be132435183fb07f200e40c980f519f601de00180290336003436188a70fa21f644168077062a2d8a048c02d0d7e1f3400a800311f227cc4f682cf1f76167c06e80d7004a06140e6836703721d2c3b1872d2181021e00180c90107076408b40798b1e054406480788103000c0fc834e80f707e46564079a7ea222442a888710b6221442f84ef0bba11bc01c89d1092603c437486bf02a61d9438c40398a5a400a010c4e51959005600180270006005401087bd0186028c0f280390e1e32b2010c01501d200840048332804300b417080f701f2000c19187c3006237cc0cd824f145e01e41e68029048e027c941802080f311bc20f81e2802b000c03c87bd03ca00a4123801503f23f240604015805a03e40018cad007213bc37f801480f300b407380f70bf6)) (q (ReplayFast.packedGroup 5 0x1c0148013803a091a008c03128f20ccc0169479001a0b843a587030016001413680f9006207949fa88891102002408c8fd11972091a004c02d001a03e40f285dd28f20b8407480f711660022005c02d001a000c0198031011900160068003002a0014127803100a61d2401a4005805a00540018005002251e400682e101d203e42378017006a03dc3e180f30336453c2f286e90016006c0109395083a004c05d8097011607d4151808f01bd00860168003000a51e400680f908de005c07b80f301d2005401a87c30336179400d81e705c2453c37480cd0bfa004402b886110ca216c46e8a17201222f41d4818701320074067803b0486034c07580451b1a087200dc2e10e9603dc017831d0ab615442ac81ec802f004411a800d28f2006c442801f0dd2005a00fc02d09820b8407c82b70ac21dcc0d7401b805a00340f288a901f1005e016888710b6000c002800b001a03e40f285dd0022060c237801500ae03a41e780af002e02d40f38099003a03c450b80eb0081005e016885f001a03e40f285dd08de004400a805728f20b842fc80e900061dcc00b80f1198a107413a82772346015200bc3cf1f6e36a40e881eb10f62e445748125165900560168003000a003407c801503ca00d49fa888510be006c127846f24ea01ec00b401b8e06270a00bc02d001a03e400a81e5000600d400880e90072006c0788a2f016a02fc7db85c328bd00560168003000a0044a3c800d05c203a407c8031049e1f0c00b819b003628bc6f99249111e06cc0d281b115063f9426881e707520054123401b832a34f2008c02d001a03e400180630f86066c2f2947905c2076c0028011145e005c92481650156084c1d490f701d9005e01680030016006c385802a802300b400680f90f16076a002c02d000a03ea006c017033600b400694790f8629740018011271e002200bc02d00060044a3c8021003e00dc00b802519f632a41d6809d13e632b429a80fd009a1c5438b820900d500960168003003e009418782470f1251e401383ad07560f641288a4b13e61794103818f136a16643c58f3d14b21d1c0718364806f005c1d48027803e02542f28f3a804b00b400180271919007e0108003001a007c123830f005200940018247061e00da01dc5cd0b9e019a01bc02d0006009e30c809d1a650096016802903ce000c008821b042a180c02780b5017a060c02880f1021e293c2e68075004636343f68056804700b40bb824905990086016800d000600141868bd101960254523401f805a000c00881e702f6007c02e8060803b079c0bd8187070200560698060801b0db40168591000651e400688b71182) (q (ReplayFast.packedGroup 4 0x93c0048007000603e40f28f0d110a007c3748005043e085402b83cf031e180c07480af000201cc0f3805d007636340114001805a0f3ca3c800d001600441278009000e000c07c81e51e1a221400f86e9015e0b843a5859111122204443821501d2058c0ad8773001e44d40cd803f00460ad40778a2f08821ccc1c5875d000214a47134009805a002c00280fd00060034003820703b601c4008824f083e184430a947905c2033407c846f0e96415c374878b06e628bc034854710c600641234007805a0034008824f0016001407c800700b649ec078800901fa1f0c801819b10c217949fb4009805a003407480070a6a063c008800b000a000c0f2821f009600240ff8057038e28bc0b28fec801300b4001800d01d2001c29a80110016001410f804b00fa0354123804504024e32003c02d002251e400682e101f2000c07b80090336179400981e5002a022415b88b3000e091c374817b04a2031a009c02d001a03e4004819b0bca0044127800301ee03cc237800b000a03a4a3c80fd215a2184431885b10aa240400b81db00363d5c0094017805a000c00680f90022093c07b90ad10ce1fbc431885510c23a74a3c82e10012066c3b485e50b2e01c45578445026500263e18008802b00b400680f903ca1774a3c82e101d2000c07b821b1166) (ReplayFast.packedGroup 0 0x2c0028003000e000430c821a800351e4004812d005a51e4006800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33661 : (runProg 6 (evenMask 217) (s33661,get4 s33661 0) p33661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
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
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h14 h16 h26 h30 h60 h64 h78 h87 h88 h90 h91 h94 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R (R Z5083 u14 14) u78 78),Z776,Z776⟩,⟨Z1756,(R Z7060 u16 16),Z1756,Z1756⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨Z167,Z3739,Z167,Z167⟩,⟨Z1004,Z5389,Z1004,Z1004⟩,⟨Z1949,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1949,Z1949⟩,Z2626⟩,⟨⟨(R u87 Z329 87),(R (R Z4128 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6266 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2078 120),(R (R Z7533 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R u107 Z542 107),Z4791,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1447 91),(R Z6819 u88 88),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2239 107),(R (R Z7782 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5142 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z7140 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2495 49)⟩,⟨⟨Z187,Z3800,Z187,Z187⟩,⟨(R Z1037 u88 88),Z5745,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1979,(R Z7356 u16 16),Z1979,Z1979⟩,Z2681⟩,⟨⟨Z356,(R (R Z4166 u14 14) u78 78),Z356,Z356⟩,⟨(R u91 Z1293 91),(R (R Z6414 u30 30) u94 94),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u120 Z2094 120),(R Z7633 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z590 u16 16),(R (R Z4905 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1515 u94 94),Z6874,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u107 Z2273 107),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R Z5164 u14 14) u78 78),Z932,Z932⟩,⟨Z1861,Z7225,Z1861,Z1861⟩,(R u113 Z2520 113)⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5816,Z1095,Z1095⟩,⟨Z1996,(R Z7377 u16 16),Z1996,Z1996⟩,Z2754⟩,⟨⟨Z386,Z4592,Z386,Z386⟩,⟨(R u91 Z1387 91),(R (R Z6586 u30 30) u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2199,(R (R Z7688 u30 30) u94 94),Z2199,Z2199⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z610,Z4947,Z610,Z610⟩,⟨(R u87 Z1606 87),(R Z6928 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u109 Z2316 109),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z5197,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1884,(R (R Z7295 u16 16) u88 88),Z1884,Z1884⟩,(R u113 Z2554 113)⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R (R Z1143 u88 88) u94 94),Z6062,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2049,Z7451,Z2049,Z2049⟩,Z2778⟩,⟨⟨(R u65 Z449 65),(R (R Z4757 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1410 91),(R Z6766 u16 16),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2222 43),Z7754,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z724,(R (R Z5058 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1650 u16 16) u64 64),Z6995,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u45 Z2334 45),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5092 u14 14) u78 78),Z811,Z811⟩,⟨Z1771,(R (R Z7073 u30 30) u94 94),Z1771,Z1771⟩,(R Z2457 u16 16)⟩,⟨⟨Z175,Z3760,Z175,Z175⟩,⟨Z1008,Z5473,Z1008,Z1008⟩,⟨Z1961,(R Z7330 u16 16),Z1961,Z1961⟩,(R u60 Z2642 60)⟩,⟨⟨(R u87 Z334 87),(R (R Z4146 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1212,(R Z6280 u16 16),Z1212,Z1212⟩,⟨Z2082,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2082,Z2082⟩,(R u120 Z2867 120)⟩,⟨⟨(R u107 Z551 107),Z4849,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R (R Z6839 u30 30) u94 94),Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R (R Z7787 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5148 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z7174 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2508 113)⟩,⟨⟨Z191,Z3816,Z191,Z191⟩,⟨Z1042,Z5755,Z1042,Z1042⟩,⟨Z1984,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1984,Z1984⟩,(R u49 Z2694 49)⟩,⟨⟨Z363,(R (R Z4171 u14 14) u78 78),Z363,Z363⟩,⟨(R u26 Z1310 26),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7646 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2942⟩,⟨⟨Z594,(R (R Z4912 u14 14) u78 78),Z594,Z594⟩,⟨Z1572,(R (R Z6892 u30 30) u94 94),Z1572,Z1572⟩,(R u45 Z2299 45),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z5170 u14 14) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1866,(R Z7236 u88 88),Z1866,Z1866⟩,(R u49 Z2524 49)⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1101,Z5838,Z1101,Z1101⟩,⟨Z2017,Z7401,Z2017,Z2017⟩,(R Z2760 u56 56)⟩,⟨⟨Z394,Z4632,Z394,Z394⟩,⟨(R u91 Z1391 91),Z6713,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2203,(R (R Z7701 u30 30) u94 94),Z2203,Z2203⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z614,Z5010,Z614,Z614⟩,⟨(R u91 Z1611 91),(R (R Z6950 u30 30) u94 94),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u109 Z2321 109),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,Z5271,Z992,Z992⟩,⟨Z1888,(R Z7301 u16 16),Z1888,Z1888⟩,(R u113 Z2558 113)⟩,⟨⟨Z296,Z4016,Z296,Z296⟩,⟨(R (R Z1147 u88 88) u94 94),Z6145,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2054,(R (R Z7456 u30 30) u94 94),Z2054,Z2054⟩,Z2787⟩,⟨⟨Z489,(R (R Z4761 u14 14) u78 78),Z489,Z489⟩,⟨(R u26 Z1424 26),(R Z6773 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2226 107),Z7764,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z748 u16 16),(R (R Z5065 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1670 128),(R (R Z7003 u30 30) u94 94),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u109 Z2357 109),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,(R (R Z5096 u14 14) u78 78),Z821,Z821⟩,⟨Z1776,(R (R (R Z7109 u30 30) u88 88) u94 94),Z1776,Z1776⟩,Z2476⟩,⟨⟨Z179,Z3764,Z179,Z179⟩,⟨Z1019,Z5711,Z1019,Z1019⟩,⟨Z1966,(R (R Z7336 u16 16) u88 88),Z1966,Z1966⟩,(R u120 Z2660 120)⟩,⟨⟨Z341,(R (R Z4150 u14 14) u78 78),Z341,Z341⟩,⟨(R Z1222 u23 23),(R Z6304 u88 88),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2086,(R (R Z7588 u30 30) u94 94),Z2086,Z2086⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4866,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1503,(R (R Z6850 u30 30) u94 94),Z1503,Z1503⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7792 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z5152 u14 14) u78 78),Z883,Z883⟩,⟨Z1840,(R Z7180 u16 16),Z1840,Z1840⟩,(R u113 Z2512 113)⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1070 87),Z5769,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1988,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1988,Z1988⟩,(R u113 Z2714 113)⟩,⟨⟨Z372,(R (R Z4186 u14 14) u78 78),Z372,Z372⟩,⟨(R u26 Z1317 26),(R Z6486 u88 88),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 (R u26 Z2959 26) 60)⟩,⟨⟨Z602,(R (R Z4916 u14 14) u78 78),Z602,Z602⟩,⟨Z1588,(R (R Z6908 u30 30) u94 94),Z1588,Z1588⟩,(R u45 Z2308 45),(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z88,Z3652,Z88,Z88⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z5176 u14 14) u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1874,Z7253,Z1874,Z1874⟩,(R u49 Z2528 49)⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨Z1108,(R Z5968 u16 16),Z1108,Z1108⟩,⟨Z2035,(R Z7424 u88 88),Z2035,Z2035⟩,Z2770⟩,⟨⟨(R Z403 u88 88),(R (R Z4733 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1395 91),(R (R Z6722 u30 30) u94 94),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2210 43),(R (R Z7734 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z618,Z5028,Z618,Z618⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u109 Z2325 109),Z3328⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨Z996,Z5368,Z996,Z996⟩,⟨(R u45 Z1905 45),(R (R Z7308 u16 16) u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u49 Z2588 49)⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R u87 Z1188 87),Z6218,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2062,(R (R Z7492 u30 30) u94 94),Z2062,Z2062⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4767 u14 14) u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u60 (R u26 Z1428 26) 60),(R Z6781 u88 88),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2230 107),(R (R Z7772 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z752,(R (R Z5071 u14 14) u78 78),Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7007 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u109 Z2363 109),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),(R (R Z5138 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1781,Z7131,Z1781,Z1781⟩,(R u128 Z2481 128)⟩,⟨⟨Z183,Z3793,Z183,Z183⟩,⟨Z1030,Z5727,Z1030,Z1030⟩,⟨Z1972,(R (R Z7341 u16 16) u88 88),Z1972,Z1972⟩,(R u120 Z2667 120)⟩,⟨⟨(R u87 Z346 87),(R (R Z4156 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1227 u56 56),Z6332,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2090,(R (R Z7600 u30 30) u94 94),Z2090,Z2090⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z579,Z4881,Z579,Z579⟩,⟨Z1509,(R (R Z6854 u30 30) u94 94),Z1509,Z1509⟩,(R u60 (R u43 Z2252 43) 60),Z3189⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R (R Z5158 u14 14) u78 78),Z922,Z922⟩,⟨Z1853,(R (R Z7206 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2516 113)⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1077,Z5788,Z1077,Z1077⟩,⟨Z1992,(R Z7371 u16 16),Z1992,Z1992⟩,(R u113 Z2725 113)⟩,⟨⟨Z380,Z4274,Z380,Z380⟩,⟨(R u26 Z1327 26),(R (R Z6574 u30 30) u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2177,(R (R (R Z7657 u30 30) u88 88) u94 94),Z2177,Z2177⟩,Z2989⟩,⟨⟨Z606,Z4936,Z606,Z606⟩,⟨Z1601,(R (R Z6920 u16 16) u88 88),Z1601,Z1601⟩,(R u45 Z2312 45),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),(R (R Z5182 u14 14) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1879,(R (R Z7261 u30 30) u94 94),Z1879,Z1879⟩,(R u113 Z2550 113)⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1128,Z5992,Z1128,Z1128⟩,⟨Z2044,Z7434,Z2044,Z2044⟩,(R u120 Z2774 120)⟩,⟨⟨(R u65 Z434 65),Z4750,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1404 91),(R (R Z6739 u30 30) u94 94),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u43 Z2216 43),(R (R Z7738 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u109 Z660 109),Z5049,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R (R Z6983 u30 30) u94 94),Z1630,Z1630⟩,Z2329,Z3353⟩⟩,⟨⟨⟨Z163,Z3716,Z163,Z163⟩,⟨Z1000,Z5380,Z1000,Z1000⟩,⟨(R u109 Z1930 109),(R Z7317 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z323 u23 23),(R (R Z4121 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),(R Z6252 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2074 u56 56),(R (R Z7522 u30 30) u94 94),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u120 Z2818 120)⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨(R u60 Z1432 60),Z6796,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2235 107),(R (R Z7777 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z772,(R (R Z5078 u14 14) u78 78),Z772,Z772⟩,⟨Z1743,(R (R Z7044 u30 30) u94 94),Z1743,Z1743⟩,(R u45 (R u43 Z2394 43) 45),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R (R Z5086 u14 14) u78 78),Z808,Z808⟩,⟨Z1768,(R Z7061 u16 16),Z1768,Z1768⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z1005,Z5395,Z1005,Z1005⟩,⟨Z1955,(R Z7325 u16 16),Z1955,Z1955⟩,Z2628⟩,⟨⟨Z331,(R (R Z4130 u14 14) u78 78),Z331,Z331⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6269 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2079,(R (R Z7534 u30 30) u94 94),Z2079,Z2079⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u107 Z545 107),Z4792,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1456,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1456,Z1456⟩,⟨(R u107 Z2240 107),(R (R Z7783 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5143 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z7141 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2505 49)⟩,⟨⟨Z188,Z3810,Z188,Z188⟩,⟨(R Z1038 u88 88),Z5746,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1981,(R Z7357 u16 16),Z1981,Z1981⟩,(R u49 Z2682 49)⟩,⟨⟨Z357,(R (R Z4168 u14 14) u78 78),Z357,Z357⟩,⟨(R u91 Z1296 91),(R (R Z6416 u30 30) u94 94),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u120 Z2095 120),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z591 u16 16),(R (R Z4906 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1516 u94 94),(R Z6885 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u107 Z2275 107),Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u90 90),(R (R Z5165 u14 14) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1862,(R Z7227 u88 88),Z1862,Z1862⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,Z5826,Z1096,Z1096⟩,⟨Z2006,(R Z7386 u16 16),Z2006,Z2006⟩,(R Z2756 u56 56)⟩,⟨⟨Z388,Z4600,Z388,Z388⟩,⟨(R u91 Z1388 91),(R (R Z6588 u30 30) u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2200,Z7693,Z2200,Z2200⟩,(R Z2997 u90 90)⟩,⟨⟨Z611,Z4957,Z611,Z611⟩,⟨Z1608,(R Z6930 u16 16),Z1608,Z1608⟩,(R u109 Z2317 109),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5207,Z989,Z989⟩,⟨Z1885,(R Z7297 u16 16),Z1885,Z1885⟩,(R u113 Z2555 113)⟩,⟨⟨Z292,(R (R Z3978 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1144 u88 88),(R (R Z6066 u30 30) u94 94),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2050,(R (R Z7453 u30 30) u94 94),Z2050,Z2050⟩,Z2779⟩,⟨⟨Z455,(R (R Z4758 u14 14) u78 78),Z455,Z455⟩,⟨(R u91 Z1411 91),(R (R Z6767 u16 16) u88 88),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2223 43),Z7755,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z736,(R (R Z5062 u14 14) u78 78),Z736,Z736⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6997,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u45 Z2335 45),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R (R Z5093 u14 14) u78 78),Z812,Z812⟩,⟨Z1772,(R (R Z7086 u30 30) u94 94),Z1772,Z1772⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z176,Z3761,Z176,Z176⟩,⟨Z1009,Z5479,Z1009,Z1009⟩,⟨Z1962,(R (R Z7333 u16 16) u88 88),Z1962,Z1962⟩,(R u60 Z2643 60)⟩,⟨⟨Z335,(R (R Z4147 u14 14) u78 78),Z335,Z335⟩,⟨Z1213,(R Z6284 u16 16),Z1213,Z1213⟩,⟨(R u120 Z2083 120),Z7578,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4854,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1478,Z6843,Z1478,Z1478⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7788 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5149 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R Z7175 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2509 113)⟩,⟨⟨Z192,Z3817,Z192,Z192⟩,⟨(R Z1064 u23 23),Z5756,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1985,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1985,Z1985⟩,(R u113 Z2708 113)⟩,⟨⟨Z365,(R (R Z4172 u14 14) u78 78),Z365,Z365⟩,⟨(R u26 Z1311 26),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7647 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2946⟩,⟨⟨Z596,(R (R Z4913 u14 14) u78 78),Z596,Z596⟩,⟨Z1575,Z6895,Z1575,Z1575⟩,(R u45 Z2300 45),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z5171 u14 14) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1867,(R (R Z7239 u30 30) u94 94),Z1867,Z1867⟩,(R u49 Z2525 49)⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1102,Z5842,Z1102,Z1102⟩,⟨Z2018,(R (R Z7402 u30 30) u94 94),Z2018,Z2018⟩,(R u120 Z2763 120)⟩,⟨⟨Z397,Z4688,Z397,Z397⟩,⟨(R u91 Z1392 91),(R Z6715 u16 16),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2204,(R (R Z7703 u30 30) u94 94),Z2204,Z2204⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z615,Z5011,Z615,Z615⟩,⟨(R u87 Z1612 87),Z6954,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u109 Z2322 109),Z3319⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨Z993,Z5275,Z993,Z993⟩,⟨Z1889,(R Z7302 u16 16),Z1889,Z1889⟩,Z2574⟩,⟨⟨(R Z297 u78 78),Z4032,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1185 87),(R Z6170 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2056,(R (R Z7457 u30 30) u94 94),Z2056,Z2056⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z500,(R (R Z4762 u14 14) u78 78),Z500,Z500⟩,⟨(R u26 Z1425 26),(R Z6774 u16 16),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2227 107),(R (R Z7769 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z749 u16 16),(R (R Z5066 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z7004 u30 30) u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u109 Z2358 109),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z822,(R (R Z5097 u14 14) u78 78),Z822,Z822⟩,⟨Z1778,(R Z7112 u88 88),Z1778,Z1778⟩,(R u128 Z2477 128)⟩,⟨⟨Z180,Z3765,Z180,Z180⟩,⟨Z1023,Z5712,Z1023,Z1023⟩,⟨Z1967,(R (R Z7337 u16 16) u88 88),Z1967,Z1967⟩,(R u120 Z2661 120)⟩,⟨⟨(R u87 Z342 87),(R (R Z4151 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z6312,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2087 120),Z7595,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u120 Z2878 120)⟩,⟨⟨Z565,Z4867,Z565,Z565⟩,⟨Z1504,(R (R Z6851 u30 30) u94 94),Z1504,Z1504⟩,⟨(R u43 Z2249 43),Z7797,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z894 26),(R (R Z5155 u14 14) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1847,(R Z7183 u16 16),Z1847,Z1847⟩,(R u113 Z2513 113)⟩,⟨⟨(R u1 Z206 1),Z3835,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1071 87),Z5777,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1989,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1989,Z1989⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z4187 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1321 26),(R (R Z6498 u30 30) u94 94),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2155,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2155,Z2155⟩,(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨Z603,(R (R Z4919 u14 14) u78 78),Z603,Z603⟩,⟨(R (R Z1598 u23 23) u27 27),Z6915,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,(R u45 Z2309 45),(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z968 87),(R (R Z5177 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1875,Z7255,Z1875,Z1875⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z271 u14 14),Z3879,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1111,Z5972,Z1111,Z1111⟩,⟨Z2038,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2038,Z2038⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z404 u88 88),Z4735,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u91 Z1397 91),Z6726,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2212 43),(R (R Z7735 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u45 Z634 45),Z5034,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1617 91),(R Z6976 u88 88),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u109 Z2326 109),Z3339⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨Z997,Z5372,Z997,Z997⟩,⟨(R u109 Z1918 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2602 113)⟩,⟨⟨Z309,Z4092,Z309,Z309⟩,⟨(R u87 Z1189 87),(R Z6236 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,(R Z7502 u88 88),Z2064,Z2064⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z509 u90 90),Z4768,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R (R Z6784 u30 30) u94 94),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u107 Z2232 107),(R (R Z7773 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z753,(R (R Z5072 u14 14) u78 78),Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7025,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2381 u78 78),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),(R (R Z5139 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,Z7135,Z1782,Z1782⟩,Z2483⟩,⟨⟨Z184,Z3794,Z184,Z184⟩,⟨Z1031,Z5730,Z1031,Z1031⟩,⟨Z1973,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1973,Z1973⟩,Z2670⟩,⟨⟨Z348,(R (R Z4158 u14 14) u78 78),Z348,Z348⟩,⟨Z1254,(R Z6356 u88 88),Z1254,Z1254⟩,⟨(R u120 Z2091 120),(R (R Z7601 u30 30) u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z586 u16 16),Z4893,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,Z6857,Z1510,Z1510⟩,(R u107 Z2269 107),(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R (R Z5159 u14 14) u78 78),Z928,Z928⟩,⟨Z1856,Z7216,Z1856,Z1856⟩,(R u113 Z2517 113)⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1082 87),Z5794,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1993,(R Z7372 u16 16),Z1993,Z1993⟩,(R u113 Z2726 113)⟩,⟨⟨Z381,Z4520,Z381,Z381⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z6576 u30 30) u94 94),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2178,(R (R (R Z7658 u30 30) u88 88) u94 94),Z2178,Z2178⟩,(R Z2993 u124 124)⟩,⟨⟨Z607,Z4941,Z607,Z607⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u109 Z2313 109),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R (R Z5185 u14 14) u78 78),Z972,Z972⟩,⟨Z1881,(R (R Z7263 u30 30) u94 94),Z1881,Z1881⟩,(R u113 Z2551 113)⟩,⟨⟨Z283,Z3883,Z283,Z283⟩,⟨Z1131,(R (R Z5994 u30 30) u94 94),Z1131,Z1131⟩,⟨Z2046,(R (R Z7435 u30 30) u94 94),Z2046,Z2046⟩,(R u120 Z2775 120)⟩,⟨⟨(R u65 Z437 65),(R (R Z4751 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1407 91),(R (R Z6755 u30 30) u94 94),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2218 43),(R (R Z7739 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u109 Z663 109),Z5050,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6990,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u45 Z2330 45),Z3357⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,⟨Z1001,Z5383,Z1001,Z1001⟩,⟨(R u109 Z1931 109),(R (R Z7320 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z324 u23 23),(R (R Z4122 u14 14) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1193 87),(R Z6256 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2075 u56 56),Z7526,(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u120 Z2819 120)⟩,⟨⟨(R u43 Z519 43),Z4788,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1433 60),(R (R Z6797 u30 30) u94 94),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2236 107),(R (R Z7778 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3141 109)⟩,⟨⟨Z773,(R (R Z5079 u14 14) u78 78),Z773,Z773⟩,⟨Z1744,(R Z7055 u16 16),Z1744,Z1744⟩,(R u45 (R u43 Z2395 43) 45),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z809,(R (R Z5087 u14 14) u78 78),Z809,Z809⟩,⟨Z1769,(R Z7062 u16 16),Z1769,Z1769⟩,Z2435⟩,⟨⟨Z173,Z3758,Z173,Z173⟩,⟨Z1006,Z5410,Z1006,Z1006⟩,⟨Z1956,(R Z7327 u16 16),Z1956,Z1956⟩,(R u60 Z2636 60)⟩,⟨⟨(R u87 Z332 87),(R (R Z4132 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6272 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2080,(R (R Z7535 u30 30) u94 94),Z2080,Z2080⟩,(R u87 Z2831 87)⟩,⟨⟨(R u107 Z547 107),Z4793,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6824 u88 88),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2241 107),(R (R Z7784 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5146 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z7143 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2506 113)⟩,⟨⟨Z189,Z3811,Z189,Z189⟩,⟨(R Z1040 u88 88),Z5753,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1982,(R Z7358 u16 16),Z1982,Z1982⟩,(R u49 Z2688 49)⟩,⟨⟨Z359,(R (R Z4169 u14 14) u78 78),Z359,Z359⟩,⟨(R Z1305 u90 90),(R Z6454 u88 88),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2097,(R Z7641 u88 88),Z2097,Z2097⟩,(R u113 Z2930 113)⟩,⟨⟨Z592,(R (R Z4910 u14 14) u78 78),Z592,Z592⟩,⟨(R Z1517 u94 94),(R Z6889 u88 88),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u107 Z2277 107),Z3226⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z934 u90 90),(R (R Z5166 u14 14) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1863,(R Z7228 u88 88),Z1863,Z1863⟩,Z2522⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,Z5830,Z1098,Z1098⟩,⟨Z2008,(R Z7393 u16 16),Z2008,Z2008⟩,(R Z2757 u56 56)⟩,⟨⟨Z390,Z4616,Z390,Z390⟩,⟨(R u91 Z1389 91),(R (R Z6594 u30 30) u94 94),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2201,(R (R Z7697 u30 30) u94 94),Z2201,Z2201⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z612,Z5002,Z612,Z612⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z6937 u30 30) u94 94),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u109 Z2319 109),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5213,Z990,Z990⟩,⟨Z1886,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1886,Z1886⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z3979 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z6068 u30 30) u94 94),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2051,(R (R Z7454 u30 30) u94 94),Z2051,Z2051⟩,Z2780⟩,⟨⟨Z459,(R (R Z4759 u14 14) u78 78),Z459,Z459⟩,⟨(R u91 Z1412 91),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2224 43),Z7757,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5063 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1658 128),Z6999,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u45 Z2337 45),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,(R (R Z5094 u14 14) u78 78),Z813,Z813⟩,⟨Z1774,(R (R Z7098 u30 30) u94 94),Z1774,Z1774⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z177,Z3762,Z177,Z177⟩,⟨Z1017,Z5480,Z1017,Z1017⟩,⟨Z1964,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1964,Z1964⟩,(R u60 Z2648 60)⟩,⟨⟨(R u87 Z336 87),(R (R Z4148 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1215,(R Z6286 u16 16),Z1215,Z1215⟩,⟨Z2084,(R (R Z7579 u30 30) u94 94),Z2084,Z2084⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u107 Z556 107),Z4858,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1489 u30 30),(R (R Z6848 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2246 43),(R (R Z7789 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5150 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z7176 u16 16) u88 88),Z1833,Z1833⟩,(R u113 Z2510 113)⟩,⟨⟨Z193,Z3818,Z193,Z193⟩,⟨(R Z1065 u23 23),Z5766,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1986,(R (R (R Z7364 u16 16) u30 30) u94 94),Z1986,Z1986⟩,(R u113 Z2712 113)⟩,⟨⟨Z366,(R (R Z4182 u14 14) u78 78),Z366,Z366⟩,⟨(R u26 Z1315 26),(R Z6469 u88 88),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7650 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 (R u26 Z2950 26) 60)⟩,⟨⟨Z597,(R (R Z4914 u14 14) u78 78),Z597,Z597⟩,⟨Z1576,Z6906,Z1576,Z1576⟩,(R u45 Z2301 45),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z959 u23 23),(R (R Z5172 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1870,Z7244,Z1870,Z1870⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z268 u14 14),Z3875,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,Z5855,Z1105,Z1105⟩,⟨Z2020,Z7406,Z2020,Z2020⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z400 u88 88),Z4708,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1393 91),Z6717,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2205,Z7728,Z2205,Z2205⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z616,Z5020,Z616,Z616⟩,⟨Z1614,(R (R Z6962 u30 30) u94 94),Z1614,Z1614⟩,(R u109 Z2323 109),Z3321⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z994,Z5301,Z994,Z994⟩,⟨Z1890,(R Z7303 u16 16),Z1890,Z1890⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z298 u78 78),Z4048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1186 87),(R Z6186 u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(R (R Z7458 u30 30) u94 94),Z2058,Z2058⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4763 u14 14) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z6777 u16 16),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u107 Z2228 107),(R (R Z7770 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3113 45)⟩,⟨⟨Z750,(R (R Z5067 u14 14) u78 78),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7005 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u109 Z2360 109),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R (R Z5100 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1779,(R (R Z7119 u30 30) u94 94),Z1779,Z1779⟩,Z2479⟩,⟨⟨Z181,Z3769,Z181,Z181⟩,⟨Z1024,Z5720,Z1024,Z1024⟩,⟨Z1969,(R (R Z7338 u16 16) u88 88),Z1969,Z1969⟩,Z2664⟩,⟨⟨(R u87 Z343 87),(R (R Z4152 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z6314 u30 30) u94 94),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2088,(R (R Z7598 u30 30) u94 94),Z2088,Z2088⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z568,Z4868,Z568,Z568⟩,⟨Z1506,(R (R Z6852 u30 30) u94 94),Z1506,Z1506⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7821,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R (R Z5156 u14 14) u78 78),Z906,Z906⟩,⟨Z1849,(R Z7186 u16 16),Z1849,Z1849⟩,(R u113 Z2514 113)⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1072 87),Z5778,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1990,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1990,Z1990⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z377 u16 16),(R (R Z4188 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1322 26),(R (R Z6534 u30 30) u94 94),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2175,(R (R (R Z7655 u30 30) u88 88) u94 94),Z2175,Z2175⟩,(R u26 Z2965 26)⟩,⟨⟨Z604,(R (R Z4920 u14 14) u78 78),Z604,Z604⟩,⟨(R u91 Z1599 91),(R Z6917 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u45 Z2310 45),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z969 87),(R (R Z5178 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1876,(R (R Z7257 u30 30) u94 94),Z1876,Z1876⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z273 u14 14),Z3880,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1114,Z5976,Z1114,Z1114⟩,⟨Z2041,(R Z7429 u88 88),Z2041,Z2041⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z405 u88 88),Z4741,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 Z1401 91),(R Z6732 u16 16),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2213 43),(R (R Z7736 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z657 109),Z5041,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z6977 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u109 Z2327 109),Z3351⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨Z998,Z5373,Z998,Z998⟩,⟨(R u109 Z1924 109),(R Z7312 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2603 113)⟩,⟨⟨Z318,Z4100,Z318,Z318⟩,⟨(R u87 Z1190 87),(R Z6240 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,(R (R (R Z7503 u30 30) u88 88) u94 94),Z2067,Z2067⟩,(R u120 Z2816 120)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4773,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1430,Z6788,Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R (R Z7774 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z755,(R (R Z5073 u14 14) u78 78),Z755,Z755⟩,⟨Z1731,Z7032,Z1731,Z1731⟩,(R u45 (R u43 Z2383 43) 45),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z828,(R (R Z5140 u14 14) u78 78),Z828,Z828⟩,⟨Z1784,(R (R Z7138 u30 30) u94 94),Z1784,Z1784⟩,(R u49 Z2490 49)⟩,⟨⟨Z185,Z3795,Z185,Z185⟩,⟨Z1035,Z5733,Z1035,Z1035⟩,⟨Z1975,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1975,Z1975⟩,(R u120 Z2673 120)⟩,⟨⟨Z353,(R (R Z4160 u14 14) u78 78),Z353,Z353⟩,⟨(R u26 Z1261 26),Z6364,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u120 Z2092 120),(R (R Z7602 u30 30) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2916⟩,⟨⟨(R Z587 u16 16),Z4903,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1513 u94 94),Z6864,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u107 Z2270 107),(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u90 90),(R (R Z5160 u14 14) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1858,Z7217,Z1858,Z1858⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1083 87),Z5806,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1994,(R Z7373 u16 16),Z1994,Z1994⟩,Z2731⟩,⟨⟨Z383,Z4532,Z383,Z383⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R Z6582 u30 30) u94 94),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2195,(R Z7667 u88 88),Z2195,Z2195⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z608,Z4942,Z608,Z608⟩,⟨(R u91 Z1604 91),(R Z6924 u16 16),(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u109 Z2314 109),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z5186 u14 14) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1882,Z7288,Z1882,Z1882⟩,(R u113 Z2552 113)⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1140,(R (R Z5996 u30 30) u94 94),Z1140,Z1140⟩,⟨Z2047,(R (R Z7444 u30 30) u94 94),Z2047,Z2047⟩,(R u120 Z2776 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4752 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1408 91),(R Z6764 u16 16),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2219 43),Z7748,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u109 Z664 109),Z5056,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6992 u30 30) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u45 Z2331 45),Z3359⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨Z1002,Z5384,Z1002,Z1002⟩,⟨Z1939,(R Z7321 u16 16),Z1939,Z1939⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z325 u23 23),(R (R Z4124 u14 14) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1194 87),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2076,(R (R Z7531 u30 30) u94 94),Z2076,Z2076⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R u43 Z525 43),Z4789,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1444 91),Z6801,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2237 107),(R (R Z7779 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z774,(R (R Z5081 u14 14) u78 78),Z774,Z774⟩,⟨Z1754,(R (R Z7056 u16 16) u88 88),Z1754,Z1754⟩,(R u109 (R u107 Z2409 107) 109),Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3467,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z810,(R (R Z5091 u14 14) u78 78),Z810,Z810⟩,⟨Z1770,(R Z7064 u16 16),Z1770,Z1770⟩,(R Z2456 u64 64)⟩,⟨⟨Z174,Z3759,Z174,Z174⟩,⟨Z1007,Z5455,Z1007,Z1007⟩,⟨Z1959,(R Z7328 u16 16),Z1959,Z1959⟩,(R u60 Z2637 60)⟩,⟨⟨Z333,(R (R Z4145 u14 14) u78 78),Z333,Z333⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6276 u16 16),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2081 120),(R (R Z7536 u30 30) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4798,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1466,(R (R Z6830 u30 30) u94 94),Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R (R Z7785 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3153⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5147 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z7152,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2507 113)⟩,⟨⟨Z190,Z3813,Z190,Z190⟩,⟨(R Z1041 u88 88),Z5754,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1983,(R Z7359 u16 16),Z1983,Z1983⟩,(R u49 Z2692 49)⟩,⟨⟨Z360,(R (R Z4170 u14 14) u78 78),Z360,Z360⟩,⟨(R u26 Z1309 26),(R Z6456 u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨Z593,(R (R Z4911 u14 14) u78 78),Z593,Z593⟩,⟨Z1518,Z6891,Z1518,Z1518⟩,(R u45 Z2298 45),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z5167 u14 14) u78 78),Z936,Z936⟩,⟨Z1864,(R (R (R Z7229 u30 30) u88 88) u94 94),Z1864,Z1864⟩,(R u49 Z2523 49)⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1099,Z5837,Z1099,Z1099⟩,⟨Z2015,(R Z7399 u88 88),Z2015,Z2015⟩,(R Z2758 u56 56)⟩,⟨⟨Z392,Z4628,Z392,Z392⟩,⟨(R u91 Z1390 91),Z6694,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2202,(R (R Z7699 u30 30) u94 94),Z2202,Z2202⟩,Z2999⟩,⟨⟨Z613,Z5007,Z613,Z613⟩,⟨(R u91 Z1610 91),(R Z6947 u88 88),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u109 Z2320 109),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,Z5259,Z991,Z991⟩,⟨Z1887,(R Z7299 u16 16),Z1887,Z1887⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z3980 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1146 u94 94),Z6094,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2053,(R (R Z7455 u30 30) u94 94),Z2053,Z2053⟩,Z2785⟩,⟨⟨(R u26 Z475 26),(R (R Z4760 u14 14) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1413,(R Z6771 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2225 43),Z7761,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3105⟩,⟨⟨(R Z747 u16 16),(R (R Z5064 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1661 128),(R (R Z7002 u30 30) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u109 Z2356 109),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,(R (R Z5095 u14 14) u78 78),Z820,Z820⟩,⟨Z1775,(R Z7108 u88 88),Z1775,Z1775⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z178,Z3763,Z178,Z178⟩,⟨Z1018,Z5708,Z1018,Z1018⟩,⟨Z1965,(R (R Z7335 u16 16) u88 88),Z1965,Z1965⟩,(R Z2651 u56 56)⟩,⟨⟨(R u87 Z340 87),(R (R Z4149 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1218,Z6296,Z1218,Z1218⟩,⟨(R u120 Z2085 120),Z7586,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4859,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1490 u30 30),(R (R Z6849 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2247 43),(R (R Z7791 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5151 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1837,Z1837⟩,(R u113 Z2511 113)⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1067,Z5768,Z1067,Z1067⟩,⟨Z1987,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1987,Z1987⟩,(R u113 Z2713 113)⟩,⟨⟨Z369,(R (R Z4184 u14 14) u78 78),Z369,Z369⟩,⟨(R u26 Z1316 26),(R Z6476 u88 88),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z599,(R (R Z4915 u14 14) u78 78),Z599,Z599⟩,⟨Z1582,Z6907,Z1582,Z1582⟩,(R u45 Z2307 45),(R u128 Z3238 128)⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R Z960 u27 27),(R (R Z5173 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1873,(R (R Z7248 u30 30) u94 94),Z1873,Z1873⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z269 u14 14),Z3876,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1107,Z5862,Z1107,Z1107⟩,⟨Z2021,(R (R Z7414 u30 30) u94 94),Z2021,Z2021⟩,Z2769⟩,⟨⟨(R Z402 u88 88),Z4732,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1394 91),(R Z6719 u88 88),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2206,(R (R Z7733 u30 30) u94 94),Z2206,Z2206⟩,(R u43 Z3011 43)⟩,⟨⟨Z617,Z5023,Z617,Z617⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6972 u88 88),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u109 Z2324 109),Z3322⟩⟩,⟨⟨⟨Z158,Z3707,Z158,Z158⟩,⟨Z995,Z5363,Z995,Z995⟩,⟨(R u45 Z1892 45),(R Z7307 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z299 u78 78),(R (R Z4052 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1187 87),(R (R Z6198 u30 30) u94 94),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,(R (R Z7459 u30 30) u94 94),Z2060,Z2060⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨(R Z507 u78 78),(R (R Z4766 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1427 26),Z6779,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2229 107),(R (R Z7771 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z751,(R (R Z5068 u14 14) u78 78),Z751,Z751⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7006 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u109 Z2361 109),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),(R (R Z5101 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1780,(R (R Z7128 u30 30) u94 94),Z1780,Z1780⟩,(R u128 Z2480 128)⟩,⟨⟨Z182,Z3774,Z182,Z182⟩,⟨Z1029,Z5724,Z1029,Z1029⟩,⟨Z1970,(R (R Z7339 u16 16) u88 88),Z1970,Z1970⟩,(R u120 Z2666 120)⟩,⟨⟨(R u87 Z345 87),(R (R Z4154 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z6316 u30 30) u94 94),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2089 120),(R (R Z7599 u30 30) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z573,Z4870,Z573,Z573⟩,⟨Z1507,(R (R Z6853 u30 30) u94 94),Z1507,Z1507⟩,⟨(R u43 Z2251 43),Z7835,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R (R Z5157 u14 14) u78 78),Z921,Z921⟩,⟨Z1850,(R (R Z7193 u30 30) u94 94),Z1850,Z1850⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,Z5781,Z1076,Z1076⟩,⟨Z1991,(R Z7370 u16 16),Z1991,Z1991⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1323 26),Z6554,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2176,(R (R (R Z7656 u30 30) u88 88) u94 94),Z2176,Z2176⟩,Z2978⟩,⟨⟨Z605,Z4927,Z605,Z605⟩,⟨(R u87 Z1600 87),(R Z6919 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 Z2311 45),Z3263⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z970 91),(R (R Z5181 u14 14) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1877,(R (R Z7259 u30 30) u94 94),Z1877,Z1877⟩,(R u113 Z2549 113)⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1127,(R Z5984 u88 88),Z1127,Z1127⟩,⟨Z2043,(R Z7432 u88 88),Z2043,Z2043⟩,(R u120 Z2773 120)⟩,⟨⟨(R u1 Z414 1),Z4745,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1403 91),(R Z6736 u88 88),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u43 Z2214 43),(R (R Z7737 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u109 Z659 109),Z5045,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z6982,Z1625,Z1625⟩,(R u109 Z2328 109),Z3352⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,⟨Z999,Z5376,Z999,Z999⟩,⟨(R u109 Z1925 109),(R Z7316 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z321 u23 23),Z4116,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),(R (R Z6248 u16 16) u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2072 u56 56),(R Z7507 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4774,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u60 Z1431 60),(R Z6794 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2234 107),(R (R Z7776 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z758,(R (R Z5077 u14 14) u78 78),Z758,Z758⟩,⟨Z1742,(R Z7037 u16 16),Z1742,Z1742⟩,(R u45 (R u43 Z2393 43) 45),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z829 u78 78),(R (R Z5141 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z7139 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2491 49)⟩,⟨⟨Z186,Z3799,Z186,Z186⟩,⟨(R Z1036 u88 88),Z5738,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1976,(R Z7354 u16 16),Z1976,Z1976⟩,(R Z2678 u124 124)⟩,⟨⟨Z354,(R (R Z4164 u14 14) u78 78),Z354,Z354⟩,⟨(R u91 Z1292 91),Z6384,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2093,(R (R Z7603 u30 30) u94 94),Z2093,Z2093⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z588 u16 16),(R (R Z4904 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1514 u94 94),Z6872,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u107 Z2272 107),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u90 90),(R (R Z5163 u14 14) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1859,(R (R Z7218 u30 30) u94 94),Z1859,Z1859⟩,(R u113 Z2519 113)⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,Z5809,Z1093,Z1093⟩,⟨Z1995,(R Z7375 u16 16),Z1995,Z1995⟩,Z2734⟩,⟨⟨Z384,Z4562,Z384,Z384⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R Z6584 u30 30) u94 94),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2198,(R Z7676 u88 88),Z2198,Z2198⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z609,Z4946,Z609,Z609⟩,⟨(R u91 Z1605 91),(R Z6926 u16 16),(R u91 Z1605 91),(R u91 Z1605 91)⟩,(R u109 Z2315 109),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z5192 u14 14) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1883,(R Z7294 u16 16),Z1883,Z1883⟩,(R u113 Z2553 113)⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,⟨(R (R Z1142 u88 88) u94 94),Z6034,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2048,Z7448,Z2048,Z2048⟩,Z2777⟩,⟨⟨(R u65 Z446 65),(R (R Z4753 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1409 91),(R Z6765 u16 16),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2221 43),Z7750,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z5057 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6994,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u45 Z2332 45),Z3373⟩⟩,⟨⟨⟨Z166,Z3735,Z166,Z166⟩,⟨Z1003,Z5385,Z1003,Z1003⟩,⟨Z1943,(R Z7322 u16 16),Z1943,Z1943⟩,(R u113 Z2617 113)⟩,⟨⟨Z328,(R (R Z4126 u14 14) u78 78),Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z6260 u16 16) u30 30) u94 94),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2077,(R (R Z7532 u30 30) u94 94),Z2077,Z2077⟩,(R u120 Z2821 120)⟩,⟨⟨(R u43 Z530 43),Z4790,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1445 91),(R (R Z6809 u30 30) u94 94),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2238 107),(R (R Z7780 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z775,(R (R Z5082 u14 14) u78 78),Z775,Z775⟩,⟨Z1755,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1755,Z1755⟩,(R u109 (R u107 Z2419 107) 109),Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33661 ok33661)
