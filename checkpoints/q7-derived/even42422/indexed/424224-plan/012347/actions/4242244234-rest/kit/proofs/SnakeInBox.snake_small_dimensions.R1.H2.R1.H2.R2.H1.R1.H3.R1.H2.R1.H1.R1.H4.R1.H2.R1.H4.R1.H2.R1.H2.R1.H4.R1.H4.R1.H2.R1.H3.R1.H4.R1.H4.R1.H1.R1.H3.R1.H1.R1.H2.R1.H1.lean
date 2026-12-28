import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35383 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207763) (lf 16239836559396) (lf 3589)) (node (lf 32128197295) (lf 7893826718952472) (lf 32128197295) (lf 32128197295)) (node (lf 8389164252632206) (lf 13218587115574) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074789935) (lf 28364533802) (lf 17074789935) (lf 17074789935))) (node (node (lf 46472841) (lf 14182424550424) (lf 13491852310570) (lf 46472841)) (node (lf 8470687271) (lf 22568521758) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 14593526638650) (lf 126663) (lf 126663)) (node (lf 13097123769017444) (lf 67216956) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 113301) (lf 13219146793018) (lf 8317004749506610) (lf 113301)) (node (lf 8740695599) (lf 27681922078) (lf 8740695599) (lf 8740695599)) (node (lf 115423) (lf 8459669337063496) (lf 115423) (lf 115423)) (node (lf 34559345345) (lf 6274931126460424) (lf 34559345345) (lf 34559345345))) (node (node (lf 14107828777) (lf 16521179750484) (lf 8389851421921360) (lf 14107828777)) (node (lf 54366919) (lf 22581647400) (lf 54366919) (lf 54366919)) (node (lf 8671741968485542) (lf 15347295998984) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 207153) (lf 8386956345506830) (lf 207153) (lf 207153)))) (node (node (node (lf 10231303) (lf 207209) (lf 8390120394250276) (lf 10231303)) (node (lf 17064495) (lf 13214560583704) (lf 17064495) (lf 17064495)) (node (lf 11829658509416520) (lf 16517131442230) (lf 11829658509416520) (lf 11829658509416520)) (node (lf 15195755089) (lf 16385210637354) (lf 15195755089) (lf 15195755089))) (node (node (lf 11415071237) (lf 26220194846) (lf 8319477576945706) (lf 11415071237)) (node (lf 16929599868054) (lf 23386938398) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994505) (lf 8739493974675520) (lf 56994505) (lf 56994505)) (node (lf 64868023) (lf 34420670056) (lf 64868023) (lf 64868023))) (node (node (lf 22051) (lf 14594341644352) (lf 34414305336) (lf 22051)) (node (lf 25954186935) (lf 6415535471877160) (lf 25954186935) (lf 25954186935)) (node (lf 124645) (lf 16521157978188) (lf 124645) (lf 124645)) (node (lf 208131) (lf 13487288907784) (lf 208131) (lf 208131))) (node (node (lf 15966585309320) (lf 30115953760) (lf 15966585309320) (lf 15966585309320)) (node (lf 11964549641) (lf 16515255558184) (lf 11964549641) (lf 11964549641)) (node (lf 33481412265) (lf 14522663851022) (lf 33481412265) (lf 33481412265)) (node (lf 220475) (lf 12114506833940) (lf 220475) (lf 220475)))) (node (node (node (lf 9293625257364484) (lf 213369) (lf 16240104992806) (lf 9293625257364484)) (node (lf 50684585) (lf 14176633788440) (lf 50684585) (lf 50684585)) (node (lf 108179) (lf 16517134606390) (lf 108179) (lf 108179)) (node (lf 34557255401) (lf 16241447183920) (lf 34557255401) (lf 34557255401))) (node (node (lf 14430743) (lf 42792990) (lf 13080339183664) (lf 14430743)) (node (lf 10985778093510680) (lf 15418152481822) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 63051) (lf 7895893671979072) (lf 63051) (lf 63051)) (node (lf 34559349465) (lf 6202638236395528) (lf 34559349465) (lf 34559349465))) (node (node (lf 24607806119) (lf 26886314056) (lf 34411153468) (lf 24607806119)) (node (lf 17070649) (lf 12529526402088) (lf 17070649) (lf 17070649)) (node (lf 30724709) (lf 8459670142369870) (lf 30724709) (lf 30724709)) (node (lf 206095) (lf 8317823746088968) (lf 206095) (lf 206095))) (node (node (lf 28604971) (lf 20421032984) (lf 28604971) (lf 28604971)) (node (lf 8177095005538440) (lf 7261198164197422) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29153899) (lf 16246155302932) (lf 29153899) (lf 29153899)) (node (lf 213321) (lf 11429460593700) (lf 213321) (lf 213321)))) (node (node (node (lf 11279883) (lf 211867) (lf 12117459623978) (lf 11279883)) (node (lf 25146779283) (lf 14588963235864) (lf 25146779283) (lf 25146779283)) (node (lf 61017) (lf 7895068232945722) (lf 61017) (lf 61017)) (node (lf 8495820645179568) (lf 31733897272) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 20574972553) (lf 15419380908078) (lf 8317829114798128) (lf 20574972553)) (node (lf 33737762475) (lf 14595394670622) (lf 33737762475) (lf 33737762475)) (node (lf 128667) (lf 14595394672712) (lf 128667) (lf 128667)) (node (lf 65918651) (lf 11425701448712) (lf 65918651) (lf 65918651))) (node (node (lf 7661178405) (lf 28505319500) (lf 8598481338927166) (lf 7661178405)) (node (lf 100933) (lf 13216720650280) (lf 100933) (lf 100933)) (node (lf 64342693) (lf 17070917480532) (lf 64342693) (lf 64342693)) (node (lf 199973) (lf 8314938333350926) (lf 199973) (lf 199973))) (node (node (lf 6319525391) (lf 11565305712664) (lf 6319525391) (lf 6319525391)) (node (lf 11688645606021706) (lf 7895891256059950) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32825965) (lf 34415134756) (lf 32825965) (lf 32825965)) (node (lf 209233) (lf 6697147352768548) (lf 209233) (lf 209233))))) (node (node (node (node (lf 75399) (lf 217441) (lf 17617730436132) (lf 75399)) (node (lf 25681548943) (lf 12527378918424) (lf 25681548943) (lf 25681548943)) (node (lf 10892384841) (lf 8457467897872438) (lf 10892384841) (lf 10892384841)) (node (lf 32409243343) (lf 14525355555882) (lf 32409243343) (lf 32409243343))) (node (node (lf 107145) (lf 16514591809560) (lf 16378081343530) (lf 107145)) (node (lf 5588619561984091158) (lf 16515252375582) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111193) (lf 15418160365626) (lf 111193) (lf 111193)) (node (lf 65399525) (lf 16247776925758) (lf 65399525) (lf 65399525))) (node (node (lf 16530967) (lf 14594750326842) (lf 31165806648) (lf 16530967)) (node (lf 17062723119) (lf 28486707230) (lf 17062723119) (lf 17062723119)) (node (lf 12391577405141072) (lf 8742243827507272) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34559082688) (lf 7330462296989704) (lf 34559082688) (lf 34559082688))) (node (node (lf 22726658697) (lf 28496952404) (lf 17623916009552) (lf 22726658697)) (node (lf 54365831) (lf 14178793331752) (lf 54365831) (lf 54365831)) (node (lf 16270021161) (lf 28355622920) (lf 16270021161) (lf 16270021161)) (node (lf 205107) (lf 8387368662370318) (lf 205107) (lf 205107)))) (node (node (node (lf 39654023) (lf 209263) (lf 6204154091426854) (lf 39654023)) (node (lf 15183667759) (lf 8457463871340568) (lf 15183667759) (lf 15183667759)) (node (lf 32405562063) (lf 8739904949361718) (lf 32405562063) (lf 32405562063)) (node (lf 15195230769) (lf 14523746509872) (lf 15195230769) (lf 15195230769))) (node (node (lf 18977856170500) (lf 26886311966) (lf 8601227433662506) (lf 18977856170500)) (node (lf 8739122713) (lf 24447577118) (lf 8739122713) (lf 8739122713)) (node (lf 65389273) (lf 14594320930880) (lf 65389273) (lf 65389273)) (node (lf 13237654830239832) (lf 34421659731) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 87715) (lf 15418957792832) (lf 16799258171448) (lf 87715)) (node (lf 13219823971502) (lf 7259960408300584) (lf 13219823971502) (lf 13219823971502)) (node (lf 124647) (lf 16522768597068) (lf 124647) (lf 124647)) (node (lf 220075) (lf 16373517940744) (lf 220075) (lf 220075))) (node (node (lf 5372024291182003210) (lf 32244817987) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5911824443228325896) (lf 22581671976) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481411241) (lf 29967806478) (lf 33481411241) (lf 33481411241)) (node (lf 217409) (lf 16237689073684) (lf 217409) (lf 217409)))) (node (node (node (lf 9293627408781828) (lf 219513) (lf 15965226039334) (lf 9293627408781828)) (node (lf 16518490709160) (lf 17062862821400) (lf 16518490709160) (lf 16518490709160)) (node (lf 6128138514200037396) (lf 24460720182) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557254377) (lf 16795918460976) (lf 34557254377) (lf 34557254377))) (node (node (lf 48050839) (lf 51182622) (lf 16241447172144) (lf 48050839)) (node (lf 8471737899) (lf 24997557278) (lf 8471737899) (lf 8471737899)) (node (lf 114397) (lf 14594331945024) (lf 114397) (lf 114397)) (node (lf 17144231350488) (lf 5851894024521736) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 31052354215) (lf 15420057501768) (lf 34414305340) (lf 31052354215)) (node (lf 34544647857) (lf 7471891276133416) (lf 34544647857) (lf 34544647857)) (node (lf 28625477) (lf 8742244632813646) (lf 28625477) (lf 28625477)) (node (lf 213273) (lf 8319473013542920) (lf 213273) (lf 213273))) (node (node (lf 28604965) (lf 17062862797848) (lf 28604965) (lf 28604965)) (node (lf 104011) (lf 8738941802938414) (lf 104011) (lf 104011)) (node (lf 62248651) (lf 14523474927652) (lf 62248651) (lf 62248651)) (node (lf 211277) (lf 17614509198372) (lf 211277) (lf 211277)))) (node (node (node (lf 10615537167) (lf 219519) (lf 7330466860392490) (lf 10615537167)) (node (lf 64317093) (lf 15413596962840) (lf 64317093) (lf 64317093)) (node (lf 6165082517612825622) (lf 14181197191226) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32303731) (lf 29980392508) (lf 32303731) (lf 32303731))) (node (node (lf 29031214228) (lf 26218134574) (lf 8389847126954032) (lf 29031214228)) (node (lf 17205419660442) (lf 26876088350) (lf 17205419660442) (lf 17205419660442)) (node (lf 25475661) (lf 26876090440) (lf 25475661) (lf 25475661)) (node (lf 13378667733375068) (lf 8314937528044552) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 6587436553) (lf 33328787532) (lf 8319480261300286) (lf 6587436553)) (node (lf 5840188786643076100) (lf 7472853348814888) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27577927) (lf 16522772275296) (lf 27577927) (lf 27577927)) (node (lf 197927) (lf 8315213211259918) (lf 197927) (lf 197927))) (node (node (lf 14910510607) (lf 11977609993240) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 8741140826210350) (lf 14919441935) (lf 14919441935)) (node (lf 32274502884) (lf 15348109172774) (lf 32274502884) (lf 32274502884)) (node (lf 217429) (lf 8315628480913444) (lf 217429) (lf 217429))))) (node (node (node (node (lf 5509637) (lf 200035) (lf 17618535745572) (lf 5509637)) (node (lf 32128196263) (lf 7260782894543896) (lf 32128196263) (lf 32128196263)) (node (lf 15187877449) (lf 13768342933558) (lf 15187877449) (lf 15187877449)) (node (lf 16524813913262) (lf 15352405205034) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 13380115) (lf 20433618456) (lf 7331841249937450) (lf 13380115)) (node (lf 25683650215) (lf 12530312829982) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 17067427295290) (lf 23374361) (lf 23374361)) (node (lf 126583) (lf 16246167885892) (lf 126583) (lf 126583))) (node (node (lf 25443865) (lf 25007290426) (lf 16243326221368) (lf 25443865)) (node (lf 17062196791) (lf 30097326110) (lf 17062196791) (lf 17062196791)) (node (lf 17622443342040) (lf 26876639304) (lf 17622443342040) (lf 17622443342040)) (node (lf 197891) (lf 17615844040712) (lf 197891) (lf 197891))) (node (node (lf 31317118601) (lf 17072546181216) (lf 8601235755161704) (lf 31317118601)) (node (lf 14112034373) (lf 8740315387177000) (lf 14112034373) (lf 14112034373)) (node (lf 6489131342348980264) (lf 14527762571272) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 219447) (lf 8390117441460238) (lf 219447) (lf 219447)))) (node (node (node (lf 43851399) (lf 216433) (lf 12116923801638) (lf 43851399)) (node (lf 15183667753) (lf 13764316401688) (lf 15183667753) (lf 15183667753)) (node (lf 59089609) (lf 8740317266225206) (lf 59089609) (lf 59089609)) (node (lf 12955629021876272) (lf 29976721456) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 76435) (lf 27700010014) (lf 23638077488) (lf 76435)) (node (lf 16255315481) (lf 17066889341982) (lf 16255315481) (lf 16255315481)) (node (lf 65385113) (lf 25802348608) (lf 65385113) (lf 65385113)) (node (lf 13237654827085880) (lf 5991119685426184) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 60117669) (lf 17068242825280) (lf 16243326221372) (lf 60117669)) (node (lf 25684438190) (lf 6767928951204904) (lf 25684438190) (lf 25684438190)) (node (lf 120515) (lf 17074673999948) (lf 120515) (lf 120515)) (node (lf 201993) (lf 8175849306094600) (lf 201993) (lf 201993))) (node (node (lf 31452649122) (lf 33337179256) (lf 31452649122) (lf 31452649122)) (node (lf 28104298181) (lf 12530331708462) (lf 28104298181) (lf 28104298181)) (node (lf 33481396905) (lf 15352397864974) (lf 33481396905) (lf 33481396905)) (node (lf 200005) (lf 8317000722974740) (lf 200005) (lf 200005)))) (node (node (node (lf 22722974343) (lf 211325) (lf 34403285030) (lf 22722974343)) (node (lf 10774259140674578) (lf 8458425944022040) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8600134121530564) (lf 7472306008916026) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254321) (lf 16246163167282) (lf 34557254321) (lf 34557254321))) (node (node (lf 78361) (lf 15419379335208) (lf 6909217270168624) (lf 78361)) (node (lf 5660817894048293914) (lf 14594320924702) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113307) (lf 15418965672000) (lf 113307) (lf 113307)) (node (lf 33356411) (lf 11288263542792) (lf 33356411) (lf 33356411))) (node (node (lf 31052353159) (lf 17069305270339) (lf 16386939738172) (lf 31052353159)) (node (lf 34410429616) (lf 12804404311080) (lf 34410429616) (lf 34410429616)) (node (lf 62247653) (lf 8459670947676244) (lf 62247653) (lf 62247653)) (node (lf 210207) (lf 17623897135112) (lf 210207) (lf 210207))) (node (node (lf 6589011495) (lf 6415121007530008) (lf 6589011495) (lf 6589011495)) (node (lf 31461054146) (lf 8739491558756398) (lf 31461054146) (lf 31461054146)) (node (lf 62772907) (lf 29973575716) (lf 62772907) (lf 62772907)) (node (lf 218445) (lf 6696735035905060) (lf 218445) (lf 218445)))) (node (node (node (lf 45948551) (lf 12528862129176) (lf 17615852953642) (lf 45948551)) (node (lf 64054436) (lf 17062863892504) (lf 64054436) (lf 64054436)) (node (lf 126681) (lf 17067426224186) (lf 126681) (lf 126681)) (node (lf 8813030826419378) (lf 29985120316) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 79387) (lf 14182432414774) (lf 8601228238968880) (lf 79387)) (node (lf 16794286651) (lf 32241653790) (lf 16794286651) (lf 16794286651)) (node (lf 32815693) (lf 8458432386473032) (lf 32815693) (lf 32815693)) (node (lf 13378666925963324) (lf 11700580406280) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 14103629321) (lf 51182668) (lf 8317831799152708) (lf 14103629321)) (node (lf 30654171842) (lf 13766476468264) (lf 30654171842) (lf 30654171842)) (node (lf 27037223) (lf 17074675052656) (lf 27037223) (lf 27037223)) (node (lf 208167) (lf 17615845613582) (lf 208167) (lf 208167))) (node (node (lf 23802500775) (lf 8456226920750104) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485732934) (lf 6768205708162102) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62248164) (lf 15349988228134) (lf 62248164) (lf 62248164)) (node (lf 213335) (lf 14315683868708) (lf 213335) (lf 213335))))) (node (node (node (node (lf 18106885) (lf 199017) (lf 17620146364452) (lf 18106885)) (node (lf 8385998717799566) (lf 8738526533284888) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15192072781) (lf 13768356040758) (lf 15192072781) (lf 15192072781)) (node (lf 123505) (lf 16246161070122) (lf 123505) (lf 123505))) (node (node (lf 47003283) (lf 21917400088) (lf 8177090820087850) (lf 47003283)) (node (lf 33201942183) (lf 14591904996382) (lf 33201942183) (lf 33201942183)) (node (lf 31765065) (lf 7261750335934528) (lf 31765065) (lf 31765065)) (node (lf 65400563) (lf 34415157328) (lf 65400563) (lf 65400563))) (node (node (lf 38679904286) (lf 25812572224) (lf 16793889441848) (lf 38679904286)) (node (lf 8470158879) (lf 32245342238) (lf 8470158879) (lf 8470158879)) (node (lf 58983) (lf 17070110579788) (lf 58983) (lf 58983)) (node (lf 204035) (lf 14311925772296) (lf 204035) (lf 204035))) (node (node (lf 12117354301576) (lf 30115952736) (lf 8601373730987116) (lf 12117354301576)) (node (lf 14112034313) (lf 8741140020903976) (lf 14112034313) (lf 14112034313)) (node (lf 33483510503) (lf 16246152157192) (lf 33483510503) (lf 33483510503)) (node (lf 205113) (lf 6204151675507732) (lf 205113) (lf 205113)))) (node (node (node (lf 6977933276680327) (lf 200053) (lf 22295900198) (lf 6977933276680327)) (node (lf 32392961705) (lf 8458013627158552) (lf 32392961705) (lf 32392961705)) (node (lf 43603) (lf 8741141899952182) (lf 43603) (lf 43603)) (node (lf 32409246441) (lf 14527773057072) (lf 32409246441) (lf 32409246441))) (node (node (lf 55915157) (lf 32255041566) (lf 15966568214576) (lf 55915157)) (node (lf 16255308313) (lf 13768878748702) (lf 16255308313) (lf 16255308313)) (node (lf 63069) (lf 8458431312731200) (lf 63069) (lf 63069)) (node (lf 34559356649) (lf 7328125834763272) (lf 34559356649) (lf 34559356649))) (node (node (lf 5298136284355380230) (lf 25802344000) (lf 15969252575292) (lf 5298136284355380230)) (node (lf 17071677) (lf 7471616398224424) (lf 17071677) (lf 17071677)) (node (lf 100003) (lf 33319088204) (lf 100003) (lf 100003)) (node (lf 216331) (lf 8316999112361992) (lf 216331) (lf 216331))) (node (node (lf 16015915) (lf 12527360031768) (lf 16015915) (lf 16015915)) (node (lf 28104297097) (lf 7894104549651502) (lf 28104297097) (lf 28104297097)) (node (lf 8741766846058664) (lf 16385203297294) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 209221) (lf 17623900280852) (lf 209221) (lf 209221)))) (node (node (node (lf 52769417) (lf 217469) (lf 8319477040074790) (lf 52769417)) (node (lf 63794867) (lf 7895888303269912) (lf 63794867) (lf 63794867)) (node (lf 8600133718083732) (lf 13219136569402) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32407659185) (lf 29980392504) (lf 32407659185) (lf 32407659185))) (node (node (lf 14955029) (lf 13426113413166) (lf 8176266991667248) (lf 14955029)) (node (lf 33738815155) (lf 25802342430) (lf 33738815155) (lf 33738815155)) (node (lf 128723) (lf 17068232601664) (lf 128723) (lf 128723)) (node (lf 33355379) (lf 8314800089090056) (lf 33355379) (lf 33355379))) (node (node (lf 8104935117636742) (lf 26886339656) (lf 34423760956) (lf 8104935117636742)) (node (lf 36419) (lf 7472303592996904) (lf 36419) (lf 36419)) (node (lf 64346853) (lf 8742245438120020) (lf 64346853) (lf 64346853)) (node (lf 218399) (lf 8174063404992526) (lf 218399) (lf 218399))) (node (node (lf 8468585999) (lf 7470652178059288) (lf 8468585999) (lf 8468585999)) (node (lf 14651005509) (lf 16516057700398) (lf 14651005509) (lf 14651005509)) (node (lf 121453) (lf 16246159497252) (lf 121453) (lf 121453)) (node (lf 216399) (lf 8385584908751908) (lf 216399) (lf 216399)))) (node (node (node (lf 27694538374) (lf 13216056901656) (lf 14316489175082) (lf 27694538374)) (node (lf 64047252) (lf 12529507520542) (lf 64047252) (lf 64047252)) (node (lf 108183) (lf 7895892866672698) (lf 108183) (lf 108183)) (node (lf 16807945813) (lf 31730751548) (lf 16807945813) (lf 16807945813))) (node (node (lf 79507) (lf 16517144830006) (lf 13492926050354) (lf 79507)) (node (lf 8740697655) (lf 14596199980062) (lf 8740697655) (lf 8740697655)) (node (lf 49759) (lf 8458844703336520) (lf 49759) (lf 49759)) (node (lf 13449173378055230) (lf 8174474916549640) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 7661177353) (lf 17070130262094) (lf 8601230923323460) (lf 7661177353)) (node (lf 20746823) (lf 15415736571944) (lf 20746823) (lf 20746823)) (node (lf 62770887) (lf 15343537888264) (lf 62770887) (lf 62770887)) (node (lf 216365) (lf 14312731080718) (lf 216365) (lf 216365))) (node (node (lf 25682075303) (lf 6767926803721240) (lf 25682075303) (lf 25682075303)) (node (lf 6020685853350202382) (lf 8738530559816758) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17075330607) (lf 16385209588774) (lf 17075330607) (lf 17075330607)) (node (lf 210267) (lf 13078728570916) (lf 210267) (lf 210267)))))) (node (node (node (node (node (lf 9733) (lf 211297) (lf 16377276037156) (lf 9733)) (node (lf 25681548967) (lf 8456776676568088) (lf 25681548967) (lf 25681548967)) (node (lf 8389164252630158) (lf 7261199237939254) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6597218146260130862) (lf 29975146538) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 54861449) (lf 14590446446616) (lf 14316489177130) (lf 54861449)) (node (lf 7664848407) (lf 14178781253662) (lf 7664848407) (lf 7664848407)) (node (lf 102039) (lf 8459667458015290) (lf 102039) (lf 102039)) (node (lf 13096848487663700) (lf 67223100) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 57750676) (lf 13426116558906) (lf 25517652024) (lf 57750676)) (node (lf 8740695583) (lf 15421642156062) (lf 8740695583) (lf 8740695583)) (node (lf 114383) (lf 8741144315871304) (lf 114383) (lf 114383)) (node (lf 34557248193) (lf 12112896221192) (lf 34557248193) (lf 34557248193))) (node (node (lf 14105727497) (lf 17070927179860) (lf 17623379136592) (lf 14105727497)) (node (lf 60658375) (lf 7895478133890088) (lf 60658375) (lf 60658375)) (node (lf 119401) (lf 14523467587592) (lf 119401) (lf 119401)) (node (lf 208177) (lf 7331837491841038) (lf 208177) (lf 208177)))) (node (node (node (lf 18619911) (lf 209257) (lf 8601226628356132) (lf 18619911)) (node (lf 29647407) (lf 7261195211407384) (lf 29647407) (lf 29647407)) (node (lf 30253883081) (lf 17066889353270) (lf 30253883081) (lf 30253883081)) (node (lf 15195755057) (lf 16795916888106) (lf 15195755057) (lf 15195755057))) (node (node (lf 18969802318852) (lf 25007256606) (lf 8600952555753514) (lf 18969802318852)) (node (lf 16930540702870) (lf 12806265531422) (lf 16930540702870) (lf 16930540702870)) (node (lf 65385173) (lf 13769697693760) (lf 65385173) (lf 65385173)) (node (lf 17075645566134) (lf 16386969361516) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 26147) (lf 14594751899712) (lf 16248963387448) (lf 26147)) (node (lf 25954186927) (lf 6556272961281064) (lf 25954186927) (lf 25954186927)) (node (lf 117443) (lf 17070915889228) (lf 117443) (lf 117443)) (node (lf 209815) (lf 14311925774344) (lf 209815) (lf 209815))) (node (node (lf 87595) (lf 17074693664880) (lf 87595) (lf 87595)) (node (lf 14112033289) (lf 16515256082472) (lf 14112033289) (lf 14112033289)) (node (lf 33483510501) (lf 15347297571854) (lf 33483510501) (lf 33483510501)) (node (lf 209815) (lf 12114507882516) (lf 209815) (lf 209815)))) (node (node (node (lf 9293627404848132) (lf 214393) (lf 34403282982) (lf 9293627404848132)) (node (lf 32397157033) (lf 14588952221720) (lf 32397157033) (lf 32397157033)) (node (lf 109141) (lf 16517135130678) (lf 109141) (lf 109141)) (node (lf 32409244337) (lf 16246162642992) (lf 32409244337) (lf 32409244337))) (node (node (lf 14433815) (lf 32540190) (lf 13492657616944) (lf 14433815)) (node (lf 10985779033821208) (lf 16517668303902) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 38427) (lf 8458843629594688) (lf 38427) (lf 38427)) (node (lf 9024343486091480) (lf 10188751906824) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 23532490375) (lf 26894702664) (lf 15970863194172) (lf 23532490375)) (node (lf 17070641) (lf 6768203829113896) (lf 17070641) (lf 17070641)) (node (lf 27576901) (lf 8741145121177678) (lf 27576901) (lf 27576901)) (node (lf 199957) (lf 8388192490790920) (lf 199957) (lf 199957))) (node (node (lf 16015909) (lf 14588952198168) (lf 16015909) (lf 16015909)) (node (lf 8177644761352328) (lf 7472304398303278) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152811) (lf 15346766466084) (lf 29152811) (lf 29152811)) (node (lf 214345) (lf 7329778860313636) (lf 214345) (lf 214345)))) (node (node (node (lf 9364133860875275) (lf 213375) (lf 12117460672554) (lf 9364133860875275)) (node (lf 32664022707) (lf 8459662894612504) (lf 32664022707) (lf 32664022707)) (node (lf 60999) (lf 8739493169369146) (lf 60999) (lf 60999)) (node (lf 9023792654426288) (lf 31999188024) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 29165431433) (lf 16518892544046) (lf 8388197859500080) (lf 29165431433)) (node (lf 13081846043802) (lf 15420031537182) (lf 13081846043802) (lf 13081846043802)) (node (lf 8811378329097370) (lf 15420031539272) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33752208570) (lf 11425702497288) (lf 33752208570) (lf 33752208570))) (node (node (lf 5513169417) (lf 30107549772) (lf 8177093504442430) (lf 5513169417)) (node (lf 11428729413) (lf 13216721174568) (lf 11428729413) (lf 11428729413)) (node (lf 60132005) (lf 28487252052) (lf 60132005) (lf 60132005)) (node (lf 204069) (lf 8385307078052878) (lf 204069) (lf 204069))) (node (node (lf 14910510631) (lf 11565306236952) (lf 14910510631) (lf 14910510631)) (node (lf 11688645605233732) (lf 8740316192483374) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 29678157) (lf 34418280484) (lf 29678157) (lf 29678157)) (node (lf 211285) (lf 6908253586874404) (lf 211285) (lf 211285))))) (node (node (node (node (lf 99975) (lf 218465) (lf 7331840444631076) (lf 99975)) (node (lf 32128196267) (lf 6768201681630232) (lf 32128196267) (lf 32128196267)) (node (lf 13040393805) (lf 8738942876680246) (lf 13040393805) (lf 13040393805)) (node (lf 32409243311) (lf 15349989276714) (lf 32409243311) (lf 32409243311))) (node (node (lf 107185) (lf 16518886776856) (lf 16790399776810) (lf 107185)) (node (lf 5588619149531696150) (lf 17065010286622) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 25473621) (lf 8742241948459066) (lf 25473621) (lf 25473621)) (node (lf 65399509) (lf 16385215880254) (lf 65399509) (lf 65399509))) (node (node (lf 16530959) (lf 15418170064954) (lf 31703726136) (lf 16530959)) (node (lf 17062723103) (lf 28487231518) (lf 17062723103) (lf 17062723103)) (node (lf 34553049809) (lf 16519550525512) (lf 34553049809) (lf 34553049809)) (node (lf 34556985536) (lf 8174887233413128) (lf 34556985536) (lf 34556985536))) (node (node (lf 31317118629) (lf 28505341012) (lf 17624184446032) (lf 31317118629)) (node (lf 8106588688450694) (lf 14178793856040) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 15194165801) (lf 29966235656) (lf 15194165801) (lf 15194165801)) (node (lf 210231) (lf 8177087061991438) (lf 210231) (lf 210231)))) (node (node (node (lf 43848327) (lf 211313) (lf 11704606938150) (lf 43848327)) (node (lf 17064489) (lf 8738938850148376) (lf 17064489) (lf 17064489)) (node (lf 59089615) (lf 14180672379958) (lf 59089615) (lf 59089615)) (node (lf 15195218481) (lf 28366106672) (lf 15195218481) (lf 15195218481))) (node (node (lf 40184467) (lf 26894700574) (lf 17623906048042) (lf 40184467)) (node (lf 16257413687) (lf 14592978742302) (lf 16257413687) (lf 16257413687)) (node (lf 59093657) (lf 15418957797440) (lf 59093657) (lf 59093657)) (node (lf 13237654830239800) (lf 34421712492) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 91811) (lf 15419385626688) (lf 34421659704) (lf 91811)) (node (lf 25819968694) (lf 7893279110618152) (lf 25819968694) (lf 25819968694)) (node (lf 118467) (lf 17072526508108) (lf 118467) (lf 118467)) (node (lf 222127) (lf 34395420680) (lf 222127) (lf 222127))) (node (node (lf 31590276779) (lf 32263436400) (lf 31590276779) (lf 31590276779)) (node (lf 5912387393181747208) (lf 6556823522405422) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 33483510473) (lf 28357195790) (lf 33483510473) (lf 33483510473)) (node (lf 220481) (lf 13488899520532) (lf 220481) (lf 220481)))) (node (node (node (lf 40178311) (lf 221561) (lf 16240104994854) (lf 40178311)) (node (lf 91699) (lf 20433639448) (lf 91699) (lf 91699)) (node (lf 6128983214411523092) (lf 7050093540704314) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32408720081) (lf 16797529073712) (lf 32408720081) (lf 32408720081))) (node (node (lf 48049811) (lf 14178803555368) (lf 16378886649904) (lf 48049811)) (node (lf 8202774059) (lf 13769684058142) (lf 8202774059) (lf 8202774059)) (node (lf 113363) (lf 8459668263321664) (lf 113363) (lf 113363)) (node (lf 17625670865112) (lf 5992631513925640) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 24607805063) (lf 16519569137736) (lf 16248963387452) (lf 24607805063)) (node (lf 50691248) (lf 7894103744345128) (lf 50691248) (lf 50691248)) (node (lf 28625445) (lf 17070111649870) (lf 28625445) (lf 28625445)) (node (lf 214297) (lf 8389841758244872) (lf 214297) (lf 214297))) (node (node (lf 20630351139876) (lf 20433615896) (lf 20630351139876) (lf 20630351139876)) (node (lf 20748875) (lf 13217525956654) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 15348108648484) (lf 62248619) (lf 62248619)) (node (lf 212301) (lf 6204153822991396) (lf 212301) (lf 212301)))) (node (node (node (lf 9502945590383622) (lf 221567) (lf 8174891796815914) (lf 9502945590383622)) (node (lf 64317077) (lf 8742237385056280) (lf 64317077) (lf 64317077)) (node (lf 111315) (lf 14593515624506) (lf 111315) (lf 111315)) (node (lf 30729779) (lf 28371355708) (lf 30729779) (lf 30729779))) (node (node (lf 14863981684872) (lf 13218609922102) (lf 8600953361059888) (lf 14863981684872)) (node (lf 17205014647962) (lf 26876612638) (lf 17205014647962) (lf 17205014647962)) (node (lf 32817757) (lf 26876614728) (lf 32817757) (lf 32817757)) (node (lf 13378667733375036) (lf 17614501858312) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 14105727527) (lf 33337176140) (lf 17623911290942) (lf 14105727527)) (node (lf 5840189336398889988) (lf 7895065817026600) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27577895) (lf 17072527568992) (lf 27577895) (lf 27577895)) (node (lf 200999) (lf 8385581955961870) (lf 200999) (lf 200999))) (node (node (lf 14914706983) (lf 7259958260816920) (lf 14914706983) (lf 14914706983)) (node (lf 14918915655) (lf 15416549228590) (lf 14918915655) (lf 14918915655)) (node (lf 32274502884) (lf 29974097958) (lf 32274502884) (lf 32274502884)) (node (lf 218453) (lf 17615851380772) (lf 218453) (lf 218453))))) (node (node (node (node (lf 9703941) (lf 204131) (lf 8177090014781476) (lf 9703941)) (node (lf 32123997839) (lf 7471889128649752) (lf 32123997839) (lf 32123997839)) (node (lf 15192072783) (lf 7472855227863094) (lf 15192072783) (lf 15192072783)) (node (lf 16524813900974) (lf 15971283161130) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 39660179) (lf 21917399064) (lf 8176266186360874) (lf 39660179)) (node (lf 25683650199) (lf 12805191785502) (lf 25683650199) (lf 25683650199)) (node (lf 25473609) (lf 17067427819578) (lf 25473609) (lf 25473609)) (node (lf 33354359) (lf 16247778498628) (lf 33354359) (lf 33354359))) (node (node (lf 25461279) (lf 26221279290) (lf 14319978842168) (lf 25461279)) (node (lf 8471207455) (lf 30097850398) (lf 8471207455) (lf 8471207455)) (node (lf 17622443342032) (lf 14596199980108) (lf 17622443342032) (lf 17622443342032)) (node (lf 199555) (lf 7330599735944200) (lf 199555) (lf 199555))) (node (node (lf 23800924809) (lf 30097326115) (lf 17623922301032) (lf 23800924809)) (node (lf 9816541705) (lf 14591110195240) (lf 9816541705) (lf 9816541705)) (node (lf 6489412817325690920) (lf 14311929716744) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 220471) (lf 8601223675566094) (lf 220471) (lf 220471)))) (node (node (node (lf 52240007) (lf 218023) (lf 8174891259944998) (lf 52240007)) (node (lf 10703754299202600) (lf 7261744967225368) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 63283913) (lf 14592989243446) (lf 63283913) (lf 63283913)) (node (lf 12955629021863984) (lf 15349990849584) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 55913107) (lf 28496930846) (lf 13080339181616) (lf 55913107)) (node (lf 8739115545) (lf 24460160030) (lf 8739115545) (lf 8739115545)) (node (lf 8741146621743256) (lf 25802872896) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 13237654558650424) (lf 9776435043336) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 30645766818) (lf 17068653080640) (lf 16380765699132) (lf 30645766818)) (node (lf 98881) (lf 7049403930012712) (lf 98881) (lf 98881)) (node (lf 120483) (lf 32244817996) (lf 120483) (lf 120483)) (node (lf 204041) (lf 8316586795498504) (lf 204041) (lf 204041))) (node (node (lf 31455794850) (lf 51182716) (lf 31455794850) (lf 31455794850)) (node (lf 31325523653) (lf 6768204634420270) (lf 31325523653) (lf 31325523653)) (node (lf 8742248285587656) (lf 15972886433806) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 202053) (lf 8317825356701716) (lf 202053) (lf 202053)))) (node (node (node (lf 27017941639) (lf 212349) (lf 6909215927991334) (lf 27017941639)) (node (lf 10774259677545490) (lf 8739900922829848) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 7755433910044820) (lf 7894518477127738) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32408707761) (lf 16247773780018) (lf 32408707761) (lf 32408707761))) (node (node (lf 3361483273) (lf 17065021599784) (lf 7331429738380336) (lf 3361483273)) (node (lf 5660817894048289818) (lf 15418957791262) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128735) (lf 8742242753765440) (lf 128735) (lf 128735)) (node (lf 32831091) (lf 6907425195051016) (lf 32831091) (lf 32831091))) (node (node (lf 6415535501558918) (lf 17069324955720) (lf 16799258171452) (lf 6415535501558918)) (node (lf 34410429616) (lf 7050091124785192) (lf 34410429616) (lf 34410429616)) (node (lf 64344805) (lf 8741145926484052) (lf 64344805) (lf 64344805)) (node (lf 213279) (lf 17624970881032) (lf 213279) (lf 213279))) (node (node (lf 6589011471) (lf 6766964731039768) (lf 6589011471) (lf 6589011471)) (node (lf 10891859525) (lf 13767281774638) (lf 10891859525) (lf 10891859525)) (node (lf 65918635) (lf 15349987703844) (lf 65918635) (lf 65918635)) (node (lf 210255) (lf 7330053738222628) (lf 210255) (lf 210255)))) (node (node (node (lf 54337159) (lf 13424765463576) (lf 8315766725174314) (lf 54337159)) (node (lf 64054420) (lf 17062864416792) (lf 64054420) (lf 64054420)) (node (lf 111255) (lf 24997042234) (lf 111255) (lf 111255)) (node (lf 125557) (lf 31193878588) (lf 125557) (lf 125557))) (node (node (lf 8140307) (lf 14594749278262) (lf 17623907620912) (lf 8140307)) (node (lf 32799291) (lf 33317492766) (lf 32799291) (lf 32799291)) (node (lf 59095765) (lf 8739907365280840) (lf 59095765) (lf 59095765)) (node (lf 13449173917031518) (lf 6696731277808648) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 7663276581) (lf 14596229081166) (lf 8319481066606660) (lf 7663276581)) (node (lf 15696547384002) (lf 13766476992552) (lf 15696547384002) (lf 15696547384002)) (node (lf 62771943) (lf 17074675576944) (lf 62771943) (lf 62771943)) (node (lf 197931) (lf 19074674702) (lf 197931) (lf 197931))) (node (node (lf 25682075307) (lf 11977622576152) (lf 25682075307) (lf 25682075307)) (node (lf 6020121941324106766) (lf 12806270252086) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 63036132) (lf 15972892725286) (lf 63036132) (lf 63036132)) (node (lf 214359) (lf 15964957601828) (lf 214359) (lf 214359))))) (node (node (node (node (lf 69127) (lf 201065) (lf 8319476771639332) (lf 69127)) (node (lf 8386960926002318) (lf 12802256303128) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 15192072777) (lf 14180660320310) (lf 15192072777) (lf 15192072777)) (node (lf 15195757161) (lf 16240641883690) (lf 15195757161) (lf 15195757161))) (node (node (lf 7400970914441363) (lf 26212367384) (lf 8317828309491754) (lf 7400970914441363)) (node (lf 13081309170838) (lf 15416541862942) (lf 13081309170838) (lf 13081309170838)) (node (lf 23368217) (lf 7472856570040384) (lf 23368217) (lf 23368217)) (node (lf 65400551) (lf 16248990390376) (lf 65400551) (lf 65400551))) (node (node (lf 38679904280) (lf 26222827584) (lf 34411153464) (lf 38679904280)) (node (lf 17062194735) (lf 33318563870) (lf 17062194735) (lf 17062194735)) (node (lf 6381115388755739682) (lf 27681397836) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 205711) (lf 15961199505416) (lf 205711) (lf 205711))) (node (node (lf 15966585310372) (lf 30097850403) (lf 17624191786092) (lf 15966585310372)) (node (lf 14114132549) (lf 15415743922216) (lf 14114132549) (lf 14114132549)) (node (lf 32407670473) (lf 16247762769928) (lf 32407670473) (lf 32407670473)) (node (lf 207161) (lf 11702189970452) (lf 207161) (lf 207161)))) (node (node (node (lf 70153) (lf 205173) (lf 13491315437606) (lf 70153)) (node (lf 50684591) (lf 8739488605966360) (lf 50684591) (lf 50684591)) (node (lf 109267) (lf 15417622970422) (lf 109267) (lf 109267)) (node (lf 34557255405) (lf 15352406777904) (lf 34557255405) (lf 34557255405))) (node (node (lf 109205) (lf 32263430174) (lf 16241447170096) (lf 109205)) (node (lf 10981929802813464) (lf 24984450078) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 47643) (lf 8739906291539008) (lf 47643) (lf 47643)) (node (lf 34559355625) (lf 8172550771186696) (lf 34559355625) (lf 34559355625))) (node (node (lf 5299825684777029154) (lf 26222852160) (lf 16244131530812) (lf 5299825684777029154)) (node (lf 8740696625) (lf 7893828866436136) (lf 8740696625) (lf 8740696625)) (node (lf 8530729332999330) (lf 33093708) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197903) (lf 8387367857063944) (lf 197903) (lf 197903))) (node (node (lf 28598827) (lf 12802238987288) (lf 28598827) (lf 28598827)) (node (lf 31325522569) (lf 8457054507267118) (lf 31325522569) (lf 31325522569)) (node (lf 8742248285573288) (lf 34418269198) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 201031) (lf 5992772710976548) (lf 201031) (lf 201031)))) (node (node (node (lf 52777609) (lf 219517) (lf 8390120662685734) (lf 52777609)) (node (lf 49112723) (lf 8458838260885528) (lf 49112723) (lf 49112723)) (node (lf 45651) (lf 13219137093690) (lf 45651) (lf 45651)) (node (lf 34557239985) (lf 31197024312) (lf 34557239985) (lf 34557239985))) (node (node (lf 7656974857) (lf 13770113454126) (lf 8317004481071152) (lf 7656974857)) (node (lf 25684694683) (lf 25802866718) (lf 25684694683) (lf 25684694683)) (node (lf 108187) (lf 17068233125952) (lf 108187) (lf 108187)) (node (lf 33355371) (lf 17614233421832) (lf 33355371) (lf 33355371))) (node (node (lf 8104935922943110) (lf 26894728264) (lf 7331843934292030) (lf 8104935922943110)) (node (lf 101059) (lf 7894516061208616) (lf 101059) (lf 101059)) (node (lf 62245573) (lf 16521161138260) (lf 62245573) (lf 62245573)) (node (lf 220447) (lf 8314800894396430) (lf 220447) (lf 220447))) (node (node (lf 14914708015) (lf 7892864646271000) (lf 14914708015) (lf 14914708015)) (node (lf 5984586550283113540) (lf 17065815611438) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28628557) (lf 16247770109988) (lf 28628557) (lf 28628557)) (node (lf 218447) (lf 17615046071332) (lf 218447) (lf 218447)))) (node (node (node (lf 73353) (lf 13426107645976) (lf 16240641863722) (lf 73353)) (node (lf 93751) (lf 12804386476062) (lf 93751) (lf 93751)) (node (lf 114375) (lf 8458842824288314) (lf 114375) (lf 114375)) (node (lf 16808995429) (lf 31733897276) (lf 16808995429) (lf 16808995429))) (node (node (lf 95899) (lf 16518894641206) (lf 16241715605554) (lf 95899)) (node (lf 8740697647) (lf 16520352668702) (lf 8740697647) (lf 8740697647)) (node (lf 48719) (lf 8740319682144328) (lf 48719) (lf 48719)) (node (lf 6885977045520137278) (lf 8315212405953544) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14107824677) (lf 27700033614) (lf 17623912863812) (lf 14107824677)) (node (lf 27038279) (lf 16515252394024) (lf 27038279) (lf 27038279)) (node (lf 62770855) (lf 15346490689544) (lf 62770855) (lf 62770855)) (node (lf 219437) (lf 16236883769358) (lf 219437) (lf 219437))) (node (node (lf 23802498703) (lf 7049401782529048) (lf 23802498703) (lf 23802498703)) (node (lf 27836386959) (lf 12806282834998) (lf 27836386959) (lf 27836386959)) (node (lf 15195741743) (lf 14523476500522) (lf 15195741743) (lf 15195741743)) (node (lf 212315) (lf 13491047004196) (lf 212315) (lf 212315)))))) (node (node (node (node (node (lf 9735) (lf 213345) (lf 34402760740) (lf 9735)) (node (lf 23533014671) (lf 8738251655375896) (lf 23533014671) (lf 23533014671)) (node (lf 8389164117101710) (lf 7472305472045110) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6597710727469374510) (lf 28364535850) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 54878863) (lf 14594741413912) (lf 15965762910250) (lf 54878863)) (node (lf 15986880039) (lf 14591099686942) (lf 15986880039) (lf 15986880039)) (node (lf 126615) (lf 8741142436823098) (lf 126615) (lf 126615)) (node (lf 13097123769010260) (lf 15352410447934) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 16530971) (lf 13770116599866) (lf 26324531256) (lf 16530971)) (node (lf 17062723127) (lf 16521157978142) (lf 17062723127) (lf 17062723127)) (node (lf 115297) (lf 15420038889544) (lf 115297) (lf 115297)) (node (lf 34559090912) (lf 12112897269768) (lf 34559090912) (lf 34559090912))) (node (node (lf 14107824649) (lf 17070935568468) (lf 8390126299830352) (lf 14107824649)) (node (lf 52792967) (lf 8458428091505704) (lf 52792967) (lf 52792967)) (node (lf 16267922985) (lf 15348101308424) (lf 16267922985) (lf 16267922985)) (node (lf 197939) (lf 8176262428264462) (lf 197939) (lf 197939)))) (node (node (node (lf 18632199) (lf 197999) (lf 17623904475172) (lf 18632199)) (node (lf 8737021481) (lf 7472301445513240) (lf 8737021481) (lf 8737021481)) (node (lf 32401366729) (lf 24460171318) (lf 32401366729) (lf 32401366729)) (node (lf 15195742769) (lf 34415137834) (lf 15195742769) (lf 15195742769))) (node (node (lf 9716662359303172) (lf 26221245470) (lf 17623369175082) (lf 9716662359303172)) (node (lf 8668436843023510) (lf 13218583964702) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 56994457) (lf 13769698218048) (lf 56994457) (lf 56994457)) (node (lf 127609) (lf 16799283079276) (lf 127609) (lf 127609))) (node (node (lf 84643) (lf 15418957791267) (lf 34420609080) (lf 84643)) (node (lf 25954184879) (lf 6767379195386920) (lf 25954184879) (lf 25954184879)) (node (lf 117411) (lf 28486707276) (lf 117411) (lf 117411)) (node (lf 215971) (lf 15961199507464) (lf 215971) (lf 215971))) (node (node (lf 15490603) (lf 32244817955) (lf 15490603) (lf 15490603)) (node (lf 14114132489) (lf 17065011376168) (lf 14114132489) (lf 14114132489)) (node (lf 32407669449) (lf 14523469160462) (lf 32407669449) (lf 32407669449)) (node (lf 211265) (lf 8315626333429780) (lf 211265) (lf 211265)))) (node (node (node (lf 4758337233296296964) (lf 215971) (lf 13491315439654) (lf 4758337233296296964)) (node (lf 63267497) (lf 15413589088280) (lf 63267497) (lf 63267497)) (node (lf 15725791765) (lf 17066890424374) (lf 15725791765) (lf 15725791765)) (node (lf 34557255377) (lf 16247773255728) (lf 34557255377) (lf 34557255377))) (node (node (lf 40185491) (lf 51181598) (lf 14317294483504) (lf 40185491)) (node (lf 95803) (lf 17067426214942) (lf 95803) (lf 95803)) (node (lf 63003) (lf 8740318608402496) (lf 63003) (lf 63003)) (node (lf 17625670871272) (lf 7328538151626760) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 31050257063) (lf 14183106911304) (lf 16245742149692) (lf 31050257063)) (node (lf 17068593) (lf 7049678807921704) (lf 17068593) (lf 17068593)) (node (lf 27576869) (lf 15420844195918) (lf 27576869) (lf 27576869)) (node (lf 206101) (lf 8599298724896776) (lf 206101) (lf 206101))) (node (node (lf 28598821) (lf 15413589064728) (lf 28598821) (lf 28598821)) (node (lf 8177645701663880) (lf 7894516866514990) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773995) (lf 14522669618212) (lf 62773995) (lf 62773995)) (node (lf 216393) (lf 8174203796737060) (lf 216393) (lf 216393)))) (node (node (node (lf 73231) (lf 215423) (lf 6697148158074922) (lf 73231)) (node (lf 8527424342803602) (lf 8741137873420312) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 36375) (lf 13768892387386) (lf 36375) (lf 36375)) (node (lf 9023792653377712) (lf 32002333752) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 20574709896) (lf 17068648362030) (lf 17620149510192) (lf 20574709896)) (node (lf 17205419664554) (lf 16519547359262) (lf 17205419664554) (lf 17205419664554)) (node (lf 113245) (lf 16519547361352) (lf 113245) (lf 113245)) (node (lf 16809519677) (lf 7329775102217224) (lf 16809519677) (lf 16809519677))) (node (node (lf 14103629349) (lf 30115938380) (lf 8317830993846334) (lf 14103629349)) (node (lf 13578312261) (lf 13766463885352) (lf 13578312261) (lf 13578312261)) (node (lf 118375) (lf 8742247048732768) (lf 118375) (lf 118375)) (node (lf 207141) (lf 6204150870201358) (lf 207141) (lf 207141))) (node (node (lf 8468059663) (lf 6767377047903256) (lf 8468059663) (lf 8468059663)) (node (lf 11688645606021700) (lf 14591915501614) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32823909) (lf 14522670142502) (lf 32823909) (lf 32823909)) (node (lf 212309) (lf 7330466055086116) (lf 212309) (lf 212309))))) (node (node (node (node (lf 99987) (lf 220075) (lf 8176265381054500) (lf 99987)) (node (lf 32123999887) (lf 7049676660438040) (lf 32123999887) (lf 32123999887)) (node (lf 15187877453) (lf 13218599698486) (lf 15187877453) (lf 15187877453)) (node (lf 32409231023) (lf 14526160865322) (lf 32409231023) (lf 32409231023))) (node (node (lf 54878857) (lf 17064347627544) (lf 34404333610) (lf 54878857)) (node (lf 5588619561984085014) (lf 22581104670) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 23374409) (lf 16517671477306) (lf 23374409) (lf 23374409)) (node (lf 64342741) (lf 34418293822) (lf 64342741) (lf 64342741))) (node (node (lf 5155429569463331854) (lf 15419384053818) (lf 31972685880) (lf 5155429569463331854)) (node (lf 8471211567) (lf 16522768597022) (lf 8471211567) (lf 8471211567)) (node (lf 9022690991124688) (lf 17069306343496) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17694254547136) (lf 8315624722817032) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 23800925833) (lf 16522790363232) (lf 17624989755472) (lf 23800925833)) (node (lf 102985) (lf 7895890450753576) (lf 102985) (lf 102985)) (node (lf 16267907625) (lf 15349980363784) (lf 16267907625) (lf 16267907625)) (node (lf 213303) (lf 8317824551395342) (lf 213303) (lf 213303)))) (node (node (node (lf 52236935) (lf 213361) (lf 8315216432485414) (lf 52236935)) (node (lf 29647401) (lf 13214573166616) (lf 29647401) (lf 29647401)) (node (lf 63283919) (lf 7895892329801782) (lf 63283919) (lf 63283919)) (node (lf 15194169905) (lf 29976719408) (lf 15194169905) (lf 15194169905))) (node (node (lf 40184467) (lf 42768414) (lf 17624979793962) (lf 40184467)) (node (lf 7664849433) (lf 15417615608862) (lf 7664849433) (lf 7664849433)) (node (lf 65385161) (lf 16518473619520) (lf 65385161) (lf 65385161)) (node (lf 13237654830231608) (lf 34421718636) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 84517) (lf 16518487007296) (lf 13494536666172) (lf 84517)) (node (lf 25819968686) (lf 8456229068233768) (lf 25819968686) (lf 25819968686)) (node (lf 118435) (lf 30097326156) (lf 118435) (lf 118435)) (node (lf 198921) (lf 6909211901459464) (lf 198921) (lf 198921))) (node (node (lf 25010198178) (lf 32263437424) (lf 25010198178) (lf 25010198178)) (node (lf 5912387943877872648) (lf 6767929756511278) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33483510441) (lf 29967808526) (lf 33483510441) (lf 33483510441)) (node (lf 222127) (lf 16237689075732) (lf 222127) (lf 222127)))) (node (node (node (lf 44372615) (lf 199555) (lf 16377544472614) (lf 44372615)) (node (lf 10770410849977362) (lf 20434163736) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6128982939130169364) (lf 13219123986490) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32408720049) (lf 34418286640) (lf 32408720049) (lf 32408720049))) (node (node (lf 48049799) (lf 14182428744744) (lf 16791205083184) (lf 48049799)) (node (lf 16524801579) (lf 25789759518) (lf 16524801579) (lf 16524801579)) (node (lf 113355) (lf 8741143242129472) (lf 113355) (lf 113355)) (node (lf 17625670340824) (lf 6203737748031496) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 31052357287) (lf 17069305270307) (lf 16386402865212) (lf 31052357287)) (node (lf 34410429616) (lf 8738528680768552) (lf 34410429616) (lf 34410429616)) (node (lf 30722629) (lf 17070112174158) (lf 30722629) (lf 30722629)) (node (lf 218393) (lf 17623360262152) (lf 218393) (lf 218393))) (node (node (lf 20630354288676) (lf 20434140184) (lf 20630354288676) (lf 20630354288676)) (node (lf 28088907) (lf 13217526480942) (lf 28088907) (lf 28088907)) (node (lf 65920747) (lf 29973573668) (lf 65920747) (lf 65920747)) (node (lf 215373) (lf 11704337454116) (lf 215373) (lf 215373)))) (node (node (node (lf 9505146761122822) (lf 26212318232) (lf 8315629286219818) (lf 9505146761122822)) (node (lf 64309909) (lf 16513108074520) (lf 64309909) (lf 64309909)) (node (lf 114393) (lf 15418152491066) (lf 114393) (lf 114393)) (node (lf 64349875) (lf 29981968444) (lf 64349875) (lf 64349875))) (node (node (lf 29031214216) (lf 13426115510326) (lf 17623370747952) (lf 29031214216)) (node (lf 8809174868251802) (lf 28476217374) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 7473269960645704) (lf 24422989) (lf 24422989)) (node (lf 13378667733366844) (lf 6204150064894984) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 7661178377) (lf 42793036) (lf 17624179727422) (lf 7661178377)) (node (lf 5840189336935760900) (lf 8458015774642216) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29150791) (lf 17072528093280) (lf 29150791) (lf 29150791)) (node (lf 204071) (lf 12113702576142) (lf 204071) (lf 204071))) (node (node (lf 14910508559) (lf 7471064494922776) (lf 14910508559) (lf 14910508559)) (node (lf 14918915599) (lf 15416549752878) (lf 14918915599) (lf 14918915599)) (node (lf 32274502884) (lf 28363487270) (lf 32274502884) (lf 32274502884)) (node (lf 221525) (lf 22027464740) (lf 221525) (lf 221525))))) (node (node (node (node (lf 18092549) (lf 207203) (lf 8317827504185380) (lf 18092549)) (node (lf 32128196239) (lf 7894101596861464) (lf 32128196239) (lf 32128196239)) (node (lf 13040392777) (lf 8739492632498230) (lf 13040392777) (lf 13040392777)) (node (lf 16524812852398) (lf 15972893773866) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 47000211) (lf 20433634840) (lf 8317003675764778) (lf 47000211)) (node (lf 33201942195) (lf 13217510218782) (lf 33201942195) (lf 33201942195)) (node (lf 31769177) (lf 24997591098) (lf 31769177) (lf 31769177)) (node (lf 31780407) (lf 16246171031632) (lf 31780407) (lf 31780407))) (node (node (lf 25461273) (lf 26221280314) (lf 15969252575288) (lf 25461273)) (node (lf 17062196783) (lf 17074673999902) (lf 17062196783) (lf 17062196783)) (node (lf 17622443339984) (lf 15420836846668) (lf 17622443339984) (lf 17622443339984)) (node (lf 199939) (lf 18269368328) (lf 199939) (lf 199939))) (node (node (lf 31319216805) (lf 30107564128) (lf 8601373194116200) (lf 31319216805)) (node (lf 14114132551) (lf 14591110719528) (lf 14114132551) (lf 14114132551)) (node (lf 6489413298765205544) (lf 15352396292104) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 198969) (lf 17623898707982) (lf 198969) (lf 198969)))) (node (node (node (lf 43855495) (lf 219505) (lf 8315628749348902) (lf 43855495)) (node (lf 25950510761) (lf 7472851201331224) (lf 25950510761) (lf 25950510761)) (node (lf 63292113) (lf 14592989767734) (lf 63292113) (lf 63292113)) (node (lf 12955629020815408) (lf 14526162438192) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 78485) (lf 28505319454) (lf 13492657614896) (lf 78485)) (node (lf 16257413673) (lf 24460684318) (lf 16257413673) (lf 16257413673)) (node (lf 48733) (lf 7473268886903872) (lf 48733) (lf 48733)) (node (lf 34559356661) (lf 6694807132445704) (lf 34559356661) (lf 34559356661))) (node (node (lf 85543) (lf 25802342435) (lf 34409577532) (lf 85543)) (node (lf 8740698681) (lf 12529513294888) (lf 8740698681) (lf 8740698681)) (node (lf 124611) (lf 32245342284) (lf 124611) (lf 124611)) (node (lf 206089) (lf 8386955540200456) (lf 206089) (lf 206089))) (node (node (lf 16105367754402) (lf 11565283687448) (lf 16105367754402) (lf 16105367754402)) (node (lf 27030030985) (lf 7260785847333934) (lf 27030030985) (lf 27030030985)) (node (lf 8742248285587624) (lf 16246153730062) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 204101) (lf 8319474624155668) (lf 204101) (lf 204101)))) (node (node (node (lf 27022135943) (lf 213919) (lf 8317003138893862) (lf 27022135943)) (node (lf 49114803) (lf 14176645848088) (lf 49114803) (lf 49114803)) (node (lf 8600134121530516) (lf 8457468434743354) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557252305) (lf 55343160) (lf 34557252305) (lf 34557252305))) (node (node (lf 6565385) (lf 17068646789160) (lf 8316592164207664) (lf 6565385)) (node (lf 5660817893911712794) (lf 16518473613342) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 114331) (lf 16518476783680) (lf 114331) (lf 114331)) (node (lf 32831083) (lf 7329637663262728) (lf 32831083) (lf 32831083))) (node (node (lf 8104935923207842) (lf 26886338632) (lf 34421659708) (lf 8104935923207842)) (node (lf 67207856) (lf 13216708067368) (lf 67207856) (lf 67207856)) (node (lf 61196997) (lf 15421649502292) (lf 61196997) (lf 61196997)) (node (lf 215327) (lf 5992632319232014) (lf 215327) (lf 215327))) (node (node (lf 6589009423) (lf 7048439709847576) (lf 6589009423) (lf 6589009423)) (node (lf 14651005515) (lf 14591905011758) (lf 14651005515) (lf 14651005515)) (node (lf 61707947) (lf 15352403632164) (lf 61707947) (lf 61707947)) (node (lf 213327) (lf 8174478674646052) (lf 213327) (lf 213327)))) (node (node (node (lf 54353551) (lf 12803740038168) (lf 22832771114) (lf 54353551)) (node (lf 32795871380) (lf 20434188312) (lf 32795871380) (lf 32795871380)) (node (lf 108231) (lf 7473268081597498) (lf 108231) (lf 108231)) (node (lf 16808995443) (lf 31197024316) (lf 16808995443) (lf 16808995443))) (node (node (lf 8140299) (lf 15417633194038) (lf 17624176057392) (lf 8140299)) (node (lf 32801341) (lf 32544798) (lf 32801341) (lf 32801341)) (node (lf 115421) (lf 14183088299080) (lf 115421) (lf 115421)) (node (lf 13449173917023294) (lf 6907837511914504) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 6587435529) (lf 15420862808142) (lf 8389849811308612) (lf 6587435529)) (node (lf 30657317570) (lf 14178781272104) (lf 30657317570) (lf 30657317570)) (node (lf 61198023) (lf 32245348464) (lf 61198023) (lf 61198023)) (node (lf 199979) (lf 16236883767310) (lf 199979) (lf 199979))) (node (node (lf 23802500751) (lf 11977623100440) (lf 23802500751) (lf 23802500751)) (node (lf 6020685853485732878) (lf 7471893155181622) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122479) (lf 16246160021542) (lf 122479) (lf 122479)) (node (lf 217431) (lf 16239836557348) (lf 217431) (lf 217431))))) (node (node (node (node (lf 3936775) (lf 202089) (lf 8389845516341284) (lf 3936775)) (node (lf 90673) (lf 12802256827416) (lf 90673) (lf 90673)) (node (lf 11829656495364168) (lf 14592978753590) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 15195757137) (lf 16247771682858) (lf 15195757137) (lf 15195757137))) (node (node (lf 76309) (lf 26218093598) (lf 8388197054193706) (lf 76309)) (node (lf 16930540709030) (lf 16516057685022) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765017) (lf 7895069038252096) (lf 31765017) (lf 31765017)) (node (lf 65400503) (lf 16248993536104) (lf 65400503) (lf 65400503))) (node (node (lf 18979) (lf 14182024780864) (lf 15970863194168) (lf 18979)) (node (lf 17062194719) (lf 33319088158) (lf 17062194719) (lf 17062194719)) (node (lf 118501) (lf 27681922124) (lf 118501) (lf 118501)) (node (lf 206083) (lf 16236078460936) (lf 206083) (lf 206083))) (node (node (lf 8174891678910600) (lf 30107565152) (lf 17624997095532) (lf 8174891678910600)) (node (lf 10890807817) (lf 15415744446504) (lf 10890807817) (lf 10890807817)) (node (lf 32407670441) (lf 34418266120) (lf 32407670441) (lf 32407670441)) (node (lf 210235) (lf 11702191019028) (lf 210235) (lf 210235)))) (node (node (node (lf 9808654857) (lf 203659) (lf 14315952304166) (lf 9808654857)) (node (lf 32397157039) (lf 13764328984600) (lf 32397157039) (lf 32397157039)) (node (lf 108227) (lf 15417623494710) (lf 108227) (lf 108227)) (node (lf 32409246417) (lf 15971284734000) (lf 32409246417) (lf 32409246417))) (node (node (lf 77335) (lf 33328787486) (lf 16378886647856) (lf 77335)) (node (lf 10985779033828392) (lf 14181197181982) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 42571) (lf 14182014557248) (lf 42571) (lf 42571)) (node (lf 34559355609) (lf 8383657005292552) (lf 34559355609) (lf 34559355609))) (node (node (lf 5299825134215644166) (lf 25812597824) (lf 16381571008572) (lf 5299825134215644166)) (node (lf 17071673) (lf 8738253802859560) (lf 17071673) (lf 17071673)) (node (lf 117349) (lf 8740320487450702) (lf 117349) (lf 117349)) (node (lf 203023) (lf 17618528405512) (lf 203023) (lf 203023))) (node (node (lf 16012837) (lf 13214557420568) (lf 16012837) (lf 16012837)) (node (lf 8177645701663940) (lf 12805209617454) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8742248285049000) (lf 14522665423892) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 206151) (lf 6203878945082404) (lf 206151) (lf 206151)))) (node (node (node (lf 27022144137) (lf 221565) (lf 8601226896791590) (lf 27022144137)) (node (lf 63796915) (lf 8740313239693336) (lf 63796915) (lf 63796915)) (node (lf 48729) (lf 13768879804474) (lf 48729) (lf 48729)) (node (lf 9023792654438608) (lf 31703737912) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 14955017) (lf 26218108974) (lf 17618538891312) (lf 14955017)) (node (lf 33738815147) (lf 26863505438) (lf 33738815147) (lf 33738815147)) (node (lf 128715) (lf 25802897472) (lf 128715) (lf 128715)) (node (lf 33355323) (lf 5992768952880136) (lf 33355323) (lf 33355323))) (node (node (lf 86569) (lf 27700010060) (lf 8176268870715454) (lf 86569)) (node (lf 102083) (lf 8457466018824232) (lf 102083) (lf 102083)) (node (lf 62245541) (lf 16521161662548) (lf 62245541) (lf 62245541)) (node (lf 205089) (lf 17614234994702) (lf 205089) (lf 205089))) (node (node (lf 14911036943) (lf 8455814603886616) (lf 14911036943) (lf 14911036943)) (node (lf 11687544482993220) (lf 23386953774) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 29678181) (lf 16385209064484) (lf 29678181) (lf 29678181)) (node (lf 201041) (lf 12116654317604) (lf 201041) (lf 201041)))) (node (node (node (lf 90767) (lf 13770107686936) (lf 34404331562) (lf 90767)) (node (lf 8470687283) (lf 13216704909342) (lf 8470687283) (lf 8470687283)) (node (lf 126687) (lf 8740317803096122) (lf 126687) (lf 126687)) (node (lf 16808995413) (lf 32002333756) (lf 16808995413) (lf 16808995413))) (node (node (lf 49100435) (lf 26220230710) (lf 16241715607602) (lf 49100435)) (node (lf 8740697631) (lf 17070110579742) (lf 8740697631) (lf 8740697631)) (node (lf 65119) (lf 14595405162568) (lf 65119) (lf 65119)) (node (lf 34559353569) (lf 8385581150655496) (lf 34559353569) (lf 34559353569))) (node (node (lf 14103628297) (lf 27700034638) (lf 17624986609732) (lf 14103628297)) (node (lf 19172871) (lf 17065010305064) (lf 19172871) (lf 19172871)) (node (lf 64868007) (lf 15346759126024) (lf 64868007) (lf 64868007)) (node (lf 198961) (lf 16374323247118) (lf 198961) (lf 198961))) (node (node (lf 32124526247) (lf 12527365811224) (lf 32124526247) (lf 32124526247)) (node (lf 8389164252632262) (lf 12806283359286) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17074802223) (lf 15348110221354) (lf 17074802223) (lf 17074802223)) (node (lf 215387) (lf 14315683870756) (lf 215387) (lf 215387)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 215393) (lf 8316590553594916) (lf 4650039322884967428)) (node (lf 32123999911) (lf 12527378394136) (lf 32123999911) (lf 32123999911)) (node (lf 107089) (lf 7894517940256822) (lf 107089) (lf 107089)) (node (lf 32409245359) (lf 29975148586) (lf 32409245359) (lf 32409245359))) (node (node (lf 90761) (lf 15419375140888) (lf 16240641865770) (lf 90761)) (node (lf 8470160935) (lf 15415736553502) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 15418159841338) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65399539) (lf 15972899016766) (lf 65399539) (lf 65399539))) (node (node (lf 8138255) (lf 26221254714) (lf 27938289720) (lf 8138255)) (node (lf 8740691487) (lf 17070915889182) (lf 8740691487) (lf 8740691487)) (node (lf 25473617) (lf 15420039413832) (lf 25473617) (lf 25473617)) (node (lf 34559090880) (lf 6908249828777992) (lf 34559090880) (lf 34559090880))) (node (node (lf 23800925861) (lf 28505339988) (lf 8601232533936208) (lf 23800925861)) (node (lf 60661447) (lf 8739903070313512) (lf 60661447) (lf 60661447)) (node (lf 16270021193) (lf 29966233608) (lf 16270021193) (lf 16270021193)) (node (lf 199987) (lf 8316999917668366) (lf 199987) (lf 199987)))) (node (node (node (lf 37556871) (lf 205711) (lf 17624172911652) (lf 37556871)) (node (lf 15179472425) (lf 7894513913724952) (lf 15179472425) (lf 15179472425)) (node (lf 54894281) (lf 24460695606) (lf 54894281) (lf 54894281)) (node (lf 15195230801) (lf 34418283562) (lf 15195230801) (lf 15195230801))) (node (node (lf 18977855382532) (lf 26222821406) (lf 8390121199556650) (lf 18977855382532)) (node (lf 8739122729) (lf 13768341875742) (lf 8739122729) (lf 8739122729)) (node (lf 59093705) (lf 14182002497600) (lf 59093705) (lf 59093705)) (node (lf 16271069753) (lf 16799286225004) (lf 16271069753) (lf 16271069753))) (node (node (lf 85667) (lf 15418975371328) (lf 16386939738168) (lf 85667)) (node (lf 25684700847) (lf 11979757476904) (lf 25684700847) (lf 25684700847)) (node (lf 120551) (lf 28487231564) (lf 120551) (lf 120551)) (node (lf 218023) (lf 16236078462984) (lf 218023) (lf 218023))) (node (node (lf 28079659) (lf 32255047792) (lf 28079659) (lf 28079659)) (node (lf 5912387943877872708) (lf 17065011900456) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407669417) (lf 15348102881294) (lf 32407669417) (lf 32407669417)) (node (lf 215361) (lf 19879981076) (lf 215361) (lf 215361)))) (node (node (node (lf 9293627408781830) (lf 217465) (lf 14315952306214) (lf 9293627408781830)) (node (lf 63275697) (lf 16513104910360) (lf 63275697) (lf 63275697)) (node (lf 6128983214411523140) (lf 17066890948662) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255345) (lf 16385212210224) (lf 34557255345) (lf 34557255345))) (node (node (lf 40185479) (lf 42794014) (lf 15966568216624) (lf 40185479)) (node (lf 8471737907) (lf 24997032990) (lf 8471737907) (lf 8471737907)) (node (lf 6237280849675981850) (lf 14594331420736) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17625670871256) (lf 8313700577454088) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 24606232199) (lf 14595423774792) (lf 16383181627452) (lf 24606232199)) (node (lf 11263474171670576) (lf 12804391203880) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 30726757) (lf 15420844720206) (lf 30726757) (lf 30726757)) (node (lf 211225) (lf 17620139024392) (lf 211225) (lf 211225))) (node (node (lf 28604977) (lf 16513104886808) (lf 28604977) (lf 28604977)) (node (lf 8177645701662856) (lf 8457466824130606) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65919723) (lf 15347303339044) (lf 65919723) (lf 65919723)) (node (lf 218441) (lf 8314941286140964) (lf 218441) (lf 218441)))) (node (node (node (lf 6316367367) (lf 217471) (lf 6908254392180778) (lf 6316367367)) (node (lf 47008405) (lf 15413596438552) (lf 47008405) (lf 47008405)) (node (lf 60951) (lf 13768892911674) (lf 60951) (lf 60951)) (node (lf 9023792384942256) (lf 67223096) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 14863981684872) (lf 26218133550) (lf 8319478382252080) (lf 14863981684872)) (node (lf 17205419664538) (lf 17069305270302) (lf 17205419664538) (lf 17205419664538)) (node (lf 25475669) (lf 17069305272392) (lf 25475669) (lf 25475669)) (node (lf 16807942717) (lf 8174200038640648) (lf 16807942717) (lf 16807942717))) (node (node (lf 7663276583) (lf 32263430220) (lf 17620153180222) (lf 7663276583)) (node (lf 11428727301) (lf 7261747114709032) (lf 11428727301) (lf 11428727301)) (node (lf 29151847) (lf 16522771751008) (lf 29151847) (lf 29151847)) (node (lf 208165) (lf 11701385712654) (lf 208165) (lf 208165))) (node (node (lf 14914706987) (lf 7048852026711064) (lf 14914706987) (lf 14914706987)) (node (lf 106063) (lf 8459665847402542) (lf 106063) (lf 106063)) (node (lf 32823885) (lf 14523475451942) (lf 32823885) (lf 32823885)) (node (lf 214357) (lf 8174890991509540) (lf 214357) (lf 214357))))) (node (node (node (node (lf 26080781446) (lf 197987) (lf 8317002870458404) (lf 26080781446)) (node (lf 25681546895) (lf 12802243720216) (lf 25681546895) (lf 25681546895)) (node (lf 13040393801) (lf 13218600222774) (lf 13040393801) (lf 13040393801)) (node (lf 16524813913294) (lf 14527771484202) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 27963497608) (lf 17068642594840) (lf 8316591358901290) (lf 27963497608)) (node (lf 5588619561848556566) (lf 22581628958) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 31765077) (lf 16517672001594) (lf 31765077) (lf 31765077)) (node (lf 17075377129684) (lf 16244131538500) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 17055257) (lf 16518895689786) (lf 67139640) (lf 17055257)) (node (lf 8471211551) (lf 17072526508062) (lf 8471211551) (lf 8471211551)) (node (lf 15491736383696) (lf 17069306867784) (lf 15491736383696) (lf 15491736383696)) (node (lf 17694254547136) (lf 8385993467518984) (lf 17694254547136) (lf 17694254547136))) (node (node (lf 31319216807) (lf 17072537792608) (lf 8390129521055848) (lf 31319216807)) (node (lf 10890808901) (lf 8458840408369192) (lf 10890808901) (lf 10890808901)) (node (lf 6489413298765219880) (lf 14311926571016) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 214327) (lf 8389842563551246) (lf 214327) (lf 214327)))) (node (node (node (lf 39657095) (lf 215409) (lf 12116922753062) (lf 39657095)) (node (lf 29655601) (lf 13214573690904) (lf 29655601) (lf 29655601)) (node (lf 32405562057) (lf 8458842287417398) (lf 32405562057) (lf 32405562057)) (node (lf 12955629021876304) (lf 28366108720) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 28628560531) (lf 51157022) (lf 12255704933424) (lf 28628560531)) (node (lf 16255315497) (lf 16517131430942) (lf 16255315497) (lf 16255315497)) (node (lf 56988313) (lf 17068231530560) (lf 56988313) (lf 56988313)) (node (lf 6777679273082794040) (lf 34423815796) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 10280713976038404) (lf 16518897262656) (lf 14319173532732) (lf 10280713976038404)) (node (lf 25819966638) (lf 11979770584104) (lf 25819966638) (lf 25819966638)) (node (lf 124651) (lf 30097850444) (lf 124651) (lf 124651)) (node (lf 200969) (lf 7331424369671176) (lf 200969) (lf 200969))) (node (node (lf 16105367754402) (lf 33337178232) (lf 16105367754402) (lf 16105367754402)) (node (lf 5912387943877871624) (lf 7471617203530798) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407655081) (lf 15349981936654) (lf 32407655081) (lf 32407655081)) (node (lf 198981) (lf 34398566420) (lf 198981) (lf 198981)))) (node (node (node (lf 52761223) (lf 201607) (lf 16789862905894) (lf 52761223)) (node (lf 10774259678340642) (lf 7473263518194712) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 32939281045) (lf 7261199774810170) (lf 32939281045) (lf 32939281045)) (node (lf 34557254353) (lf 28366633010) (lf 34557254353) (lf 34557254353))) (node (node (lf 12527385519238) (lf 15415754145832) (lf 34405906480) (lf 12527385519238)) (node (lf 8471209515) (lf 14182002491422) (lf 8471209515) (lf 8471209515)) (node (lf 128733) (lf 15418965147712) (lf 128733) (lf 128733)) (node (lf 128635) (lf 11288262494216) (lf 128635) (lf 128635))) (node (node (lf 31050256007) (lf 17069316567112) (lf 34420609084) (lf 31050256007)) (node (lf 67207870) (lf 12804403786792) (lf 67207870) (lf 67207870)) (node (lf 26511909) (lf 27681945678) (lf 26511909) (lf 26511909)) (node (lf 220441) (lf 8601222870259720) (lf 220441) (lf 220441))) (node (node (lf 89647) (lf 6133646028722200) (lf 89647) (lf 89647)) (node (lf 20223499) (lf 7261747920015406) (lf 20223499) (lf 20223499)) (node (lf 62772939) (lf 28362962980) (lf 62772939) (lf 62772939)) (node (lf 216397) (lf 11704338502692) (lf 216397) (lf 216397)))) (node (node (node (lf 9505146765057542) (lf 13423691717656) (lf 8597104265027626) (lf 9505146765057542)) (node (lf 46745748) (lf 16513108598808) (lf 46745748) (lf 46745748)) (node (lf 111303) (lf 16517668313146) (lf 111303) (lf 111303)) (node (lf 65922739) (lf 28374507580) (lf 65922739) (lf 65922739))) (node (node (lf 29031213192) (lf 26220206134) (lf 8390122004863024) (lf 29031213192)) (node (lf 17070651) (lf 30089975838) (lf 17070651) (lf 17070651)) (node (lf 32815701) (lf 7895482428857416) (lf 32815701) (lf 32815701)) (node (lf 13378667731269692) (lf 11700579357704) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 14107824679) (lf 51181644) (lf 8177094309748804) (lf 14107824679)) (node (lf 28506688194) (lf 8739490753450024) (lf 28506688194) (lf 28506688194)) (node (lf 29150759) (lf 30097864800) (lf 29150759) (lf 29150759)) (node (lf 207143) (lf 8315625528123406) (lf 207143) (lf 207143))) (node (node (lf 14914706959) (lf 7893276963134488) (lf 14914706959) (lf 14914706959)) (node (lf 14918913551) (lf 17065817206830) (lf 14918913551) (lf 14918913551)) (node (lf 63036138) (lf 29974100006) (lf 63036138) (lf 63036138)) (node (lf 210263) (lf 13078728568868) (lf 210263) (lf 210263))))) (node (node (node (node (lf 18098693) (lf 209251) (lf 8388196248887332) (lf 18098693)) (node (lf 6697148857535630) (lf 8457051554477080) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 15187876425) (lf 13768355516470) (lf 15187876425) (lf 15187876425)) (node (lf 16455422287022) (lf 16240641877546) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 47001235) (lf 26212366360) (lf 17618537318442) (lf 47001235)) (node (lf 25683644055) (lf 14179586563102) (lf 25683644055) (lf 25683644055)) (node (lf 25473561) (lf 13769685110848) (lf 25473561) (lf 25473561)) (node (lf 33353271) (lf 16247781644368) (lf 33353271) (lf 33353271))) (node (node (lf 38671498264) (lf 13770118172736) (lf 16244131530808) (lf 38671498264)) (node (lf 17062196767) (lf 32244817950) (lf 17062196767) (lf 17062196767)) (node (lf 52837) (lf 16520352668748) (lf 52837) (lf 52837)) (node (lf 201607) (lf 13487288905736) (lf 201607) (lf 201607))) (node (node (lf 31317117577) (lf 30097326147) (lf 17624996046952) (lf 31317117577)) (node (lf 10890808841) (lf 8459665042096168) (lf 10890808841) (lf 10890808841)) (node (lf 6489413298764681256) (lf 15972884860936) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 201017) (lf 11427313110036) (lf 201017) (lf 201017)))) (node (node (node (lf 52252295) (lf 199029) (lf 17615851905062) (lf 52252295)) (node (lf 46489257) (lf 7895063669542936) (lf 46489257) (lf 46489257)) (node (lf 16522794081480) (lf 8459666921144374) (lf 16522794081480) (lf 16522794081480)) (node (lf 12955628752379952) (lf 15350796159024) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 55915157) (lf 30115938334) (lf 14317294481456) (lf 55915157)) (node (lf 16257413657) (lf 13219120837662) (lf 16257413657) (lf 16257413657)) (node (lf 47691) (lf 7895481355115584) (lf 47691) (lf 47691)) (node (lf 33485089513) (lf 6905913366551560) (lf 33485089513) (lf 33485089513))) (node (node (lf 7394316839) (lf 25812596800) (lf 14319978842172) (lf 7394316839)) (node (lf 8740698673) (lf 7260510164118568) (lf 8740698673) (lf 8740698673)) (node (lf 124579) (lf 33318563916) (lf 124579) (lf 124579)) (node (lf 208137) (lf 7331836686534664) (lf 208137) (lf 208137))) (node (node (lf 12867109) (lf 11977602120728) (lf 12867109) (lf 12867109)) (node (lf 31327621829) (lf 7471892081439790) (lf 31327621829) (lf 31327621829)) (node (lf 8460291869348008) (lf 16247764342798) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 206149) (lf 8601224480872468) (lf 206149) (lf 206149)))) (node (node (node (lf 44380809) (lf 215421) (lf 8317827772620838) (lf 44380809)) (node (lf 48064147) (lf 14176646372376) (lf 48064147) (lf 48064147)) (node (lf 8599858840176788) (lf 8738943413551162) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557252273) (lf 58488888) (lf 34557252273) (lf 34557252273))) (node (node (lf 6564361) (lf 13424771230766) (lf 7331842055243824) (lf 6564361)) (node (lf 25684698795) (lf 17068231524382) (lf 25684698795) (lf 25684698795)) (node (lf 108235) (lf 16518477307968) (lf 108235) (lf 108235)) (node (lf 32831035) (lf 8174062599686152) (lf 32831035) (lf 32831035))) (node (node (lf 8104385361822854) (lf 26894727240) (lf 34422185020) (lf 8104385361822854)) (node (lf 35395) (lf 7261197358891048) (lf 35395) (lf 35395)) (node (lf 61196965) (lf 15421650026580) (lf 61196965) (lf 61196965)) (node (lf 217375) (lf 11289068849166) (lf 217375) (lf 217375))) (node (node (lf 14911036967) (lf 11565293129752) (lf 14911036967) (lf 14911036967)) (node (lf 14649955909) (lf 15416541878318) (lf 14649955909) (lf 14649955909)) (node (lf 8812479994762410) (lf 15972892200996) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 215375) (lf 8315216164049956) (lf 215375) (lf 215375)))) (node (node (node (lf 27829018247) (lf 13425302336536) (lf 13079533875242) (lf 27829018247)) (node (lf 32795871380) (lf 11979749609502) (lf 32795871380) (lf 32795871380)) (node (lf 126675) (lf 8739905486232634) (lf 126675) (lf 126675)) (node (lf 16271074901) (lf 31703737916) (lf 16271074901) (lf 16271074901))) (node (node (lf 15482395) (lf 15419383005238) (lf 23906512946) (lf 15482395)) (node (lf 97855) (lf 33069086) (lf 97855) (lf 97855)) (node (lf 113365) (lf 7895894745720904) (lf 113365) (lf 113365)) (node (lf 13449173914926142) (lf 7330049980126216) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 14105727525) (lf 16520374444110) (lf 8390124689217604) (lf 14105727525)) (node (lf 101959) (lf 14591099705384) (lf 101959) (lf 101959)) (node (lf 61197991) (lf 33319090296) (lf 61197991) (lf 61197991)) (node (lf 212269) (lf 13488094214158) (lf 212269) (lf 212269))) (node (node (lf 32124526251) (lf 6556820569615384) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485730830) (lf 7894105623393334) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17075330639) (lf 16247770634278) (lf 17075330639) (lf 17075330639)) (node (lf 218455) (lf 34402758692) (lf 218455) (lf 218455))))) (node (node (node (node (lf 10228231) (lf 204137) (lf 17623367602212) (lf 10228231)) (node (lf 12869161) (lf 7050088977301528) (lf 12869161) (lf 12869161)) (node (lf 11829658509417544) (lf 15417615620150) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 15195757105) (lf 16383600024618) (lf 15195757105) (lf 15195757105))) (node (node (lf 11415071251) (lf 24470383646) (lf 17620147937322) (lf 11415071251)) (node (lf 16930540709014) (lf 23386414110) (lf 16930540709014) (lf 16930540709014)) (node (lf 59093717) (lf 8458018995867712) (lf 59093717) (lf 59093717)) (node (lf 64874167) (lf 16386402865235) (lf 64874167) (lf 64874167))) (node (node (lf 20003) (lf 14182435036224) (lf 16245742149688) (lf 20003)) (node (lf 17062190623) (lf 33093662) (lf 17062190623) (lf 17062190623)) (node (lf 120549) (lf 15421642156108) (lf 120549) (lf 120549)) (node (lf 207763) (lf 34395418632) (lf 207763) (lf 207763))) (node (node (lf 15966585310344) (lf 30097850435) (lf 17624997619822) (lf 15966585310344)) (node (lf 14116229701) (lf 8742239532539944) (lf 14116229701) (lf 14116229701)) (node (lf 33481412297) (lf 15346492262414) (lf 33481412297) (lf 33481412297)) (node (lf 212283) (lf 8315214016566292) (lf 212283) (lf 212283)))) (node (node (node (lf 9291426234108932) (lf 211321) (lf 15965226037286) (lf 9291426234108932)) (node (lf 63267503) (lf 13764329508888) (lf 63267503) (lf 63267503)) (node (lf 124627) (lf 8742241411588150) (lf 124627) (lf 124627)) (node (lf 32409246385) (lf 15972895346736) (lf 32409246385) (lf 32409246385))) (node (node (lf 8139287) (lf 33337176094) (lf 34405904432) (lf 8139287)) (node (lf 10985779033828376) (lf 14593515615262) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 63059) (lf 14182015081536) (lf 63059) (lf 63059)) (node (lf 33484559065) (lf 5991532002289672) (lf 33484559065) (lf 33484559065))) (node (node (lf 5299825683971458054) (lf 26222853184) (lf 16793889441852) (lf 5299825683971458054)) (node (lf 17071665) (lf 12529525877800) (lf 17071665) (lf 17071665)) (node (lf 28627557) (lf 14596210993230) (lf 28627557) (lf 28627557)) (node (lf 204047) (lf 8177086256685064) (lf 204047) (lf 204047))) (node (node (lf 28595749) (lf 13764315331608) (lf 28595749) (lf 28595749)) (node (lf 7614145052117128) (lf 13217513373742) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120427) (lf 28358768660) (lf 120427) (lf 120427)) (node (lf 211273) (lf 11429459545124) (lf 211273) (lf 211273)))) (node (node (node (lf 13766483841670) (lf 210303) (lf 17623904999462) (lf 13766483841670)) (node (lf 63792787) (lf 14588962711576) (lf 63792787) (lf 63792787)) (node (lf 45639) (lf 7472855764734010) (lf 45639) (lf 45639)) (node (lf 9023792654438576) (lf 31730751544) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 5047131659050690568) (lf 14594747181102) (lf 8177091625394224) (lf 5047131659050690568)) (node (lf 25145726619) (lf 14183076237342) (lf 25145726619) (lf 25145726619)) (node (lf 104091) (lf 14183076239432) (lf 104091) (lf 104091)) (node (lf 65922747) (lf 6203875186985992) (lf 65922747) (lf 65922747))) (node (node (lf 6587436581) (lf 28496930892) (lf 8317006360119358) (lf 6587436581)) (node (lf 104131) (lf 8738940997632040) (lf 104131) (lf 104131)) (node (lf 64342725) (lf 17070916956244) (lf 64342725) (lf 64342725)) (node (lf 198949) (lf 11426507803662) (lf 198949) (lf 198949))) (node (node (lf 8468059687) (lf 8737289582694424) (lf 8468059687) (lf 8468059687)) (node (lf 11688643994620996) (lf 7895478939196462) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 16806894157) (lf 16797525927972) (lf 16806894157) (lf 16806894157)) (node (lf 203089) (lf 12116655366180) (lf 203089) (lf 203089)))) (node (node (node (lf 107151) (lf 26212341784) (lf 13079533877290) (lf 107151)) (node (lf 7664854567) (lf 13766462820382) (lf 7664854567) (lf 7664854567)) (node (lf 114327) (lf 14593526114362) (lf 114327) (lf 114327)) (node (lf 16271067733) (lf 32804497468) (lf 16271067733) (lf 16271067733))) (node (node (lf 79509) (lf 26220231734) (lf 8316592432643122) (lf 79509)) (node (lf 17062723131) (lf 27681397790) (lf 17062723131) (lf 17062723131)) (node (lf 48671) (lf 14595405686856) (lf 48671) (lf 48671)) (node (lf 34559353537) (lf 17615038731272) (lf 34559353537) (lf 34559353537))) (node (node (lf 7663276553) (lf 15421668114516) (lf 8319482677219408) (lf 7663276553)) (node (lf 5876288089845695494) (lf 22581123112) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 60657319) (lf 14522662278152) (lf 60657319) (lf 60657319)) (node (lf 203057) (lf 34396993550) (lf 203057) (lf 203057))) (node (node (lf 25682075279) (lf 7471614250740760) (lf 25682075279) (lf 25682075279)) (node (lf 7825252091006094) (lf 7050093003833398) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 14925209135) (lf 14523744937002) (lf 14925209135) (lf 14925209135)) (node (lf 218459) (lf 15964957603876) (lf 218459) (lf 218459)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28f836115fc30e09282420919dee78983e20998a3a28f82aa12a857d1cfc592791457f0f8835d141ca8e052830e8eb9e6e1419e8a78c824a0998aae2ae9e7e7a08d4e1cf857e79143bf7898cd60ef8d063c2878f426906d15fdd8a2228a9a78c866a3738d0a41c8e2e3cba34215f473f2ae9e8228e814a0c3824a13d82aa0f89dee0e09e45141c14a0c3849b0928ac2099414b0529e450efc122126414b1cf9e5e0529e8a0ef858e14143bf0ef878e77b4e2738d8f11334c1f6173478f7729e321cf9e5e140814a7a28ac208f8a8e762824a09982ba0ca84d279f9e262b581221268f0e38b8ed609d839e0f5a3a10efde321cf9e5e77285020529e8a2b0823e2a39d8a09283be16482660ae832a1349e7e7898ad604882768f184991cfc73e7919e821e3838277b478f0529e8a2b09dca2a39e3209283e609982ba0ca84d279f9e2613f9d8a78981222b5823e6c89b2a0d8835a2988baa2e8858a16d9e861268f0e38b8ed609d878e0f6803675c801e04d89061fe80f11cfde460529e8a2b0824a1cf9dee09982ba0529e8a0928ac21349e261659dca08f9e3213f8a8e76281221268f0e38b8ed6099832a79f8ad603ea3a5302cf0a4268f291cfcb960f98361141c4d2789414b772824a052850679f832a8f3450778c9e4608f8ad60b785063739e827a38aba3288bd62df8b8a2e59e8677b83c603e9d72030a39a3b58e2e3ba85e60d4450778c82de2b58d4e2a08a8e7628e8a2c9871a3d78d0a41b8e263b49e323538a822a39d8a0b78ad63a28b261c68f5e342907638d8f6a2c7850a14185022de873e79b4b7b1ad8ac61b8473f2a39d8a1c68f5e78c82de2a09b266c786ae1b0802e1cf87221b688d23f98e4a3eb90ca2de8bc67a04b7b412901e30c8ad62a0823e6c98aba2f68b7e2e28b9628d9e8677b8b7a334a39a37a8c0a1e587e53d7c8862229e6e3cdc6b62b186e53a2de323538a822a39d8a40d8e2e41c8d0a221888a79b8e3f1ad8ac61ba414f2e58365052ddca2a39d8a78c814a0ae832a79f8a823538ad605388862229e6e1ad8ac61b9871a2c9903e38d8f323cd414f772814a0ca9e7e2b59e323538a820ae8a8e7628e3e79b86b62b1814e2c9871a1b8414f08f903240d8e2638b8ed23a1878e000814d38fc14a0ca9e7e2b59e323538a820ae823e2a39d8a00b8e3e30c8b1e40c90363898e2e3b48e861e3814f002814d38fca8e762802e1b086ae052832a79f8ad678c8d4e2a082ba08f8e3e3898ed209d8f363cb8e2e3d890721b58e8a3424f378f29e313a2ce8a7a08dce7914e8b2ae8bd62e28b962de4e3f1ab8a823d7903241b86da2c78e3e342414b2a39d8a78ca3ae79b86ae2a6802e222a3d279f8d4e2b582de8f58d0a0528ed23898f5e40c86da2c78c3238fcbbe2f79e81052de320b78ad608f9d8a09d878e0e7800a38f8c322c7903638b8e868d0814938fdd8a78c8492199857a8d08f360528e3e3a263d70b78ad608f906e41c8e2638b8ed23cb903609d857a2c7839e1998c3212463d3092a3cf2ab82653b9d09a3b963cb8d085812a3de320928a8e7a08aba09982ba0c3832a13384da7729e7e7919e267a2823e2b584fe3359e8e3288bd62e28b967a19dee0f1859609d849e8f1ced68f0d09e3c34a8f78c824a13384da7919e267a28dce0918cd62a3a3c60998a3a28f8aae79f8d4e340906e3898ed23c2a3c2772a3ca127858a165836677b63cb13d84fa0aa83f279763c309182de13fa3c18f1ccd60919e320ae830e0ca9dca79f84fe3538d0241b8e263b48f0a8f0c78e00284a18efcd3a15088e636463bb250a3b727b88a93d9d07a3d963b30f983598ebc24a2b182658eacbaa0d963a78e69d718e8de868e7cba20d84be7279893e2874bdf2f78a3e2f9639b09080420f082793a8d0c23a863972b98b654e8c56a155856e4e8633f15785724fc5de7779a32d79ac82e2c3a2fd77ec03e2b58279779e33a30da33d75ac33e0cc8aae2d95d633368aa6347436b2e583693e2cf8a7589d7a0f29df9758c3de0f39d613e2dde675a83d279a4e53421908a3d34e4f42390923938e523e28e9a1d688ca06f6393423a38f4198f8979dca0225388622874b7b2de83c67a1873679d4b7b77b873677a4b772de8a3a2dd638b280895237e8a218d6ca068d6638771b9c6a24363832e983618dfe37e3168c56891637f85c8c4e85d637b175a3773708dbe29d478f2b5827d1e0c78e23787818dcc6b62278abe1ba4b9b2e78b9a271636f07c801d8dac95e07663674028b2f42a8fc92cacb2e28b8b298d8d0aa402635f1e587b93edce523ed635b1c088058d5ddbe78182de7854c2b2e88369309cc2a2938c258d4c9620764fbb3ac901a43441df0d6836207d8ba62ea89c5072c1de23981c9210c73a1b48842172cf624278fb9171c5ca27085c58d3c4260ad634b2a98b658d1c93a1588d594e4cc4230ea29525ac96a56b999a088945525ad392587821e53248bb21c88ba25a88954e4c22a08993918d0dd8a06c9e31) (ReplayFast.packedGroup 6 0x390cf761bf40c739c80c5003ce420034e3338c800d95dcad609fc23e09f645b27ca45937cc9fa37c634734aa345944c9629444e2f0938e2d79bc25279b436b09483698e0c2528e04c2b0948c291b9c6b61b94ce321f8ce104dc88204d42b309382b10adc24e0ad435b0948359289ca022894a1f2808a1d286ca0228642af09382ad0aac24e0aa42a709382a522cc87622c48a721d88a522bc87622b47a31af87a11b7c6b61b746e31ad86e11ffca061ff4a2b2808a291c5c6ba1c5435f094835d0d8c2520d8480328188011feca061fe48072818805202ca062025dab0529da9132c2561326573064a351053c2520535b1f0939b1d8eac2528ea4157007815606281cd919c9ea9194a2327a8a022538a2195bca022548a2195ac9ea280894e2178a1d22ac94627b887605d88a9959e252222a22d958c8322efa311957c702213878922acd1622a655b9208d59955caa63478a522da65532758da2349a51d953c9ee90f8205952c90a0746547281870224365430b89f81057c1d2076815e928653f42d8fa34068fa194ecfd642d65371bca35e1d4a3cb8f28f9594ce3ce1d3652f21980b207389061e2651f24aa51d94ac55e34a8d59949c53a37665232808e0e288651f4298dd9946d0823544e53394868d3e1d08a3e16517358907e42fd0c227e90be37a636336e89fa1888d2e37a4f3f8d88f3d944cd3a3656467280a465943c55e942cd2a358489321c8891941ca0228865034158c6993fc6f21d64aeb3658aea24364fb1b1874d38ec00e4008e3993dcaa229d64f38eb878193bc47e219811d93ac30a76d4fd74068fd53e9d0c23e964e327e8d269385b270949b25939c63693564e32fc8c6a37ca4df8ff9055418d06641864db0b19e058d5e0660c2a355935c26e14664d3212a359429cd5a14ec53a42964cf9298d5991dc87627b817691d4fcb2778fc914ed0aa420453714d890a14e4fcb3688d2621c891e33e8fc9910e44235464cb05b819225281d1931c99e26885cd930c87233e889592fc0e204764bb255a4b7064a44992cc4aa13964af02ca36992aca02381a4653f2c8963f28fd642a901a42090c642d8d523798c3637464a72cb9081928c096007649f12386a9926cd268e963bb21da3b93c6c5121688f1a925d0aa3cf649321c86c6223648f368a3e93c5d0c23c563ef27ba3ed922c10e0726487058801d920e3fe41f647f1bc8fdf4308fde234647b12585118edc8768ed647725288a93d5cf5a3d5647304e820591bd0ce3ecd0663ec646b2c3a325919c86a289642327e863e90864631908695917c16a072645b2498836284645721f89c5914caee2db644f0258155912c16a07463e728089528f964472168805910c8c61d6504b21d90493adcf5a3ad4f1f4228f1d3a5d08a3a54d372efa33934ccd3634c8a7590fc166007643b21d88a9228c876228501740690156cacb8a31c9b2990dc70a2434d0f3438d1229d643312a85c590bcdae1788dd990ac4aa173642725881d1908cbf237b641f2589e89906c9ea0814f273d68f25905c95a2d58d95903c96205aa40d904e3623f2640f074a40b062a407063801d8f6ca02254a3d9900d0068ffd0c242f63fb12a853d8fdc9fa34b860a37a63f305a82058fbc16e08163eb27e8d2e18e8de9055c15600763e727a8a218f8c7021e263df42a90a53f3cfce376908a42b63db27a8e0228863d71d7a3cf3f2a3cb42a8f818f1d08a3f363a727e8da279f8dea8e8d0a68d8d0aa43163438d890a57a2c1920744eb34068eb17a1d016406909179fcda23764be72808be579bc40e8e74ed30218aff3b4909a3964afb2bf8afa2435e332e88c21366c24e2bf8d99789ca6629380560ab5dcb2a88be13a6d01a3a65d8b2a88b690d9c2520d9425f31f8bd508ec23a0975b2b2a88bd16c9cb960d85b233268bdd6c7c3f62bb831e38b507759084aa591504b27988a93d7c14a76a8f5e7a083927914f6f4008f6d40fca8e3af4f5f3d78bde3289e8d40ec70a007502f1ab888a1b54f6b0958a4e29782b600484c93d7de120529daa0e19e453cbc9422434d9b01b82b1362cd8a2388d993cacefe3c4d07a40e4f0f2e28bd53c2c1fa0074eeb2e28c722f64ebb10280620d88a4e0ad4e9f07e85cd127c23e13f849d38ace2a0034e4b2ae8bd5052c14a7848e4a791814a784838e7a083723959ded3a2cc462c74e572e58be1141c5061194e4b2ae9e820e39e45391d09a3c24e373958e9d099c24a2ae82651bac6b61ba4e2f01882ad388c24a0994d0728d8ed642790212a3d09a3b4478f28d8e4640b473f4138eb915fcb8e2e489c5141ced24268ef90efc19a151414b052830e1419e5e0fc824a0998a8e7628ac27a2814a0c3a3ae2ab87823d79e3279f8d4e29e8a3a3429dee15f9e6e00b86ae09282aa0ab80360189d7203083be1cf9e5e1489e260488cd60038d061e38e210efc4f62a39d8a2b09e8a052830e8eb8aae1e08f5e78c9e7e3538a7a15f850679785220ef4d0b0c3824a0f88266)) (q (ReplayFast.packedGroup 6 0x8166e327686c69b867e72f38ddd9f8cb5e9f7c8661e067db34a8d2662467d75639436088990d9f4c36e0e2838684367bf0de837e8646727049819d3f6cfda9c9863e18a95459c9d52218b97553f6ce36188863a5494e3718c861a18d9591357c92a9ef489b21c889a3f18fda2cb8fde38d908206f873235765bb0328219425c0ea04748bb1bca5b9226c87222e889a9f481be3a38e363f790969c967d31c987463f7907e35767cf08893fd9f2cdf29f1e40228467c31f78df59efc91e24e94b19eec9da22567b727388959ecc82e8f567af2458922246946d9ead4de08896319e9c37a0e1a0e19cce73206f50bf42f8a119e8c9ce998679f7568dce757679b1b188919e5e53a79f6793904a48d9e3c222530678b27789e2691678718e863e5d76783368a55a37a677f4ff8222555677b3498d2a61a67774058a119dccd5a9dbde86284676b3498d2a61e6767173a3821716763538822258d4f273c990d59d7c91e33e89de998400f1e3804a003675b8ffa3619d5c7022128789286c8de28667531ba877942fd0be401674f33e8d599d2c95a2d587799d1c91a97a67438f78dd9392cb96392673f2ab83163884eaf3ab87ed9cecdba18a8de99cdc6be271673301d87819cbcac2347672b3688cfa98667271c88d5d9c8c6c689b43bf0a083be14d84c200763fb23988e2190a3f99c7c2820cd671b0a183319c5cb8a29d67130a0833d9c3c536138a70b34285c59c1cb6236567030d585d19bfc9569ba66fb2d68d899bdcab61b866f32af86e22799e759bbc71624366eb27aa5059b9d0a237466e3223a5e21f2504f41387c19b7c7c29b6cfa243466d7223a4a79298d519b4cdae3f966cf2efa6bf3e487c105ecf863de875a05ea6bd9b2cf7642450bb061a48e34b8f7a4324f433d090b99b1ceb642565a705b894a96966c324087899afc07607666bb1c087f99adcffe3e1a4e59acc0b207266af1e58fe51b9cabe1b966ab1bca4459a9c9629a8cb5a36565db273891620a86c6976669f039801d129c062129669b2c6a50d9a5c0ae07244c71318ce19a4cd2e9704b532d48a759a3c6c68b8668b2d78866122878238f83419a1c9960815d631379d6213c66833ec901199fc816911667b2aa86e999dc9821f066732c18d5199bc1ce99ac18e05566673ec90ce37c63d71b189da8f58891998e4ce225665f06c8d59996c1762296657223a65394e8dd1993cf961f2664b27e818234b8f764348de5991c7e291b8de5990d00e3e1875d98fc94e287663b1f0898237442930a48d422c066333688d2698c4eaf3ec8ead90dc05e90d66373688de598ccbee379662f2408d9598ac9823796627368a6233498de5987c5c2271661b8faa4828d166172a9a34a96aca523474197065a5a9984cdba983cd2637a650b158a509982c7021ff66071bc87e5980c95237e8a2997fc9ea79d65fb2e28be141cc19a41c65f72548dfa28665f33688dd18d9e366223655f02d895a2d8a55d97be46e1f865eb1b18892979c7b6978cf9e3f465df1fba46e37b65db2248b2e975d00a284653327686c694c8891974cfea4344fb73ed9069973c17634765cb3e5a35d971cd26970cda237a65bf2568b628cfe33e1e165bb3de90ca37d65b7026801d96cce0e28a65af0a3801d96ac4ae04d65a727b88a690ea5a32af86e1967e4a6223659b2fd87ed965c952964c9ea287658f11b811d962c9ce33e8a128d98895961c8b22de84f138ece3a3fc65831bf8ff195fcaaa1b8657b0a085450efc28e0ef64e79398d5194bcba20d9651f33ea345939c8c61d364471e587e18e7c4ce0c585418d3c4aa14d633f2408d9177ec63637c50c32fb87e142acb621e0509f368a421426caaa1b9508b09886e9421c7021de507b066805b016890d41cc19600750672068bbe414c7b61f8904f3e98f91057c94a05748431ab8841411c9d69474e4f24d8e4d077c252077502b257a52d409cd2e9395023281a4453aec2523ae501f094a39d406c56a8cf4f5b0b89df909cc23e09c44a7093a34d128c246128435309184a509ec23e09e427708f8275090c2420d446d31ab86d11b5c6ae1b546db1ab86d9226c87222647e727d87e5225c872225488f21c888d284c9f22844deb27e8de9086c9fe0864def27e8ded379c9fa3794df727e8df51fcc9f61fc47ef27d87ed1f8c9f61f847eb27d87e93d0cf5a3d04feb4068fe93ddd01a3dd4f8f4068f8d398d07a3984fef4278fed38ad09e38a500342790713d8d09e3d84e874278e853b0d09e3b040c741980c53e7d0663e74ef34198ef13ded08a3de4fff42290853f8d0aa3f84f9742a8f953bbd0aa3bb4fe74308fe53ced0c23ce4f473d190513fecf464114fc33d18fc13dccf463dc46ff40086fd3a0d0023a04e6b4008e693ccd04e3cc4ff74268ff539dd09a39d4a374098a353fdd01e28d4ff340a8a353fbd02228d498f3fe898d3facffe2634fe73fc898d3f8cff626348d33fa88d13decfe62344f773fb88d139ccfe223446ff3de86fd) (ReplayFast.packedGroup 6 0x26a85d6105a93aa68697723e88fea5d5b2f6cb9b9a6c382fa72d6a2b39a8ec9a89c8fa28088da3848e1632b8d91a88ca023288e15a7acaf60ac4c73a7a8c71a87ca0628087b268d9a5a20799d1762cc927625af7a879af66e582f26c25af70bf82e66bd6a1f7169b9a0ba9b0da86c5ee1a56a1723f88da0746a0ba829c5a6f482de71f6a131928695a83c8f623f82960388071a82ea0a6f582d672d6a0b0b383026f96a0708890f50a7ca560a7801da80db966c282fa71f6953a808686a546a03718868a72b69ff015804e10c69fb56886c65656997a69a9faa65a98a56d69fba69954a607a9f718b97e1a7ce9ee7169b960b09bd1a7be9ee6e182e66f569ef0b382be6e669eb2bba9c701582b1a70ca025f5953e08893e5a5fc8fa23f854615083b6a4c69736bd82da6e15b670ae9cae6e882c20bd82f2a719bdd6d4e94ea5ca97ea645af30ae9b526cf82f60bc9b66a709af1a79c8fa23f8545a78c0620a96973a78a94fa5ca94da78e99255ba9df18f98b5a75e9d66f49b0a0b19b95a75e9d60af82d26bd69d76be82ea6e169935e6a992a73a9d5a76d5422fb952da75e9d254a860a54869d3185863a5d6694fa53977a1859525a53c5fa17f95415d8cfda550a94e5d869cf26a89a690a5b2f6cb830a0bc9bad6cbdb2e0bd9af5a66caeea66690ba42a9d6a749c5a0b082f2a7369d7a4282ba6e59b9a0b382fe6e1a9c26bd69d30ae82be0b982ea6f5a9c26c369cf0aea90a6f4a9c26c269cb01582ada71c2aa0a98aee0159b2da70c056a6fcaee0ab679f9e79d05a6ee9baa6f9b860bb9be5a6fc2d60af9bada6edb9671f82ca6f469b728196525978a065948bf65c556532fc8bee59469b32819746a6bd65a3009709590c03a021551f547a9ae53b863a590551f547965e18c9681a6bc63e18d94f1a52e94aa61e98618f86265a86987547862a53d503f1c6886d31ccc7210d43d740fa9590edc5ae19643b30eca9860ed83d5a61e98671943b36dc9d160ec9c8da6ac92664d69a7a69861618285fe55169a7a6997fa17e9569a69c5f21819591a68c9aa26988fa23f85ce150865da66c2ae0058a75a51e946a6694faa67c62e5b1699b17e85fe547699718e862255b69935d9952a18b9799a43c40aa43698f00fa93da62c61e62d43d70e783de0f59b4ea439bd1a61c39e0ee83ae6d7a90e6f869833648e11a5fc62618a95b5a5ecaf60ab697719686560fc8541a5cc61218385f6564696f00f827da5aca02385696701380f1a58cc46a57cace2c8695b01083daa4f6933a4c865da55c05600769531a09c59a53c61e5de694b591965e18b94eda51d68653d86165a84c732b98a062e28c72307694306e807da4fcade09e6933a4c8659a4eca062e88af630b69373228c25a4cc9aa26984aa175692f5ad96aea4ac8165aa69273988efda48c27aa47cb22a46cffa3b869171338205a44caf638b690f281806203c690ba429cb671682ee6e6690ba429c7e0bd9b95a42c2e60c09bada41c95a25880bd227c4e222784dda40c40a0d868ff01b80621ff68fb1068361a3dc086a3ccf7239b68ef3008deda3ac6f220787e5a39c2220899449a38d2c24af801da37c4761a559e367899ca2079a2d66fc83266f59c7206882267159bf209883666f59e3205882a67841c301481c202f68db1b1882e8b847771dd90998cfc95a8cf68d702c902a0738b4a24186ea1df66e3246a6e1a34c9262078a11a33c926a32c9d628468c72098beea308de623088c6284a6821f868c343390d23ec90161f888be28466672fb90c234ba66599bc16e27b894a229a43a2af86e202ca66da2fcaaa1dd86e185be23e85b8c5288e67ab9ea9ad1a2ec3ee0d868b705b88a5a2ce8b27f99f8a0b69dada2ce8b20b082f277368b378d82c681f68af4189011a2ac71a2d9682f20aa82da29c73667268a3a28a10a7ff836e86368a3a2883720e19fa9a28dfce0dea0d5a27c4f204a84c9a26c0fa04587fda25c92a20ca771a24e14a0dea03da23c2ca0b59fbda22c22244568874ee82225445fc38329fc20dea181a20e882a21a00e0e39ff1a21c3860e2a261a20dfc286a8392860687fa1fa8824a588324a1688320d882a4b3687f4c6929220892e9129caf6129687b279893e94168772d7a755a1cc9d2284686f2748832284686b274882a284686727b88a1a18c23e0918515a17c9ee9fa685b26087e19b6c7962fb87c29b68de5a15c8662d78789a14cda2356a482379684f2e487a1a12c9421e268470d88ba22e58cc5a10ca4e2d965ef30086f21e5a5ee37d683f2a88339953e36e953683b038801da0dc0b6047683308e8b223fe8ecda0bc6c6273a35e3e5a5d5a0acdba42f6827026a36da08c11e21986dda07c8e62418785a06c71203987fd9f8c0b69f86817356853a37868132c8a80f021a80b39a9041a01c7961fa50c320b87961bc90c1a00c85628967ff247893251a66cb9b28d619fec9f691f67f736b8bbe37767f3368a6199fbc7a22714eaf3ab82199fac1f6))) (q (q (ReplayFast.packedGroup 6 0xfc822201c815651753d75c184b20ed89aa26983fe0fa9cd217498b617999b912cc0fa4f597065fe8a0612c997e28099a20ed847e66b88260459b614f5d7065fe976a12cd7fa12c85ee0ed970628189aa2699af20fe83f60f885d26d19c424f5976218b9c4e5678cb61f49c216bcd7fa17b83b65c18a0626a89a66bc959e6c0a99655285d20fb9b0e4de846e11f94fa56a855a2fb9cc96c3c16aa855b0317ba9e56bcd7fa17b83b65c188fa23f854618e85ee26a89a6a6585d20fb83ea6bc847e6045af318e8a066018bee0859b7112cc4b25fec4760ed44b326a89a617b834617488fa23fa99615197060ed89aa26985ee0d185d212c83fa0fd8fda4f5859273e847e5d8976b08595b55d8ca0618b959e2fb95a94f5c21655b4fdb6d6837a0e09b3e0999b6d12cc5ee23e88fe11aa57aa6543b726a89a60ed93d617b85d26d484824f589aa26983b617b85d26d48e36a798fda09388fa23f853e12ca94a5d89af25da9c066e382f270e82f66c09c2a7898aa2a66576b26a89a617b85d2a5283caa88810e6cb976a0de9b160bc9cad5daca066e89bba0e085926ed977a5da8c9a2fb97755d8d3d626a89a60ed85ee1748e3623e88fe14f8992a454fdb0408482a528e2e6c78a3a3889b2d38dcfda5d8a9a238d86265fe53d74f59b0e6f180fa6dd5b0f03e9b5d4f5c3b64f59b666c39cc26fc5bbf0c38e216c3d3d60ed8a063099b0e70e9bbe705848ea4c5bbf0f09d120e09bde6ef9ba1744db0e6fb9bb66efc30e6ef5bf37109cfa0f0837a0e09bf26ee9d460c382656d9c3b66f19c166d98a063238c256f1c3b61a4a9314f5c3b6a88a9c26f193d61f49d122fb9d1a3288cb674b9c220e09ce1744c3b65c189aa2699d125e65d1b0ed970626a89a65e39d131208692174aa5a73453d728189aa280899254b97be088a3f24f55bc70ed9d1a7419c4e6eba9320de9d126f16a232818c266c38c8e6eb69c30ed9d167109cfaa4c837a0e09bba7519d132ae84823885cc30f49c4d72dc30e8f45bbf2818af6a948c2d6d9c3d274543b76c983b626a89a626482060d685ce1339b667349d120e49ba56d9c3b672d899226a8206269835a17384ce135a9ce03e901e05a8a067309bbe6d69cfa6d983de085951e550952e1218bee54e5cc37309b6e75183de085936e548855a120951d6efc3926cf9bba6ef83de373a9c1a68d76238d8fda55a697f13385cd72dc3b626a89a62649b260d685cea5f9cb608184d6a60697f5c189aa2808992081816a135a90f9e79d5f66795b208894596ced9b630099756c3ca0631f8c250edd70628088fe23683b66c38d0a6ce869272d810e0769b2e733d4fa5ad82224e95b3b6c38d0a6f183b6094970623f88da8ec8362a939e2619081da6ce9cce6f5c2f26e6c1ba4e95b0f03e836229882528ec85ae26a88fe0439bd605881350edc3b6120aa350edc3b6120aa310edc8fa236831e0ed869236582528ec836216b8a3e29784de97384e10edc31aa4383b6a9984de094aa220d857071999b0ea9ba95275797066e6a9a2a5a8472197a93212aa97e0a38362137aa23298a485a68ea46a925b9b757a952199aa265c1a9520c39d5e6c38666a5a84d211ca9a15c1dd5ea548666a89849a199a952757970672d810e6cb5707757a952199aa22a5481160439d5e19988f6236aa2672da96a1e28c8e126a95203e81166e69b5a73e9ce21f497056e6c6826e6839273057072818a025c196ce20a96e9a99c8f623f8072a99828e1976a6f26a89a6a9ac25609485d570edc3a703837e73d5c3b0de839270e4f5b08f8f59a99c8f623f828601c6a6312d8135756dbc675683927416a5f12a865da93c2aa2938361a83dc760e19ce1a5dc21e4ed536b08a9369a5ccaba2f85b870949b860d969470db9ba16c3c666a51865a6c3846ea545d5f74186827335b0f6c3a951750dcf6718838a6e85bd723d88fea905b0f199a94619683e66c39bd66eb9cb732ba9696f5db0e199a946195a97612b82561968c9a2a8810ea838bda6e1ca620075b0f199a946a5d865a0f99b0e6e19bd6a889d06713837a6f15be726a89920815bd7a51866619683e66eb847ea5a5baf7419c4e0e09d596e1c66623e88da38884d22ae8d92a899d429e79cce7578d4e5d25b0f199a94619688fa23f88daa54a9760fc9b0e6e184d21338d92074a9716c3e946199865aa5483f28f49afb6be810e6f59b9a0b19b0d6e1dcb66e19bae0b09be56e1c2de0bd9b8572ddbd672d82ca6e66947a92a9460aeaa4ea96ea5a744814e705837a0999ba5a96c3820e49c166e9aa570d9aa5328f8e21a93c672a92dcd219e9cada51c66623e88fea919cd26d4a99695ea945a91c6721a09cb1a8fc38e0dcaa3da8aea2a08e6a3b0899401a5cc6662808e12a8e9ccd6bee9f2043a9720bc82c26be6a4301c801da8fdd120539c15a8ec56a25a6a370f98d0aa8ce97e1975c9b7269cce0c09d41467d1a2467a4a1a0bc932a0b6a2f2ab832e388698323e8a02236a981a4ec9a6) (ReplayFast.packedGroup 6 0x2918b726ea8b69723e77642d4fcf24589de33e8fce2255c67278a639713cbce2f092cd710c16a9075c174319c0f8f78dd16ddc81a9b6529727b9b75221c62e9714213192843506ae3da6ee86b629a8a4627f9c0e7089be206a92ee4d192ce4a593564d688121e586f234989e224c8da29918c024719c3a347930221c8cfa1b190ba22391f63f1864a3f782128b041ab2958a626f88c1e2919c222d989fe70588864b592864b892ba2c38d2624c88222fb86f298c9d3e8c090ca2858f8605e8f7a93f81aa43f48872958a623078a462d986b62ef88867139c624c2928e4c592e62c39c41718c93e27988a1713ca461ad8a6a70a8d1d710cbee8c7488729a8a462218d1e7105be31af8a621ae8a562159be21ff5c432ef8a462958b661ad8a623079c421b1a2e68bb8b0e4d88bee4bc5c434a992b64a28cfa2fba331705dc2270e92de705930d70ec6b670ac93e279a659708c6b61ae8a56291894e218877a1df80b62da5c174d9935e1ad8a622958a462d992ae20b86c62c3a2de21592f63078bee8ba5c0f1ad8a6a2958a46a1e8a223478b667039c164d7930e4b792ae2c386c62f1a2e5705c01a0059c164b5a8e24a18b0e33ea32d705cbbe7059c224a392a633ea339708cbbe1b1a46a4c25c171ada2f5703ca4629a8d1e1ad93464b392964d593021b18cfa8be5c071ad9b756feccfa5b15bf38bfa1be30fa3016f9cd26a0a5be303a8c221fe5bdf30888096f4e4b647b5bc70c98e216eeca622918bd96edc9d2a255baf111a4e16eac8666d95ba71ad86ba25787856e8e88a4c65b9716d89c5121c4861aa5b8f6e3881620a92896e3d2ba20792856ddc94aa2d5b733e790116d9c6b61ae80b2257877d6d8c8129c85b5f257a8d56d4c6b61aea7496d3c32a8f45b4727b88a56cfc22244b5b2f258887a1ae8d3a064890d6c6c2224475b0f088914d6c0c21e45b5af719186a16bcd2361b192455fed2e24ad86c64c5576b2458a115b1c9de9948895421c84a42153d727988a5378c28219385452d4cb422d44dd737589723784fdb2f08c6531cc92a96249932e8a8f912cc4b21a548ff23f899270383866e349930dca94523fdc626e5837a6fe44b36c9864605343ef28e8a4e2f843b375083b20e1839272243b36e5838e6ed429f0ec829e0ed97060fb9af212caa6e26a8992081816a0588fda00788fe015a9ed23fc3b20ed83ee6bd43b30ed97060fb9af20ec8a025ad8a065ab88fea4a976923fd7066bc83b228096b653e88fe236811208893a605a81cd0a7c3b65c183ee6bc83b22819c626e5837a0e49bfa7229b260e7829e10184121059bd26d39c8e2b7804231c9b0aa7580265b196ae09e8bee1f48ed65ae976a3b08c9608e8a8a71f4c730ed97060fb9b96718837a6fe83927229b260a7841672384126d39af20ec8a064f596ae1f48c714f5c3b60fb9b96718837a6fe83927229b260a78406a7c4c7304497690a7c3b65c183ee6e59c620de9bfa0e49c8a6c99af212c8356a9b83b226a89a617397fa12d84ba4f59b0200780e20a78c72015a9b90a7e9d6a80829e93d5b035b194fa18e96616becab61ba5af30ed83ee6be9c626e5837a0e49bfa6bc9c896bec3ee6be9ba20dc838e6e39af26ed5afb0ed83ee0e1836e7509c0e6bcdb26053864ea7343b30ed83ee0ec84b3195a9965fe43b35c183b212c825612d801e6f9816a3f653d749f914e18e91d90ecc3ee5c183b626a89a602683320a1806219797fa6d4a9921749e6e0ec44b30fb97060ed84de12c93d6094865e101833202b809a3f6a4855fedba67348386719576ba839ba95d8cc163038a752c0c65a0a0854112cc9a626a85d60ed88fa23f93d65d8854219543ef2c083ee09297060ed89aa26988f623e88fe2369be607684ce136816212c83168e78fda4f5865e19585d6104aa414f5c9aa26985ce4f54fdb2808fd912cc3b65c189aa269833e12c97626c9814e10185cd5d8c3b626a89a617593d6a4c828219553d723e88fe14f93d52c0c3ee098824a5c183b626a89a623e88fe0c4aa2e6f984da05a84ce2c085d615086564f5e996719aa3e7344b0323e89a633889aa23d8a0212c8b9605385cea4e8b0229d8fdb495aa0645344b3280a982a4343ef5c183b63888aba2b08aaea60a79e72696c10edc3b611d847e0fb83e65d88fda280a3d212c8e223868aba6eb4fdb0ed84765d883b60fb84020ff83e60fc97064f597fa3f6976a0459af15daca065da5af3708837a7384fdb3f69b455fed7060ed83ee0f983fe6cf84024f597620fc8a060459baa5dac7d26be96ad5d8c46e0ed53d773e9c420de9bb912cc8fa236a96a36543ef12c9cb20ed847e4f584b20ed83ee7459af22fb846e5c197fa12c83b6281976a5d896ad6bcd7fa12c83b65c1846e5da96ba5d8c3e25d89be10fbc3ee11b976b73489aa26985d2a9653d70ed84764f557630b782c20b69d0e6e9aa2e6c653d74f5970612c83b6281997e28099a249e927e56d88f623f88da11f811604399ae2099d0a)) (q (ReplayFast.packedGroup 6 0x50d6a9f088aa7e53a665f33ea65e9306a9b179a7e5aa5e29284f83828c4677f9df848eaa5822255aaa925596a97504940eaa4c9d2aa290a2aa3e3fea86a5c5aa2ccfa97ccbce97c6a87032a609aa0d566a9fcbcea2e6a772f387c1a5ac84aa5a6a732059971a7bcd2662168fb47c91f600742a30a899aa0a8a9eea3e9996a9caa75a9ecda242f68fb33ea8fa2529985a9dc92a274993e4d3a5a666168fb3398cfaa3e9985a9ce9ee0a8925e496a66e05a80bb35280ba6e969ef0a8999656a822251442a39c282a19eac95e92d672b02ca45d9c2c16a0728d4a956ce0a92bc10e1aa47af8f78b2e278891e33e888e1eb8a358d9cbce734534f20a86c68d98a110a8c2a292b955e4d38d4a382869e190a55992bd38e4d38d4a9ea8e0a368a4ae582a896956d5862f7a9ee95664af2788cfa94790828f7a9ee37442a30a8934e352a4ae382869e1908bde6418bce956c5e68aa64af531934e61b856292b9906a25a7aa9ca9aa192bcbde2f39c9b179a2151bde3fe97142a31bd934e35282224449116a8ca4ae04e816205d94b631ca5da203881651c94a2281870241c801e02780e6a649c9a8d688d60a881fe0808b9a30864af2f78bce382a55a8aa85e650b643b92ba439956c64212a869a14da70a13747af1eb8dd11bdc22250182224d38d4a2f78bce1bd94b6a25942e1798e0a8aa46f74d3822234a892a3528cfa382a7aa1bda55a92364af250a58588ec9e22f3a6394d3dace58b89d224aaa72536934e064a4ca6ada4ae685882a97686c6284813a40381ca9a58f8601d97422c6875d4d3d8824d39356352816a9a5aa4a07297426858b76044855e20a8b1a88e6a730889acda9bcb7a22c6a6736e882a42f6a5b897a4a1a92c0b2257aa47a4581556e9c95e02ca9166e981cda90c1f205a8096928a982a8fc24a1376a370278781a8cc64aa3753bb1c2a9911bdc55e1bd86a938ec646a37479f0d285a51bec09e1e246f712093b9050c892050813e28d8f7a223879a1e786fa1bd8cfe33b8e39a89c4829186a230a3833da85c6821a2a192045a289a01d47a51993ce2ef80d22fda8063ed8c65a01cbf6a016a0f3398cfa9fd976d8f8c94e211a3e1a81c13a05da75e5a45f678c39f66222a2e1416d056416a3fe3e58dea99dc97299d6a03193a34da7cc93a15b8d61a7bcbce2f1962d87fcd5214ec53a3744f7f1e586f23df60e72148c1a28788de2015eb77f4a4f6836459f7bd9eb60de9ed1164c592847a1fe165a261164c592843858e8394593167859287e69e783d8d4e85469d71ae887a24369d32f18c65a73e9c28768c9687969c332a8c9e873666b239a669a6ec4b6a6c61d74bf822645a6147875a3220dda145a6dca3e2938b71a6cc18a04d5fc78619fc60e4a1b5952c8e295269a306380716e9dba625780b20558a4a29686ea2daa81da66c47e2169095897c2560938541869e186866888a7d161a3868867e19ca18686287b286461a38978686869a1aa1eca1a1897e26289687b2897617f85f86821a2a19d85fe17e1a1a21d859e1661a0867a1a2a181859e99a8598686881699b19f86728585c9b1c280716e9c0b27269ba5a64c78a99e877da60c1f209584ca29aa36d217e506287885e3834a3721c89da3f8409305ca695023ce2628d400302380020244d6706481d9355cd562308d658f5c82e2c3a3d5a5acc1a9ae646f2fb8df291ba805967c9da2478b0e1b1a59e35966d307ba6d1a51c19202b81d96fec91e6fe693b13c84de33684c9a4cd13e450801da4ad182462801da45c18e02981cda43c1f68fc40bb02e81c9a3ec16e8ed687f17f85e2a1f68eb34986168e968d733e891e3498616a1fa5c61a0a559a2ec9e224a8a12402a8b78f78f9633e9c65a25c9ee07da88b05d8205982c84e9824f7f3498dba2fba6451d3c9fe1e586f21d38f7e3e98fde08387e5a1fcd262768cfa8e94de34f08de250368532538846287683727886c6750682b339a7f727aa7f5a00e53a22367ff2378a1d8e4e43a4f58ce61b08d668e4874d9fdc93e05da4399efc866a0d67b327ea3fe3f7897e983679f276a7999ddcb5e02d833d85be37e85b674b349a851996c9e29fd6653246a7b18f5c91a8f56533246a531962cab62f8657ba6da9b1942c63ea7459e366f99e1671c82667164f70dba7bd390c93a94246b31ac8e411bfc6b21bf64e327aa8015dac9ce5da63f7368a3f5933cba2a2e646b24ea7fd8ecc2528ec633327e8fc94f5c93e4f5632f36e85fe98363032fba85a37b62c320187120075e279168836404906231b4f2f21d8f2d750ccfa933888d74fc81e1bc87e1746cd264299e7d414c79641450671e589e24195d1713c84de3368d1d744c6b627ba659743c796a3a5d0b36ea8c573ec5e29fd5cd384da1c20dca289732c6b64a586be2988a6a00686ba291816a072a6b29a5810e03d81123888be21aa86961ff84de13c8d1e8f6a41e37fa87e1329cb28a2a02a16b837a84d5cc31238dfe1aa5cb371392de2f19355726ca56) (ReplayFast.packedGroup 6 0xaa294693bbd47eaab94c12edc9ee22c49f326a82a243a89f2123939a4e589d22ed8bceaa48da24e18dd2a1790a29d693752edcce633ea3ba4e149f31c68d2a24a89f2158818244c918e91ea8722059dfa43190ca3bb8ffe3c78e428d1a8622a08ce68ee9612461958e58f887233b86223de8512146804a2b884961bf84ee4108ff20968b222ed834e0b5839591ed0068ff9dfb563a36258f518f21981821588d2a24a81f69faaaca266899e58f918e9cca87220595fea5aa6ba77e953e40790ca18d85d63c7a4799ccc1821588d2a24a89d2401900a403a3fe3e58ffe3a58e422c19dfa57fa5f2205a35d97cc6c2222a73177ee96a9ae953e2fa9df9463c182158892a274a34641f90824248f162cb9016223a8721b088169f895fe546a96a409953d44cc9d244c918e3398cfa8ee957e9f390a28ffa362585518f274a34641f90828ffa3de463a362aac518f9f3959144cc866123892a07da7eaa17899a267913233e916a4599616463a872205aad257c518f368886634a9006403a3fe3ffa6923798e4217b8bea2c1a4c633084b66beaa36007513324a89d28d19082424a3de405a872205a5f22199192463aad258050eb34a892a27489f2061822243a9132ab88ce68ee943653aaaba52f861e07b8dba43190d242f8a363ac88161e4821aaa194a9ab8d13243a848e08884f624aaae241f900694aa872205869652a93c219880b6a666ae308890ea44caadb8ffaabb50da36253a513343a8866088892a07da7ea266899e44b912653a9132401a872205aad252a54af94a888eaae93c144cc63a0618d2a3a8a3fe9eca3ea37c898a2fa821a9ae87de52a50eb08889d244c90ea3398cfa8eeaade53093eb428a3fe92350eb274822244caada24a89d2ab1a872205818650e94ae18781ee43a93ea157a99a02d93c5ab1d006402a3fe8f7a48e9f3943943ac71a34a892a27489f2356907e42090923c58b2e8f79016144851aa1c8816ab1aade27b8942744820626fa7ce43a6adf9f39425ab1c8729ee888e3f781221b3804a2b881463a186b144cc8660888d2a24a89d207da7eaa17899a267913233e910a530910618e8da242f8816ab4949d44cc92a274aac6a1c881644caadb9238da2ab5d0c68f78bce3745133219913644c94aeab4e60aa5aa6ba039901e007aacf12d85d5ab1d006402900e8ff8b2e3ffa48e94a94c2ab193c5ab2e85e5844fcf06c8fcdab1c88eaaec6c29f86aa71bd90a19dfc7ae90dd0c697154231e98fd6223536f17ba5c526ac2a29df942226a937227b9396274939a349a7eaa8c93764dba7ce8e8a73926ad4220a8a77e27b892a27489aa123a7ea08181e290daa32961869633985eeaa9aaaa43190d28f79016aaca87220aa7ce5746437274954e5519c8e55949ab9df89ee21d892a27489428ee8ce6123a7ea219820607889aa07ca436a8c869617baaa6349aaaa43190ca8f78ffe3568572aaca7ce546a92aaadc28e9dd6ab397c958daa9d59258f954236baa839f385e60d2aaa590dc92a2749566551a93290da7cd508c2a29df89ee24a89d2123a7ea08181e250882224fbaa32961869633985ee4faaaa243190d28f79016a1c882a51ea7ce50653ef27493f64fb940e723c82a723a7cf36baa99508c9ee08189be26a81e29fa848e24a89d2250a3ba2199d1233982229f3aa321a585ee4faaaa243190d28f79016a1c881643a8dbaaa69126aa094a943ad0ea508aa8395380e698253eb50e93ea53a8bce1798dae0d2aaa637567cf2509d1221d892a27493ee438940e36ba54eaa6a437027870a42b811e1e28ffe90d8b063488d519e3c1f2065677f24a89d29dfa78e9f395c2555882a28490068ff848e918869658585eeaaa67cf9e3a77e24a89d29f38d26123aa82918869617baaaa43190ca4348b2e3ff9016a1c882a4dfa65e5746a83553882aaa067cf55aaa32123a4620d6aab59e3e77e24aaab29e3848e9f3869617baaa24349016088a87220a94699f3e4629f36ab39df892a27489f2aae848eab182221a585eeaa890c6434a3de405aab2a1c81ee36e882a1eb9479ab1c92a274a46208893f6aa7940daaee77e08894ea51faaaf20aaa7daa7ccfa4d3677f274a77e123aa3291886aa1a585eeaa7aaaeaae9612585957eab0e5c6368aabf8e8aa99aaec35a17b89d2aad8d26aaa90c64328b2e8f78ffeaaeaa8a4e56abb219892a274a65e460918aaae8ce613c84e612b8522007a776027a3d293c6abb35681b29ee6ab724a95924e6954258f834a33e8dae2f385e683a81b25b16aaf274aaae9e3aaa2431a3de08894be5098da2aa66aaf205835a219892a27489f2aabaaa24318b2e8f78222aac81ee36e87ae28d93e652a87921ea87a60d2a6ba2238c8231d8ce6a79e9e68506ab3aa29435aabc9d208894ea4fa943a36b85e607b834aaa6aaa73d085a5aa7c92a2748a12401a3feaa7aaaaaa99615aaae60e9718dba5636aa7a9f963daa7c92a2748a12401a3feaa8aa9e9e36aa3983a5c60888dba)))) (q (q (q (ReplayFast.packedGroup 6 0x3a5a79a2248e4206f9a0a1b08b0601da7dd2b4c1766aa89da21c9ade18e93264cb81f606189fe04ea3ea37c898a3678db638e8ad25f5821a2fe8c023a98eaa3fb8b2e3c78f7a9e6851a01286b12b4cbea032a47a3c88f761bb8ad191ec51214684960f685ce19197d5504c63a24e818634aa346986907e2628ea28ffa7b20868df21bb80ca2fa8ad31f790226a2479b0a885aa00387aa04e81766b79aaa34a8562276893a9988cfe33b887218e818627f932e4c9990e07b8dba8d890c64328b2e28d8ffe3c78f7a9e687961e68e42146804a2b4a5811eac13a27887aa534a48e4318b2e05d89ab357a4c252c47ab34a813a158a75e24e818612381766ab863a92390ca3ff8e963c78e4206f851a2c182e201d826a0cf971916ac00e16a822226a940e088892a27489fe04e941236881764ffa4c21bdc7aa3f1820a1bd47ab24a89d21ea49ab0a8800e16aa47a26a587b203882a2059879982c0e6047658714e8d5991ee23a0a849ab08889aa24a813a53a8d2605d89d253a89fea8c933a50d94be4f985ee07b8dba9ce90be4318b2e28d87a71e9889161ed47a52a9403039809e04749ab088892a274813a05d89aa4ce85eeaa890c62cba3de930aadd26ac92a27489fe50e94c207b8dae1eac87231ca4c26fe87aa8f1898d16ac00e16a9402534813a26a942a07d864205d84aa52c85ce5338d9e4cf49ab27f81ee18b8dba98390c605d94b21eb94cd16ac2a200385aa26a848e918987526ac00e0a8817616a893a04e89e226a5773368933f2f39bf926ac48e918869661e985a17b89a916ac5aa6439ade05d817e24e813a07b977236ea60e43190d23ac821a4cf80ca2cb89fe5f59aaa03489da9e68a366a29a0a1e4a6095dcc62e6b7533fa8c987516ac17616a918f27fa8dea8c85ee5fb987a61681ee36ba77d44cc7ae43145ab05d89e224e813a14585aa64498f226ae5c6904a4c116ac9e24634517145862e18f9771145d91218997d9003c9aa16a800e588938a58989e2145a85e5818cfa8d190828f7aa89145d58258981828d88622145400f16a89aa0a8913200394d2533a48e431a3de278a85eaa294b1003c00e9fa899a6b7863a123818634aa47a1a58eaa43286468fa8df25f5898a2fa8c020869a8a032885a200533727ba3baa9b508f2ac8d1d003c1869faa85e267800e18ea48e145e47a432400f278856224e81f6162818627f8d2a4cf93366ab8bce21c8cfa750a6628d1802e1b2813e41f90824238f163f7a3de374898a2608da636a800e031c51214683522b8808d003c18617b821617385d2125834614580c62b8800d44cd132533990e9619add91ec56234a8ffe3c7a3461448ce691e65bb846a0e20e19fb5961c61e158818634aa36236ea61a4328ce63c7851291ec496139513391e942a53489e244c64971c4880991ee47a6448da29868ce633e98f227ba43991ec9e244c861e061856224e89e234a8bce179a7cea0590a23398cfa3c59aae144921727ba3ba22c84962de84ed16ac9aa0a885aa556921619084aa931a7e9485d21658863a327b89c5485c9e2560848e1a5962617ba7ce8e8aaa916ac9aa16a940253382a2485a23b190933b1238695485d42a5348dae47ac9e218baabe9714eef8f7aa9927ccc1a03a880116ac17e26a82a227c8eee61da78e123aa3291886964cc932a64397d66b785ee0d281ee3498dba007a73a43190d29258eb216a821a12580ca03484e61379a8a2b0885a388809a0474eef2788eee123aa32918869617b908a463c1eeab08dae278aa825f6508b278991242290eb368aad6971508b3398cfa46398f13bbc48e278869617b987a97190c68f7a7ceaa297eea17985927cc17e26a82a227c98769e3848e219aa3291886964cc9ade4ca990e5f585ee34981ee9ce801e434809e3aca5ba04749f324e89aa0a889e212389f23bba78ea8ca4621a5835a17b908aab097da429c5e60d2a0e9422d21a485908a5dc801e10f809e7d081ae7814eef2788eee5fba7ce428a3fe22198793bbc9e2a17985a61ea76a33e90a6aa249f312385721a585ee27ca78e918908a43aa5c65ce93424ce8eed43ac9e243a51878f7a7cd422d21a48596963bbeab600749f347b91ea59d8b5e9f880b69ef83420cf908a018a54d03bc0ee00749ab26a892a27482a227c8eee461937e20a8a124028f968f7939688e8ce633e9386463c9ee961518724a848e461918ea1c882a574518f1239186158900e91e8ffea17aaca8d195d21b7a5da222a82e20a95fe216a225461c92a461a872203882a205915245595d656faa9257089ee95382061c480e626f87fd461c4f6401900e8ff8ffe8d1a51e339918627ba85e22c82062de86e207c84ee29084c9461d616a86a6913bbc92a0888eee461918ea1c882a51e518fab69005461c9d2ab1a87220a947e506913392390eb8e8a7cd3bbcd2a24a89d2a178eee53a947a52f863a20a86c628490be40289823e587b93bbcd2a24a89d23bb863a9238da242f90c620aa3de) (ReplayFast.packedGroup 6 0x8d1947d3a4cab62e48bd13a3c9322c3882e910473300c8a9e1b58f6e3b28239003c13a199800e44c8176422a24e2f789e227f933e3a4817e63d8cfa7db9aba617971e6218bce18ea48e72e8e8e43290d23dd81be3ff8d6297f873267c58f704e81764228e9244c933e7db988663d4e935378da23a45f6f190a46212aa70d4cfc9e29a2933d647d3b215793fd44ccd4a05d84d697c8ce604e908a44c5887158985e5dc988563dd71e9d794b66aea7f2617541323888e614f5133199800e27a933e07d97761a5a46250486460d885d63678e9215891315ddc11611d8a260d88692171541307d869691886465c783629d785d652d9aba6178d9e986533f2788bce6479bfa6ae98f618b94ad44cd33e6174e934cf94b53a3ce8e3a4a3fe2cba5c69309ab944ac8e62388542897a5ad422c666422512344c912a50497764488bde27aa7ea139849613c89ea08181e22ef89e297f86de7db8cfa85b8d4e7daaade53094264288da2179862e3ce85a17dadd62a8b81b27da616f885a16e46385e6509616f044aa2e043a16d7dbe46a2ef89e28bc9f6e9b18d2636894ae87f862e9b454af36894ad9b4cb0e50666c753086c651f668b33e98f66ae862eab05777504912a44c8bce27a8206078a7ea44889fe2f7a68a11d80fa045810e28986925dd9d62591668b4488bde27aa7ea278869617b991e9a28cfa63daac26ae668b37490a27dba3fe97194dd7dbdf6e06ca251998cd2a349968197cca3e2978d1d893c91e24e94b55c7cd2aa7b541344a89ea352913208181f244894029fa9412120a5561269d16137971e29084ca2efa24d960cdae36896a1893c43a27a820626fa5fea8c80fa045810e2898a1e79a86922379646a269d62519881aa01571f50489ea5c786927bac116289577764794b650b94de4f887ae34990c69ce571f3529d1629089ea08181f29fa84de1329412078912250089fea8c80fa7baa5825c7862e18f97757bacbce5915d6306c81ba763564788882167ba541327a8d4a08181f244894029fa86968938bbe758a5561268d4a74584de28e8a3e29084ca192835e308a23a5048b1280d82e687354137ad84465049645758e5fe758624f352869617b89ea08181e244894029fa89fe97f9d625c7849a3529d168938a3e0d9571f64789e2960a5c6431a3de1ebaade15c971d960d4de15c9745893cbce893647b349a835893e1769f49fe9758dd620928ac23478a5229aa34a8db809a0cf828e0a18661758dd1675883422918a4aa09623b85da246311a24d7d4c10e8795dfb2af86e9500d402423512b19980ce2ef91324488d4a2f7912a8959f7206c94b233ea33a1aa84824eda5562c4a325705c93a05f8d5a9b18219647cdae368991d149c52a149890d61ecdae2b6a6e552bdc16971549f23689c5504c5e69f4a001500ca422978bd1463df5206b9e3944cd132459e7f69bc9c2944cd1222f789ee9fa86660338bbe44a9f728aa913206ca25544cc5e650a512b3528e0a448c66630c908b0038db327aa4a92b6c9fe9b4479b2b68d2a1e6a6969ac933a17b908a07b8dae448855e44a8db23398cfa13c99ee8f485e62c6a21144ac91e24c99ed448c9fe5ce971a44ca48d36cc9e22fecbce9614adb1e6a45e952933a732918e19881929e3aa591e6e6b2969400f0a8800e033879a2b693962b68db24488d2a274813a123963e05d9612976816257488664ce85ee191953e2fe95fe449c7962058c02a308df1448c176060856234a892a274813a584a5da9e895d22199dfa43190ca2cb8ffe3a588923908b0697c4db336c848e9189565393c70a1e24db3058817624a813a58f8d2612389d2563961236ea5da4ce95d217b886642f881657f8bfb500a9292b6c92a274813a2b68db205d93869308fc68ff933a4db8bf936ccd2a24a89d204e85629d78db23688176058848e39390be3fbc5ee4ce4e4f45a9166203882a20595c23fb95f136ccd2a04e85629d781765854adb2b68e4e36c5107250a875393c92a274813a88e8176555a4c23f1a3fe4db933936cc48e91895692b6cada24a89d204e81764ce85eeaaa90c62cba3de930a7ce55f4adb05d813a564961636b933d1e9d0164f1479b588813a5898da205d933e58145ab2c68e4d033c00e0a885aa1e691061e9813a088892a274818634a848e44a912253a863a05d816252fa5da51e912628490be401900a403898a36d8db23a8a3fe9ec8b2e3ff8e3a0868df252b93e60338ada3008cfe9605127449912e61e801d1e9c2a200385aa1e6910604e822224a8d2a53a941221c863a27489fe50daaba07b8dba43190d242f8fea2cb87a5504c17652f53c7205a871441c16205d813a088892a2748d2a1238bfa18ea48e36890c642f8b2e203882a205a4c251a949e441910a3fbd4020074bfb34a813a530a5da9d7947e15793c62b4c0b69a247ab8f7aadd1e6c5aa00382a21ea94ce0a8800e16a87aa1e6856224e818634a813a6b7941205d9aaa2768cee33f8ad243190ca2cb8ffe)) (q (ReplayFast.packedGroup 6 0x125918e5cd933a17b934a33f8cee5d09876061855e1448f223c58f1e3ac8f7641f90ca358a60e37c8b1a2c2898a36d8ff208680461f786fd5d0c16a917932a9e3889d4d2c5ee05aa45e4ca93495c9c80a32287fd5b4cd4a382874e6b7800e05aa45e11a9aaa4ca8ce646397364ce85ee4d2d34a9838dba64393db07da9ba227534b276891e43190ca2cb8ffe223a52a1b198769ea9a09463c16a9a5474f352874e382479b0c984991d3c00e05aa45e11a874e07da9ba1e684e6095889f732a4a11e6cd4a97c816a4ce8646a43899e07da9ba91781f67328096007836209585d51d3c00e05a879916ac9fe07b8dae1eb446b003816ea1789ee701894a4a5846a969800d11ae9168fba4ca99ba982092889d003c46a97f800e4f6846a16a94ea34994be24788724d28c32352947a2c3882e1b186de4638b768b7874e21594a9463c00e4f6846a16a934a52f86de51e8c32120869617b918e2158bc62f7a8d9463d47a20b94ea46394aa918a66650345ab4d296d297f84821b78c322f78d4a2dd89ea16a97425b88b1215c8bc689145ab5c9857216a56d35b4934916ac93a5c999fa6b18b1201e882e349973a35885aa63f813a9fa57432c386c65d7a2295b4e5fe30c869617b974267e9a225db98ca918864660b8bde5e985625b4576f349887205f893a27f81ee36ea60e43190ca4348a363de8eb21e487961bb821a67a80ca21587fd5d0e5fe1b797421b18c322f78bc688b975f06c81ba8f5574320b8b0e1a585ee6b1975e63f86465d0575f20b8b0e1a585ee24e973a1589866a8c97436eb97c94d2d34a5d0848e53657434d2975e352848e97f9ab65d08b7668585722c686c61b7a2295d7c4824d2d34a27aa4aa536535328d90c5263cf7a263534b05f893a27a89fe92aa5fe4d29ab64d49a1621c89da1b19aea349975e64681ee050cdba18ba60e43190ca2cb81415d7e4626208bde1b7856285aa22e0e3a2095cecd2636e862e9454c6f2f18c6d5cac84e425571f07c84c95c6e89e13856d32f1844685d56a328f8a423715647339940327b817690e53db45984694f5c2a60aa806a2be47e708587e5412c17641247731dc86e14cfc1fe271518f53a943651e8f7e52a504b24f904a96893d5448c93a05f81bd422c70a3cb4fcb0e1a0493e3c09a9c647cb026828e0cc47bf1ef896e1f24f6f758918d3a3c8e22398541372c3420cc8aee8d2446b00386660338c32352933e61794ce38297362f18572895400f448846a422800e3db45a364785721589671003c5a20038d4a97f8c323728b7627a8bde2808cfa3398bbe7db8e8e04580fa2899e6a1a496d251a85725914e8f33e8c322f78bbe1a585ee1918f8e3538e8e64785623f24dcb30c89ea2f7a5fe2808cfa2ef8482a89869617b86463e38d4e61a8fca15893da37294693f2d826372975d3e3dcbe885a176077837283d4dcb20b9bad168d886372800e97f8d4a30c8b7633e8bbe16884763e38d4e3a3a3263f286928b44f8f891a2162c38f8d3f2c62e18faa0d372c00e6218482168c69617ba5fe33e89e237285a2530aaa6ab745a3353a5fe33e8ce62ef8562168990262f97ea20baa326ebaa0d168c1ee36b89e2179a7ce8a590a206e8f3a79385a2a8b84961384dcb33e8bbe278a2163728f8e20ba23e21585e664098ea349a6d93e3c5e662f4f6f422846a33e8ce6448800e2ef8c323528f6e5c7971a2f79f6e1dba25661684761a497c218ca2213dbc46a4228cfa448800e2ef8c3263c971e5c68bde726476f38286a91ccc76e95f446b448908a5ce873211a800e2ef813a27898868948f8e3db94ae17b82161a580fa7c94f6f27a813a7db8f6d3e3cbbe27889fe3f24e8f5ca8572530473311a89ea0038bbe30c813a2788d4a8dc9402955a5f213584da3a38f8e17b864252b8f6e8918b0e2c4a6621cc4f8f5dd86953a3cbbe04e89e23e385ee52b8e8e8918b0e2c4a5fe5b94f8f2ef813a27889fe3e38fcb3a38fca52b862e50985725a44f8f885a22287da2461638b125a88d26a81446b27a800e2ef813a27889fe3e39886894976e7db8f6e3f294ae11aa7853dbc9e23db576f2ef89e23a394ae18b976e11ac5ee11a86953a3e5fe91a8e8d3dbd86a247a4c26fe8fd22cb89823e790821f187c21b1880e98f8f6d6aec91e9304f8f0038c3204e8d4a50084d61368f8e1208d4a97c8c325008bbe278869691885ee19194ae07d8bbe6ae83621758d9e6fe986b530856261a4f8f12098f617b89e22ef94ae97f8bbe91a9aba3a3ce8e2ef89e22608dae64098ce20ba5e93a3cbbe2789bfa37499fe53090b642b81ba3e38ffe3a35abb885a1760e19fe963dc4821a5576f27f8fca52b863e5db573b5ce91220038bbe30c8d4a63d8e0a8ce58f74489887003985f30c8bdd5c6d4b215c97195ced71e42291220038bbe30c89e235294029558c323528e0a1a7a32617b8b1252b97395c7d122003933f30c933d1cce22e7faa75e1cc533f352913338284821aa508b05d91213dbd832) (ReplayFast.packedGroup 6 0x7240bb03192163f497765e9816a5db80b93f4c00e031924e4958fd25d7576f00380c6485976e5dd97a605a88666d757a76829a0ea3599ed5ddc0c605be5a605ba6b15dbd24e495975f64e974302c895e5b4c16aa915217352800e38480c61c68fd2969816a4859aaa9a586c61b7973615aa235485d216185a5c636890c68f7942b27885ea9f952171c69aae1b186de17aa2813f4c71a66799a22788d2605aa5a69a599825ad8cfa1b18b1a378c91e9b54dcb117a9d1217c82e93e40c7003885e0314db73068801217d2720508d4a97f947a2178ce636d94da9fd94be1b18bde38386de2f1a2f536dc85e49c814297f947a3d489ea27f8d4a919886a53a8e42287861652f88de21c89da1b18de250d81ee3728db635387921e594aa47a87fa1b7865a320a2b9378e5fe51e8d4a39094be1b189da27a886a28788d653a893207d820604e88923f18fd28ff8f9e983898236787ba50a881247a94a9372c9da21c94ea18589ea27f81ee8cb8db643587963d594aa47a93e617784421a3485f49c814297f947a24c8f5237894da2c3882e217856a4f08dca52f89da1b1905f2238fd22cba38e420a4e5372d4da97f947a20b8b0e24c8d4a24f8be69fd9c2a05d851a1b08b7a1dca6b6372905e10e8c6d217e5fe51e882e2c3893227aa59e52f893e485817621794a9378d272050a5fe51e89323d489ea352886a53a8e422878d2618594be23588e223989da1b1888e3f18b2e8ff90828cba60e3548d5a50d8d9e2c685563789429534c5d24cbcbaa1e8527397f92714c9c61697152733d481424128bce27892721858da297190c68f785ea377527391a89e29b194c217a8cfa375e8023754fa342d8fa21f04f53050a5fe50f893251689e2352945e390944a1b18cfa223a3c642baa893bccef23d4525373f9c920e39d49490c94e1c088461df503b1ae9039050c21e050512b3e5a3de98e4c0f1b087bd050e5fe0508c3227a8d4a2f18e0e2f78a2604487e77a881ba89541431f9814125cc282a8047e707d89eaa25820604e81621f98572158912a24e8c0e4908cfa25c512b49199865ac912a602524349d99aa5b0981a44ac86a12a912a28749732788bce25c8dd25b190a2491924266496b2602a3fe007a5c60a384aa17b85351f9c1f627a820604ea8961f98c0f651994a5dc99351f9e89627a81f6081813a058932605f893a27f87e666e99aa6638d2621a8872276a79a2878fc62358fde50a86f247a92711f9c9fe05fa89627a81f6081813a4cb81624c9aa6a24e925233e87e621a924626b801e50a847e47a80e204787a20158c0e2ea843150ac1f627a8a024d2c1de0d3532f24e934a4cb897326089722f38da266486c66aea5e21f1532724e8d9e50a994664d8cfa4c9542b26e8d9e05f893a27f934a1f9927649b99ba663801e3498872276a79a3f58fc691f92711f9c17e24e89e22f38cfa4919242664801e3498fd649c87961bc88121f08f923e987e69ec534b24e93264cbd9ba6638d2622653272788bce96196c6349999149cd97a65a977265f526b2118702253a751050c21e05051eb03aa0e5221cc1a330485f1bca391050c85e62c927249aa5fe651916666399ba1b189da21c81ee05f893a27f8d26050485f217888606c8cfe2f39bfa66491ea6284fd7215a819221c85e24ea5fe2218fd5494d9ae661a47a64f4fd762898b691e9895221ccee17990a242da3fe3f5925233e888666452532789d1a664a492652485f70aa7f6346893e27a8d4a21786e1492c6c23399c61485c8562f94ea30dba009390e87a2f98dab21a8e0d33fcda236b98b5031c0c6533800e031944e33fa89652ca8d65344da7339921533fc0c650a800e51394d28cb90c68f78cee5334cf71e58a3533bc9e29f3445311497ce1189655114c44a114972d031c21e0314ceb13c8ab27454bfb33e8dd91e3c61618397d91b2ccfe00740c700380c6158980e15c96b66678cee12a99a21b285ee18f85360a097891b2d32627890e90d3c5d6a9785d104fc10e79940c7003999e2fe980e1e3800e0d398a634a89e2494924a05f893a27fa896660887233ea75e750813e8d186ca41f8f163f78bce9618da636a80c51e3c00e2fe980e18e99a1146cd1a8ed434f34a89e20039252492817e24e81ee36b861e1798bce9f3a81642890ae3398cfa33d8cea3a88f163ce8ffe660821a14685a639081762b5834e8ee878e64e8ee22c6a3992fec00e66789e224e8cee12a99a23498da22fe93273398cfa66081763fcd33613b4cef003999e6298eee4318dae33ba60e6684cef0038ced3c8cdae278aa813bbcdae2788eed3acc84e8d64db736ea5d28cb4cff41c828e02680e61c4807133bccee62986166444cef17e862e6684b0b0879429011e5a244a88a5003c00e01187df27a89562878112917474f2ef9c651bfca462958b65144ca561ae8a621af9bdd11ae45e732aa41011c00e011a4ae9174047003816a11a874e6aa891e21c93264cb89fe3529ade3828d265b484e6))) (q (q (ReplayFast.packedGroup 6 0x27f87aa517813a36886f69ee41e3011874e52280461d389d60788da650793fa521949a36b8cfa17985a69234da7526941e4fe9402368a48e33985e6169e74243141e32758e42011874e510aa32078941e4f4948607b8dae189834a1798cfa16941e305d89ee08181e250793d25008dae189834a33985e6169c5a63d08dd91d3c0460328e4227880ba24a8da603388322ef8a12a2e900a3e5a3de1d3aadd369c0ba24a89e250581ee394944a36993f240697ea18793a69f38f2202d90b64f2901611b8a125ca88165114e5324a89e221c8cfa16a900a5da8bce9f3987a50890b5369d41643d90f224a89e221d81769e397ea9f3a3ba25090b642b8ce64058ffe284883220582a25119072007a5460278d2299ca755011c0ca35285620118da64938c0e088983d168c0ce3038c3220c8bbe1dba8ba12085a11eac4aaa2581f69fa84e6267a4c697c85d61938361011c0ca15c85623528da649380460888e5215caa323fc813a68f87aa6168fc68ffa5c66974ff39e3835a4b192ca5bc98da5eb801e0d285e602681ba778404705d89ee08181f290e82224b192ca60f96f295384820a3876e1f2a77613480451eac5ee1a5a8de120964e189968d1d3c74e50040cb3908d4a03287aaa258d5e3fc94425218c0e33e93fa34a9a0d3fcc7aaa258d5e0328e4235289e202e8ff20338c0e20c8bbea2e91313fcc9e2a258d5e5128cfa5178d2636898811eac0ca3fc948a1ea80ca3fc982605da3b6339941e42994893fcc0ca1ea8e4227880ba24a8ff203388322ef8a12a2e900a3e5a3deab781761d3a3b53fcc0ba24a8ff250580ba05da3b633985e6954945d032ce4235280caa258da64c9822268f8cfa303991260f4c0f19086fb4ce8e0a1a740cb1ea8da65f982220328e51146d03a1be40cb5f98e4205d89ee744a3b614688a6339995608186e2078983e63692c634a861e8db85e6705809e4fb80ca219848e04747ab2448c0e1ea991a67b93fa5218d2a33e9a0f356907e8ffa48e52659ef3908c0e1ea991a24489e202e913267b80ce682c8322efa8b967bccfa27893f234a9d425f087b29618da2517513302e8e42352944a4ff80ce34a8c3220c8a124038ffe3588b1244c93b1647c5e6411591b1ea8c0e369822260f9a3e33e99138d1907e8ffa48e6974e5360f98da68f8dae2778cfa179a5268d147ab30389123908e521eaa3fa517944e510944a3498da22758cfa620dd425f087b296147ab3948c0e1ea948a609d4865078cfa429c5e695494991eace52303891239089e202e8ff203388322ef8a12a2e87aa4024ff3505944a33e85aa4208d5a349945d394ce42394a3fa3699325394ce4236990a64c94da708880b9303c912a25817627b89423948c0e3fc8206078948a50793fa36b85e634a818618790463698f193fcc91225081763948c0e27ba89605f82060788222636983e36b85e634a861e3c68496697a61a3398ff14fbcbde6948bc28854c0f27b8176a258e4227880ba08893ee34a97ea03388322ef9bb62848ce640288b23e58c0d5fac9e250f9c8e5054e53250a8962448e4239497ea522949a500941e2758ce61799d195fae8965f9d24e429ea320d6822263690a65eb524f3909325394e89627880ba088924ea25943e51f941a394862e90d53270889955493c82a284900a8f78e5233b9415394e3de3e580ce50088321d3cce61d34e4339089aa08989fe27a800e97f924e05a895692ea69628796fe4b699d25d7984a215856a2c689326928d2a0618e5268d524f089800e26a821e5254f4f013801d390c9aa089800e6964d57247a74d26ac22626a8d5635286663d38e42087924d355e4ba355524f003988217a982652149ab3d393264318b2e0878226493813a05a817652c89de26a524f089800e3d393264358f5618599129a596f217a856a4934dab33e8da949cc932a0d4f4f49c991e6468226355c95627a8a1e003816a621a5fe9a5886a96997ea5f9855618185ea35596f65bb845e67b4d5711585561a38d563d38cfa3ff99fb66199c15f9d66a61097e660e856a11785fa17899ef33e8d55661c9329a6591f49c991a089816a9a5800e5bc983e4b1856a18185ea115868e3d38ffe5d79a3e2478cfa94a591b49ca4ba089800e69758833398cfa9fd988149cd912087866649c9499644c21e08998ff003948963cc17e061940d090c3d209041fb07ea9b963aea520d84b032c0853d5d5c60e5d557e700397e5621c9eaa435883003948561ac9ea9fa524b1ed924a3745867204a6a9616c9de6ae5827277a8e91d6c9de1bc893207481da04e80766aea3ce1d64e531bc88729b24d573948d555fad7ea6728b1a5bd57eb2c48b0e5b257cb27597c324aa7713edcc6a3ed87ed5e9c45e3f6505f2198ccd36ac82e41740c718ea9f5003c0ba031800e27a8956287a6fe3528da95ddc6c65dd505f27686c62c3905d5ddc91e276888d5dbc16a92c505f24c905d5d7d2961ada66d493c4561a352171c0884ea644fd39e3a4a2) (ReplayFast.packedGroup 5 0x36b85aa349862e37a8d5f43190ca2cb8ffe997489f00399511eac00e600474f00389725aa45ab0509965169cf526264497189979902ec222510404716a85a602e80464b292c605aa696917874e5bc8096227810e63685e68db8196a6c869607b8dae60f849617b8d2a061855e3c645ab39085a602e9955169c04605a85a616a804607da7ea267aa6a1d3d3da91745ab011a72a16980461d387aa9c289d624a8d5e2849006403a3fe3ff892a9a59cca4ce85ee1bda5c616a970294a984d357c80e9a5a45e732933a03d85ee16a8d5e20786f611a8662081899a36d98365ba9a3a6348d2a1578da264746f79e386f5357e45e0259cca4a096ca67598ba8db889e3498da21798196411855e60845ab917809673289d624a934e2f394ae4ac98ce5b9a36e22785aa065908294a9831303d0ca3ff8d511eae5a69a5a45e7328096043869617b89d624a87aa2849006402a3fe8f7a5c6640a7ce69347ab27587aa20a92be63596eea389a4e8db85e6065a55215798391ead9c243a99fd1d3c9d63528ce633ea45e956848e91d892a9a5a45e1a584f21399cca025811217b824a388a3d20078aba12b8cc29de86622fa8c1a1d38a124018fa68ff8df267f9a4e6199a7d1d3c74e6708816676474f20a881e68946f706481ca952aa59169c046169a89607d89d624a8e4235289fe05aa6969fa81fa266899ea9a86f61d387aa600923665496aa34a8186157a52a928a66a21c97c2750907e0738fde257871e64b47ab275892a35287aa4d3aa7e20388163039b5e6e94c0f64c922e007a4a20398712a3fa9a11ead2465ac980a928a66a34a855e07397c2257882a64d474f05a87a91bdc16a07da7ea267aa6a07ea696275892a3398cfa5db995249196b2602a4a299a81ce257993620aa76e66145a70118e4205b89d624a816a9a585a633e86f648c923662696aa36b85e637690ae3ffa52a3f498011bdccfa05a89d624a934e394a6b262545a705aa696275892a62899525aca7ce42d90ae4058ffe284883220a82a264d902a2578b067a2a50e60240cf275892a0338bbe20c8a1244a9009168e5c69049859078c6f296640cb1798ddd011ce4235289fe0328046078a89635785a2522944252189d6303887233e93fa34a855e4eb84821db86962b485ee526946236890ba42f871e1ca8de1168c1e2a2580ca3908d4a02e85a202e89e2078a89635780460328e425128cfa4d3943e169901a4e98ad268282a1169ce42a25944a33e8d4a)) (q (ReplayFast.packedGroup 4 0x663999e9ea9946273891e05aa69607296c265880762c6882a1b1a64228440930828e42011945a49b975d011c20a39089fe01180921ea9442654895621c8cfa247a5fe64b87d66568b0e1d698020618d2a354907e3f786f2653889f215a5911d6d95a2c38956064a592255880e215875a65347d7255886a96447af1bc88121d44093011820a39087aa5108be6218992e215994e1bc893221a995a2c3880e279893e024a4ca05c96aa600855e8e447ab0118773282800d1d3c18618ca4d516ac6f20348bf63ed420b390820a088999e0688f52658420b39082221d3889e33e89de08285aa011893a003a5fe64b8b0e2f099663688d2687f474f0118be6215886220389e624f8e42088820a16a893a003992e6538b0e1bc874e08880462f98e4208285aa06c81ba9fd9c2a05d8bc234687722f79d8d1d3c1768e445ab0039959169c93a1588d2a9b2420b088804621a8be6390889e33e820a16a8da298687a9082ce42088804621a8be62278cfa24e817e27f85a616a8da23498d5e9718de6082863e1eb8d5a15c81b21d397725df47af2fa89de21c907e4208fde3f987ae1bb87921f587fa6534d5f277893a35745a73908222011886a2f9889e277893a06885a6) (ReplayFast.packedGroup 3 0x11ce42082804649d926e5168d5e25580925b080ae9a581da056a405024c20a39080465168d5e255874e66a87aa6518b0e1d6981a34a8186024998e247887235289fe157a6ca1bc997a215a5b1357ce42011874e66a87aa651875a6068092663820a516999e273a45a4038ffe6618d5d1d3ce42011875a6068092663891e21c820a51687aa651874e357d18e5b0474f34a818627f99861578b1a41fa6ca3c586ee1bc874e65e9796346c0ea30690211eac20a3908046516895e02c926e49d96d11d6c046390820a516875a255926e49d8d669139e891d6c20a39080465168092))))) (ReplayFast.packedGroup 0 0x93087946d))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(3,16265550367),(17,50393631),(22,4439367835568378503),(35,5534438658810086434),(36,4042272598806004255),(46,6765857840594975),(49,3465321331036290591),(50,13378667731269691),(51,542511588127162420927168543),(59,7296520131519631),(77,12252775786643),(79,8316592298425352),(80,7929694120066585),(82,14315832778760),(83,62223531),(85,7613177733124230),(87,14663329329814),(91,109209),(94,521695736105525205774888899142),(101,24602290323),(106,16522924622367),(112,13766483585673),(114,40183944),(119,15285306875051),(120,6020790444393520654),(126,25138899091),(132,4294230028402379918),(134,10066995192540174),(142,20079519484420),(144,5372203513187933706),(151,16455826000049),(153,62214309),(156,10347922430381574),(157,10351222040580135),(158,10351220965264902),(159,10351222039006726),(164,8389854532038313),(167,114368),(168,8459658733853248),(169,12530342776454),(170,15829952975015),(171,15828877659782),(172,15829951401606),(173,15829952974470),(211,8809312306156698),(212,21043475932690),(214,48848043),(215,31455796395),(216,61430955),(217,61437099),(218,31858449579),(236,31733932196),(237,114353),(239,2272451012282961187490),(245,20149715357199),(251,121575),(276,4331348921386304049),(282,13287871297177),(289,34423014057),(293,3464895261824546335),(294,64311461),(295,10774259679127079),(296,21043474884114),(297,32125832847),(300,31860285611),(305,8813030826407607),(306,16655125669522),(321,10387094950403112),(324,16520508693646),(325,7894104549654047),(326,4186954599242474631),(329,4006810751191576243),(333,25549431974),(334,13273114617108572),(351,8354875116201114),(356,8316592448919611),(359,8315216172996622),(360,4477021452532756),(361,1117904826879797113366),(362,1044117357797992062495),(369,25550480554),(370,172869),(428,13799293733342726),(434,7296521207104658),(436,11406618723912196),(437,11406619797654020),(438,11406619798702596),(439,55677125),(440,59871429),(441,32939020485),(442,59877573),(445,26086290068),(446,33344815806),(447,17074703667395),(453,15833181032070),(460,61186757),(463,204577),(475,17074701304496),(476,30230747679),(477,31328406153),(480,15970888681608),(483,7893269438823967),(486,32929827465),(487,5660817894048292378),(488,61447371),(489,29493697748557),(491,5911824375046506504),(495,22829382801988),(498,12599330949255),(501,63292057),(503,115353),(504,11759150178276422),(505,17623897135129),(506,11759150178276366),(507,11759150178274318),(508,11759150042745870),(510,16383207118022),(511,14321487285390),(512,16383207117966),(513,16383207115918),(514,16383071587470),(528,1034822491254899872260),(535,3027305320353377849926),(545,4349789523488366767),(547,11970670340647492),(548,11969020535539732),(549,11970670340647444),(550,150076599910057312855724928020),(551,59093199),(552,16797136956100),(553,15147331848340),(554,127701),(555,16796599290004),(556,16797136160916),(558,157513921144741622433232223254),(564,7642263195390348310),(575,29976777892),(602,17072545411192),(604,25146777257),(611,295536007888346133676176406),(612,62740111),(618,16808968735),(636,16589365548207),(644,24202299093072),(646,17622442811591),(647,30256771280),(648,67224265),(649,34418833616),(650,34418831568),(653,7516303142908367898),(675,199463),(692,32402150057),(694,7444350964144305695),(698,2365677497923269665942),(702,8142874722520726),(703,151305),(704,4438310239204889238),(706,4041780017594922015),(714,12674635349135400),(715,213845),(724,4494115958587740834),(733,17074703667368),(734,52529829),(742,8425243860378778),(749,32805062804),(759,123117),(761,59091664),(766,6849877880154925628),(770,160563),(771,13483945434861656),(777,32275012782),(778,32126885035),(795,12955628209216048),(796,4406374609231892),(820,33604335282),(824,17212950832818),(826,17074295490708),(827,51035544123),(829,7516303142908893722),(831,13219136861760),(833,5318265876696302626),(834,23801450149),(835,8777776389260450),(838,32400837807),(844,8777913827689634),(845,4620287239821255245),(853,13237930111314488),(866,34425137384),(870,26757124263),(874,4406376756714057),(876,63292097),(882,12955629014522433),(885,1155014981080157816892),(889,26267917806702),(891,26267917802558),(892,26267916753982),(893,13449173917031486),(904,59855013),(905,204595),(906,7081983121665035268),(907,15828877659791),(908,7172055114212445188),(909,25012296767),(910,50689711),(911,55675557),(912,31752735),(913,199475),(914,32274470565),(915,8177645701632135),(917,62245035),(920,203529),(922,207625),(924,7498148007314492438),(925,199439),(928,207631),(929,201493),(930,3322579573783420494376),(931,29173310630),(932,32274486981),(933,215833),(934,219929),(935,17205419664531),(936,17614213505579),(939,520199608483262426000398),(940,31998186126),(941,221983),(942,24472538767),(944,201509),(948,10384342939601924),(953,199467),(954,32140284644),(955,56001600059),(956,164653),(962,13356719748742),(963,32275028708),(964,203625),(967,215863),(968,4403346247802394),(969,196407),(970,185137),(971,8670639898856598),(972,204601),(973,28506688165),(974,211771),(975,196411),(976,195387),(977,208751),(979,13353360105097),(981,222017),(982,20217631100425),(983,27952979976),(984,201541),(985,203589),(986,8281133738187943),(987,16237696440345),(988,208709),(989,7732335187937758230),(990,7588219999861902358),(991,1173551972242431447611),(993,215881),(994,4294123577359228424),(995,12118160394375),(997,213837),(999,217933),(1000,13412679838374474),(1001,211791),(1004,217935),(1006,196383),(1008,208721),(1010,9023439091300913),(1011,1155123525211240034841),(1013,30253356167),(1014,12956454058762288),(1015,7444104811786046486),(1016,7516303143849202714),(1017,7444245549811274778),(1018,7732475925962986522),(1019,63275583),(1021,7011619336587609122),(1022,208745),(1023,215929),(1024,201589),(1029,220001),(1030,6767926818665001),(1031,62741675),(1032,16593392077966),(1033,5588935808879710742),(1034,16592585175700),(1035,5840788570236004868),(1038,27030013074),(1039,16522794081353),(1042,59091656),(1043,11794198722288202),(1044,1016519721563463126084),(1046,6651789588668914238),(1047,9023792384938672),(1048,217969),(1049,2255783217497148484),(1052,26086294679),(1053,3230710966611631144),(1054,4439367835577029255),(1057,8495405637407428),(1058,8670639898832007),(1059,17075377134292),(1061,14321480457864),(1062,31328407749),(1063,13449174318341663),(1066,8775229330510472),(1070,1173623361883556310559),(1071,1173570163732780195902),(1072,11760322838567497),(1089,8494098757800584),(1096,5048292744135714824),(1097,1173497366921583295535),(1113,115413),(1121,28672823171643),(1123,86681),(1127,4041146774346580008),(1146,16591650660015),(1157,14871915500168),(1168,15489718126728),(1170,471221006171961607495065049674),(1172,16799283110004),(1178,8178472619974345),(1180,2256065243034980920),(1189,55937177),(1227,54105771),(1229,32805046932),(1230,63275710),(1231,8811378329097365),(1234,2309849960701567523994),(1235,2093089445217868361),(1236,6903813593585980442),(1242,5921432907567134),(1243,26276509055609),(1252,8319469927309884),(1256,6415121025106489),(1262,7614420870303879),(1265,24202298039885),(1269,4006810749039628455),(1274,26199199084063),(1280,125141),(1284,29175148210),(1290,26130210396737),(1319,8811240487490714),(1323,2292234987869616190),(1332,8810276530517658),(1351,12530342723112),(1424,9293627406422532),(1425,109173),(1428,3717099735644167720),(1448,65915578),(1457,2256100293058013716),(1473,114241),(1478,16800081865892),(1479,16655125669531),(1481,9058972856847502),(1486,2292093078379196447),(1488,27028702361),(1493,1718831945939694414879),(1495,55919769),(1496,4367980327575576226),(1498,47270111824),(1499,32798240409),(1501,11971017158466121),(1513,12956454058762305),(1520,2183901960056381496),(1522,2256065247200976952),(1534,14595423796293),(1559,121457),(1561,22967089928777),(1562,59078292),(1569,59078297),(1594,23398797477),(1596,12527378382359),(1597,50691241),(1599,7891760973889048),(1633,25854782762537),(1647,14183085425233),(1649,15420035998287),(1656,16520375747153),(1662,3471813983542174576169),(1724,7472512969771584),(1725,17618139177135),(1726,62236869),(1728,15419360444953),(1731,13426093228057),(1734,8739145008595487),(1735,31319215759),(1736,62247601),(1737,62217387),(1738,62773993),(1739,17140997254809),(1742,4474832021276622895),(1743,13420731613727),(1745,29046966420),(1747,61170341),(1748,17143550808771),(1752,3753896878680609340),(1753,27970078361),(1756,181069),(1757,1173570164834440355405),(1761,25009398918),(1763,14183106921041),(1765,2309849960702910756523),(1766,3464685942296825865),(1768,8459668676468767),(1770,32399263385),(1774,63036099),(1775,30648127141),(1777,30648126089),(1780,7896168967487542),(1781,3464685942296824329),(1784,32271343299),(1785,1173551410118320487483),(1788,2199422119911302156368),(1790,4406446555965972),(1795,14680489500661852),(1800,17074701570755),(1802,59091652),(1806,59091651),(1808,65367705),(1811,32263436909),(1816,32808217284),(1836,63014509),(1837,31319215781),(1840,65397441),(1842,51217049),(1843,7894516075888680),(1844,8317829131065424),(1854,6849877257783378491),(1858,2291811122908271675),(1859,11758256690336270),(1860,56732355),(1862,1173624313787094956088),(1871,11759152459977801),(1872,1155105404916426115128),(1878,34421718692),(1879,15418972502080),(1880,8313700577473049),(1882,2291727826955402562696),(1890,9059457927859368),(1898,14311925762056),(1906,62248169),(1913,4620287392188786801),(1918,64334021),(1929,2039434103625912880),(1932,16524812836011),(1947,62740135),(1949,59095241),(1951,13378805574973500),(1953,193377),(1954,29039080084),(1965,8315629300930608),(1978,34418833585),(2004,17623897397296),(2009,2254761506879107541584),(2010,4257213654637769241),(2011,32799815351),(2032,6697148184820784),(2033,8317004495751216),(2129,4403832714712115304),(2137,49897537),(2143,67199041),(2152,4258729892197210689),(2153,4402421487757457456),(2165,15421668108353),(2190,4295746323640277048),(2199,33065617046),(2224,4294759445663655054),(2240,3529349403372005657662),(2251,26267917517371),(2252,4477021459884564),(2255,8777707393747080),(2256,195425),(2257,25854794034713),(2259,25550483110),(2260,33460399240),(2261,2142998696647255413286),(2262,16383207117454),(2263,11687544483519044),(2264,51304494647),(2265,4258728515109953613),(2266,27017948296),(2267,26080786054),(2268,64326293),(2269,8847113526539938),(2270,2125489689979423114394),(2271,8319478383551032),(2272,65887403),(2273,2272847611142675662896),(2274,33483506396),(2277,8742249091680456),(2278,10351220562611727),(2279,4439752590419635349),(2280,8811377389573274),(2281,2292234781706976316),(2282,53310635),(2283,51728549),(2284,25684435627),(2286,32805065364),(2287,8777707389019302),(2288,201523),(2289,215893),(2290,170825),(2292,61165733),(2294,65389249),(2295,213885),(2296,15973171958408),(2297,67236577),(2298,26267917774367),(2299,55915673),(2300,57750681),(2301,26267918565943),(2302,29175936695),(2303,211839),(2304,196449),(2306,26080785047),(2307,33471153305),(2308,196437),(2309,17625670869705),(2310,59061396),(2311,33468265108),(2312,13449173915688479),(2313,33460399252),(2314,17205419667098),(2315,13378666921755195),(2316,25550483114),(2319,14663329327750),(2321,11759150178277958),(2322,56701590),(2324,8460291593556135),(2325,8812821709165722),(2326,24204447889481),(2327,78472),(2328,25953136304),(2329,67232481),(2330,14595412521561),(2331,1173497929046902995982),(2332,57750549),(2336,196473),(2337,26080782982),(2338,46477972),(2339,26267918560799),(2340,6128983214411520585),(2341,16383071558791),(2342,2292234987865406524),(2343,67232449),(2344,13353361941641),(2345,12006201807130712),(2346,32405567681),(2349,56716953),(2350,59076249),(2351,14317319426183),(2353,29712021170),(2354,55930521),(2355,62743211),(2356,16593392079502),(2358,3175323067016826405),(2359,196465),(2360,67224271),(2362,4617465615406617124),(2363,16588417604744),(2364,8177094997658248),(2365,31721543205),(2367,5912387943879447048),(2368,14503741392724016),(2369,34418833624),(2370,6767929773030943),(2372,17625667169945),(2373,1173570270730616077368),(2374,14645029713793112),(2375,13237930102648345),(2376,8742247209218240),(2377,13273114617100348),(2379,62747819),(2380,1876493624525753364),(2381,850138314648433494024),(2382,195413),(2383,195405),(2384,2996167613205465097),(2387,28639315078),(2388,2292234987866716216),(2391,33474581161),(2392,4620003840698401357),(2393,4403830231661834261),(2394,63292105),(2395,34425127644),(2396,33468265096),(2397,10351428197436934),(2398,8459597142613544),(2399,61182149),(2400,12804404082216),(2402,62248133),(2403,14317183638664),(2404,59093200),(2405,65389264),(2409,55939225),(2410,17075374246100),(2413,13354303825033),(2414,17615853013034),(2415,8777703231672968),(2416,26267918593086),(2417,26267918594622),(2418,14678216111069764),(2419,17075377129621),(2421,28600345604176),(2422,6677217972756),(2423,1173569881087822822414),(2424,174925),(2425,6146716136868451396),(2427,600867923232154303364143),(2428,33350342356),(2429,17143555274960),(2430,62773988),(2431,115401),(2432,33483506384),(2433,11757088458445326),(2434,14321480437895),(2435,26267917808190),(2436,26267917515835),(2437,8742592823273672),(2438,2292129434739424793),(2439,2051559162478464947866),(2440,26267917808238),(2441,26267918594670),(2442,26267916753995),(2443,17625667186887),(2444,13449174320472655),(2445,26267918593134),(2449,1173570164624520418374),(2450,1173569881637981285913),(2451,14679317233572420),(2452,2039292057778137096),(2453,1155123350046240713284),(2454,13378666515167291),(2456,12529525124648),(2457,2291809883942845495),(2458,13353361944200),(2459,28639315097),(2461,22831403409485),(2462,61188293),(2463,11759152459979334),(2464,181071),(2465,55391380),(2467,2180469699157761759817),(2468,26267918564407),(2469,44380820),(2471,14251012465807),(2472,9024343485296809),(2473,9024343485272729),(2475,3811453721503374023194),(2476,52769428),(2478,16383207118025),(2479,14503395373128266),(2480,8706511870202504),(2482,572496579138410235064342),(2483,7426338010087594570),(2487,13483048582552138),(2488,4088820295309897),(2490,67224280),(2491,1163827537165161588665478),(2493,62230725),(2494,17625670345385),(2495,67224217),(2496,8812267649719962),(2497,9024343478735529),(2500,8175373657133704),(2501,4367909821669803170),(2503,8175373657133732),(2504,3753896878814827068),(2505,12527385520774),(2506,103065),(2507,17075377121445),(2509,8811378329093786),(2510,26267916727855),(2511,61165221),(2513,997784500822728020500),(2514,2292234987870138424),(2519,4406377427791892),(2520,17062863892577),(2521,13081846045850),(2528,1173624313927755136056),(2530,17070917218397),(2531,48048275),(2532,23450420014623),(2533,12006615063509052),(2535,11968745252885012),(2537,17615852960293),(2539,15420046226005),(2541,11970671011736084),(2544,3525620247302143507471),(2545,26332602871888),(2546,1173497824663765557310),(2548,31719973413),(2549,15418167195706),(2550,24460194423),(2552,32399263913),(2554,57767572),(2555,4511848055746174106),(2557,64078549),(2558,7444104398663094806),(2559,30256767175),(2562,185097),(2563,12706511497464836),(2564,529875341137308364835844),(2566,27971654791),(2567,15969947823752),(2568,8494028689579144),(2569,13354303829641),(2570,59091573),(2571,4263986241247817),(2572,1034912775658805414404),(2574,13355109131407),(2575,4277481785309874312),(2576,8742248554809544),(2577,9023788612148395),(2578,8177439543233672),(2579,62233803),(2580,30256766665),(2581,8494304110137992),(2582,11760047558270534),(2583,55932564),(2585,32805857988),(2586,24202298038857),(2587,24204447887437),(2588,24202298040397),(2590,67224277),(2591,2292234983700726331),(2592,16243344099390),(2593,8455814603915816),(2594,57780890),(2595,6203733590430247),(2596,9023165033402429),(2597,109243),(2598,27836124337),(2600,15966585571432),(2601,4330500227388971077),(2602,8742248285587529),(2603,189281),(2604,8174203805159465),(2605,7516410554539614285),(2607,61180553),(2608,6903391588219657802),(2609,2292128882443198026),(2610,24206058500176),(2611,24206058496073),(2612,24202299088457),(2615,50691247),(2617,7472301448931359),(2619,13449173906783279),(2620,166665),(2621,11439874102266884),(2622,8456775877058614),(2624,31451860623),(2625,17140319064710),(2626,15348111329321),(2627,57767577),(2628,16447352950415),(2630,185127),(2631,5318195439232651304),(2632,529875341137309178285574),(2633,156425),(2634,19630979102),(2635,4042486463483641896),(2636,12526575709214),(2637,17693038451886),(2638,12806293366930),(2639,10351839440555526),(2640,9292596612697092),(2641,29039088281),(2642,12805220630056),(2643,25010143807),(2644,58548289),(2645,13354035389577),(2646,20218434833935),(2647,6489131755068493864),(2648,6489096157701104168),(2649,27694538377),(2651,10351222039006729),(2652,62248101),(2653,4041146698897313823),(2654,16447352950406),(2655,8809174864835733),(2656,12806297302662),(2657,12804387790376),(2658,3465317474289610271),(2659,10351839440555529),(2660,7614420870335624),(2661,25818655807),(2662,32400825992),(2663,3464679894849179679),(2665,25012240959),(2666,3826102565609973824),(2667,2217326388580790099496),(2669,17074032578728),(2671,16035036089990),(2672,4638194236631601200),(2673,15829951401609),(2674,15828877659785),(2675,8493819694731312),(2676,12955629014522416),(2677,16934844335766),(2678,7259953034976286),(2679,3465313213546520095),(2680,12530342776463),(2681,4403832713893959722),(2682,16448426692230),(2684,13237654827074073),(2686,3826102562920366110),(2687,8385998717784711),(2688,25146777254),(2690,15972895378473),(2692,25952084143),(2693,16232313029177),(2695,7859875542770245),(2696,8175373655543943),(2698,18224093612548),(2699,61164169),(2700,50687663),(2702,4041639275942919704),(2703,46745236),(2706,13838695608980),(2707,12530343563431),(2709,25009410213),(2712,12871251077267),(2713,600830651864469125495867),(2714,33603536538),(2716,2217327018047162325568),(2717,11689813837126218),(2718,1173624206928308641854),(2722,6849948455057533517),(2723,14544432187374201),(2725,17623916041296),(2727,1155104666044612254281),(2731,4406374609230409),(2739,17205012542611)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35383,get4 s35383 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35383 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x935c84a9ae5a0f1b19a0d930c9ea28964bf00e8746021a80a2ca4e833a08edd097cb8a09764b30fea979745cad62c8a91a8e6569b0b8969962ecbce62e569b2b5874600a8a927458f5a2f1a91d40bc02e40b4123048969992bc03e2b582e209f64ab0b28ad6010a921929c4f61324d872408d85926cb26a02808991fc1764cd647b2978be191dda7626a95ed91bc95a34ea70561fd87e3da6457300a5dd25bc92a349898225b90bd714ccfa349a7816f3dc5671484fe6f35c937178dce7246453027801d8dae8d230090063e9a3fe98a9d3d7c7c17e3de587f3f18fa66194ddf94f8ddd61bc5be98758132d89f1d557ce0295b4b9f2548e0d1e8cb9e1e8540707e801d47cd1f2604955e089821e61b87de5015843383a6fd47cd1f2501955e610822261b58438f6987e282955e003984147dc9d2205a36947cd55e610a45247c91f69036453914986e8f6800e61f645361f8a0a08982a2610612318a8c0236e8df57c7c95a1e25f13095824e14d5f0709ea91a2c75d7375c9f1575edf1e7c4874675e5d7375c87467c15def848874677b644f1d1a015912e2ae84683c682864272778cfa926415b062815a90964431b187bd90ed35645d89aa4d14c0b13f8c09394c9e2a9d4603394860255185f6548460317c86025494e5317e8e515d6e5a61b7461f5d9952a187975990dcdfa9bf539390d93928a18c368a264378a3a29a313a2a17e7df9e9f4a4f68315f9f7efa0020dd9f9d40de2b2353a29d302c582302970d1b5c0222a0874622286d640d8b25901cfa68ffa4462318de58f5c19214f63cf34286958eec64212a85c68d383e21a563b70c7a9bd3cfc62a1e78f3e9ce6393249882a33ba38f8d0a8711e7cdae179879d8dacc021e5a8c2a3b634b01b82ad8c0c95696462df05aa425029c18e029a3698b4e2aa802837e846623723c88d60755e6b3448aa236247ef205a8721fb90055d3c36219183655d2c40a2bb8e2d5cfc7b21ce86d15cccc3a1f488395c8ca4e2db43d70f582395c3ccd612856fb2a282395a6c4fe79a55170b08239469d74e4ef91a65af821e54551ab18ea6653abd0ce3ab51a7545974a88d973227aa4aa5cfa5fe5b791aa46996fa20b8bbe8b489be8db8fd65c387965a6904a5c862d3081813a05d97221b18f6a97887bd88dd74e4efa19b08895155d3e2365cc951608996be5d386f659e574f88d9732545974a866974d893c906237a449866e19a5c8891621c89d63688d2e18e90ba42f86ee203a19a5be882a5b780b2257a991646e3fe3e98bee1fa8216646569b1b189de21ca7461ed813a3e4a7ea2b6969988dc9ea5458956287880e5d29e76215886a5be96de5c3973e27887962efa19a5c888721b187b63e48adaa43969987fc86a3818a2987dcc1a33147bb3e587b9866d1a646aa66d85bc81a91b41470488145839c2c60baa06d7f9de561d1a281742c7967425f27a4980017a1c84e9825e6b2a38e46a5b8a321285e672a18746000a8f21b45e2724a8b0e9169e8635447bb1b187b9763c1ee061861e0865d172a18f5a1b48f623b55cfb27ba88972ecba60d95c9b88584fe87e47eb3e9a3fe1fa4d5b24e856e3565c8f2588d8d71ac0420ea8279719c0560c480bd705dfba7f982d67df47ef27d89d29ab47eb1fb87ea231a629701c5ae30a5bdf21aa6016edcbaa0d857e75f984e505ee64625e81796ebc19234ea25d6e9d8b62fb98a96d7c05e9c95adf27580c96b1ccb6a705abb07da9815bcc9169ed4d3f24596f1131cd3e1314f6b246a79d24cc52210185ae3da835d05ec93205e5aaf276a64d0efc64e0ef489b24d8899467c0ae4675a7f204a5ed42ec9fa42e5a0f204a535210c02a2105a0b2789cf967fc8de98b59ef17385d6104865d64dcb16789428b0a2833d647cda23774eaf37b8df226288ce2318ead646cdf2231a301644cb5a9c459033688ded409c55a40958d359280d25ab4f8f11b8f8d633cd3a1388d8a3638aae239895a150a39e91458972d58781620dc6a271587b37f8699616db721ef58370e1a03160ce9b633058272398549608c6265f8581f18fa5c55fac87a9cd57e79cb84dd5dce2a6845837686657572759e7d5cac256a8f56f3273888d032cdae2f080c95bac2860cf56d3887a2560e0a0f9593c90201c50373d89035508d07215153ef058a78d4f6ccfa354532729da37691552b31c390214a0c7023464b372cd87811bddcca05a86f531bcb1231b524f9a0a8d116ac82216a513311ba4bd44acb0e789512792988953eecfba0865123274912543cc832a9c50eb04e8891429c63e5e2507f20b90c22fb87961bc8fae991897e3de45ab11185a9411c83620c992d3fcc22250f4fd30a899593edc1f6a9a4f5304e912131bc45a31b40c7031a98a6074f471b194b13c6c956a514f170a38071394c6065d54deb23787fd378cf463b84db700396f1369cd269454d67003949907ec15a07e4d5f00394611eacb5e386475b0b4a98d1d3e43e8ee455f02da58d082c25609485c5) (ReplayFast.packedGroup 6 0x2088f7e4574bb717c821a2ed886a3a9a3022f990e6447821e45f50e7011916a462a87e4644ea74b580464574bb717c821a233d10223392a64a4892a4ada32e43490164f19285233c8ce2ed910217c821a3a988c93f8c22a4474eb708a91353a9c22a08990daa0b86b64a5804645a4bb744088ce17c821a2ed4e73846a19e0dda2a92edc81e1ad92d62ed90065da822a4b0929643f4bb78ffa32e91d4adb089915d24bc1762ed48cf0869322011916d232c22645f45f308685f249948b72509d11188ccfa49145f3011914d13acdda8f7a5190d7c9164d3421b0868ada17c91364d08222464421b13a821a4538ada13a821a43d85f20889255086d102006801608688b6232835e188913a11d86a6a4a8dfe2759176742915d188c01a005913a192a9310d7c8b60d788ca24b91021888d2e36e915e20589d242f48cb22d85f245b48b70d785f244088b623282222334a372789331233d2ca4bc879634b817e18b81ee36e89f621c892228d8ea64318e729f09d8d232c5f208891ed22dc35e08685f2088aa32470435f0868ada2988a5643784760d78c1e37f90da22da516439435f2b690de0d790e643688b72b685f24438dba44081ee44b89d692390c6434901643f89f61e588b64f1435f11d8ada440864a0d78bee61e91150d7cada436862e2b685f2443864a36e8dee8b690c637fa3de44b9ade445421b4408c020868a56298839e30b858a0d78ada440801643680f2034834a7b5421b44085f2232862a36e821a08891f6457421b18a8dba45b81ee034821a3ad90d6a3b48cb30088ca233817e848916e4338fb299f915d22dc8b63f84adb17c84ea4409cca2b651e7455881e42f4adb49d923649586b64a59246245887236b87ee07b914d17cc4ea17ca3da45345f313a910217ca3da1e581ee27d92762b68faa6f7925e97f922e430927d2b6cdae1ad8a3617edc2a49145f313aa5ea48d44eb4ba8ada44b85f22b684ea2809b2e47e45f32b684ea17c81ee17e92ea44084f644b92de1e589f61ada6fe4a58dfa4c392f64d9935248f4adb13a92ea4408ada43f85e22789bde445a54a44d4adb13a91022b691e54c0dbde47c51e71788a026cb86b69bf929637e91e647c91fe277a54a4774adb13a8a026cb85f2199858a4408ada19597ca9bf8dfa17885fa2988a462f08bd68984adb36b81ee27d8796278930221c8a362b690c6428a3f6682a6fe37e93594c0c5e21ada6fe37e92962789316952930113ac5f213a92ea440910e5fa93421e5896207b89f61ad8dba4a592fe28d90c64cca3f66f457eb13a92c95f2dbde4b352f736e8dae4d945f313a916e4ba90da90d801a0058a026cba93217c858aa4a85e245d86664408a62295919230786562fba26513ad1024bd84ea08991894bec5fe47844eb275896216286b629a801a089919217f929645a92fa13aa4b613252fb42890b68ff9016478a8d25da9176455880e6d444eb291a42e339816a4638e2213a52f74ba822643652f322a92fd4bad1024ae85e24ba821e08a916e6f7917645792ef278a5494bac21e46452e72199b514aec21e462528b11c991148fe36247c91e336e8bee37b519b08a9b01458ca0227a81f65fa51034789102466923e0879161478d2fa45897ca4ba86b64bc91e28c0929620392e697f886a4a292ba4bb86c64bda48e2ef9aae4315c6307d86554bcd19a45897ca4ba8a026cb80464bc57cb466923e0899161466d2f671892ea97b92f227586b629a8a46466a4ba4b98d1e33ea2324be8da234992ba5f28d5592edc624ba86b64a5a53e440519b92ea89671892ea97b92f2275892a4b98cfa4ae934e4a2a61e97b92f21ad9cca9f8910215c9199987dc624baa5ee4bc92ba4b98cfa29a8a463478a624bb876e2f488322ef81168c35c6392ea5ee4bc86b629a8a4627aa7ea4be813a9739c624b985a28cc85ee4bba60b381869d92ed16297b801a29aa4ba132a61e440a60a08892e9987c6b629a929605a97e5982e5ee4bc8a0a00392b992edcca440a4ba4baa53f088916105cc94a05c64bb92e86b64409c2a4b991624bda53e1a78e0606a653f97b92f224e85ee4bea53e16865ef8f692ea4588222732910197adbde06a65df2e5a901974d97e2fd9799972c3f638b65b32488bbe278879620686f21d4c6c69d187b63e68f8606b8751419c6f21b190653f9c9f61e58fe69af53db2468b0e4f65f4f27d9c0f20486f221c89da1b1a5ca39c57cb42097ca1ec9c0d761e5b27d381ba76165b306c81ae78a65af2fba405968c48a2d68ccd967d0ce3ec9865966c6f22088beea16a621683c9da683658f0b0a171961cd3a9a848af21a8be505cc17222b655b255a1fd955e30221a9841952c81a2ef8da26478bee90190a1951ccd6341653f06c9c5169fcd2e18d9a7d0fac3ea0d6653734e890d2ebc99e2eb652b06381d9945c64a1a950270609025176c356176419f005801a067a9d5943e07e0bba05d93ec2b60cf64f705a9729939e0627b683c28315af711e9af5)) (q (ReplayFast.packedGroup 6 0x291a4ca34747ef08385f2086914a440801a005916e436918a1fba9324b388c648fa7e9231c9d624a8a12401a3fe12aa4c64db91911fbc9d624a92ce284900e3ff86b6947a34645a8ce624b45fb44085f245b9176209820e24a919246289d69f1a63117cd18a70e820e17c914e086914a45a8cfa2778a6a3528a463479162367919234985fa35590828f785ea37645fb0068016155856ea4c976e43645f3086914a0839c3a27a916a9fa918a04e9192168a33217ba60a45d420f17c820e8f6821a17e914a17c820e25491024539bde45d91922fb9162367918a964880e457a406428942917ec7ee17e927e083a3da17c45fb08389ea1fb820e17c91022318dca37e92764978a0217e9b2e79d91da48b91aa48d45fb1ad85fa43da5fe48ba5b248d4dcb17ca56e08348c717c955e08347ef37285f208387ee2809b2e2314fdf08790ed372cdca17c820e28087ee6cb821e6f79115372c20e17c87ee2809b2e3f7820e17c89524408616964880e2fb8da237b90ce41897a51fbc5f2083910200680161fb9bdea3e91fe1858bee47e8da237b90c68f7942a47747ef08385f208691021fb922a181895227a8a1e8e28862487920a999920d1fbc7ee3f7820e4d985f244091629bfa3023678dfa203a3ea4d590ce2fb906237292dd3f7c21e44b47ef08387ee62188c708791351fbc20e621a3f6433906217c820e254910227a821e8e28a1e445880e121cbee5e9420f08393420838fde49588c6a3788c62988a561218c1e1fb820e45b910200591c203c80d244748c708384864c68fde495916e086921a44085ee191864247091ee0348d2e85b92c9121c7ee0838fde495821a486916e17c91022988a560058dfe231864619091c203c8c2e47b82b60349ec609b848646848c717c820e3f788c6495511f18f9f011fbc20e3f79256086921a17c91022fb8c024c687ee4704fdf083916e17c8fde5c19b2e4ba4fdf45b91ee087910e4b28a62291918e4cc91a22f8854e17a8bce88548c712398791fad0de4719baa46d46a720589d223088c6284a682911420f08386a61fa82220898fdd1fac20e1a987ea089925e0889cca44547eb44088161a986b61fa822208990f649f929664692464019769442c22244247eb1a987ea08892f91fad10222d822249346a745d9102457919222d9189083c5f208691024b99b8e1fa820e457914a4648c0244e92e645586a645387ef37f9af51a9c9d21e586b608a90daa34929640287ba45a420f440821a17c92e66e387ea1ad82220898fde1e589d244789261fb820e1a990f64a5a5724919af201d87ba3e087ad1a9c48e37f86421a9420f089822208392fa49f420f4b98222089911e3f78c02083511f4c2922d3f7d23673290fd083c9261bc89f64478dfe4bd90063e99d0e0838fde6bd91ad3f7e3fe34ba3ea25f8fdd447c926089822227d86b643d91da4a5818634b9c0e49147eb4b9917e1ad822208987ea48b923643d8796274911d1fac2224be87ea4c2dcca43e52fb73291351fad2f64018fa68ff87ea74f82162608ded4bdc926a1ca8ce4b7524f732912d45fd2e64579156274924e619511f61992963ea87ba49147ef1fb90ed379c9d21e5a8c29018de640188c22844eef46e86c646d48cf256878522dc9d21e58da2a3147ef73292051d4cb1693f45f317c87524c8917e8c0886a06a98411d4c5f245f8226732926517cd10217c9322447822245f45f344792d61e5a5fe4d79c3a4a9a78a4c28bce1bc881224d8751086c8b6086917e22d821a17c93224d791026c681ee36b86b64a5930a21c89161fb92d517cc21a22d8eee23385f13bbcdb217c48cf06a917d22dc5f24bd8db222d934623348b724a88b62339102088912e43f93c63bb90094bdd2fa4bd821a38252fb4bd88ce4be934700392c94bed2f644088ce22d9ba207b892a6ee822244b8dae43f8bbe75487ed4bdc8ce06a85f1461d31633e93653adccfa4ab48cf17c91021ad88ce461929645a891e3ad52cf205915d48fc13a05d8c7245a518723390da24e85f24408eb7462915e2788db245b93c646190092ede10683483867e948cf08688ce70e91022988a6a2958a4645d916a4628d1e33e9c2245586fe2c38c1e4648bee8ca48cf440916e45d892a4648dba2fba62243490164f1915d22ddcca17cc21a17c88ce22d8bb63ad9102708923e4b2881a4d0a32e2fb90ce4188dc948fdc224c64eb722d892a17c8bb623391029ca8eb648f93c620992cd48fc92aa1c92f12edc8b623385f24408bb66ea892a4bd4bb723385f22eda5fe6c0910d3f8c942a194bb76ea88cd13accfa13a48b708685f22ed932244088ce3f888b64c2923e6ea934548fd322209923d2ede5fe233c5f20868bb623352f73ad93c64bcc22a43f4eb7401a3fe8cb8eb54bac21e443523f5da90068ff92fa4d850e708a91153a9c86e8c145a706085a52edca0a2ed821a3a991764d1800e4b34ea717c821a4408ea64a993624be90ce3ec90c24b54ea744080464559192) (ReplayFast.packedGroup 6 0xfc9c0a0029bca26b88ea6d0880a1639c262bba9ca6bf82f214f458f23a89ae2fa880a6d0831a13e83f60fc9c0a0bd853f1a098d10c6c00a6f282ba0c6831e6bf9c260098ace5be8ebe3b28c4239a9c1e0429b4200ea94113edc4a0fd83f20029bca26d89b21a49c1217482166d09b1e70982f612088ee23ca9e2a6184f614f965e18b90750fdc8ea26b8bea13e83f60fc858e71287766bf82f25c5965e2ff8bf65d18ebe32b9c251ddc3f61639c4a0fc800a6f2a9ca2bb9c260bd9c0a5c5965e2fd87765d1458f0029bca0c69afe0fd88f223581da06e93990fdcbea26b88ea13e83f671283f2702800a6f2858e70982f62b38e463b38bee426831a1a09649426c2f63afca8a21d8ebd3b3c3f270286825e04e471639c262b382f62a2800a6f288763008bf2391831a3afdafe00996fa3b38ffa2c78b22353871a1d19c461b99c19391c2f670287765c2458f0fc800a6f28aee0c78caea729afe0bc9652a6b43f70fd9c121a49c490fdcbea0fc9c0a26d89b217b85d271283f618a858e54b8bee54e877732891a1163c9ae23a84fb202810a1fe43f72fa89ae23a95263008bf255e958632d87f90fcc476702800a6f283f2704866a26d89b217483f66d088ea26b83fa2029c3e21f888213e84ca0a0821653e959e56d82f62fb9c267128cae56a44fb704866a23b88f26ff853e16384fa5f844a335391a5022c7465b7400b21d91be46e8eca39a808a706803200284fe6ff82561dd8f4e6bf803e128477770287760438a330e19bf51ddd1ba0229c1a00c9b420108eca39a9afe128c2c2a50400b46e808a70680323b28e6a3af8e462a382c20029afe00f82721dd9b420ea9bf604584a11dddafe70680fe128c0861ce9c1d002c10e6fd800a0ea91b1002c27609c8a3200280421289b426ff82563d3408b3b38ffa3b28e6a0b088764719c1e4709c261dd909a6bf871a009803e06e8089471c8761cc9c2677e86de2b59c461c68d4e2c951c321d9afa70c8ad63138b222c7871a35386e671151bb21d91ba21d91bf2a78a967069afa70c51bb54580327069afa46dd1a270251b303d9b413d3c87a2208f4d46bd1a26ec83826e251a30e4837a70c483b6df81b66c446d3235949d172c6d21728839223c7b22234de32b7a95a301cde2301518b2bf807d048c122396517f4379965458c8768e8513b246a4911fdca0623a87f627150df91d9a713efc71a9bd4f6734e865d3bbc5ba6e54c730c68c71223d1261ce8f663ef97311a6c0ce437885a22391c21a691611fac9d63bb469b47480ce1ae86be1fe8bea22391c21fa91ce275869a4728eef24aa7c6989469b43791d24738da222391c21fa80ce1af86ba12387fa2fa9b5237f91b6a3390068ff8dee17b86991fac88e47090de44e8c3208887ea20a91b9354ccfa5dd488f03386ba1af90de21487fa2fa91d2291a6022f991ca47391be349a6262478cfa27790c64328b2e3ff888e3548b0649a8eed437d10a437516345891b145dc13a9765163089913944dc7467a050df2958a6247080ce1ae86be30887fa144810644e822291790dd187c602187513300a9e6511ac6f611a4fe32778fe1449ca925cf511f0279e850d7c9d20d74a372748a3540bca9a40b51171059c05144c512033510b6f880cd41fc9fa41f5103247912511ac1f611a5083278aa893dfc81a3df4fe32479d413f7c9da9d14eb702da8553a9c09a44c45470a68545131cdbe1314ddb06d8089372c9ee1ba4c73015a4b130ac9562588e1d231dafaa12a6f5109c426a4446ff1bf88c68d583020bf9dcd231c6fe770a05e0c1a07d1bfc6fe23182d20b59e35231c6fe78182e285c46ff0b382de0b69e150b9c2e61bf9c160b382de7f342e7231a50e0b982f681948c77df9f7a0c09f891bfc2be0b2a58d11ec47a82d83ba7b0447b0eb83aa7c8421b81aa1de0f69edd083c41a30a41ab56c95a233e95ad033c8c6086a896083847a1bf9cca06a80ce6cf8cfa44240cf6cf8666033822243f46ff06a847a4d1820d06ac47a36c81a9086c47a083821a1bf88c63528c72381921a0889cca43b4c7306a8e09231c47a011820d1bfc21a23186fe11e921a481a6fe3f748c708686fe481822611e46ff1bf821a231921a11e8c724829baa08890ed31cc20e08688c6486892a11e86b608890ee4899296275920eaa79211231cdb21bfc47a06a820e086921e231920a2c391022088d4a1bf8ea5231c8c604e821a487820e35291021ad8a6a2918a224868826489a5ce31c8fe248448c708688c6486820e11e8d4a1ad8a6a29182226ee90ee4a59cb24848d1e8cea2f62229f71231c1aa11e48a733ea749228c8a219e868a86a48a385d867e88847ef3eb90ca96645fb22884da22945f33ad928d11ed192083801a00588c6a4c8d2a1fb85fa17c916e24a910246289d6368847a44e86366ea91e511ec21a452820e17c85fa0068016231a932372864611e8695372d14e462860a155916e24a9c52a25a1d5231c7ee086914a083976e3528a6a))) (q (q (ReplayFast.packedGroup 6 0x2c48a260469e992c4c93a28899c23cf96ee2c68d4a6908b76116a1d924ecf3e5bb84626549a4a3808e066939a466908da224e85722c48da65ce863e18e98d65eaa3ba60e4f3f1189952692848236ca3da97f9a4269199c22c3893a6938da2349869617b8da6158983a19286425ea98d63c6c1ee3cf4487118822668f44631189a423909bde6914463693846260e821e5219a4a8c0a3f620388564339a264188485118da4a4879486576822626a9a3e6919bde8c08f1a97f9a4220388565bb99c268984622c58bee646a501487c21e5764e4739193a938bc41e38b521b2f196fd484d32e3bb45fb2de85f905ec7ee2fb86f205e520f0039511482c63e034a45525ee64625ea649481cbee36889e22ef87969018f924289249478c62e478475324d807a1d44f7f3df95fd47fcc124ac51fb9509da1112c44a86751e70b2a071477de5680282fa8a751d340b848a96d811d46fc82a9b851bb26885d52edcbb646f837a46e51bf46f9ff9473c0b225781565d793b914fc2d6141c3aa141853d472c03e2b5a811471de0a0de9dd9470c02a92f502f1af902d3cacf2a11951bf2ed83727f251bb841836e8624ea396e91ba3a8a19d46ee7a60dc9fd546dc6ba1af87fa03351b37e791b246d83720e39fad46ddfd20e09f9546cdf9e9f483927ad4e9f12d8e9d468c6ba1af80ce216913b44e87f9361c8de361513b2648c1a6ed87fd426c9da44e509700c8a9e0f5507741d9fda83a836e858507741da0c20e19f9941dc37a0dc9fb940cccc62b98ccd40bc6ba40c80cd022c5060224cf730680ce5d8451740b851654d862a58949f727d8cf541bc3aa815503321687fd40bc516560500320ba4413fdcff606b81b27774ff775f81ba7cd4f4f24a8a113b3c2fe7fa4ecb1e58fdd3b1ca3a96a4ebf074818aa4e4e8b137a93a08180126ae4e474eb86c64ec4ddf12a829614d4ce312e8ce12e7ca1e2e78a25376c0b696f4d073399755340e636335e4de317461f1178456596461b2778da215b8d2633ea5263554603180861e335861a18c956d335d8225524c732bf93a2159854e5024bff112868d2c9c8529804aff2bf93a64e893bd2bfcafe59885625af4aff15493a259e4acb01f8afea634a7b68086c66a84a33251890d26bc1ba4f2498b256877d261c9862628dde1f0487f3e0875d21ec8328e3a6591ddcad62a29f051d6e34237446d724a89166af458f2aea83d127c856425408b0eb80890cadd367528d4e72f427f0b5853d09dcb8a2ac8bd5091c71a40b41d72b38a820c08d4e3a2410b107a9e1023c312a72408b2b78275002c00a6e283f61369c461339bfe3359c02702808a6fd824a21d827e0ae808e0759afa7068a9a179810a3d3aa2e0c49b427099bca14f8d4e3b59002340410b6bf800a6e283f61369c4621d81d66be9c1a2a686ae09f82621339bfe3358246700808a6fd824a0ca8d4e7099c4a0c5810a3249bca70f8bd62b783f22df8d050cac32a09f808e70285e60fd9c0205a81ba538432b702827e02385e60029b8a0fd84da71188760759afa7068a9a1ab84ce6ff8cd6091824a21f887a23b88d63528d922d48d020c5810a2df906e6f29c3e2b78ff5075dc0a02281d66fd427f0029b8a702808a6fd8266075c38e70c408f023800a6e283f61339bfe70089b226d85d623b88f207583168e79bca13f97f5075c00a6e283f670084da71188ee23581d5023c00a6e283f670084da7119c0a23b88d63739c32099808e075dc263648d4e0029b8a0fd9c0226c89b613385d66ff88ee23c816a50c81ba6bf83126f2854213f97f1023c00a6e283f61369c4621d9c0a3739c326be9c1a2a686ae2ae826671284ce6ff8cd60919c0209283160428c926f29c3e2f5849e2b78b7e023412323c88d6076408b0029b8a022849a0439afe0029b8a02284da6de80220ae830e0ca9bca7009c2600f8ad60489c1a1d18dda3968a8e09f84fe1349bfd048c03e0029b8a1369b7a00888763cd871a1348dda0489bfd022c10e0029b8a21d9c46075808a0ae830e0ca9bca7009c262a08d4e38f9c262b59afe00f800a6e29c1a1d18b2640c8a8e09f84fe1339bfd022c00a6e29c466bf88ea23b88d68eb8e227069c022ab9c263648786353830a02241d7700810e6bf9b7a008800a6e2887623c88d606d81d616382ba0c3832a6f29c2600f8ad62a08d4e1b59c1a3cd871a926458f0439afe06d800a6e288768eb9c1a22293b20b6830a6f29cb6709453f2b59c6913eca8a0b28ad62c843f726da6850fcc3ae1d6410b2b981090c6c9962358116287400b7009c0a0028a31042c87e21e8aa29c5400b0029bca093887e21e810a70f8af631c9afe00982f20c6866646d8b8a29d8a7a2a88ab208e9c267118ec63538f3206e85850c6dc0a1a0800a6f2810a70f8c726bf8af6093887e21e88ea23b88d646d8b8a29d8aa22ac8ab67099c463649c1a1e18d4e1d19941042c00a6f2831a0fc9b1e9729c262b282f60429c1e31081023af43f30c684fa0fd8bea) (ReplayFast.packedGroup 6 0x40c50295d40c70319d02741810227aa46697fa4e228981162f7a19e608991219fa26a4848e71114c7b28a0444b2f796ee8aa427b357937d040c0c65f299fa09e810211fa17d09ec44a569827a34e856909ed9a21149955012cae20128279114d80e667991e923444b040847e867844a114864e48f4453040847e112845207d84724358b020618d2e54b80468fb80ae4c89a564c79aa6a6699526a19a0614bc91a7d34473589961e4bda896581a426588445386799f239099c1112c47256941031e38bfe114844a3d9810291ba5869bea6a625186e63d1410315aa17e7409d06887a4160408aea32c89ee25181de3658c86912852e2be4cb308793a12bad65615993dd040e41625881929449bae907a5722ba890e41e92be32c8c8604a8102545871515ae41622a86de55e444b2ff8472112848a85f444b61e847236d844a36d8472887856615a94ca05aa4892ffc78e577953656984522ff961e4c4950e887856671093892ffcbfe543848a110a19d2ffd62634985ee2ff8f4a8ffa5c258859fb92797c9647d0c68f78bce635587b5eb800e5f44453197878d113c4525ad999611397893d1e2823d1821e429d95666086c664e478f89a987a1e390a6668587b1e395a55f6dfe68a757bf4fb801d5c5d9c6677882e68a53a31b78f468a04ddf3778bf25c54ddf6a38bf65f640c7377991e0314d5f35794753d1d48a3d1946d4c4e46e961a6fa57189461b99311435da5e0039ad92c0d83e003987111cd9560039999031e46611c97be031847e710a17e031a19e34e97be4358b5a961a6fa9c788e61348b01435cd3a5ada21e90582fe0b390d5031d3a203195a555ed95655e9939435de568288f5701580bd11cc472011896a4c7932299b995261e86de8a044735ef95a6589961e56085fe8cb90d63d5a17e10e84721a3856a54359f3666845646959c35698456543595321991cd647e49e3774db736d91a54c4d312581587b6959aa61b19a05031c656031a269493d5e6493960d4acd2b255f583b510800e515557b4c4998154bc04625a4ddf377a6fe5f24f7f57486c65844ddf5f2983aa1e8a2264799529baa4e2254987a3df8dde582962a58b861a4e34f7f54b9615377cf7e55e8ddd3dfd5d25638f7e58d4ddf27892ee377a42657c587b57b987a57995ea9098119654c0460878a22a1ea6ea1b789528a0947652486c652e591f2889913a1e86de644a2820119761644ca22a1ea6ea1b789528a0994265786c666258d7278991d55ed2ee17f9579634c1b6887587b45f987a55d85fe566588718b861662c587b185862e626583b5f298231aa97eb27a9ee95f2cbde8aa97435d09ace2f19a595efc65a145a2695eacbc22f39a6954bd52e58e4dc72e98dc513acd2636884e95e9d9b201195b15ddc0464de5763a7e959927dcdba27d90c6478574762898ae33e98b15d0cbc22f39a515cfc2d27e457172fb97bd350ca4291e454735085455c1d7065368bce52357072f08bc65255083420a53a35456ef5bb8bc22f199615bbd9aa2f39959597d93e1b19959596c99a20056535948bf22fb9781594d972300978d576dba6627555f3688dae649497b208893634b89794d3c62a4d85207206920525ecbee1bc8979230c8c24d390a154bd63e58c95ee36a95d54bec692858478f1e392fa5895523353a18d2ffc56a2ff4de72058de5545d1b68b04c731998c71223c02a22355132479c51338cdbe338427731d8275449c02a44947bb27687b9527c6b65d054872a2a4a94f1d03a1e24de31f483da37853ab2dc82e5377d63a579a54a57e45db1e593a9131c64e7c484c50a3c19a0a38541131c4c6193aa02377829a3c284aaa80864e09385d94eec0ce21691b54eac81298153a3195a9a689a536f1819891262c7022625363300a59ea3b535b34e8d914d4c7fe033521f2ef921d4d3e3fe9705317033a8394c4c6c68a0530b17f861656252fb184861654d52cf18492cd4bdc60a18595594bacb2aa028001421cb5625690854b3c666182a50a54852c334ea3d54afcafa15041db063809607652b355c86c655d4afb2438afa8d248979e588954a3cb16994524f1b195cd492c6f2204a53148fe26a19da21d078c822078522b004818a9bb522787ba072143a2051d4c8221d4521f20c8c65318cbbe3184f432a38f593cfc95e02c9215380c83220a99f1176e3761768a7527cc85a27c4da72f38bc66ad4b1334e9c8d24ed3164c4801d187c0ca3d0879d078c0d20784487110861d118caae2b08d9105edb263a8411b11895da046817a1bd983905ec11a05e98d6693862e4b092be34b9a4a97090ca3ff816a463a40e9ac96ee67e9a4505ed5da04692c24af81fa928a45d046c11a05e9a3d118d95212195d905ec222521411b5768462654811a521895687f9a4e690893a691811a521895627f9a4a3688d2697fa302670880e2158b0e05e9a2524ec4628f69951046c462654811a8f69a45046cf3e5bb8462654893a28899c201e8d4a2c68db227a8b76)) (q (ReplayFast.packedGroup 6 0x53e5b435dd94556cfc1ae786534f36e934d6cec62e18a9529689da2666d5b2b28fa841594d652974568753ea99e5a15b236578046566588762199b96c7d5b218e9819621d88656c5b1b505862e4de5b0306b9f4142bcf6a3f7a3c626090ae50a5aff33e81196b7c21e5625a4f69394d56aec21e58c5a8f2ef98d5182c60a18595656a1c21e58a5a8303a885667e5a4f4e3800e5235a4b58b800e6995a474289e7d690c6f242e4d5b9208d5968fc9e204648972478cfa277889568ad01a2bf5a2756d800e659583b60e9379685e82a55f4bfb2778bf967ed9fa20159ff368863e4d859fb20088de2668a1d67cdb3a5e459e356795b63009529670cbe61b7587b2778cfa2479d1913ac91e13a552f54b98795a9c22a5a959bf1de80bd647c48a2f757335cc882a2059931644d7ce54e82224f858d36789a0269488126a0587b8a19e461d1a26d5c5e8865cb4f0f66f97152a8caa23c35823790a2721d2a26d4d4c6ba1af93511ddc0421dd58132e5a9715f2c47e6c957bf0b382d6884573364e881265b4d97365a18e858830a7824cbf32f9fbe78282fa863564f0eb8b822078a95242c90a593571339d8e59014c05201643a30e8a4e520ec83a72a565783aa2160df9fd955ed9fe6045537801837e844552f54ba2721d29e4154bc7361ce9e494bdd2f68a554877689e4e0df9de1477d1de8a253df83f9ff20dfa2614e8c2aa4c7ca3a388531305d8e3d41ed07a82552f77ff837e842523f7ab837e7b34a3321d8a31477e1060df9ff941edf820dfa055369cda604645fb24f85f941be5f23b18c2d417c4ba1734d8b0dda0e9344e3d23888d1236243a34179ece0e89ebd417c3a641b4f4b5d386a13d1c7465904f071708cde1324eef41c85410f1c3c62a54eeb827a08a2229f2d395cb823784e4b73f9cd62229b7d0a5c2965ef4d973659e4a0bfa211365c3060c09e29357c38a8a54cbf32f9da20c19ffd32fc2ee0ba9e4932cc3aea4f4c071018bff3bb835911cc74611c4a972b78c06a6349af094a37672e44531198efe398a941097c1ba7b940c70318452043825d114c25e8678452099aa2e0ae83128a7a0a204480f68a49efe85f85073168505114e19e097a00a044a29203d9efe114871a2a59b2a8a78c5a26b4a9702d80f67bfa292802a19e8aba35a31287d21e3a29e33282ee5c2445309780f67bf81128a4a00a867a6f68a084526caa29e316873626bcea26c99e6e0e7948682844531e38cca2f7425f795845226b82666d38aba0c3a29e097a0a2887a2ae045a29231080fa463848a11b9efe06e83da4f849af1149e56802802626ba2922a5a29e477874a2a280fa7bf803a2baea2a0214a976c8845126bc116114474fa2ba86d114c4521d3a29279589ae099918e2aea5fa867a2928a78c5a7958cca32c49af09982ba2aea19e0c5a0a23baa2ae31283f20eb8a8e3bea17e119474f099918e0ae8aba8679e5603f9efe1d3a29e26ba2ae2a58b7a2198bdd2a5de568a09fe611c49af31e8f0d1d3caba0998c960c58e4a3c3a21e1aaa17e912843226b447300a8a86590a80aa5844538679e567409d0680280260ba84528a4878e8a78c5a1d28a8a472a0a209384721e086b66be8ab62318dca24187061c2903a8dba43e1d3857e04d8cda29d44731e3a29e795a00a00984528a4874a86782ea2a28c5a472a0a29bd84727bfa5de3a8478f2a88e563a84453795a19e80282ea00980fe7bf84528a78a8a11c8ab69bd871a21996423c3878e39b44738028a8a795a19e0ba80267f996423968e6e3a88a8e3fe827ea58a0a279ba2ad114caa23258bda2e58ea1031c0c604380c68678aea114aa2e8a783028874453867a2aa044a292315aa2e8a78cce11c80b68eb84525bd44732dea2821eca8a5112caf61039e31031de562a580c66d3a29e112830a887444b6d3824a795a2aa11281161e086b638f8942393a54d112c11603ea2927bf803a11c40c72a59e56031a19e11282ba0c1a3d28a7444b867824a795a2aa39c8bfe8a78c5229f8cbe1c6905e72c844a1e091ce38f970605d98d27d7444b86780fe7bf8d5e8ab901e105a26a1a8867e1124d5fa5883ba4108ffa39a8f06000822a1194cbf8aaa29e29fa19e3148e727958b7a8a09fe600a91ca8289e6e32f99ca2f39a152ffe19e8aaa3d20c5918e828803e2ffa29231584722d78cb388786aa85f81ba51444732de84728a0802aa3d91252ffc03e887a19e1cc80fe8a09efe1aa802a0eaa17e06e807e5108e6a2f18f021194b0300f8ed20fc4a972a58aeb802a19e0e2a2a92a5e00a7958a960bca21d2a5e2aa802837e8469e562c08aea1c6837e846a4ce8ab8a96009880e03e9efe8d6803a1f480863968e6e2a38fc23fea95a5cc89468288bce8a7831e5c44b032baa4ce8ab82528aa880e30e847246d8b028a086e21b7a57e28f8cba0d896da3a9a54d2c0c4728aba2aa30e87b25b2848a6724aeb045a291251cc36a57478f3fea9628ab456b2f099d111cc74a1cea29e95fa281) (ReplayFast.packedGroup 6 0x18c819e23249cf27389d64c345f318c8a6206785f22918bd638280ce1af8a621aea89a3d28e711b5cd4e87845f31b586ba0338d1a1a693ba2fa902e468848e216819e2988a462f880f62b685f24b5811a4b8915e4a1892a33e8fc61fa863e34f873630345f32758bce17c882a8d94adb46880ce21693ba29186b69f887823888c823a84a7320aa68d17cc19e4a992b645585f272d46d706780ce00686ba005935e4c386d627393663498a724ee8d1a4b78bea1a6a92a18f82229f2912e20a8f3e4ab4a734c3819e382866f4d58a622918bd603386b672c92de8bd88321b1a31221392ad18cc19e4c8934645b426f93880cd067c6be1ae80cea26819e09b9bb9144cb261a1868a885419f067863209b80ce1af8a620068a721ae85120d893162029cb23858416879a2aa7caa2d619b821645345130338a4646c8e22957918e22a8ada06786321448bda495923648b924670990026dca4592f6c45e2c9e1921a0a1752b6c19e18c85122f192364bc92c9144c19e18c826e49790e64c6419f03386be1aea89a09b819e14480fe702419f005801a38e9b8629c93164d4811203386ba1af880a09b8a622918bda2818e7246c8e2246398f6a8c84220cf8d8235c819d28dde1a1d1a1b518cd10a09bc0ce2c9863209b9cc26c3925518cc26e18c9cc2495463328d826e1ae80ce346869a2168a061ad8ada6cb9296730865e47692366bc882a8ad86324534adb28d826e033885a2988a4643f90f620a8dfe2f8912e2f3a31128dc26e4b99cc248b426f4b9826e4a48226455426f09b9342089919109bd19a19986ba0338d1a1a6861209b8ada199919a1ae80ce346869a184826e24993ba2fa8a0628d882a089a7ca4368d2e6cb91411cbc926a1a426f27e86ba0338d1a1a693ba2fa885a28186b60068a56005910e45b9b2e4a5933247b9dfa0ad865e4bf92ca0618df621c86c624690d2829a2b63dd826e1cb919e7965333368933178dc7367985e330e49fd574fe2067f7837a83b4e7374f8e7283883828795dfb47b8d2e4d05ddf13284e5775cd4e470577b77595265de86165d95dd7775860ea775dd7564861255b5dcf38f9dfa13c5be724a9be5504e4261a09511131c4aa138864e1319412118475b24589ce1d64fc7aa38fc5770c34e26e8fd5763c63e1685d7f3da81b288b46cb4fb86c9754c9d6a9e5d1b10e9d1a6fc5d430e38376842a116353a0e974fce720dc838e85554838b4948281283827ed54830de83928554c43310a1be8738c3a8744c435208c4e310a1dd520d4828705bf36fc8c4a315a31d746cc46316a309743c3827aa5d0b6ed85be1b44ff73fd8f6e0e09d85732c35a46c5cb718f94ad5cbcaae8e54f273c994d518dd7ce47c86365cb5c8f20698d22fb9056317531703a931571ac2225244b432d08289714c5221385a8f6bb800e69d54237c49421174c1f617454230a59421230da8e2308879712e08677582f27e4563b58e95e637995f91d6cbbe1d6a86d711cc4e8635c3f33e94ad393c0aa39340a3028a52904ac4f204a84e170ce25287882ce82e5c2b0b09db5589e03e89282f27a64c0f3498cfa303a5c5435d0d65895c2727489ce0465c230a895e1707d90a560800e6365737546973608893c163fcd2e14b573f1ff88021c39e31532d8fe532a0e65cf48a724788a5706cd269d74d6735994e5705c94ea6458ff5329db60af9dd5532de228399fd54e2d4ca63f9389409d622696800e6b54db736d950d3c9c2a25234d573498da233e853a355463740986363c9a691704dbb679b8809703cb8a3075c0b2958a6230891b5700c25609284e1403d006403a3fe3ffa3626bb97526619a21520cc368714827209883270048275238826520498b21389896d9c866331503740da21d634c81a96b565330c9651217c91a21750532049051156c566156522b3c398d117ec9e617e4f17120a3d111cc30611c494729f8945066c19a3c54e8b9fa8e893afde8a3af51cf2209229472c2e247249876d991cd25dc9762615c07370a701700c816528557b2d89579366e99a27c8d1a03a8c1a02ba3aa36684311f6c91a1f65bff08795dd22ecd1aa66871202f47db0618d2e21c89fa1f688b96cec2266ff4f7b3cc8e653aac22a08895b50ffc3fe10a8cc1263c5fe6ce47db061887207b891a1bc8f7a2638eaa1f69d8d3f3cda23f398793f4cfd266957ef71097ed6ffc22a4dd5bf7089958d6f8c22658b5bd37d2a1b6222a1e16f2c4461169649676c916a6a4fdb5daa8ae3f6479f07b879d42dc22a4e547a78e48cee67687a642d479f189879d414c6c627690516ebc6c650f5a0f2469a0d1f1cbce1f150531bc90516eac1ae1eb5ba7214a4c16e8d9ba65898b266a998e65e89f656c5a3f2779a3d6e5c8568b85b8f897a9563bb501b40694e16a1da865355b8b2f08bce5785b7f47a86596dec21e52457f737b8df23688dba34b97f54e6d45237e945527dc1ee27d4d673599399406d3960039495156c1a2406855a6055b535af8046)))) (q (q (q (ReplayFast.packedGroup 6 0x28280a66939a4a11a84821a585ee13a811a69a987a06c889513ac00e2f3960a05b963111ad20e5bd41db97fa3da36c82ba2dd91661b78a0a2f782a62c69a4a07697aa8a542a76b89a626ac86c62f3a275076cbde2c69a4a8a59a3e13a8da5074c82e2f1a2fd062c572355416f2779c3d029c16a072810e029862207640a700581ca025a6b29a58a5202986f6893846a05b869693d820604480f6903801e17b899a272818a04d8db61ff81d22448a5a240826613491a69988a6a2b68cfa0a981192b6d77217996925a2835e5a34a6b5d4969e5bfaa665b84a5b13c8cea97c974e46c4a53005816a072a7ea025899e3ed9405255c372a7946d787386d685d41db005895696481da0448155240c90228f974ea378361240d18e388446324084610b0c3922949e3a0b09dd1294c2f20b1a081252c46238840a7029a45d1e9c7a680d837a85047a70e483827ea46ff1bf82f647946ff7e082de7f640a704380a517cd62617c82f60be9e3d17ce4ea7fb453314c9ffe357a18d14cc5320e18392873453380d838e7f340cf0dc9d95029c2ba1aa86960298e2228f8aba2ab80ce5d381c604285328358382863453314c838281882de4be453383082de814410b85d810a87341c707182ce5ef82d60e3a245071c1c682c830282041c70e3837681541730e0a0cd042c2de81a40cf02982ba3888a3a033808e91740cf02982ba388869628e864a04240a71a580a60ae80ce46c974e28f8a4e05c8b6a0b984060aa86427324173005825290340cf2f780a71bd848e0ae869692780a63888a3a033810ba71a45d033c01612382ba1a5a49e0298e222ab86fe02c8096a82810a28e8aba1988d9a7308a423518ac28eb817209285ee95681123308bea105816a8db801e08191ce2728912033811a07182a614c9abd0a9c7a68d9882a62f41c7581800e6a940cf0a981c603385321798cfa8519c322c698b914ce7da14c992a63298e620aa7c914cc2ba14c98926889a9e403a8d114ce61236e85326748de667a453343490164328ffe661a8d261540cf14c9aee58d9a1a62299220339a9514cd55e58e85e65fc98c664998ee638818663f42a770790d636e97f6431a3de40985e633b8bfa69541c786997be3ba410b00582ba123869692780a63888aae09281fa38e93a292886fd029cdfe0298642064aa32a42835a46c9076324a8a20b9830a0bd830214885326e49d9a4afa9ca25281c629497e5029cdfe02980b20a98a4a296824e4ea40a737f810a17c974e29380a632a82e610182a9029d74e2ea8ba20478cc2104a9b693580a603c410b3248c9e0b9810a04742a700580b20258dfe0448a62062815e0a985f25d38ba260c42a737f8c920b982b20a98a3a2948ec61918019298c0169284a5716b8695291d1f26068bbe60049cf11f91b117cc5f246c4497263849656d497723b8d8d236c8da23e8d8d24edc4a24e82da70a493b78f82c67fb48cb1238bdd1afdb8a1af47eb3de85851f6d1f22f18bc261246bf58b8bc657a46bb6b885e607d99151addcee25d8fe51a6c116964466f094825617b85c618585fe45146331b48a1d188ca66094824a29286132f891b117cc69252044430058252007426fa24a29d067c01690340cf36e87d9006ce225c6401700580ce70e8631005c0ce1ad92967448942005801a43e90fe8e4a89643b401b00580ce74489420889156033915e8e4a896452401703386b64a5912e0068016088a929033c0ce17ca4e209b85f229a819e2918d1e03386be29886ba2f88612214913a46d8c1a3238c821a6926a110a302188866e17a8bce24e977119bc26e4ae912d188c26e1ada1c2873a1b6864873617a92ad184c26e199819e383426f17c861249d826e381910909bc26e17c461319b861217c8e061fa4613184819e18892651fac5f26e980cd184c61219b80ce17c885246d8c1a29a819e2918d1e298923638183622f8a2b285683828ce4613184866f44285f1184c5f206780ce21491b62fa861219b8e06499924649f922e989a412354466f03385f22148a6a0678a4634786b6298a2fa2c9a319184e56a17cc19e03386be17c86321849276499924648d8cfa0d7922e19ba4d63848bea1fa466f17c861249d819e499924633e923629a8a463478a622f48e1e34d925d184c6121a688ca19b493b0679afe4b5466f06785f23878a462988bd219b9c4e17aa2a919bc63206785f24c3893a387866d24ec6121a688cb03386ba346461317c86122d988c9184c8ca18489aa45746132958632232892a27380ce1af8ada46da4d62038a12401a3fe1848632006801624e91860d792b5184c6129714adb29588ca17c819e2fa8e1226a8ada1fac6320678a6a2918d1e03386b68be8bd68c687ea21297f92f5c6b60678a6a2918d1e8be8a622c9c7b22f8a339295c39e2988a563088b251d3c74e4874b2723285f22c98b670068016011a9292c9d1b606785f23878a462988bd22328a6a34780ce295884e2d9a43a0119de62b6ccfa45a48cb) (ReplayFast.packedGroup 5 0x28280a657a901a69b817e2c38d260d4973a358a6ca4248e9a07a98e61c98f529fa41eb0798856964a3da28280a64069a6e0d481da0628b0e459a5fe1b78db207aa22688a8c562dd848285a435300592da15c85625bf86ca61241eb69b88e62388bde89da2e62dd848286da22e0e1856206ca01e612a39e7d841e706281da459a5fe1b78db22828bc620b81e61b182a63e081ea36a8b0e21786f20038bde6e595fd07ac1da0628bc607982a63e086c620b916697f86de8f68db202981ea53983526a688562f7a2e10d4c6c6246882e2f19baa3b241eb2f182a63ea90c21b1882e2f1916697f86de8f68db207a8bde6e59a950a9cf9640041eb459a5fe1b7a3da36c8da22f7a2768bda2e2179885628598ee57e869a9189aae61490c68fa41e700581da062882e2f1a3da36c91660799ac258393062f79abe68f8da207a9a7a215a5928a285e663e986a8fea4866188fd68fa87929b741eb20b86f246a920a618aa325f141e7076818a4598a0a079800e58541e72c3882e2f191662828d2600396123688d027238bea2fc95f26a09531062e5fe8f69166282818a67d811a00395c1062c1da97fa3da45980a6079946267399d26758bc268f816e06285ee63d96c9079c1da97fa3da02989da2f181e64df95ce57495d605b818a17b98f653f41e7282800e00589fe0768bc62768db22f7887297fa3da0299a1a51d929a687929e4a88da2248817e0a998c661a813a058801e5b180363398cf27db982a34ba3ea18e90ba6dd90c643290d26798b2e3c78fd622487921b38fea07a81e638a8e321ac8e262b8835214742a72f1862e17980ca07b8f2289890a25e8864a8ffa69260a41db97fa3da36c8a0a11a81da459a5fe1b789ea8f68db213a9a622049ab22f79ae20a98bce1aea4723b244eb076a5fe36c916628280a691a84ea21c852e68f8cfa1bd880e204a59269a948e5788d2605f89029fe9a4514bca0a4598db213a81da0299aea699962e5368d2605f852d1bdca0a4598db213a81da1bc80a668f8cfa1bd9a6a52395e2368a61a48291f2a8c97b11bdc79642686c62f3a5e513adab61bd8119076cdb207695f636ca3da0769a2e1dc9a91076cdb28f684ea07689ea4598a0a02988569649a4e2409ae26b986ba698962a6ac85e6081991604ea3fa3daa79247c490369285e61bd811a69a95e26378cfa368a3fa98691f11bdc00e582908258c44eb97f8a0a11ada12672800e57241db076916636ca3da97f86de2f782a6)) (q (ReplayFast.packedGroup 4 0x46816e17b86f9079c18a30c8d4a0328e0a0798bc230c82125d041e70799a5a084c22257a41e730c8bde8aa85e607981eba2598da0889575079c11a68fa33206c8d55062c0ca029949a697822257b40cb029916636ca3da97f86de076818a079811a032949a69c8b0e2f79a762f08cfa07a9a3a21582121208352985a30e8a9a2f2878873a0e19e9ea8ba0450d4e2fe8c885328df84da7da421369c8b765c0857289141eb079a3da0329a72459811a07695ee27f818a2c380a652688721bc85aa16997baa8c984d032c9fa0629166079811a2468872076a3da02980ca07a86f208495ea69b94963499f1e1fb42131bc8bee208811a24688720298bc268f8da20d49492579a64a4829846a8c97b507ac11a68d9a322f09a3e0d440cb45981e6046818a076a3da215a59207a8bc268f835257980ca34b98468fe98e2a8c862e07b861e5ed40cb005a3da459811a2f09a3e0d495e64b480ca431909e923a6365ed98462fa847603a829608440cb005a3da459811a2f09a3e0d495e64b48856964891a21c89ea2cba3de03298e29faa3fa04e816261188929a790ba1c7872267e8bea34043533688d2633e853a4f641eb27e818a45981e6046891a21c81da27aa3da) (ReplayFast.packedGroup 3 0x544835113ac48e4cea46219298da3c697ad07ac46a07980ca13a8666708848e3fba5c643190ca8f78ffe07a85e63f383525d541eb55d81ea918811a947955113ac22211ac1e6029948e3fb80a6032948a525a5c6431a3de11a84ea046446b029949697190c68f78b2e032948a349892a754880e079948e11a8bca2ec8da21238cfa3038bfa5bc8d3e2c1838e0e085e61b0802e1cd8cc250794621728e3a40787821f3a9664f49eca034938113ac0a6a25941e50085e6341446b2758fee05b94ae0d4d64604641e735280ca0298c323828bde06281e652597068aa85e6507a896))) (ReplayFast.packedGroup 1 0x1e70058a75007c016007418b06280ca0799a5a0848469079c46a07980ca07a9a525778da234984ea60f856218ea61a)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(2,55399466),(5,195),(6,8601647553539240),(7,42542214),(18,20213067698215),(20,8670640303837831),(34,1035019521879541567527),(35,15828877396617),(40,29035410055),(41,98969),(49,131132),(50,115393),(51,3068227337683486728),(64,5299931857844981254),(66,4259572939498741801),(70,55617612),(72,55390856),(74,64047251),(81,18973426985476),(86,65352339),(91,4477021458573886),(92,3537026254304737840),(94,17624041872548),(98,50655820),(102,6979104057921671),(103,65356953),(106,8740318607605790),(113,8319477592121897),(116,4259575131407424073),(117,12674429056479793),(118,59081328),(120,11759356200902175),(121,16661580728482),(126,49099411),(130,49903267),(131,32126883471),(134,2199420146695682416687),(145,22292118931989),(151,9766225320969),(155,17623369205864),(157,34558303981),(158,8739488599674904),(159,20217631886863),(162,8178672192017032),(163,16929599869575),(165,13356186291874),(169,14679662979750473),(176,8314937515725349),(185,15966584522793),(198,59090609),(202,8601235780072044),(215,7984500742729),(232,6204154116077615),(239,4438380676667757218),(241,1035021001271629860361),(245,2003119425784651268),(250,25010984591),(252,20218437193225),(253,108180),(255,4349789523484171919),(265,32122162831),(272,44901510),(274,32274994855),(275,4331350159161081905),(276,529496370439674709412868),(280,17141942292133),(284,3912690120793609),(286,4295741783590068783),(289,16516072374833),(293,13217510227515),(295,15489711562376),(296,8737284881150504),(305,4494257378034544303),(318,12674084645129765),(321,1894366182268489231),(324,31721576513),(325,15418172948543),(332,16248981244008),(335,3947873821806095),(337,15899748556438),(342,8738942860153369),(343,14320674886286),(346,13759090563144),(355,8354456611933320),(372,33604335274),(374,22962928652814),(380,17623367618601),(382,30254928037),(384,13219151830079),(386,12524022956607),(388,16111005422756),(390,2292234983697578009),(392,90275),(396,8811584487003290),(397,581343885301320571296989209),(411,21910815295),(425,8192407150157),(429,1115633613024706409830972),(431,62970398),(436,17209454072986),(437,4403832714699266096),(447,11429472401449),(459,47270107721),(467,2255783219915954736),(468,11548249968366105),(470,2256100293731461709),(477,1108825954581179288079),(483,17624056815780),(487,21594708401695),(488,62758091),(489,8319477591625789),(490,4638442182970540201),(494,14677735074206793),(497,11689813836338244),(502,32260020790),(506,9332113545646104),(509,8811239142405263),(521,8458425940091416),(526,14519709497369),(528,2021137678232226313),(535,5912705703410438726),(542,2255782325351905339),(543,7497655012712286216),(547,3912966614556169),(549,4477021452531732),(550,293118359199224309131521044),(552,16243344070721),(553,4477021459098168),(555,63292117),(557,4477020381945421),(558,8493685494599832),(560,1173624031004428105787),(561,8354667072948872),(562,62227121),(563,8776878598490248),(566,34425137375),(578,16996028190855),(587,64072388),(588,25682597543),(590,17614509248553),(593,12674016471191592),(594,17144223977637),(597,2254762349513707387441),(603,4476743352096318),(605,17625670332627),(606,2292128880022285849),(609,27970061465),(610,17138985568392),(611,13217526742587),(619,17279518606507),(627,16593115239588),(636,32400839855),(637,2291810296529188383),(652,8777843493670038),(653,2180252824615445107248),(657,8457467897086006),(661,13288004739243),(664,21783454857),(668,2180469699159373683273),(670,2217651986957105928773),(677,1035021001272032513545),(680,32275028713),(690,1024624368480483019780),(698,1803975879486082052),(702,2272956331814239162006),(703,4474338759325807144),(704,2002134881976193540),(708,17625670315673),(717,8495335842613384),(720,8776806517527176),(743,16522931183808),(747,8390129952855210),(749,14317318129744),(767,4006951489216797867),(769,4006951489216796327),(770,1108914338067463811090),(778,17693174759577),(784,4295746327951761968),(792,6633704478092597808),(795,12956179172989481),(796,8738253811253817),(812,10351839843208710),(815,8174890999904297),(821,13483394603208784),(824,33081648827),(829,8531211577286306),(836,34425098405),(848,124653),(854,13483945434841625),(857,17062864404504),(865,17625670340807),(866,11696956534833),(869,15966576605225),(873,32267885140),(877,17072539090984),(881,33752183979),(882,59882181),(886,17143951624361),(887,7895478943669856),(888,2021525393510518287),(890,14940098106510),(896,4330928486095037005),(907,15831159361167),(913,3826100923719241752),(914,8599512944781884),(915,8177645701649031),(916,22831664503370),(917,2021525599668948495),(924,34421694634),(928,151311),(930,29575694484),(935,33604335251),(936,34405962916),(937,27963249287),(938,25802883609),(939,3913001448026236534286),(941,16590437715113),(943,14868414542484),(946,1948551218833166868),(947,4257175713551239177),(955,8668711720930466),(961,17273063298706),(963,15420864127569),(965,31323415205),(969,4476030493246128152),(970,12709263508266024),(976,26745981390345),(977,4759500312589111812),(979,24205521631312),(981,13766487781513),(985,17144351915694),(986,23376050819604),(990,160521),(991,7472847441398302),(995,23532488839),(1005,65631907),(1006,13479879285156878),(1007,62229065),(1012,8742247067607104),(1014,2255783219915169840),(1015,1948551218563944980),(1016,4406377427798072),(1017,1127200186143294134810),(1020,3609645559735943199),(1021,16240652390425),(1024,11688991352199753),(1030,17062863880216),(1033,33344780384),(1036,9023792384680112),(1037,17624996049468),(1041,7050083749372480),(1044,3877714062514761),(1047,17212533995162),(1049,2255783218302982729),(1051,8742592683547822),(1053,23666968632),(1054,8315216447174694),(1055,1173497929596658815510),(1057,17143550546628),(1061,3910212324706831),(1065,4042698122697148992),(1067,1154870055825410654740),(1069,10462028923422),(1070,2292232715553500703),(1077,33344781408),(1079,33319065665),(1082,11972938083379780),(1084,4330716830105901632),(1088,2183901960995908116),(1093,32128198315),(1095,27835850887),(1096,2291987043023354927),(1097,22279761463817),(1098,2183725488440119856),(1100,3699591021080585),(1101,2180467588098120782405),(1102,8493755160693931),(1112,17209721459866),(1117,10252243475017),(1119,33336392780),(1122,10382141768862724),(1129,33330098216),(1130,2291809883942841887),(1131,16246161098813),(1132,31721608356),(1134,17209580414122),(1135,4088821907233353),(1136,2165675695628361225),(1137,6204150064892424),(1138,2021313873752887812),(1140,8493750049907854),(1143,8317828324171836),(1144,13449172698822175),(1148,32260022326),(1149,2292127780511710255),(1150,2996169749554024996),(1151,32407133838),(1153,4060742680068791885),(1154,2292126612278763039),(1156,4006951489753675435),(1158,11561544768040),(1161,6697285059637303),(1162,16522793291857),(1167,5992632336807950),(1170,3665026476184084),(1171,8740319682136606),(1184,32400839343),(1186,8777494651818632),(1187,2038623004407375880),(1196,7472855760794654),(1200,17136699139225),(1203,12530331976255),(1210,2165675696031019017),(1211,4477020377225788),(1213,8319477591625788),(1214,9055672137183280),(1216,17141396463670),(1218,8738523177845311),(1220,51726997),(1221,23530644623),(1223,60641445),(1225,566865534806481813436712090),(1235,4473854447875631),(1238,17143959761079),(1240,2292126543291644975),(1243,6412231034306079),(1250,17072534896664),(1252,8390129546748476),(1254,2374466618997247868952),(1256,12530342776485),(1265,4186954599242474632),(1271,8316591373581372),(1275,93843),(1284,4477021452534334),(1288,16931079417519),(1312,34421691556),(1313,8315216171399176),(1319,27029488793),(1330,9019316205850665),(1348,4477021452532792),(1349,8388202033915022),(1352,4185541234463371824),(1355,8177094318133820),(1357,8385584908786236),(1374,9024338374513288),(1398,4330716842059137082),(1427,271324573371079095591390729),(1428,7261198173396544),(1429,16240656545848),(1430,16384952213134),(1431,4330505725887679040),(1441,6768203829116456),(1446,3842321375841801),(1449,3609646659247558681),(1460,34421691448),(1466,8174892484989063),(1467,32262642240),(1470,20080190573060),(1473,32252156440),(1475,21043877537298),(1476,139017),(1477,8459665052590120),(1480,8460429710954664),(1482,83604),(1483,8742249091666085),(1484,4042487016460687936),(1485,15415751276584),(1487,4330788243759519374),(1488,32271030880),(1489,4475043136369098810),(1490,16034633436815),(1491,31457640107),(1494,52529817),(1496,7472856566104094),(1500,8601228253128764),(1501,13214572380184),(1502,13219149676090),(1513,33336391744),(1522,32408691371),(1526,9023168515707452),(1529,17074966586516),(1530,67224241),(1531,4493479330592093238),(1540,62215845),(1543,13449174320438815),(1544,4186672290884519996),(1545,8670293209736358),(1549,9021514938612273),(1550,8738938843856920),(1552,17074701566105),(1558,24272491813444),(1563,4006951489215751851),(1567,3876132708717076),(1568,1182643179598000991799344),(1569,13219136569407),(1573,8777498014091400),(1587,4620463726890149013),(1588,14539889450458701),(1589,13378805572868668),(1600,26267918588990),(1604,8459665857896494),(1606,14539888233848351),(1607,62218921),(1613,2039433621913493545),(1620,16588422595737),(1647,1097585026360605572928134),(1648,30253617349),(1654,7472856573456960),(1656,7261198172848158),(1659,4510367901828068495),(1660,4474832028526763584),(1662,16385489084046),(1663,2292232096407903775),(1666,13378666515169851),(1667,5851778945544),(1669,7929281268184094),(1673,17068233113664),(1674,4474338759325839929),(1679,55638621),(1680,1173623150364605050399),(1682,16509349191776),(1695,2292126543291641391),(1697,8742237385056321),(1699,17059374219295),(1710,16509615243801),(1713,9058973100593200),(1719,8738522223899673),(1725,17624583206575),(1728,6202627498979849),(1734,3465319269451988504),(1735,6767923464011839),(1736,33336367168),(1738,17074704208584),(1742,12802249228858),(1743,4257599858082329109),(1744,17068239912984),(1748,17068244107304),(1751,12527385520783),(1753,9023792654422704),(1758,8736185764577823),(1759,4349401670623526586),(1763,4438380401112196233),(1768,4330928911189342272),(1769,34423030479),(1771,1848138525760841613336),(1773,53304491),(1778,6767379208241201),(1779,7436158243466800),(1780,2254761083292252940848),(1783,65397473),(1784,16509346824769),(1785,2292092597885238331),(1788,2199422119911302156337),(1789,12798491132474),(1791,15406067647001),(1792,125091),(1793,16174627511962),(1795,16524814699726),(1796,7296794877578894),(1797,7931080219135112),(1798,4477021452529684),(1799,17072543809594),(1801,55624285),(1809,4185540683639322672),(1812,16793235967652),(1816,25819966619),(1817,13766353039497),(1818,8736185770088479),(1827,2292128883922738765),(1828,8599510254410288),(1830,8315758391094823),(1838,65893547),(1842,16242807233700),(1854,109210),(1858,4511355126502218923),(1859,3068227756445943822),(1861,1034912703362023575055),(1862,4295746327935244337),(1871,13079560617016),(1872,8600952557066801),(1884,2143576213353649967630),(1886,2199348791139014054414),(1887,1607784854604248653269017),(1889,19899906073),(1891,2292234983692844564),(1904,2078994457057169060999),(1907,55675540),(1909,1081155840053444877833),(1911,8601641915328658),(1915,1921998196476869644842),(1929,2183901962205182025),(1932,9019315922958896),(1933,2143249838917807275016),(1946,34425133797),(1993,20969114578953),(2120,13449173369910831),(2150,8737285281697817),(2173,4620181697868947631),(2189,28360124552),(2231,65352342),(2266,2291987044768715311),(2276,8602973934139),(2285,16035440316038),(2291,13288405290661),(2323,1921997983236976035849),(2324,13838695605385),(2335,64072357),(2345,16655124866103),(2347,20217633197577),(2352,67224272),(2365,83609),(2366,2143972039881235173510),(2381,4493411031109430934),(2385,2723006172064035399202),(2389,33345077401),(2408,9024342812893353),(2423,31854513807)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x574936254f4b1b1508722018811d225c66637991ea770466b1f58dfa21aa5fe2f9866a18585fe4c2937656392b255f8d2615b8fe119ac7d61868a0a225800e2c6866a4dd4b1b3498a0a186800e21a8be697f86de27a8dfa8cb90c64328b2e3ff8c72406918257496123dfa9f23da8b062c6813a546820616985de6084c738cb90c68f78dba50a8619225c86a96488de2f9a5fe1b7861a37e8666225958a58d95ce583924e178a25a6d8865a34695f9225c7d637e8a0a2258dfa18687d621aa5fe2f986de31c89ea19985e208794ba51d9b621b194a66dfa25931cc21e50c466b15b8a0a003958e19a951268548af26791b919acd26356a5c5186c7d61864613292824a2998611186c8ae0468dfa19a95e657a938217a861919ac8ae0468dfa19a86162829412225c21e406466b37e9b79168c5a2225866a7064aff4719d99156da2a31c855a2bf4f1b0028f1a0dc83827214f1b717837673c455b1569455355cd567834f0b01c801d38ace2a41d4eef5958eee7e6839283d4eef0de83827fa4dc71708dc53bac64e90c4ec73b19b926ec838e6e74ec73b183860e49c853b1dcf20e29c5d3a6d1ae0029cf20df9b9d38acafe31c9a2a38a4e337959ea63739ea138ac55a4e64deb2668de9389cc822894df70d48ce136ccdb25f74d3f34f87f9379ca022148d9a27a9bb607788ea44e4ddb21499f936cd54200390dd366c85230680ea67e46ff366a1c10b0e8b21bf8db20b082e20c29f7d36cc2c2a2c9d9e0b79d91363cdb23768d8e7664ddb0e2838e7684db37869db20e19e4d366c3927f24d8f0e49e09358c852324a4c1357c3868064d570e19da5354c38680542931c38b3a0a44d3f237a591226caba2264d37592939e08794ed090cb86030824134cc0620074d0f4fb82b5341c4ea175428b2ce8289340dd3a74d89c533cdb0a6c189c533bdc6e6204ceb71e9c7e2714c4323898251fbcae61fb4c0f3038c4a315a335303e31230fa315070c71a02f405b02f81c20164bfb20a881656f4bdb20a88165194bd720b99392f4c13e43c99592f2c13e08881d902ec0ba6554b6b5668bc656a4b674e1822a5814b53556822a4dc4b276ce95812b6c9aa61c4a7b15fa589258c0b2258884e1c0949e1df4a2304d801d19ec9d6349a3a619ea551285ca22285a1aa0dca11d285c38e2854a23898a0fe0dda181248cc427468c526fc49033308cc62d68e11226caae33046b70cb811d18eca861d191c90a6e1f6a1141db537863607694524e3822604f41db536948e07691f24e3aa324f8863e0a6942e07b8f210a6c1da0a691f1076c1da28286663c9970652389d6368911218e882620a9472256938e92390c68f788aa33b8dd2485942e339809e1bd801e12d84e518ec1da28286663c9938e34b89d6368863a42f891622a94b50a6d38e2888dc222691121ad8352240829aa80490312a81f624886429d946b722684aa13984e2633890238586b65144a2307d8922190a429248d45208984c5226c89a51481da2828f25226ce42535463728284c7076813e18d8952226a5fe964880e21586b666b995a64f99aa65c87961bc8da256a920a5e399aa368995a27896ee3948f923e7a3fe42ca48e33b8dd247c98aa3398d3a13146b7254a592215880e24894de536948e5288da22788bde17a97061ad49236ae821e58b89529648da2215880e57d95e22f389e250a87963e8489b04f81da93d8ad9069c8121b189da21c9a0e8d78f923e6a7fa8f181a63da4637076813e18d9a4a6b84637383889a18d804658c489b66998426a1463718d8046610938d18dcd26288804618d95ca56a95e215b927118de87a58241db076813d18bccfa22642a3190a43104fc63653182a247c8b265869ad218b864238ea4625f38bde5d0863e88881ba04f462f2c982a247c990618baa325f3462f6b4961a18b81ee6b38f2269446370298b250a8cb2602994c66b38b521799906a259aa224897422f79a3e694961a13d86660a89aca6b48e3a368a48e18d90c62cba3de3748ce629e86c243a9dcd29ecb266a880a65318dda6808a7a75f4b535d0961a6949ace6b493ea6354b276659ace17a8e160314ae32b880a656a4ae319991723858adb067984129dc6ba364436f0028a760dc836e6e74a77717837a6e44a6b50c85e65384a5b12a84e1294e216353a295285c38283249af28589ae8734a170dc838e85046d71b58a160e09772548a161285e0de8308d4e83549ff0e09dd9272d5e20889a5126bc3828354903190a4328f3a34d22ec2024cf48938a29ffa0e2a189208d28222e47ef2e881e5005c016a9244c700584c51dcc01650840ef00580ed1c8c0166e3471f00599510a5c0160a546f7005a4851b3c01626b46cb0058eed1aec01634c46b3005a5b51a6c0169a7461f005a451172c01690245ab0059325169c016a09453b005a66914bc01641c451f0058b5113ac0163c2446b005a54d0efc0160ef41570058155057c01605743530058d0d084c0168db41eb005a379) (ReplayFast.packedGroup 6 0x7399cfe35386620d285960c99b121d1969a5b7830e6f6432772a9b4e739859623b88d61368d920c984a1165c30a16546630fa800a0e09caa6d39ce635388761848f3673598c61d185970439b110cac8ee2359b4e36483ea0028876728832a73c9d4a165992217a97460749d5506dc3ea0029b4e21d86123cd869288d869e7489cbe6e09ca274d9b321d181b61988596506469f0e086611a4c79a13943eb0928d0a0d983ea28f9bc63b246636d388761848f3623b88f272a8e4a7359c9e7398ac21e69bbe88d9b1220e85426f6874613f93f5173c9b626c85d617383e60d84613184861f21d8e3d184c24a23a88d618480fe0448eca9cf8785184c8ea235877e174ea2e1de45934efa19a36d45272a19d15148ca662f845171e09afa231870a11a44b30589315033cafe0e180ce766405f0178bdd107c6960a5869d017e49e0a584b2029933a9278d420fb8c9e37f8c7632482961459c02017a47e0998ad214880f60cf80621078d0e1be4523474811e4fb816271997e610c8521145cab23508bde1459cc297345172ac8be22e58a662f7851697c89ee14982960a88c92327826614ac20607c86b247486fa0cf45279278bdd145dcc22f742c3a41811266f42a30b085160fb82a1148c4b619845170b0851637f8c7201742a30a582c223f805e0a88ab22f88b922e391610dbcbe227b857d0a8c9be26882960b085163278bb63248dfe381805e33988fe2ec861235082a2062836e20a881607f846aa068e8a14b87ca4ce84de149852242282e65b3436f0b0805e1458dfe3818ce62ec818a40990d62788fee52b42a3029836e14a9ad66b6961e2788da237490a23cea3fe8fa98720a8990a1e7aa325f4452b20a881626f81f211aa81a679894218793c50dbda5671a95e5017c29613c81fe08080ca029836e23f82c21a585163278dfe32483ee3508a7a7009cfa1bd84e2149852a0478782259805d14ac09e2598051149c52a351405f0178066243852635145172f782c346c829710e869211d81d212380a612080ca0a588ca3bb8dc6043811603e8e2a16782c237180fa167821604585d227289ba370870e3098d5a24b83de54e42c30298516a528a0e14582162728df616482c218a83de56395761d395850b0d53e17995250a5c48e2f78296032848212381d211d8692043811603ea4ce0d88a3e29382c22db8d820d6825207da7663049cfaa644c1312d90390b0e3826ed973e0d680a607da7660b08c12458a57a2729d45304c6ea1e0922a3948f5e27281ba39142c30b084aaa9342971a48295272c6be5c182225d0470f1ff88021c38c8e308492f371859e35682160f7a9d9164d63e1799591074c48e074456b7749dc60e09db90f3de92792838277c41d31208f2211d86928eb80a60328f160998e222b0892e8eb843a04381161e083ce074856a5c58c123db84ce17185925a2968e29c969115ac56a3c9807a3d7882a2724f272f295c915ac25a3c9856a3db84ce171859208895713c9c83601e9da9074e3ae1e0974204f8f6e13385c6164969663081d263643cf07697060f3948a51b93b6074cb1607443cf70983ce20d9936391ce468b843cf51e93ce518946a20c8fda8b283ce84d4f2311d848263a44a372a84a273f401b0d98a3e29780193c7e0260e4a2fd3c2dcba2714ecb23c88ea2208f093a5c8de2398071394e20e88f83927f84dc72c693dd167c59e48f83923714e2b4778e2a0e083927e94e2b84d837a80a4df752182f28004def765838276c4dc7743859d367e296793830a8854d5b853a2a20dea04134cc1ba7934d1b412a61515acbc615a4bff6ed8bfd337c7a64bd4c73350908d304cbc24864b2f0e19fa12c6cb1a0e0837a8034b1b7e88392847436b0da9cc92aecf963944a773daa5e24004a6f29b8df5069c93606949cf7008a75244c5c274245070b5850518ec02a18e41030b78101225c8123b247ef3378dc51bec24e34c466f09487ed19ac25633681e5186c24a9bd9afa25082662f78eb61c288f627b8aba2f88b9221d8b8e08489c50a5c0ca1be4293093829506fcc120a441839198dfa19a861a282886a1f5a5fe96488de060825219b8fb61848d9e26e847ea268b2e45e821e446418327a866a21aa59223581f60818a021bd88960609212077847e859418327a866a07d866608186f6225886a96481821b485d60d3a84e13389cd060c9ea19a81f608186f6058813a21aa59224487d61998dfa1868c322828d9e3708b1a11f8eea4c58ea61568e2a047a166a5c8076a7f85ee2fa851237b8bce432901a3a5821e06f81825594b1b36789ea19a81f637e82061bd889621aa59223988de2f9a5fe1b787d61868a0a2c6848a32880fa043807235685ee2cb8f1e31ca20e83c838288f4c7331c8d1a087881251d4f1f469868215994ba51d9b625294d5b199a4324b3855a4e89d3d2c6cb1a16ca1652c6c9ea07d8206058a59223988e219985c62c6865d346c21e5294c73573881257e4b2f003a60e431a3de50a95fe)) (q (ReplayFast.packedGroup 6 0x30803a05b818601241ef0ae830a8f4a1cd061c0c23968e663b98e761cf824203580da08d81ee1668bee52689d23f9404b00e85ee8778c66415a9363e9842281a82da0008e5a2a38e7609c8f5a01280da142879a911949905bc39e0f48c268774083135829601780a61a585ee03291b22de816e27f8186295a0da786a1b6076802a0f1946251b883273480fe21b9ede1f380c200e80823968e7603683d20d28c66506a46251f93f634b90590f1d1b22dea1b600aa0da1d1873a8739cd28f4831603f886e0aea06a7b787ce00f80c20f083c5061c29646c8b7a029896e0dc9c3683d9c2e77d897e0bf802a076844628487461ce87261d0a142734a3d20c580fe21ba05a7b487ce00f807e3968a8e39d827232c80de061850a31790622344a1302985ee1998a1127fc29602985ee1998c468649e4e06e82fe076844627f8a13000946e4f38e6638e8f3251f941a161946227488326f949ff46c8b7a89d802a84387461cea296734a3d20c580fe21ba0967bd87ce00f80c20f1c07e5c480d905bc4d60a5869617b80ca01783c605b897e0dc8d32311497f83d81ba77d496f89d89270dca12905bcdfe135829601780a61a585ee032938a062816e2038caa216892651d94e2529a8ce1e58aba4024927274892a1b58a12339900a3e5a3de1f0a676374896e53a416f232811e734882a2f6947e51d947a039816e11a94690f1cdfe30c829646c8b7a0298a5685da0da786a1b64e2818a27489268739ac68f48c820c59cd20aea1de81a88162e183c5249c30a1d192ea353947e52b9479135c29601780a61a585ee03291b22328c522728dfe1358c4e27f938a14a818a2f3947a27494e24e594ea249882a1cb9be63498cd6401a7d642f885a918897e52a98f29fe418b029818a524452b219852a2d7a3d114ac78238f8ac6372a3ae05d8529313c29601780a61a591b2232838e0dd8c4677881ba0bf8c4e1c68866000a1063978f62449a10238fa3ae11a89422d78e4d313cb7a84085268428caa841873a1ec9461149d1321d18bce51e44d702982962728dfe46c8666a8b80f61359c66149838e0dd9ece842853e81545270a5852631344d70a591b2a8b80a602d8e2230891a628e8ac2135a76240945270448cd603d91b2a8b80a62de9c6634285260e0a0ce1ec818a6734527831a0628619eda86382de1494d0b3428d0f86187368634d0b0e089ae1cda0cd335e0d20e0a189314c0ca0298c3227249ff0a58c4e06e89fe7824c4f0a58c460e0a0c116fc38e0e09f31132c5be1324c478858d8a4be4c2346c8e228f48ac21b54c130dc9df5295de1a06ea175294df3e0dc9f49268c9a23159c45268e286314a189255e1928a59ef6141a0951d6e1928a58c468a846d71b585be750895629444cb5dc84ca87845bf5dc838e0dca151135c29613585be0e092fa8638d960b7a062a71864a02345bf8318dce83744d70e38376842830283a44cb0e0a0dd0dac5aea1797e50a8cc4e316a19104cc36a13582960da8cda0a8805e0ec8ec604c820627a89ee1a582960da8ce65d385ae24c911697c8d7637f8d7a0b983363af9716272892288e811275893ae4f093b64eca5821d64133268813216f81dea8484c90dac05e0a591b2295829646c836a0d98a5ea8497192f5d0b65884baf1c5a8e66604b6f2f395dd2d9c992330468f20c8bd50e6c39a3bc868d2c9c03e1d1802a18e80861118f42396496700f8ed292b47f72c9956d1c5cb6656840672d78b3a259890e01987151eacb621ea47171fd87152bfe1e678ca19d299c1aa5669596568835e5694a0f25a8046543936a6d449b73688bbe7234997105901d18ad3ca505862a517498f076813e2f2822a56a454b14b854924bd73223fc0ba56648f31e58bee206904e911485f400a3ca21745f75de849617d898e36c48eb01b806a94d93d5232c24a09491b1224d4d2271483b95585cb05aa2de5ca85c91f2c312a71479f076944620694411bfc8921bf838e0e1a02903bc0ee925801d1e6ccd637c477735685960e083927ec474f5218dee0e4837a77d469f6c799b91a4dd026f0839275545cf173a00919ee01289a83928b5466317785ea48845d783e837a7fb45cf7bfa29e1dda0a1165d536356456b2668bad0b2ccde16582fa0b28569165c59617382e237b9da1173df760e091fa0be82ca77145977e3a0360b89db1128d0360fd838285243f75b483eb8ce8d4e8c9432b7eea4da81741d32e88b8a46c41b75048cfa19c8679048c04e007407307ba1220348fb9002c9b6265820613384a204884da0749d0201c832a0fa8382002412304384a206d812216583f613684ce01c832a0fa800a0e085ce32d9d01173c87626588d6287811a2f394be6aa822a66345970fd84a206d887613684ce01c8da60ca41b706d84a3647826506dc1b613383f506dc1b601cc24a26d89b222088ea23c85d61738d0a28f801e6f180fa01c43273539cc506ddb4e21d86123cd88ee23583ea00281b61368d920ca838272a9cd6) (ReplayFast.packedGroup 6 0x191c48a0439b4e93c42c366c999a25a926205a801665799422f3872e20a86c6616405b04388ca044aa2e1bf91b2191a466a11806640c8cc694b84166bda8820168afe19f82c22d297326c842c394b81f61058cf61b3905d016c1120438646331aa2e46ca8460ec8ec62328b56968801a2d18d7e35b8cf6067805a0b046471918d7600646470128e12320aa2e04383b246c8ec604480f637e89ea1f5a5fe2f999fa077932e16d836648484360c88f5516dcba6166e5f222e84f114ac0f60438112a8b852a46ca4c204f97428aa859a40784161a8a88219c95a60859f29166cc0e2bf452b0128e16043aa2e14a88ca044a59697f8b7604a86b114ac04a35d8e1e97f8d19149c04a385451b3fc9595142c46a0598519135cdfe37e84d649b819e75744d737e84d64ca9622087819e53344d737e82262f5918206744bb6a3963d11ec1f60d644431fe8712110429b81383928cd40672168299006cb322d18b5a700a3d213c801a35c8cae0ec91b23b186ce07f820222e80662ea8a6e079401b2368b5a8f484f211e91b23b1801a07f82022968065006cb5a8f4847a46c8b322d186ce3b188da13c9c0200684e212e81e62ea88b911ecb5a8f484f2236812a11f847a13894826ed835a3c1820222e891225d447b11f8a5a118c35a52043c75d890a60889baea3943c37a8a2f68c9863a82f436b238a6c10d2e28e0e4a02d0c9de923d78c3a7a542c333684dd0add36e58f42439139da908fc64e4b0423748085e649b421b0868236797414b086814a08de2b61d1a2c5086c21a796874a8ae421b1ce9e35062c7be1f0879665a86c664c41330128e11041c21656a40678ea8f09012c066012829601781065d38a3e2e98baa3888131041c2961a54067019804a0a5805e1a5818aa8b8106191841603280a602d821a0448cc22f2813e5789586572a39258b421b0448921041c04a407804a0a58696019818a08d84da08f85b61349bb601788ca086804ea59801e041813624187f9086c2961a58066062831208d823e01285b613680662b0aa2e01782965d38a5e73e986a3478dfe02981122728922086991108fc35a012423701282360d6421b11e821908dc04a01982961a5805e23285ae13981ef05886b1062c04a0a58696017974e2ea8ba604c418735d84e105bcb6604740670a5805e019804a1a5974e2e98baa0a581333b183b204c80a322e84dd020c0820ba8ecd020e1760bc9fd1019c0820a58696012974e28f8e220cf8066104811e32a86461928b062e88baa02980ca17b805e2328e0a2728b6222a886e20286ee1c486f63db81da028816e50994be53094b217988c105bc8729eb885e4fd947a51f90ba4df40a304694964e093fa52688729eb90b9019c2961a5804a0d680825d38a3e388833e032805e0288dfe32a811e1a5974e29786422938d460cf8b5e16b85b60ae8ba22ea8ba62df8a3e02988caa25836a08086f61baa5f26d7803605b80660619d2a6fa9d226cc9ca272f873a13f81ba4fd418706281c608d838e72a8186737418b7248cf233b9c726f3873a60b416f05b818a0e39c9671d9c6e373aa1d062dce27369b1672b81871ec81ba062416f6fb9d267539c8a7299d4608f8cb22b786ae2a6a545028c2961a5804a0d685ae020974e28f8e220cf80ca01788ca3828d762d884e60288eca047820221b8a062ff40a303280a60a588ca03f820205889ca1a6922a74b9d2a2ff40839cf804a0a586961019bb624c974e0d6a38229785b602086d2080836a35e84e5020c04a0a58696101835a190974e2938a5e24c808223b88fa3518bfe35a8202139408301282961a59e6e101835a1908eba5d38a4e0ad98ea028808201b9c1201a8a3e16d82ba297a3826ed89320179cfa0328e3e1e1886e30c8dfe5f98d1e080816e3018186722a38633a8cf207b9c59061c1860908d026cd9d2611c9d45090c38e72b9cda6c59cea07bc1ba14941876d6838e6db416f494816e07181ee08d81866da838e6d542376cc838e6c441ef74d838e73941c7748838e735418747084720c9416f71e9c568e18cf27759b49020c296047404b032829601791b2232866602984d6012aa2e03d8112734808205b80b60278e22308801e28e93ee46982b2042c1c6042416f46caa2e2de9c6625589ae061a0da7b7a06a86d810a2a1873605b99c674540830a5811273480f646caa2e029866637f8082719922a25587ce26b8186042816d061c3723169ed214fa05905be0da7b7a06a03083c20108ad60368e828e64083a8b80b6027895a388a3ae11882c1012c4d60a5805e1a591b22328666020871a14a804a311a19279381ba0bf80023998f3205b80ca382404b0a5805e23291b2020852a1c684d6032804a0dca0f677d897e0bf80023998f321998e0a05bcd4a161404b0a5805e23291b2020852a1c684d602986960328666295a17678681da07b8002399873e08d804a20c88264eba55e1db404b1c6829646c81ee00080a6076a0da720866673480fe2139ede))) (q (q (ReplayFast.packedGroup 6 0xea80420008e5a39d824646c81d24078416898821603787ce307424701b9ef6010a1920ea8e5a2a382723998f323978f6201d826a000a3d2885851206e84fe09f858687e9f5a35284d275a82468a942cf2a9866909fcaae0b4806e7bd83aa010800213684ce8a9a1fa13f82723b58eda3b7a3c23cc8e6a5c3857a0018d4aa2a964108ce29608c91b209f8112793a1928a582d609a8b2689d833e8eb427f864806e7bd800209f423308ca29509fe28a8aa8506316816e1314233864823219f84f908cc06e7bd827e3b6873e000901e8aa8416012a26208582322828e1501bc0fe01b42a333e89de375406f01b82a297f99c10a8e2aa012800238680fa8aa804a8a280020a882ce144868e0fc42cf04f816e64f882a65642a301b80fa8aa804a8a2a19223280020a8a296316813e05b83350a8e2aa012a192232a8be2d89e4e885851252781ba0bf93a501bc0fa8aa804a8a2a19201b8c4a0a8a2a28a5839a0f4840e2d88426885851282582ce5aa88325ad440f0e6a2aa012800238643d30e6a28a03e806e89da2aa00083d10fcd04665543d301288ca48a80e611a851241190a50e6e28a03e806e0a8a2968648c4a8a8800297fa5965cb899246c406f03ea2aa8a288ca000806e97f804a04f816e3f483372f48962263416f089822a2b881d901be27603ea2aa012a28a232800201b813e2638ae2089995a597975e380406f000863501ac1ba88540030e6a19203e833605b806e0e6a19211fa97a8a882ae293806a0fc80028ed8782793a2768a2873a7bd91fe1f4979e0f48362843439b0fc9e4e01aa276000a28a1ce806e00a833605b843a1299ef616da9be12b8cc6103839916dde4e00e843a89da28a1ce802a30ca2961e08cc20c1a97a590839e108840e396a26284396e639d80c221b861603544af00e8c32320a9be8a8839e1f485b65908e5a39b8e6a39d8fc23c080de20f822611944a710e80020cd816e1098cc25d2839b8f491b1000c06a89d83f2793816e21a8866129a2aa8a58cb632287462a1a1928a883065b5a9624108e6a01296a6000406f01aa2760fc9e4e0cd80627bd806e129a2aa8a58cb632288d2864406f0cd80620fc811e0fc9e4e01aa2768a2873a0cd80627bd806e05b843a123847e8aa8cae323a2961e0a2a240887d25b3979e64c82fa0c283de0e6406b0fc9e4e05b863a8a5806a8eb80fa045a0027bda28a00982fa2a2803a1d28ae9057c6e228fa8960d9406b0fc9e4e18ea29686483060cd816e73d84ae01b806a05788a2800885e46c48a32de8e3e0da8f2d057e2160fc9e4e0cd824e05b880e21986de8aa804a057aa166e644af12ba9ea0ac8cc228e88661b844af093a3ae007812a8dc84ae137463b0fc9e4e0cd816e2bba57e2d5a2aa32ba19288582fe18e8e2e01288a26d4463b0fc84a68aa8cae04745b70bfa2150fcc10e04483f20168cc10fce1920cd805605ba97aa7a8422103a26246c811219faa2e8a58cce3ba804a5a183d70c0a2150cdc16e30ca0960cd9e4e0fca276a2fa2960f5a1920448cc203d9ef614fa3ae19f91b213ec99689843d70f5a0950fce0960cd9e4e0fc810e8a58336793a19213e80f67bd44fb0b58a862b583367938c3209f8ee23fe8b221cd840b044a2890fce0960cd805a79343d70cd810e79343370cd82d20b182e2864a0026d3a2950cdc3f20cd871a102a2762dea00295fa2961d28a8a8a2a2aa322a2a203f83d67bd440b30c863a1cea296129a2890fcc02a009802289da0024c49f590cdc03e30c808639b8ffa0cda29613e91ca259a0022a0a2a61349c990cde2aa3208cae8a88b02864416f12283f205ba2962d78b4e1b8a276129a28a0cd9e4e1cea00200c8b5a46ca19223282ba73c9cf604789928a88b02825840a018a9026ed846a16d433705b805a8a5416f12283f22c1816e0448cc246c9e6e0cd416f2c1816e7bd848a0fc91b2800a1922329e4e0ce885e79b88668a8847289d86e2a088a3e11a82860d8416f12283f246c80f603f816d129ccaa8aa43f3122a19230c83f28a584a679380f60c49ef6825851214f44a70fca29630c88da89d863a129a095236c3f212288ca38f8b7a21989423938469129c3f28a5848a86484a603fa2aa7bd8c8a23444a700a83f28a58746236848a86482ba30c8cc279ba10e21b9ef61be93ee129486f0e9886d236c48a14443f3122a1920ae8b5ea8b831695f9e4e825a27600f802a8aa8c8232aa2a28a283f21ce8ed1234c4728a8486f119a926590485f009a28a30ca296330874a2a291ca79ba095022c2ce14080891f2c7ca0c4931d202ce723a887d72e2a9711aac04a1aa479b08795f51dbcc9e31e8c9604487438a0a19e7bfa29e8ab847279547277f083722cb44876c9834d10fc4866f2978e10f96b918cc1fe18c471303e810e3a5437b80ca2920dea13d1b4e11a7bfa2ae54b83d21f4979d1abc99204746a303d965a08146973848ea10b0ca6601182c266246674079481192c02a449a8f2a5044531a28451) (ReplayFast.packedGroup 6 0x6c980fa31f848a3288be22e488020de86d201285f20de85d61a0a92d032ca4a14840a701297d620e93e5028c04a757405f26789c2081404b1aa848e03286aa0288476120804a01780a6344810e04580fa5209d5a19986920319bb68e0829a5cf88ba04089ca7dca3127a881ae20940a30ed847609f805e012841e03694821a49bb616e85ae02840db04380ca09f841e1908476120804a01780a63c593a212698ea091859227280d905ec17a08c42d700c82310afca3e5c842332bf82320afa00908cc2323f2429736581d226b830a09b42471b5829640d83f65b4824635384a10b4c51e2d086ba29b42bf0e2800109fc05e1aa848e1aa82be09f82965b482d604382d10b5c6aa6d3829601d81ba031a45e120849a34497060fa8a690b4c0c677f83827a842bf09f86aa0a5948109fc6aa11d835909ac26a0009f3a0dd9f4509ce0ea0dda16109bc26e3049e1909bc3820e39dd909ac5be29442470e0a159074c1d20e0837285d42330e39e31074e0c20e3a0f5040cdde04f40df17b85c618040331e38032040817a0e78ea205382520178c3291981d233280de2648c1a047823a0b98232a4b423b07e8a6108cd73628385ea35285cd074c78e00c8c7a044822e03f94ca1db81d286e9fd67b8a06e425a1e9037c0de8a440333a88b967728ea29779e6e332811208b80321d0422f219a6f500ccea279b8cca044a5de0748ea279b8c322eca1baa739fd687a8a9e00c81122b39e220be8746a0c41033a8814e2e5825205e81020a18be22ac86f613b84b600741d30e1a02276da03e81384727ae41030538b96094810202686b22f886f612d81072ac84ed040c58e2f840df60da1c9036dea28c982e282f40d7030873a77f837278840c386e837284b408f872837284f408b6c9817a0de8c9a09b874a1cd9e7901be88e86382be7ff406b0128e0d010c83a07640070eb86760224003010810e0309b4e36780420439e4e0309b4e8a58002001802200a9f5a89d84da1338ac6885a2a687e9bbe01a8d4e302a095000c042045a28a0439e4e0309b4e8a5874a023806e7bd803a00080863968a8e035a3ae12487820e796da3d693920fea095035c06e7bd80420439e4e00e81168a280c26d3a2961d280863968a8e0c3a21682589662b5810213fa39a898a1fa84385ae8ec40c30308042885810e793a002009806e7bd803a0bca9423978ec23968a8e5be823a8a58a2e0c7a096a56a39a8a8a4ce84340c30378042885810e793a00200981168a2806e7bd803a0bca9423968e760e7810684380c203680d61f482168a884028984107010a2160439e4e800802601b9ef600e82f2a508e5a2a3a4ce0f8a2a2a56a095037c08e0108002124408f01082968aa404304180de0108332041808e8a8a19208b81d1010c1060ae80de010a095037c6aa08c80de01b9ef6864808e8a883ba00085125e3423301b9ef608c9e4e04180de864808e8a883ba73c9cf61d6a2aa0c591b2885804a14481ba4f2a6966eda38222e4233041808e0c8875a074422f3128409041c0de86480028aa804a10f40df037a00202381061d6a2a28648c4a8a2873289d8a9e0449e4e0ba806e7bd803a800802688581baa8a807d041c0de041a0020749e4e009806e7bd803a0aea192023a2a20ee822d074c08e8a8806e7bd800202b8112076a28a8aa87d2012898e67e879a65c4107037a002023a2a2864806e7bd8002041a2960bb81d28a287d25c28eb220188025b688de26696f620a8a1e04f41d3800a1920bb808e8a8806e7bd83ba0448231041c0de800806e7bda192023a2a20ee81060748233793803a009822f114a215074c0028aa804a5ae816e14a410703791b2800a19201b9ef600082be8258406898a2aa0128105037e192037a09601082ba0b5a3d28a5404301b9ef6010a192023a2a2a568ede39a81d2312875a8f4a28a0cba216793873289d802aa5041d301b9ef6023a2a2a568a8e3bea1920ee851211940df864a73e8a583d6023a73e1d6a29601b9ef6864a2a203781d279384722dea275074c00204483128a296da8eb873689d40df023a73e1d6a2968a8a19201b9ef60008eb2037a3ae5c2a2761f484728a2811279340df1c6808e1d6a29601b9ef6864a2a20ee800202d8282793a21647c80de15585627c98465037d2ea2ca85523ca408f037a096074a73e8a581d2037a0962bda19201b9ef6000822e044808e8a2a2aa1088c5a012a262041c67e041422f037a09679b806e7bda10e030a1920e99e4e00e8232108a26219f82160358e7e1cfa21606e822d08ce1920748002037a09679ba10e793806e0478c260c1806e7bd803a03083a61f3884e0368b7a39ea276398802a3d141d3037a096000844a46c40df08ca19203782d20af9e4ea8ba001037c232864806e7bd80020379e4ea8b91b24078112105a28a8aaa262012867e08595aa53e80b6565883614a40df08c806e7bd804201d811e1cca27600a80de01a807d037c23201b8076047873289d8ae67bda192)) (q (ReplayFast.packedGroup 6 0x3238a25103c3f60fc88523308c1a97d835a0128a0a17d865a28543f70fda8522ab885297d91fe2dc848a1ad43f72148e2621480e628788de1fe89be09283350fccd62214a4c231d8ca20fca3e2214a6f60fd80cea5c8b9234f43f73669b250fcc8520fc8c7603d99f90fcc85203d8a2a37a8a2508dc04a19882350fac74e38a874a3374353012848a26989b20d483ea3848ccd0facb3a1b383e10d4c48a2328b5a3308b9a2738d160d486e62bc8eb50f8c04a3848e710f5c9c60a7c04a0a743d302c80910edc5ea00043ab225987e30d9249033c0ce0e9c782024439b09283e10dbc04aa658656285427b9ae8091036d7da327952d024c04a09e80da0e6809220e947e087836d0e6c0da089836d0decbde17a83790dbd5d609ec04a036836e0f4839a28289ea2e7827a254a506131831b2f085ea0c6800109ec04a0db839a0f48e0e0e980da08795ce0e6a87a09e43a7012883a036947626a83a509ec27a07d839a27a820604e836e03689aa16895c10e6c0da0ed83f20fa436f4aa80da0db80920ed9a1a06783f50dbc04a0f5427b0db83aa282827a68695d200399d109ec04a0ea8a0a20e836e09e83d2383a87a036840e573957256ea87e570436f01283d20ea89ea2e7841e254836e036889e0e6436f012883a0368042506946217892ee215836d0e6c21e0e6441f01283aa0f5c83a036947a08795d10eac0920f580da10785e20ea80da0ed841e17280da68685e2631441f0f480da0ed809210785ca6849a1a63185fe23099cd107c0da02483d208a947a0ea81da17f88c251843d710795d10f4c3d217283d50f4c0da06080920ed83d10f5c0da06083d5107c22603640430128182010440f08780d9102cd3a1938771036c04a03699420119595036c40a17280d9102c04a27a959664b840a0db8796103994a965a38a651880e64f991a278a6cd103c04a20e943e64b95960509941102c04a5658856965804665044071798001100e81a13a43b702482260ed95d10f5c3d602443f708a94790fcc09217283d708983d50fac0920f4c2265734093012993a57180921728e42681439b0e695ce0db83d25719bde57595ba57285ea4bb43d30e695ce17283d50e6c39a57189d60f495c233e83ea553855634a97c22fe95b90fac39a571822a4df91520f8d3ee05a8a6207243d30e695c60f483d708a937d0f4d1525d743b745481b6570822a5d7937d0ead8c208a94190e6c39a0db83a615b95c257581822298bee57243a7012883a4df439b012893e2798d4a9488182575437b2f380010dbc04a0db99de20e946664c821e56f436f56f804a08999310cbcc9232582f90cae18a782873a861432301ba0620bb9f810c6cc9e2f740cf2eda8a21d280ce54b430f07d971d0c2cd422ac836e42342ff0d991b10bee282795873a8a442eb0848a21036c04a146993901ec04a01e830e036954a0be980d036c30e01e8b520c3807a087aa3901ec30e0b8a5fe01e807645980da0ba91f20bd82fe5599552555954e36a95610bfce420bf42f7044a5950bac04a6f781820ba9569036c04a97f954a5ff93f224d980a0369bde0c840db01298021b191f22918b1620b82a621f407b97f830e036904a012830a0b897fe4fc807a60086de60286c67699e2e0bd81b2156a6524c0430b01282e25ff93f201e980217e8f3660286c678b81b21569bde4a391f1036c32e00489ea036820607d830a3888a422b09ddd0c2c0da27a8e89036e5fe0b8830e0cb904a04e84560c280da099831a965832a060989255a89aa623432b01289ea2e7431b21a81161f6a1750c2c04a97f830e0b8855a1599bde965940e4fe93fe4fd87da20390ad036c9ea280830a04580da0c6a5923bb87120f881dd0c2c4560c2a16641d84060ca432f0c3832e084830e0cb89ea0cdc6f6081432f01291d6438821e44f430f05a804a20e85ca0cd830e475822644f430f012883a0cd830e5d780160cb433701298765568ada603432f0cb9566555954eaab95610cbc04a089832301198150c3c04a554980261189aa612430b858a166a549c562ff907609981d10bfc21e50242fb08893f10bac04662342e359f82e259d82fa5a089520ba91f297fa592599966a215966e2fb920641996710bec04a59e804653c42eb01282e259d966206096810b8c04a598822653c4297782a18e0008cc2865886603f8b7a7b6a18600e802a1d18296a038945057c15e1b7429b1678e2a1f4877509fc94214242470128246080810e52086927568252077846e11f83e60f880c6040867a24e819e19c9b51091c10e0728102122810e137847e52084620d885ae12a8a4e19e82aa24e951d040c04a5fa810e04580c60918102272898e3dba256812a3127a886820bc93a6513957a411424701297ea5209d5a1a4810e031820227281de895a04a7a8846e1a09bd5040c04a5fa810e03189ca25aa2561a08f6e5dd40db2f78ca25fa804a2f7848a3288c9a04380da79a85f228340db045810e2f78c9a03285169bd847e) (ReplayFast.packedGroup 6 0x5c802e0519f420839f45051c1720088146083a05e2b2a179051e062865a93e3b58e86051815285784d2869420f1a084ed00bde0e7879dbe7609e0a781a93e00b86823b58eda3a18f3205185769299e0105cc17276081b2781417306e9b0103bc1f60d98a3e388815691780ee0248b5e2d881723db838e7614173076845e29440ef07d836628f8e22055a45e11e88ca084828626f81f294b80ee05c80023db93163a98e966d1820e076845e0f98a55083cb5a32aa17e294417307d847a94b836628f8e2291781561c6838e23282120a181f24c58ea63a584362429b4627f852e1509d865c1886a0068caa85f82c1055c1f60d98a3e388847a23282120a181f294baa224c589fe10d412f794a27a1d1a299049e18605ca1b503cc48e38d8a15037c24a037931603881f20cd80de03c842a104824a038846a38f931603d80fe27a820215a812e0ba820e0498e721e085ee42aa3d1049d22a049aa9625b8155083c42a09283fe22684be8f4828a079412f104824a4c5852e04b88ae120412748a89ca73440f309280de038846a38f931607c80f603f80f2239890614b812604ba5921df8206931836e083aa56293890248a85268b340f309280de038846a4c581f203d80fe03c82ea08189ea16e40f309284b2037c0f603f80f2018828e0f881fe14da97e0d680dd14de382037ca16133853603743e301783e2334a89661a85bb1348e3e85981ca23f80a22f38f6e1f6871219488167d943e30d6a45e285a1663fd86290f5c78254b80910a3c0f201885ce07d828e081899e27b84a2173824a12a834e0d88a5e1b289765f9428f17381f612880f201880fe09282020a383d616c85ba3a386ca96489760f843d70f5932e0d3428f23b8f1a63a85ae0a3494f0898bd5221d382089865d214cf7a01f454313485411fec86602447033888b3a07940cf46c8bde3249afa03344ef19583e717985f50f3c2662f783ee324a4f90c9e3ae045810e09980fa1e0809254b83260f3873a8b99f0a0e0a12663aa4ce0f9847e8baa2ba30e84ed0f3e3ae04381161e0809254b80fa099a2fe7c5838284c98ea0f9847e086821619c8a850c9e3ae04381161e0809254b80fa09983ce75d98ea93383e611f832679884ef0858672147430f0c384ed1a6c3b246c8ec607740ab02a8091103c70202444032938482a2043f72f083b50fcc94e02443eb840a1061ce8736778a10aa8b8c920fd400b21483f200283ea0fd8d9a964901e2379bb61fe43f704391b10facde62148be621483ea1b7870270543eb00283f246c885249080926e98cae0fa400b27a80090f1c47e221400b002824a039869a0848162081400b0fd83f2214800a3308c1a1038a024078f1a10089ba9ff87fd012c04a0f142c301282c12a9c04a2eb46970128695121c04a12140df01280dd1a3c04a1a3469f012869d1eac04a1ea418b01281891fdc04a1fd4a0f0128a0d2a7c04a7334717012871524bc04a24b498f012898d18ac04a18a479f012879d23fc04a23f4a9b0128d35156c04a15640bb01280b92a1c04a2da490301289012a0c04a2f44a6f0128fd1125c04a1254a6b0129779299c04a6d44a6301299d9296c04a3aa4a570129ba1294c04a6d04a4f012a995291c04a6214a430129b1928bc04a5944a2b01299e1289c04a67c4a230129a25286c04a60e4a13012a92d27fc04a71849e70129745273c04a5e9444f012844d06ac04a06a49c301296ed269c04a57649970128b9d25fc04a45f49770128f6525bc04a30a496b01299ed011c04a011434f012834d050c04a05049670128cfd258c04aa394957012926d251c04a496493f012923924ec04a5ad49330129261124c04a1244913012981923ec04a65948db01296a9234c04a65348a70129599228c04a657489f012980121fc04a656486f0129955217c04a48c483f012997520ec04a65a4837012997d209c04a5e047db01294451f3c04a5ab479b012989d1dcc04a567476f01298051d6c04a65b474301299911cfc04a628471301294491c3c04a66046e701299891b4c04a65e46cf01299a91aec04a66746b7012998d1aac04a66c4693012996119fc04a53e467b01296b119dc04a5af466301296c1197c04a510465b0129455195c04a5164653012944d190c04a4fc463b012945d185c04a4e9460301298ad17fc04a5f845fb012989917dc04a50545f301298a517bc04a38645e30129279175c04a66e45cf012865916fc04a25a45b70129795168c04a5d94593012977d163c04a5e1457b012978915bc04a4f245670129791155c04a56b452301295a5147c04a56a451b0129549142c04a5684507012956d13ec04a54a44eb01295b112bc04a56d44a70129379128c04a197448f0128651120c04a195447701299b511cc04a66944630129999112c04a5e6443f01299a1109c04a62d442301298b1107c04a603400b0128852103847e107800a28081f64d24403012824a077834e26f8401107c9ba37087fe1c38a19103c40e2148dda)))) (q (q (q (ReplayFast.packedGroup 6 0x268400701f80060a58cc63308b5e10a42970a591b201f86ad0a5c00601f88ca184828a38fa3ae2b191062508b5e0a78cc2393a5fe37282121e88352271428b0f5a7e28f4400701f809201b8b7a00182f901bc09236386fe01b874a95f853101fc07e219828a46c82d605780050a2c07e21a88660008b7a0a285368f4428b01f886602480065f642730e781d70ac888501fe45e0c0800101bcd8e00083fe0ca402310a800601b842a0c5800600881d603f82ba0008bba2f182728619eda818a16200a803a06e807e3968e5e3998a8e3d88f32a5686da865972e3528d76160a1a613f84ce85742732ab80060008c3e0a28272886972e19ba52e35d8d72338428b10a800607581ba0008c3e117837610a831600181d60ae828a840a112815802a5cb803e01f8d4a1fa428b111800230f845e2f18bc210a831600181d60ae82960a285910a5c36694b9b2a826a27a352803e00a8852161428b2ab88ca0d582d227341d700088ca7828d8e0dd8aae778806e30f828a794406f463806d008c00602480020ca80227909e461ec8c5678a868a21f402300080920ca838a00883e61bf402302480020ca8376008800610a88ca2ab81d60a28431075caae02480020ca8376008800610a88ca075828b5cb901e2e882d294b41d710a80060c58092000832a0ae863604f81d689ba27a593a089008e1021cea105001c09210a800230c800621a800a0f5832a320838a00881d67fd812f037811d008c2ba0009da20c580de140400730c809210a82ba000802232a8c820ca838a0dd83ea04b81d689ba27a7fd8b820c5a20a82283ae2a580063788812207a25a7bb84125eb41d70ae873a00aa28e1bf8316883a08e00f83ae114412f7909e461ec9e2a463868a23f402330c809210a82ba00083d60a280fe322838a04b83e20a5802e0089e4a7599e2a29f8ace0ee868a1198efe3c48b1e3528131008c0920ae8022884a27273ea45e06e868a012865d008c7467bba20a00e83ba1a2845211980223bf9f563c484da075a27d14ac8aa17b429700082960dd852a778453746381450a2de0a0a2a18d14ae10a1d1a101009c026024a29e795874a8a440271c683d630c848a8eba29e8029e568288a8a00991c9140ddc67949e463959d650e7c39e52244bf12f8579131c226a5d415305480a112fc56e08884f912cc2e62a7443310c8c5630ea19510cc4328624437840888e7b3443330fa28d10ac28e055842a0438cb632b83d65d6816a40a442b00588ca055828e000871e5d780921b7842a016811233082c20dd83ea08ea52d10ae45e05543e336385321d19ff5055c28e005800205583e2280a56a98089ea002a5922f980921b788d6238842a0f5810e3d588ca33082c20dd83ea407a52e10581f622487ee152807a156922510ac28e005800232b805a8f4832a36383ff1bf838a0f9c73a7fd43e3005814600041570a38016000886a051c156051428f00580020c087de0a3813e05b89460678a6d0a3c016000828e0c087de2f183e2456853a8d485ed0f8c3e200580022f1828e0c08046089885e228853a8d443e300580022f1828e0c087de4b195de14e80468d49a550e7dbfe21b42b3282839d0a3c01600082b20a38a0a2638bc6221839f08a88fd0a3c00214a828e131433707683232f1865d0c0d7061af821e27042b31f797421af8226270428f044810e26840170058bdd0a2c746861424f02488da24e867a0a98a62709a5d501bc63626340173248c9e328801603d806e9bd8622145406f03683a5005cc763248c9e328801601b811e09387de02c80929bda5a61728a6636d8226540950a20aa721093c2660a2861619f8a66088a59624e40170ac811e86382660c88056093846a0079afa0b086f602480160a342b38629eda047a1961f482b22368a661f3a5963ac82ef24e882a02442b330c82660a283365d682c2024414f299a596284406f3248c76099843a32f806e0c082ee824824e01580f6007a8a2053823a0ac430332482667ff83027f6433797f80b20998a0e2638b560a2432f882a20e1cda2110b0cd0e862428b04380320a2a56a0b081510a2cf562f7810e03d8c760a28b966c9814e2f884362ac85ae13842c30328bde04380f617a809e0b5801e31d82b31bd828f09983ee4fb82b20a28b966c9814e2f8843616b81050a2c4320e8a8a20c88a99036c32e036420f00b820627a81cb055800217a81532f5821e054417300b88ca00d9b3d055c156087822a2db8bd5055c1522f38886522415325394cd051c8fe2f380a100dc20627b8e3e27a80021a1803633984d22b081ca3db8e2223f87121298652011865a05191be02441472d888cea07870a0ba4037000868608189ea27b84e60008e3e0728f6e23f84ee1c484a616b84b612aa5660118642196803601280ef8cf8b628f440378af82161409f0e1bea0a900bc8ca07d847a084836628f8e22055802e1cc8ea500bc1fe07d836628f8e22917847a23282120a182ba29780360e7a52e07c80ee) (ReplayFast.packedGroup 6 0xa8b8b7a719810b09c808a868814682ba1c28bf853e7c640cfa66aa2e0f1406302180620339b2604298ea4078901042c0ce0189bb602183b23b1901e09c847a0d8a3820778cc2051815228f916237285ea03c804a2d5813103cc0f27f140cf01880862198c9e32a809203385320448d8e05781461d1802603cc38680740cf32a8c9e21980620218b7a0249bb6044835a00ba382a2580ce0518025033cb7a024838e03c80ce09c8686012a2e503cde7209c868601240cf0a782521d181c622e80cb00d9f61018c08601888663278caa02491b226b81122de826e1d181260dc838e84a4063021806246c8bb609c8c76188815217a85e603285be22a80ce03d810a03c843e15e85f218f81f61c98486128897616c852e4fb872103cc222205882a03c87d9042c522205882a1dc80f39348091032c0863528695018c086018a3ae099a3d226b80ca1e0826e024874a036c14673440cb02180620998e222268a3e28ea3d28eba9ca09c8c2207485be1a08c2e051908604282ee73440630928086032806203d809a16980b61ac846a08180924fb899a267814a12d80f21238c7685986a203680a1052c4e60ba8d0624180f2173972631ca16613580db179896616885fa1e6842669f85fd018c0ca021811e0928086018801e08493ee08183ce267aace03c40630218062039833e32480dd032c24a02181621bd86b24748062039833e324812d031c2221f6408b05485ea24b40870218cb632b8c8e328847e12280fa10a808a032a3ae03180da38a40c709480c68ec40db03e8086323847e3288cae32d848a043842a032a3ae03680923ac836a0a68e9a05286ea250878a24188f61c28afa0b2919611a414b0218ca2122847e3238cae32d80fa10a80ca8eb829a04380da0248eb20228a3a2928abe05282ca053950697f8986131414b71482a9036c71a1b88a3e0d8874e38a874a1e940cb0438782024814a03698ea0328325052c10e1e0809205b98ea0c99dee0e0814905bc7820248f1e0528392090414b44da2e1036c0da1d28736769839279c40db0368392806a03a76b888e7ac40db7a4873a8b940cb1d2873679c838277a408b021848a10a80fa0438cb632b8c8e328847e02280ca1e0809205b80da0c981ea05283de3e283ca1d2a13907ac7820249d721d2873675b416f0228086122842a3288c8e32b8cb604380fa032847e63a86726ed88021e0809205b81ea08583de2298772204834a8c241eb11f808632b8cb6122810e03e842a0328c8e6ed880205b86721e0809275c9d7a07a877218f883507acc0220488f905bc6721e080920528592209881275c414b19c821613e40cb021848a10a80fa32d8cae3238ca211fa3ae03280db167877608583de19c84f9022c48a043808632d8cae328847e022a3ae37180cb094835a031c36228f81f61b886ea372827e081408b08683a5021c47e122808a173807e89a810e045835a0318b1a8eba3d202140c7022847e173807e045810e89a82363268516024a6f6086408b022847e03181f60d3899ea438116122810e9199482aa5a3d212686460c98152024874a38c40c7022847e12298ea091408b5f2848a099847e3298c9a07d829e0d3899e26c810e0328a7a145808a024408705283a501fe94e1258a6900fc906239a3ae174403b0fb80ca2f88b9607a402b1fd9b3a2c2402728da1cd008e1ae1d1a1bd001c00600980226d3807d009c022001802600a807e0fe8c860c7849100ac006009a4ce08b8c862a882960018026933822e3218aa21d38022000803a00a907a00f873a4498f7239b80860ae80c500edff60dfa101009c22e008800604580fa00e802632b80028a09e568a49efe223a2ad00ec00603e811603680c60ae846e0c79b26000803a1409e5230e9e4500ec0da0018116031846e0d88b7e6c980020c782ba03e8252008803a05ba26e7bba08a30e8de105bc02a00080fa045831e091816e8239ef200f83da0a3416f2a4873a1ec8c3a2238092210825e05b89860cd403b00180fa045802289ea28e7be803a03182ba11b9b26886864a00040db03682890a3e08e883a93e06e9189031c28e031428b0a280061658116000837e00180221d3a10603e84350a2c0220019da27fda006036828a0a5c11638a428b000888e03e9ead08bc02201f8005036c0262f7407f04583d5009c0220018ca632683d5008c022001802611f848a8eb811610a9d0274186665208cba2aa8dca077402700986de008800297f80c617b85ca272402700181162f9852a031402300180222f78ca632688c5008e6f6001870a1c187661d88bde11f8ca2009848a0ab400700180226be88769bd8bde188807e03688c63248b5e8f482d5036c00608b802101fcab637288f61c2821229e406f1e18091008c0062f7800603680922198b36625828a9f883d676282d5001c00601f806e2de83d600880c5001c006031842a97f829695785ed0a5c07e00180c60a5a5fe04b813e1bf816e2a0429701f8002031842a97f87aa)) (q (ReplayFast.packedGroup 6 0x293a20508dc4f61204233062822f10381b100dc23217c802a70797ee17c958218184f65a5822e021848200d8456860422f17c822e636423317c803600180ae00a422f0de990d086d58e0de9575085c10a083c1361038091082c09299e81ad07ac40e1ff40d709280d5030c0c28a041db0808631074c91e0a841cb324878d071c2b61754073189807106dc71a1b740931e2809106cc77a02441af1df8091062c84a0244187213809105cc76a024416f2d78091058cb5602440b702d8091057cb3e024409f0278091053c942024413f1c2809104dc95a024404718d804504bc5ea001404701181a2263404704d812e04f81da0118226053815d011c51e0118471057c22645c975e582414f58c81b658a413704f9be21b3412f172898d049de76024410b2d88091040c86202440f323a82ad03bca0a25f8d665648142649407f01f85ce28540df77b87361d29de9036e132849873a77c40231e0809203680de0089e11037c7361d29e0d036c7820368091032c782024800603780ca03b873a785838676b40ef357a1b1037c782024800603780ee1d28d5200840ef3558005037c7361d18f5d036e1be785873a86c40d72ab8701032e0260e1a1bd02fc71625894b2087870d02cc0b27e182da7f840b30bc82c681e408f2e48801022c5de0014083035800501ec08e8a440672118091018ca0a2868182359403f01f85ce1c9403700f8035016c95e024404b17986a900fc5de17a990d00dc6ba17985f1004c8ca00482121bda41a00f91b223280121bd821202281121bf803602f85ca08e82fe94ba9b61a88cc248a403723280b2012814605483b600d403f232801200793ee10088ca004801e07e8061004c05a00480620518152027800217a80cea25803d016c0121728081004c8ca004829e46c8ec627a81de4c5a5fe41286de02487de02280ca0168006363811e019886a03c874614c8b76061a3e5016c0ca97f904a1b7808a3b191b20a78112015a596036811296589ea28786fe46c8ec6077a5fe02487de2658822016921214ca882310873601e855a81d850e87c40cb23280120a791b23b189ea077931697f904a1b787de02280ca044a596037986e4cb800a26540df3b191b20a780db0bf9cba8ea8599032c0923b191b20018d8e127811e4cb806621a986e03c82fe1d182be14c408b3b191b20a7918e022809a01889ea3e381dd018c006051815217a8036018408b46388ca00782121bd820613789ea12d81460338001020c13208c4067051886a0c0406300b8d8e01888ca137833208086f60a18699018c0822a7404b02786f6137403f000814e09c402f072814600080ce232a89600f80629fa899a38f81f609c84e62b08e2200baa2e03d81121ac80b60c4813601289068b99f0e86da2e282a87fe3c3853d00bce3e09c802e0228ad2012406305880de04986f500fc03e39c403700d91b205184d2133800213281d24cd826a38f81b21c49bd2222892500dc8ca00d9bb611e9cfa051800203385ae12d801e05b84ce03b802e01880daa1140372328066051800203384b600d801d019c1522638bc200080ce16b852608c84ce03b802d00dc2560049316051800203381f673e85ae30c806600d8102057899a016811202780561b789f20424067051800203380660b580ee032812d05bc1460008272407836228f86ea05b80f201281720189b6505cc52608c416f0218116263a81a1498a2e8cd4103051800203385c212da89607d820a0a7801e05b81021a6416f051800203383563e3816e040c086149810105bc2723b1a7ee208911e263804a1b7868e093845a7f1415f09c800693b814f1b7804a03c40ef07d9cfa38f827209280ee0818112266899e3a7801e027a81a012892e8b840ef07d9cfa092816213385c6049801d037c4da05d813a0378146000815217a8e3e129804616f80ee1c4865209ca5da02440cf05485e617a80ce052c50608885f1049ce3e09c824aa8b86b20278056388804a28fa22e880a0aa8b983620d982de13faa020b840df05180021f9803f149803701880ca00f402f272802e73e8e3e0d18272096820e022815201280368799f4a0e59e1a17b81ae3bd898a1e786521c49016245a8c900dc02e272824a00d85267dc408b00b808a86d40db00b9cfa38f82722198062051815217a804a8bd40cb021886604480fe216880e032826e09c8b7a02480da04e8176074868206e804a1f68712049838e22540db09b82722de809209a81ae051815203385eaa258eea012865212987da18e86427478a6269040cf05485ea13b40cb09c8b7a092932e00b80caa959cba73e80ce083814613b804a05c9f61033c29e22e86f60a18ec9032c02e09c8b7a024814605485ea278a896012818a86d8f9a8f1808a04e8f6a2a9408b09280c900fc06202180ce04b80de00f808a036403f09280b6027803e00782121bd81364fb84b60db40df0188086033812ea8b8cc2037824a30c841694b81f6052855e027803e00786f6a98414b) (ReplayFast.packedGroup 6 0x84805e01c40530188a0a0908a2206b8be6002813a014807b01e808222980e6155408327e817e01f88a21a4811a349857218b407f05086aa20f86e62f3889501ec8da19d814219f4073055804b1798256012405301889ea28788de00e8052017c0e20268199014c08618886f500ec03a164808618885b6014975e1f79c42163857a1598cfa04c835e070405300e856e12f803a1648062090800a2f981ae15981a6112403b00e86922298086188807223e886e18f8da227580522288132349892a08881c205e90be197880e5d780460b781b6020405300e80722299c4202e404f188861a007809a008403b0218072014803a08281b204c872e20a90063e9a3fe01381020a286d21dc981e20d404f0b7807900ec052013805e0218d4a0da80c600e82ae036807e023880a097408f06f82ae0218622048808d01fc08601f41230ac861a4fb80220489515023c2ae02184de13c834246c82762ac866a03d808d00ec05e021814e00e82d5053c26663a807f01f814d00edc4201784de00e83466ed901e0a5844100ec086055803a053c1f60bf405301c8086188824614b81c204c814e3529c420868136031820e03682322818162103805228c8189070c086091817a0b78e72202826605b825d039c4ae13a8bce3689bfa142404f01c808618880e601341b30d88521039c13a07f82028fc80570519cfa35289ce02f8cfa015404f02180c60da804e04780e61bd404f021820a71080c60da807207b804d015c15202f891a97696c6368843d013c1c20138056a0681fe26e9bb60e880ce0bf40c7082807206c893e1d6877203182221f6975e907917620e40c708d80c506cc36a01c820a0dc821a04d81b20dd8a5a08d86390ddc816274879630086a6a30a636448863e13a41b31e5852210f86ba18f80d230089e264090c64338f963ec87f21bb81b21b087c50dcc8121bc828a3e990061cb852210f86ba36892090dac07204082460da852210f86ba67f87590dac246040820a1cb90063e9828a1dc811295c80c50a2c5da61980d228a420b01c846211d89d20828102091883e28986a68da420b01c8476155863e24c846204c86aa36885be47d975e20f86e6082882a0d7a2ce339828a0be420b103805a0f4820901cca0a018824200289ea1f78be606b803e288807207d820604e836a06986aa289883e1b9836f2f39051069c142349877206985090dac8a62288692763811901cc36a22988a2234817e34980710dad34e1dc800e20f43670ae829e008416302d8161072c1ca004436321b800e118435b17989cd0d5c99203b401b0a78d76006413f04f819909acc32703404709a80450d4cc3240f4163058804501fc58a01f40d7035804508cc232011406321a804500fc062011403300c804500ec58a00f402b00e8029033c58a033434f10280290b5c2d6011434b162836d006c01a01141cb072804508fc23e00a4183060804506fc1be011434716283590cfc58a94b433b4a280450cdcc321af433370180290cac58a29143271628a410c7cc32113431b30c89c10c5cc32265431325a80290c2c5aa00a430361a80290bfc34e00a42fb5db80290bccc323a442ef16296a10bae90e00a41fb07e80290b8e89600a42dfa1180450b6c3be00a42d337080290b2cdbe00a42c717080290afccaa01142bb32780450adcc8a01142b331d80450abcb5a01142ab30580450a8ccc6011429f324804507dc1f600a429b12a80290a5c4c200a406b30c80690a3cc32149428b16285cd0a1c64e00a427f12d802909bcbc2101426b02baa2e09a40db6c9901e03b402300180220dc80d909accce09982d5097ccca01141c71a7860a071418b6be91b1053cd3a04c40ab04f80aa0a1814d05cc8ae00a40870218045014c61e243805205c40df1d588be1d7404f01381c1036c3a603780d9058c162062820d096c97200a400b0028045095c4ea0038691094c29e0c2414f02483a60ce814e38f423b0218bdd08dc3d295c422b333804505bc16e01141af27a83f2287405301481c1040c85a01140ef2488cc20114037103818606b402b03b802a00d40ef04080ed052c9ea049402b00a822a052421b0588045052c14a00a40ef03b842203b802a087958d03bc02a08d823a08d821a011802a068818203b421b30c802a08d9ade26a821908dc602141802a17e82220034043277a65500ac23617d802a09485f60109439094d43617d941e30c8379092c40e0618805040c10227a89526f78a1e8f9804608d821a0c6821e50d414b0888505040c23617d85060409bde092410314188aa1cf823617d814a092879a01189ea2548a1e2698422040906617e414b052824f27a89522158a1d052c23605285f5092c22200d42471fe8045090dbde01142371f78036917824202583d204386225d7801e4fb8236089873e17e89e60d742371418236551424393d8096056801d08dc0366fd85ea08d41cf01683d2073423b08a803508dc236153855200d82264dd918e53d423713d8236))) (q (ReplayFast.packedGroup 6 0x35910102bc1a20754073012889e27a812609388fa2348da204a404b012865e027819691782fa0a6816a02b849a137404b21780e224d81a627a81aa04e809e012852e05d811a23e80e6368807204596c62288012339895234e894a8e7935906ac9ea081809e06581f5069c1a209c40e3068814a09c40d73398cfa9fd8119025c09606c804604c809e02ee2561a08001025c09608980d602e892a03840bb00c81aa02e809604c811206982e2917896106ac0ba035c03204c811291785bd02ec226025c9e200c81be3d3900a8f7804602e8dae0258dd2339940206a40bb278803206f8f4e404906202e8132011800a04484fa02780d6895867e096851a158a45e12940bb02e81bf002855502ec00a01180322788f4e404906202e8bea018802d02ec13200c8046278809e018a3128cd80ba00981861dc41a727880323d3900a011a8b5038c5e6038419b0408711044c112027812e8c440ab2ad80aa97e8279001c26a001419709b8005062c35200141830c8800505ec3aa001417326d800505bc8f2001416729d8005058c336001415b2308005055c2a6001414f6348005051c31e001413f27d800504bc31a001412b25e8005048cc62001411f1d48005041c1e20014103481800503fd1e200140ef46a8005039c31600140e321e8005036c8b600140d731b8005032cdaa00140c77898005030d91a00140bf41f800502ed12a00140ab0bc8005027d85e001409ba748005025da0a001408f9588005021d0c20014083427800501fe45a001407b908800501ce332001406b1168005018c446001405f1178005015cbf200140532fb8005013cbc6001404b2f08005011cbbe001403f206800500ec82e001403320c800500bcc66001402b2c38005009cbf6001402331a8005006c06a00140170a38005002c00661783f5001c0060058a0a018824200287de2f981ae0608d6625f84ba17a81b608796026d89615005c086001801a009812e17a8112008814600080160ab80b63ef82c21a2832d009c01a02186220678151006c01a009800617a812e00885bd009c01a00196360899ad5006c006006812e9178151006c08618880060068152025802200785de07e401b021862200185ea0088272051800200580b63ef809a006821200780be22089ee059825222c401702182660058031008c0ae10a8039006cbce1b181d1001c022006803e001804602885e60b84023012801a00f80460218e3e00a804e00882460ad82be03f814602f802600b86c609c402f00180ce0519e7200ba2e68bb9f0e0c18a9e5ba83ba12f4023011803e006804a00a8e3e021811e0088e3e8f482ae05b81b202882722f38a7202f404f00a8e3e0218e72051827202fa2f61b1824607082a2106811d00ace3e001808618882666048366030827202f80ce1b1802a09181c205b80a9012c01a00f800601180860b580a217982e200481ca0ae9afa032401b00f80060068086282806209089ea9308be606b811e01281b607d820601380120a780c9013c4ce0c482d20b2a97203580230d5802100fc04602186220068052018824227a8be606b8a1e235803e0138012a8b80ee01c805e1338302015834901cc0860068046014804e018824200289ea2f98a1e2358012a8b80ee1f2803e03d81ae18884da41b820601589fe10b405f021801a01180520138062090800a27a8be628788d6004aa2e03b803e06b862201584e613286d604e81aa01f88a1015c00a1e88a0a28889ea28081de2e8833e0aa81f6081830a04e826201e404f01889ea28788d6021a4c22f9800a0908a0218883ee350829e31ca84e0138056079805e27182ee04a84e200782c6026855a41d405f07f830d015c9ea2808b8e15f81da0c3404f27a8a1e2358a026048266a5c804e07c857d014c08601482d6a8b811208a87d609740530448046028805217980460218622015809a00b802b07d801e1bd827e081817200a9812041402f188801200b827e007405701485e60b8804602f827205181f601d808618880560048e3e00b84ce134827e0819f66007899a027a81a683882a1d6405702180462a7801a0fb829e099a9c60b94053011815205180020a7842a000804609c8086188801a02680b60848fbe73e80be21c86c6246a26e89c882a1ca852210790ba10f4047021862291780ae025803a007842a056835a07e403b02182d60448045006c01a1f78086710839a04c82d5006c03a0218622014805e04e801a02082d605185be09c81fe01c8056091816e02a86f5020c05204c801b014805e00e8086188808202382920b5801a12c408f34e84ce0a486c9020c2820aba71e13384da8ef405f00e8086188805e020833a0268212065801d020c05e014803a02888fe0218bce0d385e610a80720b5405f00e805202181320b581460178073021a3ae8f482660a483c20448229017c05206c803a021862227382724fb825a007a392038809a04f405300e80861888a0a018824227aa4c228788de00f805208181f6) (ReplayFast.packedGroup 6 0x12005801a28287de013809e0008006007800a01b800e01a834e01d8066026824e01c401f00a809e0138002001801a27a801203982e200d8092007401b00681a202a401b006805a0208025007c012045804e017809e06da1b5006c0520064017005801e008a4f6014802706780a1008c01602a401f005801b00b808a004807e402808602a975e00d804e007401700680160128021005c062004803a005401b1f78a0a004803a003802a015804201c810600980d23ec8eae01d401702386f200987e23e990560254013013809e006801205280320458016011403300c803e01e400b00280a502ac00a054401f055801d028c00a409409b03b801d003c00e0074097026801d024c6c6007408f1e5801d022c9d200740870029181020c00a4ca40071778005017c05e001404f013801d00fc03e007403b00e801d00cc032007407b0029a8901dc00a53a407300294a901bc00a4e5406b00294e1019c00a503405b00294cd015c60e0014053089800500dc00a584402f0029621008c00a57f401306180060028022052801203e810e07a808a26682ea0544013007800a0088012052962200c8006027805e058a1c1008c01e001803a004809e058802e000401300780362c1801210e805a00e80522fa802241a90161cb800e015804300280061f7824e0104053014801203e99fa005405b05280570058053004823a007800601380b9011c01e08e804e8c440370078006011803a00da2921a0a241011c00a052840e01180920168151011c10e004403700589ea0394013001801e0028036027805e013a1c200e8032052800e6b5801204da3ae8f4822d00dc01e002800600d8a0a1f7824e003804308794e100dc00a007800600d80b608580424098032017a1c9010c0b6085813100dc006007803a027805e013a1c100bc68288f402b0878005006c512001400b002800700688aa00b800610f85d61d0801a001824e00a883500bc01e006802e04d80322748006010976a4028f9604b87be1f086c21e4879620d818600d80f607a4043006800622a874100bc01e274807e402800617885d601181561d08a5a5d7863900ac01e06a814a04e8179006c02a2828a22001c01e006800600b804212980522828a1a09387da04f8199014c01e0108006006832600b86520338159010c01e014803a01040531f78016044a45d00bc01e0068dba0018656255832a1f7975e00586ba1ad89d200c891642f9be60448d2e01ca572244401b00b84ea01587de07d802e006801601980522734067007802e01587de1ae803207da3ee1ad976a401801a2448d2e07180c21b480ea00780325da900a24589da42fa7ca2608bea1ee824900bc00600b85ca015c01e00680061958182368802e129834e190a3ea43190d222a90161c48156052865200c976900bc01e00b8095014c1920a1823e2c4a5120cc85460b3402f28287de286401b007801a00e802e0058112917801e001865615b8652129872e900808100bc01e006803a00187de195856e06084a6018805600ba4de020402b014801d006c01a007814a014401b006814a00a80430f4a45d00ac01e001865619480da1f6401b061801e00a8016001801a083811200c83d2194401b007810a0578b062818136005801a00c9d3203c811200d9e8e01aa3ae02c8661006c01e15e86ba05180563688122415a3fe01e8521001c01e0018d4a0068042014c096273404300789ea050a87a94184ea14280ca0fc4007010814a01080660688072054801e00187720368521001c01e0118016001880e01b8112014406f0888759014c01e36889e201181361e581720538b063e490a21ed8dd21b08ce6361806d001c01e00582221d6803e014a3128c583ee0014043007806600e804201d80160629e8e06ea24101dc01e24d803a019807602384ea25586d205f80ee014808602f89123eb8fa63ec8d223e19056433811e03f866202680620b685b5023c01e01189e206a813a02380a222a8839028c01e1bc816d023c01e011816501dc01e00e86aa006883e01181aaa1e879604e8fde1b94043007803a01980420068111010c1a201082f6028404301d808e01088aa02a40430078da2011893600e86c605580423e0900a4318ce61eb80dea33a3ea1d68b061db89524d640ab007883a03682f61c3408f00787720368052148836e040850901ac01e04d818600d80aa0234067019806901cc01e02586a901ac02a00581a216f8152007804600a809e22a807202d8a9e01a9f5101cc18604d803699e820d019c01e068803a01280160448152011809e1f9404b27a8856039402b01981ad007c02a007869100ac02a00795e900ac02a087801e69687de007949500ac01e08995e9007c00a217804a227809e065802a19787de5d7816a07e886e0469a3e007819e06388a20738d2a33e80c500ac09e065804a22782e20469a3e02b886e27a812606a807204e88a234a802a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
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
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3366:=zb 4 3 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3644:=zb 34 1 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3696:=zb 39 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  intro h8 h16 h22 h64 h70 h72 h78 h79 h90 h92 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35383 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1183,(zp true [11,26,47] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2046,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z2046,Z2046⟩,⟨Z2807,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z385 72),(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u72 Z385 72)⟩,⟨Z1365,(R (R (zp true [14,19,37] [] 0 0 (by decide)) u79 79) u102 102),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z2968 u26 26),(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,31] [16] 1 0 (by decide)),(zp false [24,33,53] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1577,(R (R (zp true [14,38,62] [] 0 0 (by decide)) u79 79) u127 127),Z1577,Z1577⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [35,47,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3309,(zp false [3,23,24] [] 0 0 (by decide)),Z3309,Z3309⟩⟩,⟨⟨Z1007,(zp true [41,55] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z1007⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2626,(zp false [3,20] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3550,(zp false [6,30,54] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 4 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1203 22),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2075 u8 8),(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2846,(zp false [20,54] [46] 0 1 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z474,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(zp false [20,51,53] [] 0 0 (by decide)),Z474⟩,⟨(R Z1410 u92 92),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,41] [16] 1 0 (by decide)),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1599,(zp true [19,22,26] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3327,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z1041 u92 92),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1852,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1852,Z1852⟩,⟨Z2663,(zp false [6,20] [40] 1 0 (by decide)),Z2663,Z2663⟩,⟨Z3596,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 59 1 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R Z163 u8 8)⟩,⟨(R u72 Z1244 72),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2871,(zp false [23,53] [40] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u79 79) u126 126),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.2⟩,⟨(R Z1437 u26 26),(R (zp true [14,28,47] [] 0 0 (by decide)) u79 79),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk45.1.2.1.2.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3095,(zp false [3,9,23] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨Z967,(R (zp true [35,37] [16] 1 0 (by decide)) u102 102),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z967⟩,⟨(R u16 Z1637 16),(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.1,(zp true [38,47,55] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3388,(zp false [3,39,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u79 79) u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1886,(zp true [22,31,38] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3653,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(m.conC 6 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1292,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1292,Z1292⟩,⟨bk43.2.1.1.1.1,(zp true [28,35,47] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2889,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2889,Z2889⟩⟩,⟨⟨Z593,(zp true [22,47] [32] 0 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z593⟩,⟨Z1510,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1510,Z1510⟩,⟨bk109.2.1.2.1.1,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z991,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(zp false [30,33,57] [] 0 0 (by decide)),Z991⟩,⟨Z1731,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3489,(zp false [6,18,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1160,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨(R Z1967 u6 6),(zp true [22,41,47] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2749 22),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3696,(zp false [17,23,30] [] 0 0 (by decide)),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 3 (by decide)),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨Z1188,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1188,Z1188⟩,⟨Z2050,(zp true [26,31,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2819,(zp false [20,30] [40] 1 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [11,55] [16] 1 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1383,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z1383,Z1383⟩,⟨Z2242,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z2242,Z2242⟩,⟨(R u90 Z2987 90),(zp false [30,53] [46] 0 1 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 Z730 16),(zp true [28,41] [32] 0 1 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z730 16)⟩,⟨Z1581,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u126 126),Z1581,Z1581⟩,⟨(R Z2456 u64 64),(zp true [35,55,59] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3313 u126 126) u127 127),(zp false [3,23,39] [] 0 0 (by decide)),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z1018,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z1018⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2646,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2646,Z2646⟩,⟨Z3559,(zp false [6,33,54] [] 0 0 (by decide)),Z3559,Z3559⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 54 5 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1210,(zp true [11,31,55] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2083,(zp true [26,38,59] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2853,(zp false [23,24] [40] 1 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [14,35] [16] 1 0 (by decide)) u79 79),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26)⟩,⟨Z1419,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u79 79) u102 102),Z1419,Z1419⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z3073 u64 64),(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,47] [32] 0 0 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1619 u79 79),(zp true [19,22,38] [] 0 0 (by decide)),(R Z1619 u79 79),(R Z1619 u79 79)⟩,⟨bk113.1.1.2.2.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3337,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1068,(R (zp true [55,61] [32] 0 0 (by decide)) u126 126),Z1068,Z1068⟩,⟨Z1859,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1859,Z1859⟩,⟨Z2669,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2669,Z2669⟩,⟨Z3617,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 59 4 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z167 u8 8)⟩,⟨(R Z1249 u86 86),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2177,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z2177,Z2177⟩,⟨Z2877,(zp false [23,57] [40] 1 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [14,62] [32] 0 1 (by decide)) u79 79) u127 127),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.2⟩,⟨Z1468,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u127 127),Z1468,Z1468⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3102 u92 92),(zp false [3,17,18] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z971,(zp true [35,47] [32] 0 1 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z971⟩,⟨Z1660,(zp true [19,28,41] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.2.2.1.2.2,(zp true [38,55,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3433,(zp false [3,51,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u22 Z1113 22),(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1890,(zp true [22,31,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3671,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z320,(zb 62 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z320⟩,⟨(R u90 Z1342 90),(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),(zp false [23,51,54] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1516 u94 94),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u79 79) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.2.1.1.1,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u102 102) u126 126),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3179 u64 64),(zp false [3,18,53] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z995,(R (zp true [37,59] [16] 1 0 (by decide)) u102 102),(zp false [30,51,53] [] 0 0 (by decide)),Z995⟩,⟨Z1754,(zp true [19,35,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.2.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3498,(zp false [6,20,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1164,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1164,Z1164⟩,⟨Z2006,(zp true [22,47,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [18,23] [46] 0 1 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3712,(zp false [17,23,53] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 1 (by decide)),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨Z1192,(zp true [11,28,38] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2055,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z2055,Z2055⟩,⟨(R Z2835 u127 127),(zp false [20,39] [46] 0 1 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,61] [16] 0 0 (by decide)) u126 126),(zp false [20,33,39] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1397,(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2999,(zp false [33,53] [40] 1 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u16 Z784 16)⟩,⟨Z1585,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u126 126),Z1585,Z1585⟩,⟨(R Z2484 u80 80),(R (R (zp true [35,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3317,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1025,(zp true [47,59] [32] 0 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z1025⟩,⟨Z1840,(zp true [19,41,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2651,(zp false [3,39] [40] 1 0 (by decide)),Z2651,Z2651⟩,⟨Z3578,(zp false [6,53,54] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 55 3 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1219,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1219,Z1219⟩,⟨(R u72 Z2093 72),(zp true [26,41,59] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2862 u64 64),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),Z1423,Z1423⟩,⟨bk107.2.2.1.1.1,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u102 102) u126 126),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3077 u64 64),(zp false [3,6,20] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(zp true [31,59] [16] 1 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u90 Z924 90)⟩,⟨(R (R Z1624 u79 79) u127 127),(zp true [19,26,31] [] 0 0 (by decide)),(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3353,(zp false [3,30,51] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1864,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1864,Z1864⟩,⟨Z2674,(zp false [6,39] [46] 0 1 (by decide)),Z2674,Z2674⟩,⟨Z3633,(zp false [9,33,53] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,(zb 61 0 (by decide)),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z175⟩,⟨(R Z1278 u26 26),(zp true [11,38,55] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2202,(zp true [28,31,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2881,(zp false [24,53] [40] 1 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨Z565,(zp true [19,47] [32] 0 1 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),Z565⟩,⟨Z1489,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z1489,Z1489⟩,⟨bk109.1.2.2.1.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z982,(zp true [35,59] [32] 0 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z982⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.2.2.1.1,(zp true [41,47,55] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3460,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1149,(zp true [11,19,26] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R (R Z1939 u69 69) u102 102),(zp true [22,35,59] [] 0 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3677,(zp false [17,20,30] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(zp true [11,26] [16] 1 0 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R u72 Z332 72)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.1.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2942,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z618,(zp true [26,38] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z618⟩,⟨Z1523,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u79 79) u102 102),Z1523,Z1523⟩,⟨bk45.2.1.2.1.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3184 u64 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z999,(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(zp false [33,39,53] [] 0 0 (by decide)),Z999⟩,⟨(R (R Z1780 u66 66) u102 102),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨bk49.2.1.1.1.1,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3506,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1175,(zp true [11,22,55] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z2017,(zp true [26,28,31] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [18,30] [46] 0 1 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,⟨Z3718,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 0 (by decide)),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨Z1197,(zp true [11,28,59] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2063,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z2063,Z2063⟩,⟨Z2840,(zp false [20,53] [40] 1 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),(zp false [20,39,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1404,(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),Z1404,Z1404⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1589,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u79 79) u127 127),Z1589,Z1589⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3323,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z1036 u92 92),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(zp false [53,54,57] [] 0 0 (by decide)),(R Z1036 u92 92)⟩,⟨Z1847,(zp true [19,47,59] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2659,(zp false [3,53] [40] 1 0 (by decide)),Z2659,Z2659⟩,⟨Z3585,(zp false [9,20,23] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,(zb 57 1 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z139⟩,⟨Z1234,(zp true [11,35,55] [] 0 0 (by decide)),Z1234,Z1234⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,47,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2867,(zp false [23,39] [40] 1 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [14,55] [16] 1 0 (by decide)) u79 79),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R u90 Z501 90)⟩,⟨Z1433,(R (zp true [14,28,35] [] 0 0 (by decide)) u79 79),Z1433,Z1433⟩,⟨bk45.2.1.1.1.1,(zp true [31,38,55] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3083,(zp false [3,6,39] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z957,(R (zp true [31,61] [32] 0 0 (by decide)) u126 126),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z957⟩,⟨(R u16 Z1628 16),(zp true [19,26,41] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.1,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3366,(zp false [3,33,53] [] 0 0 (by decide)),Z3366,Z3366⟩⟩,⟨⟨(R u22 Z1097 22),(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1876,(zp true [22,28,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2678,(zp false [6,54] [46] 0 1 (by decide)),Z2678,Z2678⟩,⟨Z3641,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zb 61 3 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),(R u72 Z185 72)⟩,⟨(R u90 Z1284 90),(zp true [11,41,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2206,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2206,Z2206⟩,⟨Z2885,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u16 Z577 16),(zp true [22,31] [32] 0 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1505,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u79 79) u126 126),Z1505,Z1505⟩,⟨bk109.1.2.2.1.1,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z986,(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z986⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,31,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.2.1,(zp true [41,55,59] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3465,(zp false [6,17,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1156,(zp true [11,19,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1955,(R (zp true [22,37,55] [] 0 0 (by decide)) u102 102),Z1955,Z1955⟩,⟨Z2734,(zp false [17,53] [40] 1 0 (by decide)),Z2734,Z2734⟩,⟨Z3684,(zp false [17,20,54] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2952,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [26,55] [16] 1 0 (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [35,41,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3236 u64 64),(zp false [3,20,51] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1003,(zp true [38,59] [32] 0 1 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),Z1003⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3531,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3531,Z3531⟩⟩,⟨⟨Z1179,(zp true [11,26,31] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z2022,(zp true [26,28,59] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2796,(zp false [18,54] [46] 0 1 (by decide)),Z2796,Z2796⟩,⟨Z3733,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 47 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1185,(zp true [11,26,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2047,(zp true [26,31,38] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2810,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z386 72),(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u72 Z386 72)⟩,⟨Z1368,(R (zp true [14,19,38] [] 0 0 (by decide)) u79 79),Z1368,Z1368⟩,⟨bk107.1.2.1.2.2.1,(zp true [28,47,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z2970 u26 26),(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [28,31] [32] 0 1 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1578,(R (zp true [14,41,47] [] 0 0 (by decide)) u79 79),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [35,47,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3310,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z3310,Z3310⟩⟩,⟨⟨Z1008,(zp true [41,59] [16] 1 0 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z1008⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2628,(zp false [3,23] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3551,(zp false [6,33,39] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 51 5 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨(R u22 Z1205 22),(zp true [11,31,38] [] 0 0 (by decide)),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2080,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z2080,Z2080⟩,⟨Z2847,(zp false [20,57] [40] 1 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [14,28] [16] 1 0 (by decide)) u79 79),(zp false [20,51,57] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1411 u92 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3047 u127 127),(zp false [53,54] [46] 0 1 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1600,(zp true [19,22,28] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3328,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1042,(zp true [55,59] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1853,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1853,Z1853⟩,⟨Z2665,(zp false [6,20] [46] 0 1 (by decide)),Z2665,Z2665⟩,⟨Z3613,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 59 2 (by decide)),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z164 u8 8)⟩,⟨Z1245,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1245,Z1245⟩,⟨Z2155,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),Z2155,Z2155⟩,⟨Z2873,(zp false [23,53] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [14,61] [32] 0 0 (by decide)) u79 79) u126 126),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk43.1.1.1.2.2.1⟩,⟨(R Z1439 u26 26),(R (zp true [14,28,55] [] 0 0 (by decide)) u79 79),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.1.2.1.2.1,(zp true [31,41,55] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3099,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z968,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z968⟩,⟨(R u16 Z1639 16),(zp true [19,28,31] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.1.2.2.1,(zp true [38,47,59] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3413,(zp false [3,39,54] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1887,(zp true [22,31,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3654,(zp false [17,18,39] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),(zb 62 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R Z218 u6 6)⟩,⟨Z1293,(zp true [11,47,55] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.1.2.1.2.2.2,(zp true [28,35,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2890,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z2890,Z2890⟩⟩,⟨⟨Z606,(zp true [22,55] [32] 0 1 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z606⟩,⟨(R Z1513 u94 94),(R (zp true [14,35,47] [] 0 0 (by decide)) u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z992,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),(zp false [30,39,51] [] 0 0 (by decide)),Z992⟩,⟨Z1742,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨bk113.1.2.1.2.1,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3493,(zp false [6,18,54] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1161,(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),Z1161,Z1161⟩,⟨(R Z1968 u6 6),(zp true [22,41,59] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u22 Z2750 22),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3707,(zp false [17,23,33] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 4 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1189,(zp true [11,28,31] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2051,(zp true [26,31,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2820,(zp false [20,30] [46] 0 1 (by decide)),Z2820,Z2820⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [11,55] [32] 0 1 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1384,(R (zp true [14,19,59] [] 0 0 (by decide)) u79 79),Z1384,Z1384⟩,⟨bk43.2.1.2.1.2.2,(zp true [28,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u90 Z2988 90),(zp false [30,54] [46] 0 1 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [28,47] [16] 1 0 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z732 16)⟩,⟨Z1582,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u79 79) u127 127),Z1582,Z1582⟩,⟨Z2478,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2478,Z2478⟩,⟨(R (R Z3314 u126 126) u127 127),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z1019,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z1019⟩,⟨Z1833,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1833,Z1833⟩,⟨Z2647,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z2647,Z2647⟩,⟨Z3572,(zp false [6,39,51] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 55 0 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨(R u22 Z1212 22),(zp true [11,31,59] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u72 Z2084 72),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2856,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R u78 Z486 78)⟩,⟨Z1420,(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),Z1420,Z1420⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3074 u64 64),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,47] [32] 0 1 (by decide)),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1621 u79 79) u127 127),(zp true [19,22,47] [] 0 0 (by decide)),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3339,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z1083,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z1083,Z1083⟩,⟨Z1860,(zp true [22,26,28] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨Z2671,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2671,Z2671⟩,⟨Z3619,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 59 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u72 Z172 72)⟩,⟨Z1254,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1254,Z1254⟩,⟨Z2178,(zp true [28,31,35] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2878,(zp false [23,57] [46] 0 1 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [19,38] [16] 1 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.1⟩,⟨Z1471,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Z1471,Z1471⟩,⟨bk109.1.2.2.2.2.1,(zp true [31,47,55] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3103 u92 92),(zp false [3,17,20] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z979,(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z979⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [19,28,47] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3434,(zp false [3,51,54] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u79 79) u126 126),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3672,(zp false [17,20,23] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(zb 62 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z321 u8 8)⟩,⟨(R u90 Z1343 90),(zp true [11,55,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z615 u92 92),(zp true [26,31] [16] 1 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R Z615 u92 92)⟩,⟨(R Z1517 u94 94),(R (R (zp true [14,35,62] [] 0 0 (by decide)) u79 79) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3180 u64 64),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z996,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z996⟩,⟨Z1755,(zp true [19,35,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3500,(zp false [6,20,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1166,(zp true [11,22,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2008,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z2008,Z2008⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3713,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1193,(zp true [11,28,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2057,(zp true [26,35,41] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R Z2837 u127 127),(zp false [20,51] [40] 1 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(zp false [20,33,51] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1398,(R (zp true [14,22,28] [] 0 0 (by decide)) u79 79),Z1398,Z1398⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [33,53] [46] 0 1 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),(R u16 Z787 16)⟩,⟨Z1586,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u127 127),Z1586,Z1586⟩,⟨(R Z2485 u80 80),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3318,(zp false [3,24,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1027,(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z1027⟩,⟨Z1841,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨Z2652,(zp false [3,39] [46] 0 0 (by decide)),Z2652,Z2652⟩,⟨Z3579,(zp false [6,53,57] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 9 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R Z1226 u8 8),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u72 Z2094 72),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2864 u64 64),(zp false [23,30] [46] 0 1 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [14,41] [16] 1 0 (by decide)) u79 79),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u78 Z492 78)⟩,⟨Z1430,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u79 79) u126 126),Z1430,Z1430⟩,⟨Z2294,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z2294,Z2294⟩,⟨(R Z3078 u64 64),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [31,59] [32] 0 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R (R Z932 u66 66) u86 86)⟩,⟨Z1625,(zp true [19,26,35] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u102 102) u126 126),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3355,(zp false [3,30,53] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R (zp true [61,62] [32] 0 1 (by decide)) u126 126) u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1866,(zp true [22,28,31] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2675,(zp false [6,51] [46] 0 1 (by decide)),Z2675,Z2675⟩,⟨Z3635,(zp false [9,39,53] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z176,(zb 61 1 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),Z176⟩,⟨(R Z1279 u26 26),(zp true [11,38,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2203,(zp true [28,31,47] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2882,(zp false [24,53] [46] 0 1 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z567,(zp true [19,59] [16] 1 0 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z567⟩,⟨Z1490,(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),Z1490,Z1490⟩,⟨bk109.2.1.1.2.2.2,(zp true [31,55,59] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk45.2.2.2.1.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z983,(zp true [35,59] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z983⟩,⟨(R (R Z1676 u80 80) u92 92),(zp true [19,31,35] [] 0 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.1.2.2.1.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3462,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z1151,(zp true [11,19,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1944,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1944,Z1944⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3680,(zp false [17,20,39] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),(zp true [11,26] [32] 0 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R u72 Z333 72)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u102 102) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2946,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [26,41] [32] 0 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk45.1.1.2.1.1⟩,⟨(R u22 Z1528 22),(R (R (zp true [14,37,59] [] 0 0 (by decide)) u79 79) u102 102),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.2.2.1.1.1,(zp true [35,38,59] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R Z3232 u64 64),(zp false [3,20,30] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1000,(zp true [38,41] [32] 0 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z1000⟩,⟨(R Z1781 u66 66),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3517,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1176,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1176,Z1176⟩,⟨Z2018,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z2018,Z2018⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(zp false [18,51] [46] 0 1 (by decide)),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,⟨Z3719,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(zb 51 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),Z88⟩,⟨Z1199,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1199,Z1199⟩,⟨Z2066,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),Z2066,Z2066⟩,⟨Z2841,(zp false [20,53] [46] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z455,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(zp false [20,39,53] [] 0 0 (by decide)),Z455⟩,⟨(R Z1407 u92 92),(R (zp true [14,22,47] [] 0 0 (by decide)) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1590,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u79 79) u126 126),Z1590,Z1590⟩,⟨(R u49 Z2505 49),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u102 102) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z1037 u92 92),(R (zp true [47,62] [16] 0 0 (by decide)) u127 127),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R Z1037 u92 92)⟩,⟨Z1849,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨Z2660,(zp false [3,53] [46] 0 1 (by decide)),Z2660,Z2660⟩,⟨Z3586,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z141,(zb 57 3 (by decide)),(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),Z141⟩,⟨(R u72 Z1235 72),(zp true [11,35,59] [] 0 0 (by decide)),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2868,(zp false [23,39] [46] 0 1 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1434 u26 26),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk45.1.2.2.1.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3089,(zp false [3,6,51] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z958,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z958⟩,⟨Z1630,(zp true [19,26,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u102 102) u126 126) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,(zp false [3,33,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u22 Z1099 22),(R (zp true [11,14,28] [] 0 0 (by decide)) u79 79),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1879,(zp true [22,28,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2679,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2679,Z2679⟩,⟨Z3644,(zp false [17,18,20] [] 0 0 (by decide)),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(zb 61 4 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),(R u72 Z186 72)⟩,⟨(R u90 Z1286 90),(zp true [11,41,55] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2886,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2886,Z2886⟩⟩,⟨⟨Z579,(zp true [22,35] [32] 0 1 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z579⟩,⟨Z1506,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u79 79) u127 127),Z1506,Z1506⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z988,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(zp false [30,33,39] [] 0 0 (by decide)),Z988⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,31,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3467,(zp false [6,17,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z1157,(zp true [11,19,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1964,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),Z1964,Z1964⟩,⟨(R u22 Z2744 22),(zp false [17,53] [46] 0 1 (by decide)),(R u22 Z2744 22),(R u22 Z2744 22)⟩,⟨Z3686,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1360,(R (zp true [14,19,28] [] 0 0 (by decide)) u79 79),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(zp true [28,41,55] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2957,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2957,Z2957⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [35,41,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3237,(zp false [3,20,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1004,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z1004⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3533,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3533,Z3533⟩⟩,⟨⟨Z1180,(zp true [11,26,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2035,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z2035,Z2035⟩,⟨Z2797,(zp false [20,23] [40] 1 0 (by decide)),Z2797,Z2797⟩,⟨Z3735,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 1 (by decide)),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1186,(zp true [11,26,59] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2048,(zp true [26,31,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2813,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2813,Z2813⟩⟩,⟨⟨(R u72 Z389 72),(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u72 Z389 72)⟩,⟨Z1369,(R (zp true [14,19,41] [] 0 0 (by decide)) u79 79),Z1369,Z1369⟩,⟨bk107.2.1.1.2.1.2,(zp true [28,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z2972 u26 26),(zp false [30,39] [46] 0 1 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z727 16),(zp true [28,35] [32] 0 1 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z727 16)⟩,⟨Z1579,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1579,Z1579⟩,⟨Z2435,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2435,Z2435⟩,⟨(R (R Z3311 u126 126) u127 127),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z1009,(zp true [41,59] [32] 0 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z1009⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2637,(zp false [3,23] [46] 0 1 (by decide)),Z2637,Z2637⟩,⟨Z3553,(zp false [6,33,51] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 54 0 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.1.2.2⟩,⟨Z1206,(zp true [11,31,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2081,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z2081,Z2081⟩,⟨Z2850,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R Z483 u26 26)⟩,⟨Z1412,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z1412,Z1412⟩,⟨bk107.2.1.2.1.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3052,(zp false [53,57] [40] 1 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,47] [16] 0 0 (by decide)),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1603,(zp true [19,22,31] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u102 102) u126 126),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3333,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1044 22),(R (zp true [55,61] [16] 0 0 (by decide)) u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1856,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨Z2666,(zp false [6,23] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨Z3614,(zp false [9,23,53] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,(m.conC 8 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z165⟩,⟨(R u72 Z1246 72),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2175,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z2175,Z2175⟩,⟨Z2874,(zp false [23,53] [46] 0 1 (by decide)),Z2874,Z2874⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u79 79) u126 126),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.1.1⟩,⟨Z1466,(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),Z1466,Z1466⟩,⟨bk45.2.1.1.2.2.2,(zp true [31,41,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3100 u92 92),(zp false [3,9,39] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z969,(zp true [35,38] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z969⟩,⟨(R u16 Z1642 16),(zp true [19,28,35] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.2.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3418,(zp false [3,39,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [11,14,47] [] 0 0 (by decide)) u79 79),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1888,(zp true [22,31,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3656,(zp false [17,18,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z300,(zb 62 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z300⟩,⟨Z1306,(zp true [11,47,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2891,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2891,Z2891⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [22,59] [32] 0 1 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1514 u94 94),(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z2329,Z2329⟩,⟨Z3165,(zp false [3,18,39] [] 0 0 (by decide)),Z3165,Z3165⟩⟩,⟨⟨Z993,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(zp false [30,39,53] [] 0 0 (by decide)),Z993⟩,⟨Z1748,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1748,Z1748⟩,⟨Z2575,(zp true [47,55,59] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3495,(zp false [6,20,23] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1162,(zp true [11,22,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R Z1969 u6 6),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u22 Z2752 22),(zp false [18,20] [40] 1 0 (by decide)),(R u22 Z2752 22),(R u22 Z2752 22)⟩,⟨Z3708,(zp false [17,23,39] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 10 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1190,(zp true [11,28,35] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2052,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z2052,Z2052⟩,⟨Z2823,(zp false [20,33] [40] 1 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u72 Z398 72),(zp true [11,59] [16] 1 0 (by decide)),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u72 Z398 72)⟩,⟨Z1385,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u126 126),Z1385,Z1385⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u90 Z2992 90),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z750,(zp true [28,47] [32] 0 1 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z750⟩,⟨Z1583,(R (zp true [14,47,55] [] 0 0 (by decide)) u79 79),Z1583,Z1583⟩,⟨Z2482,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2482,Z2482⟩,⟨(R Z3315 u127 127),(zp false [3,23,53] [] 0 0 (by decide)),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z1021,(zp true [47,55] [32] 0 1 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z1021⟩,⟨Z1837,(zp true [19,41,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2648,(zp false [3,30] [46] 0 1 (by decide)),Z2648,Z2648⟩,⟨Z3574,(zp false [6,39,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 55 1 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1214 22),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u72 Z2085 72),(zp true [26,41,47] [] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2859,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [14,37] [16] 1 0 (by decide)) u79 79) u102 102),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R u90 Z488 90)⟩,⟨Z1421,(R (zp true [14,26,47] [] 0 0 (by decide)) u79 79),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3075 u64 64),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z883,(zp true [31,55] [16] 1 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z883⟩,⟨(R (R Z1622 u79 79) u127 127),(zp true [19,22,55] [] 0 0 (by decide)),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨bk113.1.1.2.1.1,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u102 102) u126 126),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3351,(zp false [3,30,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1862,(zp true [22,26,31] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2672,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z2672,Z2672⟩,⟨Z3620,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(m.conC 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u72 Z173 72)⟩,⟨(R Z1275 u26 26),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2179,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z2179,Z2179⟩,⟨Z2879,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,38] [32] 0 1 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨Z1475,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u79 79) u102 102),Z1475,Z1475⟩,⟨bk109.1.2.2.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3104 u92 92),(zp false [3,17,23] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z980,(zp true [35,59] [16] 0 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z980⟩,⟨(R (R Z1673 u92 92) u94 94),(zp true [19,28,59] [] 0 0 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3437,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u79 79) u127 127),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3674,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),(zp false [20,23,53] [] 0 0 (by decide)),(R Z323 u8 8)⟩,⟨(R u90 Z1353 90),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),(R (R Z616 u80 80) u92 92)⟩,⟨Z1518,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u79 79) u102 102),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3181 u64 64),(zp false [3,20,23] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,(R (R (zp true [37,61] [16] 1 0 (by decide)) u102 102) u126 126),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z997⟩,⟨Z1756,(zp true [19,35,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.1.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3503,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩,⟨⟨Z1167,(zp true [11,22,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2012,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z2012,Z2012⟩,⟨(R (R Z2783 u86 86) u102 102),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3715,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 4 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1194,(zp true [11,28,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2060,(zp true [26,35,59] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2838 u127 127),(zp false [20,51] [46] 0 1 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),(zp false [20,33,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1399,(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),Z1399,Z1399⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),(R u16 Z796 16)⟩,⟨Z1587,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1587,Z1587⟩,⟨(R Z2486 u80 80),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3319,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1028,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(zp false [51,54,57] [] 0 0 (by decide)),Z1028⟩,⟨Z1843,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1843,Z1843⟩,⟨Z2653,(zp false [3,39] [46] 0 1 (by decide)),Z2653,Z2653⟩,⟨Z3581,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 55 4 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1232,(zp true [11,35,41] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u72 Z2095 72),(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2865 u64 64),(zp false [23,33] [40] 1 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1431,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u79 79) u127 127),Z1431,Z1431⟩,⟨bk45.1.2.2.2.2.2,(zp true [31,38,41] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3079,(zp false [3,6,30] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨Z936,(R (zp true [31,61] [16] 0 0 (by decide)) u126 126),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z936⟩,⟨Z1626,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1626,Z1626⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u127 127),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3357,(zp false [3,30,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z1094 u69 69),(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1867,(zp true [22,28,38] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2676,(zp false [6,53] [40] 1 0 (by decide)),Z2676,Z2676⟩,⟨Z3637,(zp false [9,51,53] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z177,(m.conC 7 (by decide)),(zp false [18,33,53] [] 0 0 (by decide)),Z177⟩,⟨(R u90 Z1281 90),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2204,(zp true [28,31,55] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2883,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z570 16),(zp true [19,59] [32] 0 1 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u16 Z570 16)⟩,⟨Z1492,(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),Z1492,Z1492⟩,⟨bk109.2.1.1.1.2,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk45.2.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨Z984,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z984⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3463,(zp false [6,17,20] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z1154,(zp true [11,19,35] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1946,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z1946,Z1946⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3682,(zp false [17,20,51] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [11,28] [16] 1 0 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u72 Z336 72)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk107.1.2.2.1.2.1,(zp true [28,38,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2947,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [26,47] [16] 1 0 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),bk45.1.1.1.2.2.2⟩,⟨(R u22 Z1534 22),(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u102 102) u126 126),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3234 u64 64),(zp false [3,20,33] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1001,(zp true [38,47] [32] 0 1 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),Z1001⟩,⟨(R (R Z1782 u66 66) u102 102),(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3519,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z1177,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z1177,Z1177⟩,⟨Z2020,(zp true [26,28,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2787,(zp false [18,53] [40] 1 0 (by decide)),Z2787,Z2787⟩,⟨Z3721,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1201,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z1201,Z1201⟩,⟨(R Z2072 u8 8),(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2843,(zp false [20,53] [46] 0 1 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z459,(R (zp true [14,22] [32] 0 1 (by decide)) u79 79),(zp false [20,39,54] [] 0 0 (by decide)),Z459⟩,⟨(R Z1408 u92 92),(R (zp true [14,22,55] [] 0 0 (by decide)) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.2.1.1.1,(zp true [31,35,47] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,38] [16] 1 0 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1591,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u79 79) u127 127),Z1591,Z1591⟩,⟨bk113.1.1.1.2.1,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u102 102) u127 127),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3325,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z1038,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z1038⟩,⟨Z1850,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1850,Z1850⟩,⟨Z2661,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2661,Z2661⟩,⟨Z3589,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,(m.conC 2 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z161⟩,⟨Z1236,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1236,Z1236⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2869,(zp false [23,51] [40] 1 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z512,(R (zp true [14,59] [16] 1 0 (by decide)) u79 79),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z512⟩,⟨(R Z1435 u26 26),(R (zp true [14,28,38] [] 0 0 (by decide)) u79 79),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.2.1.1,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3090,(zp false [3,6,54] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨Z959,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z959⟩,⟨(R u16 Z1631 16),(zp true [19,26,59] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,(zp true [38,41,59] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3385,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1884,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1884,Z1884⟩,⟨Z2680,(zp false [9,20] [40] 1 0 (by decide)),Z2680,Z2680⟩,⟨Z3649,(zp false [17,18,23] [] 0 0 (by decide)),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z187,(zb 61 5 (by decide)),(zp false [18,53,57] [] 0 0 (by decide)),Z187⟩,⟨(R u90 Z1287 90),(zp true [11,41,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2887,(R (zp false [27,53] [40] 0 0 (by decide)) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R u16 Z582 16)⟩,⟨Z1507,(R (R (zp true [14,35,37] [] 0 0 (by decide)) u79 79) u102 102),Z1507,Z1507⟩,⟨bk109.1.2.1.2.1,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,18,20] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z989,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(zp false [30,33,51] [] 0 0 (by decide)),Z989⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,31,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3472,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z3472,Z3472⟩⟩,⟨⟨Z1158,(zp true [11,19,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R Z1965 u6 6),(R (R (zp true [22,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u22 Z2747 22),(zp false [17,54] [46] 0 1 (by decide)),(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3690,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [11,35] [32] 0 1 (by decide)),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1361,(R (zp true [14,19,31] [] 0 0 (by decide)) u79 79),Z1361,Z1361⟩,⟨bk107.2.1.1.2.1.1,(zp true [28,41,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2958,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk109.1.1.1.2.2.2⟩,⟨Z1575,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3307,(zp false [3,20,54] [] 0 0 (by decide)),Z3307,Z3307⟩⟩,⟨⟨Z1005,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z1005⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,18] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3545,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z1181,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1181,Z1181⟩,⟨Z2043,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z2043,Z2043⟩,⟨Z2805,(zp false [20,23] [46] 0 1 (by decide)),Z2805,Z2805⟩,⟨Z3737,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 47 2 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1187,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨Z2049,(zp true [26,31,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2817,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2817,Z2817⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1371,(R (zp true [14,19,47] [] 0 0 (by decide)) u79 79),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2976 90),(zp false [30,51] [46] 0 1 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),(R u16 Z729 16)⟩,⟨Z1580,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1580,Z1580⟩,⟨(R u16 Z2453 16),(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R (R Z3312 u126 126) u127 127),(zp false [3,23,33] [] 0 0 (by decide)),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z1016,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(zp false [39,53,57] [] 0 0 (by decide)),Z1016⟩,⟨bk107.1.1.2.2.2.2,(zp true [19,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2645,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2645,Z2645⟩,⟨Z3555,(zp false [6,33,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 3 (by decide)),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.2⟩,⟨Z1208,(zp true [11,31,47] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨(R u72 Z2082 72),(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2852,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),(zp false [20,53,54] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1418,(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),Z1418,Z1418⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3067,(zp false [53,57] [46] 0 1 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,47] [16] 1 0 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1609,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1609,Z1609⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3335,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u22 Z1051 22),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1858,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z1858,Z1858⟩,⟨Z2667,(zp false [6,23] [46] 0 1 (by decide)),Z2667,Z2667⟩,⟨Z3616,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 59 3 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z166 u8 8)⟩,⟨(R u72 Z1247 72),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2176,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z2176,Z2176⟩,⟨Z2875,(zp false [23,54] [46] 0 1 (by decide)),Z2875,Z2875⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [14,62] [16] 1 0 (by decide)) u79 79) u127 127),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.2.1⟩,⟨Z1467,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2312 45),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u92 92),(zp false [3,9,53] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z970,(zp true [35,41] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z970⟩,⟨(R Z1647 u64 64),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.1.2.2.2.1,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3432,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1110 22),(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1889,(zp true [22,31,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3658,(zp false [17,18,53] [] 0 0 (by decide)),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z317,(zb 62 3 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z317⟩,⟨(R u90 Z1341 90),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2892,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z2892,Z2892⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(zp false [23,51,53] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨(R Z1515 u94 94),(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3176,(zp false [3,18,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z994,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z994⟩,⟨Z1749,(zp true [19,35,38] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3496,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1163,(zp true [11,22,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1996,(zp true [22,47,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u22 Z2754 22),(zp false [18,23] [40] 1 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3710,(zp false [17,23,51] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zb 48 0 (by decide)),(zp false [17,33,53] [] 0 0 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1191,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1191,Z1191⟩,⟨Z2054,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z2054,Z2054⟩,⟨(R Z2834 u127 127),(zp false [20,39] [40] 1 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zp true [11,59] [32] 0 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R (R u72 Z404 72) u80 80)⟩,⟨Z1386,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u79 79) u127 127),Z1386,Z1386⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z2993 u126 126),(zp false [33,53] [40] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [28,55] [32] 0 1 (by decide)),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),(R u16 Z783 16)⟩,⟨Z1584,(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),Z1584,Z1584⟩,⟨(R Z2483 u80 80),(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3316 u126 126),(zp false [3,23,54] [] 0 0 (by decide)),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z1022,(zp true [47,59] [16] 1 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z1022⟩,⟨Z1838,(zp true [19,41,55] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2650,(zp false [3,39] [40] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3575,(zp false [6,51,54] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 55 2 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1216 22),(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2092,(zp true [26,41,55] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨(R Z2861 u64 64),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z489,(R (R (zp true [14,37] [32] 0 1 (by decide)) u79 79) u102 102),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z489⟩,⟨Z1422,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1422,Z1422⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3076,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z907 u26 26),(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R Z907 u26 26)⟩,⟨(R (R Z1623 u79 79) u127 127),(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3352,(zp false [3,30,39] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R Z1090 u86 86),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1863,(zp true [22,26,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2673,(zp false [6,30] [46] 0 1 (by decide)),Z2673,Z2673⟩,⟨Z3632,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(m.conC 1 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u72 Z174 72)⟩,⟨(R Z1276 u26 26),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2201,(zp true [28,31,38] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2880,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R Z559 u79 79),(zp true [19,47] [16] 1 0 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z559 u79 79)⟩,⟨Z1477,(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),Z1477,Z1477⟩,⟨bk109.2.1.1.1.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3105,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z981,(zp true [35,59] [16] 1 0 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z981⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3439,(zp false [3,53,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1148,(zp true [11,19,22] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk45.1.1.2.2.2.1,(zp true [22,35,38] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3675,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(zp true [11,22] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z325 u8 8)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(zp false [23,53,54] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92)⟩,⟨(R u22 Z1521 22),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u102 102),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.2.1.2.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3182 u64 64),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,(R (R (zp true [37,61] [32] 0 1 (by decide)) u102 102) u126 126),(zp false [33,39,51] [] 0 0 (by decide)),Z998⟩,⟨(R (R Z1779 u66 66) u102 102),(zp true [19,35,59] [] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3505,(zp false [6,23,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1168,(zp true [11,22,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2015,(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),Z2015,Z2015⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,⟨Z3716,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 5 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1195,(zp true [11,28,55] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2061,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z2061,Z2061⟩,⟨(R Z2839 u127 127),(zp false [20,53] [40] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.1.2.1⟩,⟨Z1403,(R (zp true [14,22,38] [] 0 0 (by decide)) u79 79),Z1403,Z1403⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [39,53] [46] 0 1 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(zp true [31,35] [32] 0 1 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1588,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u126 126),Z1588,Z1588⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3320,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z1031,(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z1031⟩,⟨Z1844,(zp true [19,47,55] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨Z2654,(zp false [3,51] [46] 0 1 (by decide)),Z2654,Z2654⟩,⟨Z3582,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 0 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.2⟩,⟨(R u72 Z1233 72),(zp true [11,35,47] [] 0 0 (by decide)),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2096 u102 102),(zp true [26,47,55] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2866 u64 64),(zp false [23,33] [46] 0 1 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [14,47] [32] 0 1 (by decide)) u79 79),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),(R u78 Z498 78)⟩,⟨Z1432,(R (zp true [14,28,31] [] 0 0 (by decide)) u79 79),Z1432,Z1432⟩,⟨bk45.1.2.2.2.1,(zp true [31,38,47] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3080,(zp false [3,6,33] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z941,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z941⟩,⟨Z1627,(zp true [19,26,38] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u102 102) u126 126),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3359,(zp false [3,33,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u22 Z1096 22),(R (zp true [11,14,22] [] 0 0 (by decide)) u79 79),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1875,(zp true [22,28,41] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2677,(zp false [6,53] [46] 0 1 (by decide)),Z2677,Z2677⟩,⟨Z3639,(zp false [9,53,57] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(zb 61 2 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),(R u72 Z184 72)⟩,⟨(R u90 Z1283 90),(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2205,(zp true [28,31,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2884,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u16 Z576 16),(zp true [22,26] [32] 0 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1503,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z985,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z985⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,31,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3464,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1155,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1155,Z1155⟩,⟨Z1949,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1949,Z1949⟩,⟨Z2731,(zp false [17,51] [46] 0 1 (by decide)),Z2731,Z2731⟩,⟨Z3683,(zp false [17,20,53] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z345,(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z345⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [14,19,22] [] 0 0 (by decide)) u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(zp true [28,38,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2949,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.1.1.1.2.2.1⟩,⟨Z1572,(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u79 79) u102 102) u127 127),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [35,41,47] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3235 u64 64),(zp false [3,20,39] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1002,(zp true [38,55] [32] 0 1 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),Z1002⟩,⟨Z1784,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨bk113.2.1.2.1.1,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u126 126) u127 127),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3528,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3528,Z3528⟩⟩,⟨⟨Z1178,(zp true [11,26,28] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2021,(zp true [26,28,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2795,(zp false [18,53] [46] 0 1 (by decide)),Z2795,Z2795⟩,⟨Z3722,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(zb 51 3 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.1⟩,⟨(R u22 Z1202 22),(zp true [11,31,35] [] 0 0 (by decide)),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2074 u8 8),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2844,(zp false [20,54] [40] 1 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z463,(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z463⟩,⟨(R Z1409 u92 92),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.2.2,(zp true [31,35,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [51,54] [40] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1592,(R (R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u126 126) u127 127),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3326,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z1040 u92 92),(R (zp true [47,62] [32] 0 0 (by decide)) u127 127),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),(R Z1040 u92 92)⟩,⟨Z1851,(zp true [19,55,59] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨Z2662,(zp false [6,17] [46] 0 1 (by decide)),Z2662,Z2662⟩,⟨Z3591,(zp false [9,20,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 59 0 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R Z162 u8 8)⟩,⟨(R u72 Z1237 72),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [26,55,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2870,(zp false [23,51] [46] 0 1 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk43.1.1.1.1.1⟩,⟨(R Z1436 u26 26),(R (zp true [14,28,41] [] 0 0 (by decide)) u79 79),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3092,(zp false [3,9,20] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z960,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z960⟩,⟨(R u16 Z1633 16),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3386,(zp false [3,39,51] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1885,(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),Z1885,Z1885⟩,⟨Z2681,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2681,Z2681⟩,⟨Z3652,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(zb 62 0 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R Z191 u66 66)⟩,⟨(R u90 Z1290 90),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,35,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2888,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z589,(zp true [22,41] [32] 0 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),Z589⟩,⟨Z1509,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),Z1509,Z1509⟩,⟨bk109.1.2.1.1.2,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z990,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(zp false [30,33,53] [] 0 0 (by decide)),Z990⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,31,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3488,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1159,(zp true [11,19,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R Z1966 u6 6),(zp true [22,38,47] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2748,(zp false [17,57] [46] 0 1 (by decide)),Z2748,Z2748⟩,⟨Z3691,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1362,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2960,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(zp false [24,30,53] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1576,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u79 79) u126 126),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3308,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z3308,Z3308⟩⟩,⟨⟨Z1006,(zp true [41,47] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z1006⟩,⟨Z1807,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1807,Z1807⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3547,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3547,Z3547⟩⟩,⟨⟨Z1182,(zp true [11,26,41] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2044,(zp true [26,31,35] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2806,(zp false [20,24] [40] 1 0 (by decide)),Z2806,Z2806⟩,⟨Z3739,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
