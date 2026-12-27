import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s25818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79169333723152) (lf 57349) (lf 57349)) (node (lf 88521357615255) (lf 918821190502694940) (lf 88521357615255) (lf 88521357615255)) (node (lf 128106595147913) (lf 114358336749576) (lf 128106595147913) (lf 128106595147913)) (lf 15638241449)) (node (node (lf 84122371432583) (lf 900827138461597726) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342749833) (lf 6862963501421172195358) (lf 11342749833) (lf 11342749833)) (node (lf 131405532717199) (lf 828753601639153702) (lf 131405532717199) (lf 131405532717199)) (lf 13724904574675183108148)) (node (node (lf 9731956875) (lf 13087146080) (lf 9731956875) (lf 9731956875)) (node (lf 1089970077883973778) (lf 810742499248603180) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038938879508502) (lf 130853293113386) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3178773)) (node (node (lf 954862087049461892) (lf 918817891967795224) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 113258019946574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 942183) (lf 3359055))) (node (node (node (lf 1597587) (lf 878296495538143256) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 918828887084204060) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 101164465455116) (lf 1663051) (lf 1663051)) (lf 15772246187)) (node (node (lf 7379454317793297612932) (lf 954870334661230632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 837756398552432670) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 16375873652) (lf 53331750412305) (lf 53331750412305)) (lf 15638143161)) (node (node (lf 10035389073414974177288) (lf 837748699420655632) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 7822257255745224917044) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777877) (lf 8781505964177399201848) (lf 1777877) (lf 1777877)) (lf 3359007)) (node (node (lf 10330428896601853558792) (lf 6641584554839210524696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 127557510103144) (lf 1614019) (lf 1614019)) (lf 8929278100447367282850) (lf 3539291))) (node (node (node (lf 13221568645) (lf 89620801110044) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 927843783054671900) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114947140) (lf 93468018163726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1067481769849749676)) (node (node (lf 1155085) (lf 107214464090164) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 927828392173748254) (lf 15906218125) (lf 15906218125)) (node (lf 114912858284177) (lf 114360215797796) (lf 114912858284177) (lf 114912858284177)) (lf 2056431)) (node (node (lf 14027071633) (lf 711647914283483152) (lf 14027071633) (lf 14027071633)) (node (lf 3825623063) (lf 98964368916532) (lf 3825623063) (lf 3825623063)) (node (lf 1810587) (lf 129756331606096) (lf 1810587) (lf 1810587)) (lf 3162411)) (node (node (lf 119309428072601) (lf 810731504132325400) (lf 119309428072601) (lf 119309428072601)) (node (lf 117111747289221) (lf 15973638254) (lf 117111747289221) (lf 117111747289221)) (lf 16443613413) (lf 3309929))) (node (node (node (lf 10134610055) (lf 116561319460892) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 113257214492700) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 91269397528596) (lf 130305886822541) (lf 130305886822541)) (lf 13577312605488510992464)) (node (node (lf 112709673787525) (lf 109964249923656) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419471) (lf 774711503206318120) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632900) (lf 114360350015526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227913)) (node (node (lf 46732801187861) (lf 900799096754339856) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973658265) (lf 918844281589432392) (lf 101716973658265) (lf 101716973658265)) (lf 8389369933) (lf 3440961)) (node (node (lf 10671579283) (lf 918817895189413912) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 1062937482117349384) (lf 13893165191) (lf 13893165191)) (lf 15503777959) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 810737552788455440) (lf 1106053) (lf 1106053)) (node (lf 720663361889681550) (lf 86869740339228) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128107668906181) (lf 134149546344456) (lf 128107668906181) (lf 128107668906181)) (lf 1925227)) (node (node (lf 110512261111943) (lf 927848736225869854) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524425) (lf 774706005648179230) (lf 12416524425) (lf 12416524425)) (node (lf 1071971074416656526) (lf 11409817642) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443662517)) (node (node (lf 10671480971) (lf 13087244384) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 918828888426643500) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 107764085456946) (lf 1728711) (lf 1728711)) (lf 3326229)) (node (node (lf 1677910023) (lf 83571205439512) (lf 1677910023) (lf 1677910023)) (node (lf 516127) (lf 8322416736) (lf 516127) (lf 516127)) (lf 1990885) (lf 3211601))) (node (node (node (lf 1409359877) (lf 900827138058944536) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 94565516541980) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 104463000387596) (lf 13893214411) (lf 13893214411)) (lf 68727060930661)) (node (node (lf 2885787659) (lf 918841537910636588) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 7600959365160463040542) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 1062977066146562152) (lf 44535388905489) (lf 44535388905489)) (lf 8389615675)) (node (node (lf 9731956877) (lf 79171279880208) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 7600977391653600460852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777817) (lf 8707800052675719594040) (lf 1777817) (lf 1777817)) (lf 3522847)) (node (node (lf 10330573028832560971784) (lf 6641602569237720039448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 14161330214) (lf 46734412161093) (lf 46734412161093)) (lf 7047258181) (lf 3440993))) (node (node (node (lf 11074183301) (lf 94568939094044) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 102262903357468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323595) (lf 107761669537806) (lf 130306155323595) (lf 130306155323595)) (lf 1648379043718709350)) (node (node (lf 15944059559941) (lf 918841538850160698) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564843) (lf 954849990743326750) (lf 1564843) (lf 1564843)) (node (lf 941365585509941392) (lf 134151425392676) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162371)) (node (node (lf 10403094675) (lf 774698309066784784) (lf 10403094675) (lf 10403094675)) (node (lf 7986470969) (lf 900822188377571386) (lf 7986470969) (lf 7986470969)) (node (lf 2056395) (lf 130857453863016) (lf 2056395) (lf 2056395)) (lf 3326251)) (node (node (lf 7969822190145161576596) (lf 7822257240352062128152) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670170696942895236) (lf 1062965523690389572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547813) (lf 3162479))) (node (node (node (lf 7305658333200028598407) (lf 10939662364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 7516979228) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 104463537258516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657386792527921232)) (node (node (lf 918813498284261508) (lf 112156629106723) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1384593) (lf 810740300225347624) (lf 1384593) (lf 1384593)) (node (lf 9003002018649834406084) (lf 134151559610406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195149)) (node (node (lf 83418980840616371656237060) (lf 954842292282884112) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716906541208) (lf 109958679756872) (lf 101716906541208) (lf 101716906541208)) (lf 14832795852) (lf 3547567)) (node (node (lf 12550627467) (lf 927825094444171288) (lf 12550627467) (lf 12550627467)) (node (lf 44535120437257) (lf 8781388844198808289288) (lf 44535120437257) (lf 44535120437257)) (lf 62129454227497) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 89619862126608) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 927833887449874460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128107132035209) (lf 81373255860236) (lf 128107132035209) (lf 128107132035209)) (lf 7449960491)) (node (node (lf 110511187370117) (lf 107212987695134) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 7600869293167915466782) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523156041) (lf 1044936279357980728) (lf 44535523156041) (lf 44535523156041)) (lf 1103514964915290292)) (node (node (lf 13892706439) (lf 6862873421732043227152) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 954857685445673004) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 104465953177656) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 10268893331) (lf 6862900447727854010392) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 950373879980359692) (lf 12819325087) (lf 12819325087)) (lf 1990887) (lf 3424597))) (node (node (node (lf 2483134469) (lf 89620398997528) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 918833285130780700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634004080183119200394) (lf 129751768203276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930605)) (node (node (lf 10403029131) (lf 107213927219244) (lf 10403029131) (lf 10403029131)) (node (lf 1351139264859291684) (lf 900806795214782494) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 62128917192777) (lf 8781397866791225835556) (lf 62128917192777) (lf 62128917192777)) (lf 2056427)) (node (node (lf 14026940559) (lf 6641539514444890226704) (lf 14026940559) (lf 14026940559)) (node (lf 828761849185206420) (lf 7822347327737772490804) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1007699) (lf 129755123646526) (lf 1007699) (lf 1007699)) (lf 3260709)) (node (node (lf 88520954929289) (lf 7822194189957278826520) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681115941660810297348) (lf 950373882933149752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693605) (lf 3539297))) (node (node (node (lf 1105927) (lf 102265520603164) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 109958679560220) (lf 11342766215) (lf 11342766215)) (node (lf 121510062301381) (lf 130851414065166) (lf 121510062301381) (lf 121510062301381)) (lf 16040911055)) (node (node (lf 42333143932933) (lf 107214866743354) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368207) (lf 6641602578033813061672) (lf 1368207) (lf 1368207)) (node (lf 696403) (lf 8781695104366632828964) (lf 696403) (lf 696403)) (lf 3285391)) (node (node (lf 1220629) (lf 810727105280507920) (lf 1220629) (lf 1220629)) (node (lf 466997) (lf 927843784262795322) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 8707800059272789360708) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 1269787) (lf 7600959361861928157208) (lf 1269787) (lf 1269787)) (node (lf 6912811079) (lf 78074452492296) (lf 6912811079) (lf 6912811079)) (lf 7986815079) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 13087244316) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 6641584558137745408030) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 129752305074196) (lf 1695823) (lf 1695823)) (lf 16443662515)) (node (node (lf 918828891648401540) (lf 112163273277516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187603) (lf 918826689403387944) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 8781695105466144456742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162383)) (node (node (lf 99516071190661) (lf 79173159485456) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104751532957843482) (lf 954875277631717452) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 12986944728738600517712) (lf 3260741)) (node (node (lf 1279072873654468628) (lf 83570400690200) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135164195684672269221896) (lf 8781397851398063046664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 108807456308923179341512744) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 107212584484888) (lf 1597575) (lf 1597575)) (node (lf 10805821592) (lf 92367298560028) (lf 10805821592) (lf 10805821592)) (node (lf 8560226109437932765320) (lf 7231862344203410636812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726059)) (node (node (lf 110512261243017) (lf 107212987924510) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736881380117200906) (lf 810734802667208734) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412361) (lf 13959954512) (lf 53331750412361) (lf 53331750412361)) (lf 16443580633)) (node (node (lf 9346855575561) (lf 711647907975233552) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 94566322274348) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 129754720993336) (lf 6510288969) (lf 6510288969)) (lf 3440925)) (node (node (lf 10671546503) (lf 711652310450946072) (lf 10671546503) (lf 10671546503)) (node (lf 2621502) (lf 116009483894820) (lf 2621502) (lf 2621502)) (lf 1925315) (lf 3424599))) (node (node (node (lf 4630814725) (lf 83570400452632) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 98963563118620) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162629) (lf 10738581518) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029)) (node (node (lf 11476787339) (lf 837768497676632116) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 918821192918990878) (lf 15906218155) (lf 15906218155)) (node (lf 101553310987325458780586000) (lf 7674674287159932289060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1711436586065756268)) (node (node (lf 114909770817677) (lf 7600770206279531741200) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098977826827436180) (lf 954862083492184116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 127556503011396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211559)) (node (node (lf 101715631349909) (lf 6862999526919656341528) (lf 101715631349909) (lf 101715631349909)) (node (lf 112713432342661) (lf 14161576004) (lf 112713432342661) (lf 112713432342661)) (lf 15906709733) (lf 3342691))) (node (node (node (lf 9597689991) (lf 113262784528412) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 112157702848540) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301325) (lf 10738630676) (lf 121510062301325) (lf 121510062301325)) (lf 62129856946281)) (node (node (lf 81000834017446539126980612) (lf 102265521143866) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958031) (lf 7600833269868454576168) (lf 1958031) (lf 1958031)) (node (lf 1728659) (lf 7674674288259443916838) (lf 1728659) (lf 1728659)) (lf 3350935)) (node (node (lf 29139004497941) (lf 7822257235954015617040) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 954865383906115642) (lf 3825541145) (lf 3825541145)) (lf 6510321693) (lf 3506491)) (node (node (lf 3959660571) (lf 7600977376260437671960) (lf 3959660571) (lf 3959660571)) (node (lf 13893181639) (lf 747685508200841224) (lf 13893181639) (lf 13893181639)) (lf 16040927463) (lf 3506545))) (node (node (node (lf 79790579942186610048679940) (lf 810737553727979550) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 7822176178857304195102) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 11007164452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329415253)) (node (node (lf 9961376916589078724614) (lf 116561319559252) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 102816485367955) (lf 92367299018792) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 107763548586026) (lf 729111) (lf 729111)) (lf 3326223)) (node (node (lf 810731505810817156) (lf 774702701744455704) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078634) (lf 112158508318796) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457315920) (lf 3539273)) (node (node (lf 10551960965571011592206) (lf 774706000279355420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 7674674271766769500168) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 107212047613968) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 954849988058529820) (lf 88521357615247) (lf 88521357615247)) (node (lf 119311039013061) (lf 127552476479496) (lf 119311039013061) (lf 119311039013061)) (lf 128108474212521)) (node (node (lf 110510650499207) (lf 918823944785068062) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637749925) (lf 7822194193255813709854) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 11141382182) (lf 131405532684431) (lf 131405532684431)) (lf 112434676543674628493180980)) (node (node (lf 10671497359) (lf 8322285603) (lf 10671497359) (lf 10671497359)) (node (lf 8929061900174174208146) (lf 7822257251347178405932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777875) (lf 134151828045866) (lf 1777875) (lf 1777875)) (lf 3227925)) (node (node (lf 954862087250813060) (lf 954846689523630104) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 116555749523540) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 810737553325326360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 927836086473162780) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 7231952416195958210572) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610)) (node (node (lf 7379454317793767399558) (lf 92369916264488) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 837756399626174494) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 936853186835775550) (lf 62127843434513) (lf 62127843434513)) (lf 134155989614776)) (node (node (lf 1225023080250851340) (lf 900799095143366672) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 837768493180338228) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368537) (lf 7674728341350577111096) (lf 14564368537) (lf 14564368537)) (lf 3408159)) (node (node (lf 10330573011789929414664) (lf 6862945483724127797272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630403) (lf 950360687451242532) (lf 1630403) (lf 1630403)) (lf 1876069) (lf 3318163))) (node (node (node (lf 10000375941) (lf 107212987154460) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 954865381221548060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344237589254090412032012) (lf 101164599672846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307833036972)) (node (node (lf 15944059559947) (lf 98966986162228) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 927828392979054622) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724066449) (lf 127554355527716) (lf 114912724066449) (lf 114912724066449)) (lf 2056383)) (node (node (lf 1204243) (lf 6862945479326081286160) (lf 1204243) (lf 1204243)) (node (lf 7986421811) (lf 7600959380553625829434) (lf 7986421811) (lf 7986421811)) (node (lf 1728715) (lf 130855843250256) (lf 1728715) (lf 1728715)) (lf 3195179)) (node (node (lf 119309428007049) (lf 7379535382582227583000) (lf 119309428007049) (lf 119309428007049)) (node (lf 125907840311429) (lf 16376291444) (lf 125907840311429) (lf 125907840311429)) (lf 15906676933) (lf 3342697))) (node (node (node (lf 13355835527) (lf 10939531292) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 113258019799068) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 93468420816916) (lf 130306960629901) (lf 130306960629901)) (lf 1657386792662171752)) (node (node (lf 112711552868493) (lf 109964250021960) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176328683662) (lf 6862999535715749363752) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762089264516544363790356) (lf 127554489745446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293449)) (node (node (lf 83418980732527781374738436) (lf 7822347307946563190800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 918844283468480584) (lf 12416622761) (lf 12416622761)) (lf 6241755165) (lf 3473729)) (node (node (lf 10671579275) (lf 7822347312344609701912) (lf 10671579275) (lf 10671579275)) (node (lf 8486430125394151096454) (lf 90169080578056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071984270166769830) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 837759150552727568) (lf 1138821) (lf 1138821)) (node (lf 855771900802187414) (lf 774711497837576220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 128106595131529) (lf 8560226073697495678984) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939)) (node (node (lf 84122371432581) (lf 954852741804097566) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637881001) (lf 6862999530218191224862) (lf 15637881001) (lf 15637881001)) (node (lf 1071971074416623758) (lf 11946688562) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16443547861)) (node (node (lf 13892706443) (lf 13087244400) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 918828890305691692) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 127555295051826) (lf 1728663) (lf 1728663)) (lf 3375385)) (node (node (lf 204823) (lf 6198817661073102192664) (lf 204823) (lf 204823)) (node (lf 4228341791) (lf 14161084424) (lf 4228341791) (lf 4228341791)) (lf 1876163) (lf 3244369))) (node (node (node (lf 2483101701) (lf 918841536568459288) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 94566321848348) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 107761535320076) (lf 15772262603) (lf 15772262603)) (lf 62129722662989)) (node (node (lf 1812062219) (lf 954857689941966892) (lf 1812062219) (lf 1812062219)) (node (lf 59926403964965) (lf 7822320294045380313118) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192781) (lf 91270471270436) (lf 62128917192781) (lf 62128917192781)) (lf 8255332411)) (node (node (lf 9731956873) (lf 79172353622032) (lf 9731956873) (lf 9731956873)) (node (lf 101716973625493) (lf 7822338320538517733428) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 107764890763326) (lf 761931) (lf 761931)) (lf 3178789)) (node (node (lf 88520954929301) (lf 6862963498122637312024) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412128261) (lf 14161362986) (lf 46734412128261) (lf 46734412128261)) (lf 7047258149) (lf 3473761))) (node (node (node (lf 13221666949) (lf 107213926793244) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 927851479636181020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 114358739402766) (lf 114912724082829) (lf 114912724082829)) (lf 13503521126143666995278)) (node (node (lf 24740957921293) (lf 927848738104918074) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400975) (lf 86868935573534) (lf 1400975) (lf 1400975)) (node (lf 114912791199888) (lf 7674728330355460833316) (lf 114912791199888) (lf 114912791199888)) (lf 3195139)) (node (node (lf 12013707411) (lf 6862999522521609830416) (lf 12013707411) (lf 12013707411)) (node (lf 4228276263) (lf 7822338323837052616762) (lf 4228276263) (lf 4228276263)) (node (lf 1663131) (lf 134155988795496) (lf 1663131) (lf 1663131)) (lf 3391789)) (node (node (lf 7969822186296669536392) (lf 837753100017549336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172895966150788) (lf 1062965524495695952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369543845) (lf 3285391))) (node (node (node (lf 1122313) (lf 7516741660) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 8322285596) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 107762072190996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1990771)) (node (node (lf 7527046280383705464964) (lf 112156629106755) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11544101008) (lf 7822257249148155150376) (lf 11544101008) (lf 11544101008)) (node (lf 8117540287063797563540) (lf 7674701309857208188966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244301)) (node (node (lf 99516071190675) (lf 954842293356625936) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 109959485063240) (lf 1531963) (lf 1531963)) (lf 794719) (lf 3178821)) (node (node (lf 837756402512576650) (lf 954846690329395224) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (lf 62129453998121) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 107212048302096) (lf 1138823) (lf 1138823)) (node (lf 88521357598865) (lf 954855485616750620) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107668906121) (lf 828750301762093068) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235)) (node (node (lf 92919001391241) (lf 89620801781790) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 7822230222052832739358) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1062950677867495480) (lf 53331750412365) (lf 53331750412365)) (lf 974951)) (node (node (lf 13892837519) (lf 7822104113566684741648) (lf 13892837519) (lf 13892837519)) (node (lf 64324987412501) (lf 954857686519414828) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 107764488110136) (lf 6510288981) (lf 6510288981)) (lf 3522841)) (node (node (lf 10671562903) (lf 7526983234382605828120) (lf 10671562903) (lf 10671562903)) (node (lf 1564831) (lf 1062965519932293132) (lf 1564831) (lf 1564831)) (lf 1892547) (lf 3490133))) (node (node (node (lf 4630618117) (lf 107212585041944) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 927840484519739420) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679437) (lf 130851279847436) (lf 1679437) (lf 1679437)) (lf 62129722466349)) (node (node (lf 11476770955) (lf 107213927350316) (lf 11476770955) (lf 11476770955)) (node (lf 1351139264859242508) (lf 7600977379558972555294) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53331750363153) (lf 93469494558756) (lf 53331750363153) (lf 53331750363153)) (lf 2056379)) (node (node (lf 9731940489) (lf 6862900443329807499280) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296319140) (lf 927840485727911988) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007691) (lf 130854635290686) (lf 1007691) (lf 1007691)) (lf 3309861)) (node (node (lf 101715631349911) (lf 774702705234247704) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681115943859833552900) (lf 1044951124375568440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852564549) (lf 3162467))) (node (node (node (lf 1006706695) (lf 107214866432028) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 109959484866588) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323589) (lf 8707800029585975410702) (lf 130306155323589) (lf 130306155323589)) (lf 1958119)) (node (node (lf 42334217805837) (lf 102265521045562) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958055) (lf 6862963506918730334248) (lf 1958055) (lf 1958055)) (node (lf 1745107) (lf 93469628776486) (lf 1745107) (lf 1745107)) (lf 3293443)) (node (node (lf 15944596496403) (lf 810727106085814288) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639449) (lf 927843785336537146) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 9003074065242245660740) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 2080612379) (lf 7822320290746845429784) (lf 2080612379) (lf 2080612379)) (node (lf 4899528711) (lf 720657313366704136) (lf 4899528711) (lf 4899528711)) (lf 7047274567) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 878294296917508126) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524455) (lf 6862945487022662680606) (lf 12416524455) (lf 12416524455)) (node (lf 61028331806735) (lf 134150351650836) (lf 61028331806735) (lf 61028331806735)) (lf 16846315699)) (node (node (lf 1171471) (lf 954876383787122766) (lf 1171471) (lf 1171471)) (node (lf 7718002739) (lf 918826691282436136) (lf 7718002739) (lf 7718002739)) (node (lf 729171) (lf 97867943788586) (lf 729171) (lf 729171)) (lf 3211535)) (node (node (lf 117108257235077) (lf 79173159616528) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 954875278705459276) (lf 102816351084699) (lf 102816351084699)) (lf 12986944728738600517712) (lf 3293509)) (node (node (lf 1279072873654468620) (lf 83571205996568) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 93467615510536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13282128667113555558440) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 734173610880778264) (lf 1204363) (lf 1204363)) (node (lf 10805821584) (lf 810742494416699420) (lf 10805821584) (lf 10805821584)) (node (lf 8560262138234951729288) (lf 91268860657676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846282987)) (node (node (lf 6198790635083801870468) (lf 774711505823563816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550774955) (lf 7527109338470707314718) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434569) (lf 15570567272) (lf 62127843434569) (lf 62127843434569)) (lf 16443580601)) (node (node (lf 44531361898509) (lf 756683904920027152) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 94566322405420) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 130854232637496) (lf 6510288921) (lf 6510288921)) (lf 3473693)) (node (node (lf 711652314142883974) (lf 711652311524687896) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 21475344440) (lf 116009618112550) (lf 21475344440) (lf 21475344440)) (lf 1925283) (lf 3359067))) (node (node (node (lf 9463472261) (lf 107212585173016) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 98964368424988) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 936836692953399310) (lf 44535388872717) (lf 44535388872717)) (lf 130307497500845)) (node (node (lf 13624270987) (lf 918833290969448500) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 918821193724297246) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 8560118002699601379364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1711436586065756252)) (node (node (lf 14026940557) (lf 7822131135164449013776) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296204436) (lf 954862084565925940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810643) (lf 129755526299716) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 101715094446217) (lf 7822230218754297856024) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377215173) (lf 14161674320) (lf 125908377215173) (lf 125908377215173)) (lf 16443580645) (lf 3178857))) (node (node (node (lf 10134560903) (lf 116553869975580) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 112158508154908) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 855771900063236116) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946257)) (node (node (lf 81000834017453136196747268) (lf 102262903431226) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11476983951) (lf 7822194198753371848744) (lf 11476983951) (lf 11476983951)) (node (lf 1744981) (lf 8560118003799113007142) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 46731190542357) (lf 837748701971038224) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 102262098362426) (lf 3825639465) (lf 3825639465)) (lf 6241820749) (lf 3350935)) (node (node (lf 2080595987) (lf 7822338305145354944536) (lf 2080595987) (lf 2080595987)) (node (lf 15503794375) (lf 828750301493657608) (lf 15503794375) (lf 15503794375)) (lf 15638257863) (lf 3178869))) (node (node (node (lf 79791760533807327459983364) (lf 878300893987373086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 756691605259616286) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 936838893184614436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329300565)) (node (node (lf 9961593089371192508422) (lf 116561319690324) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133603213615283) (lf 92367299149864) (lf 133603213615283) (lf 133603213615283)) (node (lf 680007) (lf 114360618450986) (lf 680007) (lf 680007)) (lf 3457297)) (node (node (lf 954846693886673028) (lf 810731499300290584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078618) (lf 954876377143345230) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 843877) (lf 3391821)) (node (node (lf 10551960982613777399830) (lf 810734797835190300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 110514274869385) (lf 8560117987306438590472) (lf 110514274869385) (lf 110514274869385)) (lf 15638257833) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 734173610343907344) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 86867861291036) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035269) (lf 129751499767816) (lf 128107132035269) (lf 128107132035269)) (lf 15638012073)) (node (node (lf 92919001325703) (lf 918841536971112478) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 774706003769131038) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071971074416656582) (lf 936839992696242214) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13724936101521842143284)) (node (node (lf 113810124972175) (lf 10939760736) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089973376418857106) (lf 837764097012875308) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 101167015591986) (lf 1777863) (lf 1777863)) (lf 3277077)) (node (node (lf 1237015) (lf 83569326391320) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 116556554829908) (lf 516155) (lf 516155)) (lf 1892581) (lf 3457359))) (node (node (node (lf 1089541) (lf 837759151089598488) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 954857684640038940) (lf 417827) (lf 417827)) (node (lf 7181295691) (lf 7674674273965792755724) (lf 7181295691) (lf 7181295691)) (lf 1941613)) (node (node (lf 7379454317793767399556) (lf 107213658914856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 837756400431480862) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 1044949473497514064) (lf 53331750395977) (lf 53331750395977)) (lf 2056315)) (node (node (lf 1225023080250851336) (lf 927820693310242832) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 837768494254080052) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777865) (lf 8707746009480191049784) (lf 1777865) (lf 1777865)) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 756688306724732952) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 14161313828) (lf 1663171) (lf 1663171)) (lf 7315726437) (lf 3375457))) (node (node (node (lf 11074117765) (lf 92369915805724) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 102261024309276) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344827939109294114947084) (lf 7674674275065304383502) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307430383788)) (node (node (lf 24740152582155) (lf 107214464319540) (lf 24740152582155) (lf 24740152582155)) (node (lf 1062944631225090188) (lf 954849988864278558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912791199944) (lf 129753378816036) (lf 114912791199944) (lf 114912791199944)) (lf 1958079)) (node (node (lf 3422724115) (lf 7600815242275805528080) (lf 3422724115) (lf 3422724115)) (node (lf 4228325415) (lf 900822186498523194) (lf 4228325415) (lf 4228325415)) (node (lf 2056403) (lf 134154378182736) (lf 2056403) (lf 2056403)) (lf 3244331)) (node (node (lf 6789122479188201341064) (lf 7527109335172172431384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412670172896167502018) (lf 936853181668393022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676901) (lf 3178861))) (node (node (node (lf 11208417415) (lf 13087014940) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 116555749425180) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 97866467393556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657386792662171728)) (node (node (lf 112711552835717) (lf 954875282128011340) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417385) (lf 810740298346299432) (lf 1417385) (lf 1417385)) (node (lf 102762974726248130400632852) (lf 129753513033766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217)) (node (node (lf 83418980840614172431630340) (lf 927820694518611984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 927851481917931592) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 3506497)) (node (node (lf 12550660251) (lf 927825092565123096) (lf 12550660251) (lf 12550660251)) (node (lf 1646665) (lf 7231862342004387381256) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 878304191582781456) (lf 1204357) (lf 1204357)) (node (lf 855771900802187406) (lf 810740295393411100) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128107668971721) (lf 8781695088973470040072) (lf 128107668971721) (lf 128107668971721)) (lf 7315742795)) (node (node (lf 110510650499205) (lf 954870333990141982) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749897) (lf 7379508364282998194206) (lf 15637749897) (lf 15637749897)) (node (lf 1071970524325265550) (lf 12349341752) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443547829)) (node (node (lf 10671480967) (lf 684626310076760080) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 927836087681400876) (lf 64325255864371) (lf 64325255864371)) (node (lf 1630359) (lf 129754318340146) (lf 1630359) (lf 1630359)) (lf 3408153)) (node (node (lf 253975) (lf 6346391613663047041048) (lf 253975) (lf 253975)) (node (lf 12819325087) (lf 14161117196) (lf 12819325087) (lf 12819325087)) (lf 1876131) (lf 3342673))) (node (node (node (lf 4630585349) (lf 927848735823216664) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 837768490630152220) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 114358605185036) (lf 13758980235) (lf 13758980235)) (lf 62129722662957)) (node (node (lf 2885804043) (lf 954870334929666092) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 900806793335734302) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 7674593222366639472676) (lf 53331750395921) (lf 53331750395921)) (lf 8255266875)) (node (node (lf 114908697059465) (lf 79173158928400) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025317) (lf 918833286473154612) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007709) (lf 114361960628286) (lf 1007709) (lf 1007709)) (lf 3195173)) (node (node (lf 84122774184073) (lf 7527046284777389129752) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926090784102505085681668) (lf 14161428530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7852630117) (lf 3490145))) (node (node (node (lf 13221798021) (lf 98966985670684) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 954873077803057180) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 127552879132686) (lf 130305886871749) (lf 130305886871749)) (lf 16040943823)) (node (node (lf 42333143965709) (lf 954870335869190202) (lf 42333143965709) (lf 42333143965709)) (node (lf 1958059) (lf 86869740879902) (lf 1958059) (lf 1958059)) (node (lf 114912791167120) (lf 8560226089090658467876) (lf 114912791167120) (lf 114912791167120)) (lf 3227907)) (node (node (lf 12013723795) (lf 7600869285471334072336) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544570687510) (lf 918836585008037946) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2056347) (lf 130857722298476) (lf 2056347) (lf 2056347)) (lf 3309875)) (node (node (lf 7969822190145161576584) (lf 837753101091291160) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 9003074085041038983332) (lf 3342703))) (node (node (node (lf 22541666164743) (lf 13087146012) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766245) (lf 8322416668) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 114359142055956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679219)) (node (node (lf 918828891648401546) (lf 112163273048140) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 837761896110571560) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 8781505954281794551846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293453)) (node (node (lf 117108257235091) (lf 954842294161932304) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 7822347340931912024140) (lf 34638576115755) (lf 34638576115755)) (lf 778319) (lf 3195205)) (node (node (lf 1279038238836817932) (lf 954846691403137048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874249) (lf 8560036922513145774088) (lf 57729796874249) (lf 57729796874249)) (lf 13282160193960349040712) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 89619862355984) (lf 1204359) (lf 1204359)) (node (lf 88521290481808) (lf 92365419511836) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262142083443769540) (lf 10738565132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846266603)) (node (node (lf 110511187435657) (lf 107212987826206) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994520700901422022666) (lf 810734800788160542) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843434573) (lf 12751994942) (lf 62127843434573) (lf 62127843434573)) (lf 2007273)) (node (node (lf 7600770206283894702214) (lf 684626314640162832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 954857687324721196) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 114361557975096) (lf 5973385289) (lf 5973385289)) (lf 3375389)) (node (node (lf 10268893319) (lf 7600770210677578252312) (lf 10268893319) (lf 10268893319)) (node (lf 21475344440) (lf 14161133582) (lf 21475344440) (lf 21475344440)) (lf 1892515) (lf 3359063))) (node (node (node (lf 2483200005) (lf 83570400190488) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 954862082686615580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 134149814779916) (lf 44535388921869) (lf 44535388921869)) (lf 68726792233005)) (node (node (lf 13624254603) (lf 94568939749420) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 7822338308443889827870) (lf 11611234469) (lf 11611234469)) (node (lf 62127843385361) (lf 97867541135396) (lf 62127843385361) (lf 62127843385361)) (lf 16846315707)) (node (node (lf 114908697043081) (lf 7379409277394614468624) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098979476296319124) (lf 927840486801653812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 614427) (lf 134153170223166) (lf 614427) (lf 614427)) (lf 3326245)) (node (node (lf 101715094462601) (lf 774702706307989528) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747322053) (lf 12751364158) (lf 117111747322053) (lf 117111747322053)) (lf 7852564517) (lf 3195235))) (node (node (node (lf 2617319431) (lf 109964249595932) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 954875276826345500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 747685509006147604) (lf 114912724033677) (lf 114912724033677)) (lf 16040911055)) (node (node (lf 80999653353768227677749252) (lf 107214866874426) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564815) (lf 7379472340983537303592) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 97867675353126) (lf 1728707) (lf 1728707)) (lf 3318163)) (node (node (lf 29138736029715) (lf 7527109330774125920272) (lf 29138736029715) (lf 29138736029715)) (node (lf 466985) (lf 954865382027067450) (lf 466985) (lf 466985)) (lf 6510321741) (lf 3359035)) (node (node (lf 1946378259) (lf 900803494800850968) (lf 1946378259) (lf 1946378259)) (node (lf 6912860231) (lf 81372987424776) (lf 6912860231) (lf 6912860231)) (lf 7047274535) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 774708756708950046) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 7527028273677414498334) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 747687708834709540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1126034063570387122)) (node (node (lf 43432789811215) (lf 113262784675918) (lf 43432789811215) (lf 43432789811215)) (node (lf 63225878437907) (lf 954855486422417448) (lf 63225878437907) (lf 63225878437907)) (node (lf 729159) (lf 101166478721066) (lf 729159) (lf 729159)) (lf 3244303)) (node (node (lf 117110136316053) (lf 711652306021744664) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001260109995) (lf 954875279510765644) (lf 138001260109995) (lf 138001260109995)) (lf 1585320401457348696) (lf 3342661)) (node (node (lf 1279072873654419468) (lf 83571206127640) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485861384) (lf 97865662087176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282160193960348811304) (lf 3473789)))) (node (node (node (node (lf 1597579) (lf 878288798956634136) (lf 1597579) (lf 1597579)) (node (lf 10805772432) (lf 837764092583575580) (lf 10805772432) (lf 10805772432)) (node (lf 8560262142083443769480) (lf 93467883945996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943819)) (node (node (lf 7379382255801213173892) (lf 837761900606865448) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 7600896314765679738910) (lf 11611234443) (lf 11611234443)) (node (lf 44535523123217) (lf 15839002732) (lf 44535523123217) (lf 44535523123217)) (lf 1908953)) (node (node (lf 44531361898505) (lf 774698303697944592) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716797751741530132) (lf 7527109350565335220276) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973286937) (lf 134152767569976) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 1253401) (lf 711652312329994264) (lf 1253401) (lf 1253401)) (node (lf 2621496) (lf 1728672) (lf 2621496) (lf 2621496)) (lf 1990851) (lf 3391835))) (node (node (node (lf 10000343173) (lf 89620399226904) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 900822184887795740) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 90169483231246) (lf 59928820162573) (lf 59928820162573)) (lf 130307833233612)) (node (node (lf 13624500363) (lf 927848737702264884) (lf 13624500363) (lf 13624500363)) (node (lf 11611185293) (lf 7822347315643144585246) (lf 11611185293) (lf 11611185293)) (node (lf 114912858317001) (lf 104464611000356) (lf 114912858317001) (lf 114912858317001)) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 711647912404434960) (lf 10805715081) (lf 10805715081)) (node (lf 4228325427) (lf 98963563479092) (lf 4228325427) (lf 4228325427)) (node (lf 1810635) (lf 130855037943876) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 101715631349897) (lf 810731502253277208) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111478853765) (lf 15570985064) (lf 117111478853765) (lf 117111478853765)) (lf 15638241477) (lf 3211625))) (node (node (node (lf 11208302727) (lf 116559171977244) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 954876376337989660) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 1062937482922655764) (lf 130306960629957) (lf 130306960629957)) (lf 62129856913489)) (node (node (lf 112709673787531) (lf 107214866972730) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819193999) (lf 774711501327269928) (lf 12819193999) (lf 12819193999)) (node (lf 64327403610133) (lf 104464745218086) (lf 64327403610133) (lf 64327403610133)) (lf 3178761)) (node (node (lf 46732801155093) (lf 837748703044780048) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 102262903668794) (lf 3825639449) (lf 3825639449)) (lf 8389369941) (lf 3375425)) (node (node (lf 2080595979) (lf 918817893310365720) (lf 2080595979) (lf 2080595979)) (node (lf 13490512007) (lf 10738532360) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3195253))) (node (node (node (lf 79791760605864921497911300) (lf 837759151492251678) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 756691606333358110) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 1044925284241702948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727329169461)) (node (node (lf 9961593097067773902854) (lf 116561319788628) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 837768498751226002) (lf 7822230229749414133804) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 974919) (lf 127554758180906) (lf 974919) (lf 974919)) (lf 3490065)) (node (node (lf 954862087250813074) (lf 837753097467166744) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998013082) (lf 954876378217087054) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 876645) (lf 3457357)) (node (node (lf 10551960982613777399822) (lf 837756396002066460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035271) (lf 104462731952136) (lf 128107132035271) (lf 128107132035271)) (lf 128108608430249) (lf 878285499884830736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288798419763216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 86868935032860) (lf 88521357582479) (lf 88521357582479)) (node (lf 114912455598217) (lf 130851011411976) (lf 114912455598217) (lf 114912455598217)) (lf 1049465172316979368)) (node (node (lf 110511187370119) (lf 927831144039825438) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 774706004842872862) (lf 128104447385737) (lf 128104447385737)) (node (lf 936862535504150670) (lf 1044926383753330726) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443662549)) (node (node (lf 13892722831) (lf 8322285635) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 900814491796176940) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 104465550524466) (lf 1777815) (lf 1777815)) (lf 3293461)) (node (node (lf 2080579607) (lf 83570400133144) (lf 2080579607) (lf 2080579607)) (node (lf 4228341791) (lf 116556554960980) (lf 4228341791) (lf 4228341791)) (lf 1925349) (lf 3539279))) (node (node (node (lf 872488965) (lf 878304192119652376) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 94564442800156) (lf 1351843) (lf 1351843)) (node (lf 5302214667) (lf 8707691942095406694412) (lf 5302214667) (lf 5302214667)) (lf 68726792478797)) (node (node (lf 1006739467) (lf 837764099630121004) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 7527172388865490616350) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1062963872007028816) (lf 62127843418185) (lf 62127843418185)) (lf 8389615723)) (node (node (lf 1225023080250834952) (lf 954842291477118992) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 837768495059386420) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 8560226100085774745656) (lf 14564270233) (lf 14564270233)) (lf 3490079)) (node (node (lf 10330573028832560988168) (lf 756688307798474776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 950360687585460262) (lf 1613893) (lf 1613893)) (lf 7852597349) (lf 3408225))) (node (node (node (lf 13221601413) (lf 107213658325020) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 102262098051100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082885) (lf 104463134605326) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 42333143932939) (lf 900827140340645946) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400999) (lf 954849989938020382) (lf 1400999) (lf 1400999)) (node (lf 941365585509941392) (lf 130852890460196) (lf 941365585509941392) (lf 941365585509941392)) (lf 16779165886)) (node (node (lf 10134659219) (lf 6862963493724590800912) (lf 10134659219) (lf 10134659219)) (node (lf 4228325399) (lf 900822187572265018) (lf 4228325399) (lf 4228325399)) (node (lf 1728667) (lf 129757942218856) (lf 1728667) (lf 1728667)) (lf 3309867)) (node (node (lf 7969714099905612644488) (lf 7600896311467144855576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412634141899923931268) (lf 950373883738456132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547845) (lf 3342701))) (node (node (node (lf 13356032135) (lf 7516479516) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 116556554731548) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 101165002326036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657386792662138960)) (node (node (lf 774698310208405636) (lf 954875284275494988) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417361) (lf 810740299420041256) (lf 1417361) (lf 1417361)) (node (lf 134704470204565) (lf 130853024677926) (lf 134704470204565) (lf 134704470204565)) (lf 3178765)) (node (node (lf 83418980840616371454885892) (lf 927820695592353808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416524441) (lf 954873078608461896) (lf 12416524441) (lf 12416524441)) (lf 14832804045) (lf 3522881)) (node (node (lf 12550627475) (lf 927825093638864920) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874309) (lf 8560027915313891016712) (lf 57729796874309) (lf 57729796874309)) (lf 62129454227529) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 918841536031588368) (lf 1335429) (lf 1335429)) (node (lf 855771900802154638) (lf 837761893560287260) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 119311039013001) (lf 78074720927756) (lf 119311039013001) (lf 119311039013001)) (lf 7315742763)) (node (node (lf 92919001325701) (lf 89620801650718) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 7527082316872943042590) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 936849888300892216) (lf 1712209) (lf 1712209)) (lf 16443416757)) (node (node (lf 113810124955783) (lf 5829855753602429288464) (lf 113810124955783) (lf 113810124955783)) (node (lf 29140480991253) (lf 927836089560449068) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761350283414) (lf 134152364916786) (lf 118761350283414) (lf 118761350283414)) (lf 3424537)) (node (node (lf 188423) (lf 6641539518842936737816) (lf 188423) (lf 188423)) (node (lf 1564859) (lf 950367282910494732) (lf 1564859) (lf 1564859)) (lf 1925351) (lf 3391829))) (node (node (node (lf 1409392645) (lf 954870333587488792) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 900818886352863260) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 127552744914956) (lf 13893197963) (lf 13893197963)) (lf 68727060930637)) (node (node (lf 9597722763) (lf 94568939520044) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 900806794409476126) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418129) (lf 8560036937906308562980) (lf 62127843418129) (lf 62127843418129)) (lf 2056435)) (node (node (lf 10805715087) (lf 6198817656675055681552) (lf 10805715087) (lf 10805715087)) (node (lf 134702322458773) (lf 918833287546896436) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 127556100358206) (lf 761883) (lf 761883)) (lf 3227941)) (node (node (lf 101715094462613) (lf 7600833261072361553944) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681079912863791333380) (lf 14161477688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693637) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 107214463729692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 109957605818396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 129751902421006) (lf 112713566560397) (lf 112713566560397)) (lf 1958123)) (node (node (lf 42334217707533) (lf 102265520914490) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564839) (lf 86869741010974) (lf 1564839) (lf 1564839)) (node (lf 114912656949392) (lf 8707800041680603316260) (lf 114912656949392) (lf 114912656949392)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 810727104206766096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7822347331036307374138) (lf 1515577) (lf 1515577)) (node (lf 1126020867216195738) (lf 134156257230956) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3375413)) (node (node (lf 7969822190145161560200) (lf 837753101896597528) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302198343) (lf 7231754255613330292744) (lf 5302198343) (lf 5302198343)) (lf 7449944167) (lf 3375473))) (node (node (node (lf 40134925950983) (lf 10939760668) (lf 40134925950983) (lf 40134925950983)) (node (lf 101716168335525) (lf 6346436652957855711262) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898083468) (lf 127553281785876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16846332147)) (node (node (lf 918828891447050372) (lf 112163273179212) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857203) (lf 837761897184313384) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 8560226090190170095654) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326221)) (node (node (lf 117110136283283) (lf 79172354179088) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957909018) (lf 927853679867445324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 778271) (lf 3227973)) (node (node (lf 10478164980977407000588) (lf 954846692208443416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877828) (lf 8707610875103090622472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282160193960349040680) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 107212048400400) (lf 1335431) (lf 1335431)) (node (lf 88521290481808) (lf 92366493253660) (lf 88521290481808) (lf 88521290481808)) (node (lf 7969930299079227113608) (lf 90169349013516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726091)) (node (node (lf 110512261177481) (lf 89620801880094) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736873683535806474) (lf 810734801861902366) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523155985) (lf 13154648132) (lf 44535523155985) (lf 44535523155985)) (lf 2007225)) (node (node (lf 1187857) (lf 684626315713904656) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 94565516967980) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385241) (lf 127555697705016) (lf 5973385241) (lf 5973385241)) (lf 3391773)) (node (node (lf 10671546515) (lf 7822131139562495524888) (lf 10671546515) (lf 10671546515)) (node (lf 21475344440) (lf 14161182740) (lf 21475344440) (lf 21475344440)) (lf 1990891) (lf 3408215))) (node (node (node (lf 4630683653) (lf 89620399128600) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 98962489376796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551710733) (lf 81373390077966) (lf 59928551710733) (lf 59928551710733)) (lf 110016382146554406048989228)) (node (node (lf 10403045515) (lf 107213927448620) (lf 10403045515) (lf 10403045515)) (node (lf 11611234445) (lf 918821191845249054) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192721) (lf 101166076067876) (lf 62128917192721) (lf 62128917192721)) (lf 16846250171)) (node (node (lf 10805715085) (lf 7526983229984559317008) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 927840487606960180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007643) (lf 114362363281476) (lf 1007643) (lf 1007643)) (lf 3162407)) (node (node (lf 88520954912905) (lf 774702707113295896) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907840344261) (lf 14161526846) (lf 125907840344261) (lf 125907840344261)) (lf 6778560549) (lf 3309923))) (node (node (node (lf 2617368583) (lf 112163272884252) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 112156629106716) (lf 1384489) (lf 1384489)) (node (lf 130306960662733) (lf 828750302298963988) (lf 130306960662733) (lf 130306960662733)) (lf 1958095)) (node (node (lf 81000833945388945089052676) (lf 102262903357475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1958079) (lf 7527046293573482151976) (lf 1958079) (lf 1958079)) (node (lf 1990867) (lf 101166210285606) (lf 1990867) (lf 1990867)) (lf 3326211)) (node (node (lf 46731190509587) (lf 7600896307069098344464) (lf 46731190509587) (lf 46731190509587)) (node (lf 466969) (lf 954865383100809274) (lf 466969) (lf 466969)) (lf 8389402717) (lf 3391803)) (node (node (lf 1946378251) (lf 900803495874592792) (lf 1946378251) (lf 1946378251)) (node (lf 5302181895) (lf 738678308946083848) (lf 5302181895) (lf 5302181895)) (lf 7449927719) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 810734797835231262) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749927) (lf 7600815249972386922526) (lf 15637749927) (lf 15637749927)) (node (lf 100948774286038799349235726) (lf 828752502127525924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157)) (node (node (lf 43432789794823) (lf 113262784905294) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031319405306755432466) (lf 92366493712424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974937) (lf 104465013653546) (lf 974937) (lf 974937)) (lf 3293455)) (node (node (lf 117110136283269) (lf 756688302966538264) (lf 117110136283269) (lf 117110136283269)) (node (lf 855786745484361882) (lf 112157703012428) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457348688) (lf 3424585)) (node (node (lf 1302559) (lf 756691601501437980) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 101164197019656) (lf 114912455614661) (lf 114912455614661)) (lf 13282160193960214593576) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 900814488306286620) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 97865930522636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846250155)) (node (node (lf 7379454313395251101828) (lf 878304193193394216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431499) (lf 7822257243650597011486) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192783) (lf 15973220462) (lf 62128917192783) (lf 62128917192783)) (lf 1908921)) (node (node (lf 44531361882121) (lf 810727101253779472) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 7600896326860307644468) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368585) (lf 8707718987882426777656) (lf 14564368585) (lf 14564368585)) (lf 3522845)) (node (node (lf 31337759285257) (lf 6346436649659320827928) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 114359947386960) (lf 565315) (lf 565315)) (lf 1597603) (lf 3490139))) (node (node (node (lf 11074084997) (lf 107212585271320) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 918836583665713180) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 91268994875406) (lf 59928551661581) (lf 59928551661581)) (lf 130307833233580)) (node (node (lf 7453250302387237781643) (lf 98966986031156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218149) (lf 927828391100006430) (lf 15906218149) (lf 15906218149)) (node (lf 114912858316945) (lf 107763145932836) (lf 114912858316945) (lf 114912858316945)) (lf 1711436585663037532)) (node (node (lf 14026940553) (lf 711647913478176784) (lf 14026940553) (lf 14026940553)) (node (lf 3825623079) (lf 98964368785460) (lf 3825623079) (lf 3825623079)) (node (lf 2056413) (lf 127557308317776) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 119307817394313) (lf 810731503327019032) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 15839420524) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 3228009))) (node (node (node (lf 13355786375) (lf 116553870237724) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 113256140750876) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 90169885884436) (lf 121509793800333) (lf 121509793800333)) (lf 62129722695761)) (node (node (lf 112711552835723) (lf 954873085252239432) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583339) (lf 774711502401011752) (lf 16040583339) (lf 16040583339)) (node (lf 64327135043605) (lf 107763280150566) (lf 64327135043605) (lf 64327135043605)) (lf 3211529)) (node (node (lf 46731190509573) (lf 837748703850086416) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825541145) (lf 102262903799866) (lf 3825541145) (lf 3825541145)) (lf 6241820701) (lf 3408193)) (node (node (lf 3959676955) (lf 918817894384107544) (lf 3959676955) (lf 3959676955)) (node (lf 15503843527) (lf 1044923083607834632) (lf 15503843527) (lf 15503843527)) (lf 16040911047) (lf 3277173))) (node (node (node (lf 79791760605869319544422404) (lf 878304192522305566) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416524453) (lf 756691607138664478) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 1062939682751217700) (lf 131405666967695) (lf 131405666967695)) (lf 13724936101522781798452)) (node (node (lf 87420906365067) (lf 10939662432) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089973376486105250) (lf 810742497369554988) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 581655) (lf 129753781469226) (lf 581655) (lf 581655)) (lf 3522833)) (node (node (lf 7822230218758660702340) (lf 900803493189877784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126002723126591642) (lf 113257214640206) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 876647) (lf 3490125)) (node (node (lf 10551960982613777367054) (lf 900806791724777500) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 107761266884616) (lf 114912455614601) (lf 114912455614601)) (lf 15638241481) (lf 89619861569552))))))
set_option maxRecDepth 524288 in
private def p25818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc438b81f103b22b4c56cc6b307221b1a568cae114162b5456e85570ad60bac3238e070aee1e943d387fb0fe21e0438b8ad10a0a14a46c0821915b2388e25f8429020a121a568cadd15aa15ac57085571c0e15dc3d387f10e2e1e943fd875514160bac44d8e3915a6076435481f102a238ec56d8e2302b605844cf8ad104260cd453782ed070e0dba71dc4d31c7538e656e8ad50ad62b842ab8e070aee1ea43f3870f0d8a282c175889b1c7229bc0f28213133e146c71e8103042138f60c2850b06ae06940a8815b15b638ee2b384ec9c732b742b58ae10aae15dc3d287fb0e4235845054e0795ba2b7c24f8e069ba7134c2764ad595c22b742ab856b15be226c6e98e391ab215dc2ba8adb095612c428884d315ae2b542b384e9876a13a271cce3515a638de359838f0d8d38d63d687af0eca38ce1c283989c6306346f24e2f8b7218fa6e9cdd30c8e2b7456f8ae11416381c2ab856b1136127c2bb87a50f4e1eb43fd87f10f5e1e0438b87d91b0238b635185e50ccd360629485210a4a267c56d8ad502b60f3c6c081f09ba71b145708add0aae15ac1a78dd3133e146c2ba8e2b8f5a1ebc3b2839c9c53134c2744dd39c5237146e98a6e9c532b4c713c385192938963d787ac9c47056c0b0899f06ca2b42710c14b05f9387e0c581a49c3b07640f84e1b9ba21c326e3c1d3030e371c0fd4e19869e0e72052c19907ba143a051c0a30012029270bc7210ff638463ae83989bb313e42ba489b95ba2b84708899f11360bac1098dd89c2b1a1c3458e138c9e194c2d04e1195ba38442ab8ae09c23146c707c56b0aea38363d687af0eca382e1ab839c9c131a2434685a09c0f195c56c4ddb82b637562688dda91372b7444d8dd5071229ba6eacdd515a21a5c1a88c8c9bab226c1c186770d1e2b8456d85571ab21e9c3f887ef0d761a9435486c715a60b646cbc1e50419226e6ea8a6f1c0e3254568889b0722365c5694e079baa29bc33b868f15c22b6c2ab8d590f4e1fc43f78c9507222b4c702c6a90d75380e1778d069b2f0bbc6cb8c8a9c030bbc6454dd59baa2b826ffc6bb1bfb1fbc3f8875f0731355e2b58d590f4a1fec3908d569bf714a40e44df98ff61e926fbc1e301fe08226fac2ef039d1e3e28b84d10f1d37ce6ac8df1872e37be3d687af0ec937b629786ba9bc3378438e4deb8a3615d26f4c75d072d379e3f887ee9bcb15bc1c381df03f5378e3f9879109c937863d787f70d75377e35d8d711ab11e463f387909bbb134428984e51ae635623c7c4e5034a1e3c3f8870c9bb713943c887e70e3207c26b8cd710fdd37666ea8a6e9baf134c345861b0b4137562ab856f0cee0e246eb839706a22b443478adb1ab21e946ea87a69baf15bc3ae875f1bab1fec3f887210fde357429b86ba9ba70d3c6e78a0a8e4f1ebc3934dd18fe21c5a6e7c3891ac237361cb8dcb8e421fec3ae4dc983a635846e3c1f10e421fec38a4dc58326357a11ac0390469370e2b383b509d51cde03e87370fd21b722f0c5e10a1d019e11485e100cd1c463d787109b8316e432040f18252039a076c0ed001603c26dec5290d4536de1168dbc8e8718446dd457b80ae087c3a1824f0af615fc1198db71b751d0e10f87370e721fa43f5872b0e8608cc2be8dba9b7f01842874dbd82960ca46c44dbb815a0a5a6dcc5250c0a1a8a077c54f016a113c0774db788de1caa3b9c7a30ee536d66ca872a9b670f6c20e4db18296010c0bc4daf8baa17ca6d6c3dd004536ae1cf84df076130661168c189b53147c28747e38812181a033c06704a91876025861c8db31b643f147bf8fca1efa6d3c6130c7d36960f481e700451ba63f586e88d931b240034da383ce0dea365c6cb000d1f763ee87eb0f7936861cf85b309be0eca6cfc45d089a153a389c1a70db71b6c38947e18a9211aa29ec53d0fc13676031850e87970e841e54d9b8bb2181a6ccc7710fbf1f2c3ef46d18ee21b443ef86808c8b089c3224d978ce20bfa3e3c6d90f8d36563f487368f8b089c02685cb04911cee3e286368d9f1b3c39d47b98b061b643dc44838746018c24185df07c5364e30a86170a9d364639c8d8f8fd61d0a373c46f0dcd1d061d0804d0b960f1a383c3a1009a172c1e446d58a4213ba29ec6d50e0d11be3f4874088d311bc29e84689b1b149c20e46ed8f461bb26c5c6eb0edf1f943b74d898ce20c0a6c3c227009a172c123472f8fca1cba05ec621017a0a92322c5c90ce20c0c006824a8c87190c2c386449b0b088c02b824e9b071fec3904d818a6a11d26bfccc3063631ba6bec0550baa093a6bdc0bd0a9d1ade05982b701cd102620483f90a1d1ad635b86b50b4135e66b18211083f078c0114419883e141420c461d8742139c2e383ca8c37187430d854e9aef149c0e54d758a4e07326b9c7a70bef1fc43c745f58bee15ec2fa4d718fe21e9a6b7c42f091935b61ec8429097a121a6b5c29b06f935a61ec848a9acf0b841be47898a5207320e7c1d906dd07160e7850703890de63b687eb0f110dde1bc854d06ed35962e786110c95358e0cb81e1042135862b781d31ab9357e0f2820a869b0d441c282ef06990c76177831c9abb0e246ab4d5b8cba196c6a34d598ad6144c2a985749aaf06340fd4d558a3615c205ac0b1016a153a60cc14b06012f9610f8234979f2f94018802b179d2f9660c802717c9) (q (ReplayFast.packedGroup 6 0x3b5e2498dc69dab14d40fc4ed38c8e1b1a768c6130c811b6e36d87f89d9f02bc07543f19cd60fc2766c54908d93b2e060846c9d9303cc1084ec7888a1df438d4ec580b20272761c7850e493b0602180e69d7f10ac2d04ebd85420df275dc3750a9d3a060f282108c3719dc74044818c3612042184eb9885a119a75bc39304213ad6215854e9d67061c0e981f89ae735cc2704eb18bee1e9c2ba4eaf89c617dc756c7a70ae53aae0cb80229d5339bc35d4ea78c5e1992752c5e50d453a8e29a84769d4316ac5f24e9f8d2e374a74ec38304213a56369879e9bd716f41e34ddf8aca38126eec62f0cc11c0636487009baf375c0d34ddb809a172c1254dd795b61ea42bc4dc7884611d26e2c4410a661af26aacd5501b11126224854e9b7714d40f84d7d8c0a10626aac6cd0dd52fc61ac8d5495bf00f402084ea95ab017c28743bf877e38a23fdc15109dd1fc63438dd68fd715b474a47e986ba2fc23f3c5571bbd1f962b58ade8faf15ac56a47cd8ade371a3e5c55f1bb51c862b587208f93154c6ee47c38aca37aa3dbc35106391ed62b58dc4846b16dc11a47b3844236ea3d7c2631af907f62b781fc8af315ac2bc42f7844a0bda127c221049d0a5e1118296852b088c14a429984460a621d7c39f075d0ec61cf83b0875b0e7c1d643b3873e0eca119c21f046511de2b6847689cb134427244e189a213822bbc56b0aed07e62b781f883ff15bc0ff447d8ada11f223dc56d08f511d62b6847488f315b423c4237843e08da118c21f04611e6e3d7879a8dfb1ebc37e46cd8fca1b32381c7e50e051b863f286e08f3b1fac3ce46cb8fd61b2a3b6c7eb0ed91cb63f5872c8efb1f5c3be46fb8fae1bea280c7e70a011d463f387508f2f1fc43cb477b8fe21dea3a5c7f10e951e663fd87988eab1fec3aa475b8eb61f323d1c75b0f851e363ad878c8eeb1d6c3ba46f78f461bda371c7a30dc51c163e587048b071fa42c146c98fd21b223d0c7e90f911bc63f486f08b071ecc2c1479f8f6e160a3cec7b50b0514e63d085388f371e7c29c47998f3614e23cbc79d0a7114063cc85008daf1e5c28040078dae001a366c6cd000d15c62b585709d3706340fdc56f03f515ce2b5857286470c8c3388e99829a0c02274c51f0ace13a274bc193041535762b78d5c9c4308b47104da1806e36823a1c2230e8536261168d888c8b0c9c322424b844e092a124c22704910f161d083c487930e841e4467589ae19d20a7c4d9029d09161138244848f089c1234243844e090a12ac22904a913c626984f089d7134c27544ef89a613ba218c3a508610f1e1d083c687c70e8c1f142a584560a92181c22d06050c161168304860308b418042fd845a0bf217fc22d05fd02f611580bc9d2b07e429a84769aab062c28d856b034e2b746aa4e938e261ec2748c03b01353a3e1ec850e9d1b0c6418d8cb69d1710042874de38cfa378a6eac5651c391f4e33e8dd48eef199c3e987768eff1fdc3d7877e9bc713442b28de29d13074c0f84e878b7e181a6f1c6bb02c2378a6afc56b1abd37562b28dd48aeb15ac2ba47ef8fe21fbc35d4e858ade061c0fd4e838abe056c70e4dcd844e3732740c1511ba539ae3f387768ed339ac0d3471f8ed21c7a736c0e10045138e26884e297e30564736839c8e1f2fc43874e7f82b61e3a73ecdd10ebd39ee1e783f28fa71f9c3e94e79844e0cca73bc16103e139a61998e69066937560b08dd48da7001c3d186d29ceb15640e98ae18ade2b82739c187034939c670387a48e2f1e9c3f8871703e539a6024824697e31f9c73447938f5e1e4a37fc7690dfd2fa66068be904ba2fc23c0c7fb0f0106a601d80e6834306a427c81a09cdf14dc29681f09cdb0694735cadb0ec113a626984e89b87134c6e147d58fae1f52734c7610739399e0a881d103e139961aa83969c8f145c7234e638326084c10481cd039203fc0b5808a9cc31d9c1cd4ad38ade2b4a276c4d309d9372e1c38187072e372c6f24e5f9bce1d7a72ec56502b237ac72dce1b034905be0bb816f004539660ec8dea9caf10a42a74e558a9611b238ec71d0f5e1fda729c5230391394621484ce9c9f05440f84e4d812a35d2045c08b0102008a3abc7f10ead392e26883a909c11d4e3fd87528f2b1fec3ca85008ecf1da43b347858fae1e12724c53503e5391e0ad81a49c8b0e4c64a4e43870a0e5a276c17509d915c628c84b10ae104160828d6c9c8317743034e3f80e630026fcc0b5004537ae0ac81f09bb301cc0d14dcd8b7e09126e2c519096615ca6c0c1071ad9357e2ac8dea8f5b040c10e47218eba1d943fd87af0e421eb46ec81fa95c337ac0c387b103f61ca63b4872895bf156428d8deb034a2b763d48adb8fce1c3a56bc7f10fde1af256ac75d0eca1fec3d787210f5a07ec297857495a737340fd4ad1871a357a537c38d1b89282e6fc8720933f1ac435785a09137135c35786748dab226c5708adf15ba15ac2ab8a0b133e2b5c31784ab0aee1e9c3f887170ef61fbc35e86bf0a6e14cc0f8844102a20e9c26f8adb09a61b524cfcad11c6e282c44d82eb15ba2b842ab8ad515a236044cf8a6f15a638f61c38e399c22381e3fd87211ac1267e2b58213133e37ac3d387f10e2e2b6456981d903e205440ad8e3b15b536065708a0b15aa2b742ab856b0a2214a42908575133e086456d87a702b6) (ReplayFast.packedGroup 6 0x1232809c3d91b5140460888022a01f09d4806c05d013d35ce25283a91ae615ca7c6c489091a0f642674f319f1a3cc431e4d7b8d6635ec1be4331844e0cc2805c66720131f543b14eef83be0e1c569452d8d7a14b477750078c5e1ae2802cd3119fe0db468650038746135428750018c6619927ffc2d3059e1b1a7fec2f9029f06440a74ffb8a06142c0e4425187ba09422adc4d10ab61e5a42ec85d10c2008a77ec1df1df93fe619d83310ce20c127fbc10b1add3fd61c68d969fe7041c32b848a9fe312543324f238ab63c8a79ac5611e693c360c58f0c8fcf19f43f34fc3827e3f0a5b0c49f16c13e6618c8f988f97171c3e54e9184ea3a427b2c03f1ec908d610f82349e570cbc7954fef85f6226a217c48b09120f842174fed8ae212c43d58feb8faa19a26d4c4d31b5137de24c8481879e11d205dc54f0176120202fc05f07f60f8a3e9c7d30a6e378a045c213032607346fb808a9fd313541d185290a1d32c668c8d4f062e3312606c8b3116e23c4319890a91673034317863511653036477863111512fa66068be904c609a46584cf189863f920d6c1ad0a1d33461408246981b3034678825b19a13f9e1d083a30a4e106a7bfcf7f19f53f961d083a3012a149c20b4fe3850639a27f0c2831fa13f7e29084ea82bb05740ac88609dbf05842af8dc89d4f12bc75347cb89ce0f222fdc5fb1dbd1afe28b87ca8d731ae429686be9fbb18c43324ef981ea3be27edc283048d3f6616385e29faf188c2d047af84421eba7eacdb5046d3f2e7e5837a9d2304cc7484f459e8a17ba7bac0451ee93f4e09b821a9fa316fc7e7c045048d0bde33682f68e071c0c3a24fcd8b7e0a1c01f82469f7b09f47de4fcb85920dfa7e4c7330dc601e27e3c58f0c813f161c489f89f870a341754fc18822027a7dfc5dd04a93ef62ee805d04a93eee30782969acb11cc6b24fb9807a027a7dbc11900a601e27dac117042d3ece6da8fa69e5f3cbc06a4fb183a615647d7c72107313eb602a8fa49f57184414b4fa98b9e17c2074c11701d13e9e02b8fa58bae093a31cc6390b413e8e02b85d5049d3e860e9855903dd3e7e2bb85790a5613d423b4f098a263c2238bc7170aed3e762f88f9b8f461cfa7ccc31519913e5e0158be49f2b101c3a04f938eea1b927c8c3cf093211da7c7c67106012d8624a849b16c13e36309863c9f17102c2de804107913e2629286a29f0f146424c857299b714642bc4cbb89ea13fc2b98a0b03f532be2ac8df10ae9180630086a297f71a8c0e58bed808216f420583c697cf2fb465d8caf04be2f9a5f6cbfb04b209945f64bfb97f6096c66d4f858faa1eaa7accf590f553e0e5ef8c8704b631f27c0ccb519e60aa460f4f7f99820aa46164f7d86763dee0a583049ed73dec7b58c1d0556305a7b5c2ad1ed53dee6188cc5055233fa7bcc2ad1a813dde01f8f758b8a091a7b9cd2f06da33f27b8c6ff0f613dbe06681269edb17241224f6b855e32ca7b4c04504853d9e05a8ec09d5b37447564f658502090a72cc18b0a3639627b1c5c5048907d6021818083db07b429781f49ec314ac2b94f5f8aaa15ca7aec555095615ca7adc049009a13aa7acc7d50cc93d5e2ab85729ea738a47a98dd29eab374c714814b1ea7012c0bc4f518a7e15041be442f885e008a7a7c48b091214342a582109b87147c6e14f4d8086011c275441f9e82083c1068199083d3c960228f249e97146c2ba4f498b120bfa7a3c5f11e8b1e8c39a4f43898610627a0c1e1032e082a79fc67d0f913ac62a98eb08ca319441d740078192001a72dc5f100fa1b8c3e04e5982b2156472d8e5888ff11fc2654f3d884611e279dc29b06ed3aae0cc8eaa9e73040c1074e7f8abe062c73f4f358c5e3cd279bc0cd0ac607ca79ac6a90d791e3e0ae878e9e671e6c3fb4f318d621b1a797c72f0dd53cb631a86bc9e570124794c5c90495103620683fd0a1d176e2ed850e9e4f144c28b851513a93c867908ca09e4b1714161824a9e470ea4271478f8aba1e3a14ac0ad05293c86645831118f13c7e0ec856503e53c7625b85769d13156474447d7871206343eb83969cbb0d4c72e4f1b82b21f9278cc1d903e53c5e23782969e1b0564786418395b6391a0bec183001a05f278ac15b0fc91e3e0c5867d0f1d3c4e0c587e49e2319dc3f74007819a030c1d78775000d3c3e02280e6817302e4011478f86a61e3a5f8c4ad17e13c361a981a49d2301747484f0b874a153a784c5530ae53c1e1c581df0f4a360c74d4603808a092a2fec5fd0c061682782c42905b21212781c6b306f53b5607a8ed508f13c0607a81f89dff1774004825497e301c45f846518eea1cd2326c6510c9a168277ec6a90f3104260f1810904113bee33e816118e53b6676c81f89df306340fc4ef79c4a15d277ac0af01cd392635986c688870e9c0668e4908853bce1ec84849de31e9c754cdd11bce3aa2777c53308893bb63fb8eeb9c4a15da652c085032a3292774c4230f312e862a5846a97370f3c6e34b9997322e6c12e8ba09d5f154c28984a507523aba758ceb109c93b9e108873b8212043401145838b061cea306c60d0f31094612880689dcb0d9c04981c48a0b141428681ca9dc7064c770c11704353b7e30085a09dbb10a42464ca58a520d9c0e54c858b960f2a63dcca5190a097463d4edb8f0a1eaa76cc4ff08ed))) (q (ReplayFast.packedGroup 6 0xc3e1878c5f19920c4c65a430f861e31941888c72861f0c6c1878d0ea1ff43fc01a803918d543fe62f8037197d070e0e18413014543f60a28164a1f702b43a180fb0dee1d1a87cc5ab046d43de12c8236800b093c00282969e9f0e4c32b81131e9d43d61ab8e429c3f0d5c70f50f38a4e36b40118087082d43c60f08208a16302542938567076a370c26183bd082e05b46d680dd1d711a0e29790b08a7b051426f866d02ca14f43414c1982ca425c1d9432986523062877c0390e5a1db411a8633075d43b62a985550ab22952875c5630aca2de27d0c5591f4237443d3857682473dc40914f939f260eba874c03f21cf16fc12450e589b2134c0c04ead8ac203347568f1ea04f0cbc81350e380a6009c08c807ca1c316942ea83ed0cbe17c286fc5a90f5e43761d7876d0e71436e14490d9837a026a86bc4a1203d10c61c881e50d6610c26b3c1e50d66359c56c44ed8a4613b230fc61f054943566878cc9061234725b2c4a116c9430e2ae90c2a1a70cb480b50d1814e0362050c05d04e202820b1c70102c5433e2aa84ad0aed43363e787d90f0238942bb85790a56418e27a84749dd315b42aa8ee888f305240bc41f98942418c3d2847903f1432e1f583ae9c730e2471c4e6386ca022e73181e1011543267158f1ca18f15642ba50c59b4a395a861c15b0f99430608890a8a11717fc2fc899ea0c71e046c1908a83f315dc2bc852b03f1407e2ab85769d4712840fecea30f4a07f21dfc557212509463458521077d022604482509e470d746e544e18a261382761c5151e4539760c58e5c8fe31fc42744b65896e12cc5b24623a0c6119a215c42b0c4535c619386918ce21a423f5c5571ae107f607a84a10fd615e4297852b09ea07f4761901e83f313e40fc44798a5e15da0fcc0f503f211e24b1c5771ab2258a85fc6571c6d3b5607a84a10fd615dc1c187a50d8e360c3c086471da942f61a88396a097412c3d84cdb8966336a85dc35b07391fae25085771d461e923dac5f907b6105232ac65509191c9625080f50a321ed41e787a50e4a1e043f550b986a21f5a85bc6471c6d42d61a78ea4a1672b4c1cb90b18a6e1fbe3f7875ea15f0d3c3514fed8bd63fb2856c4d909ae0c0225fc657097d42ae3f890a69d0b146c1ab87d685430a8405f470b8e162b6c6c187a91d0935b66b682d90f0942a62149014a14718c4851435980e20d62742cf4b0a5e3a12853c5211c75428682190a086b30d640d3479f8cf219ec3cf4ea38f02360c07a81ff83fe07f427f8ea29fe7146c82144c189823fca847c361211d3cb60228f2c92c7127c4b150a5885a02fa851c49f0cc93c2e26a8f0aa14335642bc896d096e2e1a84fc4b70af14276287801707c5426e236846908521332198c22d066142660438d76897f041c25f8489885212226b8cd710d79425e382877089c3154c270509589b2135c18250938d52424631886bca11f02646bb501180d6072a76cc4a101ea1e046c185370a663b627b0c3c109d5375e25980731bad042e08590109dab3d8476a508d8eda1ef276ac4a11da9422e07a8ed51ec313fc23d4785885212f477947258e4a360c3c287a51ec211da1f8c49907e23e1a605cc0b199a096c6774df98a1606546fc4e9b83a63a6a75ecda51d7a008a272c15b09c94226007801f02f1421e7aa889aa10b1624181508385563222840c02b0b6208da83fc04903011f2e02587caa0fb12c42bc507b8eb61cfa83cc3cf19b61e943c08ed69def3bdc3b250778ebe0e720f3c16b03cd41d60c6838903fd0ef62938173077941ce7278dd2a0e31d7c6e88e6ea0df3e14333506d8e420e5a835ce711ab141a66f88578a0cf1b146514ff387b23fca832c22d04560dda3c3c5351ab91ca6021817a83f31e1c39481f8a0c7170c31f50618aca18d4828905f8e3a1af282ec58f0c7d2d0e5a184b109322d4a5a1cb43093e2d1a2cdc59b0c7d416e3e2846ca0b3130c1da84669b7f018c6df4ae18aae2b8282bc39920ab39f40f94ffd805608da0f3c1e71ff940de1c49036a0a739f4828c56301a607ca827c38f1ea11e6e3cd8758a09b10846fb504b8ece0e6279dc38f1e75412621f89809e9b032c0f943bd877a2b7c7a68f5b009d2e6e70b81fa8a5b18bc2b280cd095e07cc38d871f0efa1fe4296449189222e6a7a1c3b5012a3d0a28fc3b50a3e36b40418416a08f15747024dff8d5237fa822cdef20850fc61f887a8a087155c2ba50418c8e3f7221bc4370d7937162b08dc48907120c2874ec7819a3b1c79b4f5185363d426d4c1951b5110c6218854e9e5b0aec0754d7b8ac23cb2310c6cf0dd510c63598d7b06fa1884218503f9b0635726d6c3a31b5940f66f386b8a0771ba436f50398cee0d3c19a5037831a2b4a2adc4230ab540d63d780550e6d40ce1cb8ad315af1d7c29b8ad6a06313046b44799812e107227dc4230f021e6427d8dc6a05f32dc682830f18cd40b62a1848ca057178412a4c85809a3212814c32b204f0124124501b8092406a812c23906753df67be8332a047052c1814da987ba36a2810c6190549094e12985a09fd73fac3fa4deb880a37aa80fc0f508ed324e02c809a97c32f846494c5d8b920af47e74be198ba067c5f0501d857e190a77ec56f1df93d7e2498f5ea0371714125501984c62b92075c0b301d50a7e14f837ca02f1724124501587c2) (q (ReplayFast.packedGroup 6 0x1e9c3d882131ba21d9c70e90bb02a23b9436a5169a2d22c628b7cb19116a35642ba8577162a146458390b1161612ac58d516d916e22d47318a89163245a48b2516b82ea44e28b4d169199e2a228b4ca2b0ab21acc1c78b1b0d8e195c587849f22cf39c42bb5165960a077c1c38e311aae360c58a875d0f4a28ac73b8e43218e2c041aa85190d1e1b548888b06a2c313e46f245df8bbe45828b1cf1b145545860ce82188bbf067445b88b503ca28ac3d68d5f0a0e06143d28f1b1e2a1f943c08b01162a054471b868f0bbe191c32b8fef09de2c2c5878e1309220eec58350699632146c71b8b1b0cae2c3c24f90689fb739d451542098326082416a820a9e673ccc79a4f5b9b6a1eba6ecc51d1bb13ca67ad8f28990f074c35f43298ce20ca23a9cc8704ce31d21a6c753069939661a98e589ef73dec182833b001a3f6a7f1cfe30665386e7418e1b1c8d432e01690caa2bf0064010819b200545767a78bea82ff00f40bf50e18a36062c1ac47278e4e38c2701c3851c052b7656e8e1ea107015c6c280f90dee1cf22c0d0830b0231e27e8c4551bd503be02380ee8b033f442c08625054e453c64b8c8d0b96361c668860304ae0a0c1368bdd1936320c02a8f9d19320fb487087c10dc60cfc645832518b245460cf802900fd3e7609d8f9c9fa3160484182a718f2325c13f8d869f3b11540764c198b9e17c48a887ba8fbf196c2eb847301f6192c3ad86f88fbb04ec17546c9844602b402986c88a7b137c2d7853c8ee30a9c7f0453d828a14f431a8c188d0b148c71445ed84c617b233fc03b02663bd22c0d08318f2160412b8281050609b45ee8c9b0bda320a2fac7c10be517b62ea83eb005a16bc86f87af0c663e722c0c625210631e48a78045054e090c7e88c5d193617d462c8ca1060e0a9c33f80370b5e36ac34286d10ee618c42c087c10bd917d662e8ca1054e01147e88c9b04860c1c1958325191a322c2fa867f87ca0fac8ae8bdc8beb19b415385f517ba04cc17545f58b5e00b41358771075e18d4319867f0fba17d23b8c7710ee61f7c3e0867f0c6217d26d5c0371b551b6636c8708a2bb04cc00980e682d3368401b84df02d1456e02d81b50135390613b8e4085ef051417b40f1815e03c28acc7750dca01fa8a7d14f1829455e8418c9c8bdf17542f74cd1807e33428aacc89055231e28a9c32d04fe3d8a7cdcf9b0be545466ca87ae9bdf0e646f78d5ea29f32741568c88a12f0a9c0764169a12e05a28a6c093227d452e56d8e1ea2931cec6bc514786ba3c6a8a2cd8709dd1c5e2ac81d901961c5a0ffc7830e4607fa855c21d0436064c74047cd8abe056c1c387cc8907370c26983910326148c740848315b1177e26986b30ace153c216852115b23d8485585df1d56143a8a1c1df173544fe294913ea2830f3c24e847aa27f0d9c0e65045a08a0e62091c5590196048a0f7c15b09c502ae05380ab03dd1b3636686f501f10626029818903451dfe3bf86bc866f0bb411c83369af7414429b8d7aa27b16f42774ebb86e63aea89dc55f09c944e634790a6a26f027460041ef8abe056c0f7512d8c0a44b289ac1e50326084c10551338a520d940e5513183260e347404e519ca21232731c5291cc541662ed86068247048c2bb5011873a04941a790109e9714cc1f784df0d753a3e0818ff49bf7155c7158f4a8a3f14947474479832237ea0a4d1310a9615042618dc320b242c40a4847901ba147c0b751318a96150426183b901c2119a897c3b9011a105a896c5250839409e2e49026a19716a486547b383ca1acc1c8837c800b175c30880048aff36542378d850afe1eca895c28b0c0d302e8958cad04c6302a895c22f04d2302a2f7c24f1f3617ba5e7c02d179d44a61c981130d8e15242a6848d0a1a0842886c19102d64432893cdf11abd449628d8d5f0f522b6c7865123899613a426651218c1e02a406d86e7052d447e116822b07013ee602e8fb8a23b0e145514d8b9b16036a88dc19515a941762c2905c9ffb16d47fe4df9832237e288cc5db0812445e29083c8a22b44546ad8d3f0cb2350288acd431a92197c6a650a183c60822846c00d06093d3e132825f1955347668e8c669d1b3a34186831719693a3665b83111a0934767468d1c9def0a0c6e6429f8046369414f4e7786a2373a6a8c55f1ced333e1098a6e999742342f9496d838206cc287496b837600f4144812b192525a64b48ccf0b5e332a4b4c5b70b6235424acc565212124ee2558576839f1aa40e749279dee0e62489c96d12b225a449389130a363834850492792d625b4493893b12c70e3c0c98d671d01249e1c789690aae392449386571ac2282c4b149599e9e2562889cddf02a20bb433b83369d6b3ad42d04f4f870a25a41cc85570eba1d946c18e251c6224ec7a7896aa1eb155c28d8ef721e93d3e2bb8963091e3d3a888c3671b71385e70b8e30a21f4334332510d86ca37ea885c195010e35d2884c51b20d103de07b86d30e8d381e7038714a20f146c78643f18a320f3c1f8510581be039401147ad84161eb41084fd789aa135c2a185451fad1a162d98684a207422c3634d9988720fa41d74641854e1902342c4df1b56366434246d189be1b446d551018cb611cc25d4fb3992a0db4644458f8b1e181a36cc6d90d010196033825500ca143a687cfb3046d004e009800b013d) (ReplayFast.packedGroup 6 0x33c66dd8df6905720ac18e885310560c74678882706ae062c42c8f15119933c6415831d07e633c446385190932214c3ed85730f4a360c6b088fd9ae221fa456c5eb1cf522264448576905720ac1f9856d07420e9426a86b30fb622b44218895093e15dc3d287a70f6237443b388fd1fd233c40c28881079e1464726888d0ace23ec733854e9c9b13443ca839d06920e6247ec843103a21640c583571e2a223242cc3a10022008429085671c52216447dc5671fbd22b671b86470fb60fcc4568577219a1e946c188fb10e221b46ae8fdd03a223cc42548fb8fb60fcc456916691e70e3c35983a509aa3d442a748ad893e23cc24c81d311c20e244568cf1107522b673a8ae110e120ae74781e507e6084c359839115b22c6c32385670f5a0614415883f10e223f41ab8f1490571f6c41588f310da43347ee904f109520ae41587a90f562b6c3ea88ad1076428c8278820915b146c45690a3105a23ea456c51b1c3e056c82788ac9c1f146c56e482b9abe20aa6f6c4df18e137663598b1b07223d42221c56507420e946e88de703e6110c35e4dd78942127c4094d578426064c6ab4dc38426064c72647f9870a415a340c3850d011c7e2b28dd50e3e1fe47024d739eba3b6c2484d5787263ce2690c2131e7133b6354856d08463cca62bc07518012426866866691ef144c6b948f58d1e13a2479c49f10d9232e3d28f5e918333b419f8d2090c33a3486a4829813218147f347db8fb621942b289088fb7155c3ed46e78d52159478f8dd50d7a00bc05480d90dce3eea18ec31d118a20a23e1c18d17350c763e1831d1ae220ca2efc2130bbd20a644887c387e620a443088c111320fcc414886111823fa40c28de51b061e943ed87c291832304462c18d117923061c2904b0aae3e1c2bb90d71102123c7f28806917b0e1c8a1486190520c741f9881d03be21842ab882b111340fc3d2482b905615da430c31d107d20a618e83f31ae220fc6b8838510524112415c49f107520a640c8513105e146441484f30d52004401081d90fca20ac6e1885909d11f962498ee90f4a407a3edc55910e11f0e1f98f8711c615dc24784a1093e3f944b9474fa2961c62340c1df1aad0c7618e818b06ae386c444431d863a21840ec8357070a390c3ae875f0eaa37446f388fd0d5215940e78f1f0f86377c1b886bd05e602a4156860f0b5a15463408f170fb513ae1af839c863b0e842909003030a1d3c27584ef1112154433b868f0fca1aa4702831d0fee05647128d5f11811f9646283531e3624223a7c521200606140a8852107420674008802102f21a3c714855106ae1d3c48487e510e11d3e87a835710ca387473e8e42863b43d41ab838511820c74177874f0ea21d543f98ded06dd222643890f510c921663478178905b056c70f43f391ea232c47b888910b2315c416851b20861e9c6e883a103a63a243e1815102b622f4479852107e5232e47a8dd711961acc62b882d0a362c6c2a88e0e9baf315c41690f511ed315e47a8c57111235c60c98fe898af21641d081d31cee0e2445e8d5711e6304e3478b18963707947854b198a4645b258ac28721d12c3e8ab8c7896171514287412183e604840e88ec8827304e407647df8c161f7a583cd931c5d2c1618b8ffc9603357c0ac8ef0951317246b84a2b856a33424dbc28521a525260ba8e52916f0d4c0ac8c56916b39e473447b98442175c3dc42499e9209222efc193229913968048664811f152c23240859632023c5448085136e1394582838906ae41a2272c08f151202144db838b1fb5023e58c8085136e023c58083530316458a047ca2b010a26dc04783571632357c3d887671c862c141c885de811f2c6404289b706ae28ac0478d5f0f621d9c7218e8f16090fce34784ee811f02144db8b190a3625240c58a2b0ab2357c3d387a90bee2b6c87086d506c6023c58a815b09ca376433b8db9160d023e04289b706ae1a3c04289b7163225245158d5f0f522b6c87086d506c6146c0c58dd7160e13a458580ed019a08746094085811e0fcc5448b0f0722064c0f2821101e6021458c8ee5129235643d886ff0ece22dc45a83511602079c2948b1b0e7612dc75cc17120212c3e5828385010a2c64241d04b1ab1110e3128eca87e728ac042906b1631021658c8ee51292021458590cf0f4e37441f98f3714550fce1f98a8903a628aa042c3f315122c540428b071456074c58c85591b8605b40b981510ace0ed47728949116e22d422185771f421e940608d83090612f477c8b0e88873b944a48b19096e2c6a1f9cb191dca252458a8a2b0ab20fcc2218b011636131e1a890c889073ae4879444396323b944a48a2b0326021458381751b8635dc585806b095a433c7b88f6e87e70d3c047cb191dca2524515855921922c6a042cee512922c6466d83f30daa0d9c515916515120fcc36a819316323b944a487b10ece12cc291916f0396023c042848316022c6477289490ab21e9c3bd8dd10a4644e43478b0b088613ba241c19316323b944a484b307ca22dc45a8351217a390c68a8383160a35e40898483098d45be3d8876702ea2c048b4c35107390fce8b28a8903262c6477289490f5239ac25985190a46134c03a916907e545b60ba84eea2d317ac58d51659ce228aa1f9c3f3079a143a772ca2b22d22c148b68b19160215648b2916f1512)))) (q (q (ReplayFast.packedGroup 6 0x135c26a86190b8a1682471c43b11c52c6e2ee8b1a97930cfc5d44bc78ed611bc7dd4285807e0a1486c4b9f89a6136428585030302072a58dc2d31fad2c1614186a295a317243514a0b87ca028a4dbc2d70919242e2e785f283770b5c108417f837605fa484c25b1a1d0bde1b582f6914b0fac45248fd8a061a8a394c4d309b21ca247dcb97033e2e2a47cc5030a9d12ee12d802b062a067c7e490f686f30ebc1bc84ba9197047446547df82361f7a465c439119523de2eb8fa70c9741ec32548f380ae11cc478cfa70e7a1bdc07d48ef8b9e00ac13483ed1e8e2f92476c43f178d238e21e8bc891c3145472548d5984a235461348df9a3a3e6462f831718e5235621c8c2291a3426c26748cd8c223eb46c882968fbf015c3ef48cb91120fa43b7878b22011f7e05387de9193052c0bd47eb8fd615e2463c1e51e0522ce2b38e2891630fac1d848a98722359a452c02d21bd22862db90ee913f12b47564899804e3eda2c9c5130b2522362aa8bf083df145c0f748898b5e3662442c13d21b522062aa88f6876716dc1d9487384ca2c1217bc31305ed184e3098e2e90ab01ac5e7483f8a2e44ea0e1c28f038520be2d98daa814300fc050482b8ab243aa414c03f136d209e15e8fe090430b0c7ba42518ace0942003c39f000d13ee2b684fa8feb146483e43b380720eca3bec49f1211158e2b1877d0a6a14cc82f8f368efb158c06684451d8e1df429b87f50d7920760ef85571f5d205e81b839b0a5e1d947128f1c902701241958242901f159c7b046d18b661b42406c5b11f2d1c9679a86e68e1f195c894463d893e433485144f1864a0c9c278459382b63ac207ac1931a41027604e80f5112238e443243f3843a0c7656c82d91fe9060e28b83570e1e387a07ac0f5013a0c746b888d10d662c6c432883311da159c1ab818b073a23e40c1876081eb027418e88d11ae202741f981e515b223cc3238901106622c424a8357200240241ce409d813a03d42c9863d0e4a07941f984930aaa108c0fb811715b21acc47986471636303483c90cd0ad215dc26d87a50f4e1e043bd8de71e7a3b5c220844507ae029c01980f90dea1dbc1d885a90b66198435c890a8e4b0c741f98d71104e146c24985551c1a15ca31ec63d07e6127c477463d863a23241f98ad911de23c43238dd9219a428c454459381ea02742c9863d07e623bc24f88f1203e1e946c18d6110ad18f604e80f50b260c741f9863d0e4a074c429472589261554444463d813a03d431e83f30b2638dc32387250c5e124c8874725892615542bb87a51b063584438463d87e6164c18e88d5092615542bb87b10ece38dc323907911c214948af8829114a0e247324593863a21fc71b889507e62214323880f09260e841d19079219a220433085250bca457c04a841a834b14642488781119503d604e81a50996006400e811507e6164c250831d0b32162c31e880d0d6603d46298725112a23bc2aa8ed48e4b128440781fd0e4a07e2407c8850c5e226207ac4a101ea221444a88991c6e191c8668ea6901b162c2cc863d1192237443f88d501ea18bc629452ba1563fd20d2c09d0a5606941f9859309420e841d18d7115b2132c48588f1107e191c28d8d73219a199c47185e50a4a1052295c31d11ba069618e83a100220e8c00c84cb034a14ac4638525082e10546b88605013506962c585990c7a132c1f98593094206946538dd911651ff6292841a8b27204c1f9880f092616642c584cb102e18f43178ca7043606966b8821c813b20ac04e8817105606941f988070712200c6eb8e9b0887282c80f41a5905635c43fe851b102e0e8482187a915b6062c70f835702a223ec4898e471005027604e882b1ae2086c6b883f30886069407a881d1102164c44a84a1173e14641e7856d213e1e947f4838f101a061465188730f2a0d9c1a48c8e903b0fcc0d280f51ae220a444a8873101b1f6c1aa90c88b2720ac26641a5834a0fcc10bc4a1071207f20d2c019105600746b8811507e6128461d87db099a225441490c906aa21ca04ec3f30942027442c882f034a110c41f8f090f561f540f28ad911e620ec3238fdd104106961f984a110b220bc78487a51b06206440e81d31df102760d2851b07e612843ed8573002221644158019013a13342c982171c7e21522c9ce3f11bd085e3d48adb105906960d2882b0439069610b85250886146c1f984a10742004401083a30fb621642b9817b0f522b6c0d2880d031643842c98846901b149428d83a10746056c0c590e11142164e302841b00d60d5c0d341a58a4a0e841d1838d15a2316c0c281a3034a01ac20d86050b26006412a834518a9085e41583f30fb6216410b852522bd1c9632383831c91085e28d84a10ae61e946c18011004205ec10b8019013a20340c38f010e4a074c42a480d9102210c446807317a5110e415831d07e62034250852b118e39343d48adb0886209c28d852507420e8c0c590e1113e181420d806b0346054447d88cd02b6214a221c3f3063a20ac40688530fb6110c29f8d711daa21fa221c4a11c9a1e9447e84430f4d23f676c88fc8887237422181d311f9393680f88dc8a570c741f9880d07ca133472988270a561e9466d452b8f02399c7c8852b1c9a23f2733c0f511f9394e1f2880d0942004400c819d00e644da726c725030a3fa25e9c15b17a5) (q (ReplayFast.packedGroup 6 0x322c184830d0616328463c902718b131566468c79062a3162574c54b0a820af482d48bd871631545744675832a426217dc2fb0ce9160e2b385211c51120e2d6858287170e2c53d8a7313ee43d44c586a9070a1d645388a7d0f8e29d48b5848314f11f1e2ab8f3509563bb23acc3851bea1d6485e438b831a38e41c546378c6e1f1c384438b917a283a176c38b1ac21c8c3ab81cf05da379c2b28dc902a2373c81c8e0498ab286473b8a7e888b12bc317844498a712ac6ee4c3b86c636e2353c5591e9a0e6409181d118751836353860d0d7930ee0798e9c83ab072c0e2819304350686359838080db07b40f881a1004e075c0ea807100da35525dac565095e033431784451e6d0e5682a839496d305f446483329693077c1c3906c966f159475448c78722231a599c5af00660eba56fc5c5057e33442298ade963f0c1c0c04adf857e1c1c6c38283083926e62d5826917c92686287812f1739254e1548ba491bb16147e348d984c6236246dcb6907522e0a46cc027206910262de8409222e143a46bc5671cad1dfe2df82830c0d1b0e2928416888b14d429b877f088914465fe8bf306da2fd2178cfb319150bbe1df872484a7094c5f5420b801a027a07ac20b05de28ec1788953167e03d454c86b3164e0e1c59f855903b23eba07ac6b3164e0e4c07a89c108ef146c1ab8385195d0bc6361820b05de045c3598b2705e22a641c3821b19290bc610582ef14761acc593870f166e2cfc2ac84a11c6a15da177c51105e215343618e970426064c108820b0d661a942a2870f013a11dc294850f05de235c51b88bf16662cf42b28385094634b46ff84cd05a219dc84583ff22223374697901917f9235e71a855721ae3c7459a42ef923e253c1778951129a15940ec8bb51c22127c67687550aee0dc43d38dd11bce0efc37344778a9a144438782f103261b0c10880f31d2e084c10586b3145a2c8c4a58b1f0aca435c25087a50f4e1ec43c08dd10ece1bfc2a285290a1e0f34808847710ff05446dd45118d66082c12686c304161a943608d33192a086c28885651c722a5c187887d828234b2288c6b3041628b470b89fa861f196c6fe86bc85e31acc105854d0d4a14fc178830f06aa0d5c4d088d705d20872187c6b3041614fc352854d05e20c3c43e897b137a07646578e431be614443af861b137521f6359820b0a7e1a942a682f1061e43d40c58dcb146e2a5470d81d907261eb459c8e430a0e186c3af430f945a26e46f78b2285e30e0c1c48385145a2a2c4dc8b230aca0d5c0c587ad1abe3c5428381970f4e2c847888f5285df0e144a5424d870a0e24545420b8d661abc105824d05de0bc436186971a6a0bfc1b48d07062209fc65e42f184162362177c6c30d5e1acc1778c69061e34d418982f0861f1abc35986971a220c2c178c2ff1a0d0bbe0dc830e84a730ec671424d8416235a112cf731a15082e1c186b30d5e0bfc70182ef11b60d441c483830a9a14fc43e820b0422358c0c98f53049a14fc2a682110326358c7a9850d06a21acc35782ff0d6215243608697091a335c04e822904a60d44682822502a2139c178839f1a25093635986af05fe093434b8ade84170d4446d82ef10fa082c35986af05fe0e0c2a6820710fe093456f87ad0a7e157243fc35111b60bbc43e820b040e0e0c35786b10a9a151429f850f10fe15743d6487fa006335c11485e100ce23742d0420b8706153429f820b1e82064c43f8f5295bf34141a58cd690ff1a5c646487d85de236c1a883890d661abc17f853f10fe21f456f8c8d19161a5c1a58e291e42320c13787c495bf1acc35782ff0d62151429f82190aba34141a58cd704a606ac28785e100ce267c46ec68b0c01094e7ef8dd3205e171c12987c48abb06e474f42ef87120bbc35986a50aba2a7c3f38aa08abb0e0c2a6855d041606140c983510d6623745218b551e3627222aec35105de1a9456f855d0cfa1fbe3f7839c95bf1acc2a68a4316aa15945ab90c91226084c3d689c9030a3c6a46ec17d06a20bbc359867d0f1e25f40b08c730d2e319a46dc54d0706236c28385290f59236e35982ef0712148428886a513fa378c54f461b8aca1a9429f8dd11bce07c430d86ba91b31b0c187c3511a210bbe17786c31cee0c3a46bc6c319291c9e02490e6861f0c3c3598aa50d5e0bfc70146cd870a2a922edc5db07c5188e3118642861f0e4c35986af05fe380c359872705de0c3c1098b5d12be1acc1a8855921922d7a187c30f0a9a1eb2187c2ef0d66273c0ac88db11ae1abc17f872703ee065c10382f1061e0da2178c3511886341463382f102f20094021803d18422fdc053811900a61b32187c2ef0d66273c0ac83510d5e0bfc46c817d16b231a46328e7f069619dc630826f061d23660cb85070a7e1a5c7a9472785de1acc35786b10a9a14fc39388dd11b20d441c9820b1e82141c2868193139e05646468c5906d205f40bc85fb15be012c64d8bdd192e106c1f58b488e4f1acc35782ff1c010bbe35986af14920bfc1c282ef1a0e1c9c1c98a088eb31d543ae47278d66292417783850d4a077c1b787270eb130ee1348caa979718bc7f58f3491db0e3477348e391c623b45e5479b8d5207643cd8370984f0d943514c2386c61802606c43f17712fc60de80a297a73ddc5c54bcf8a86134c29d8c850e0e101423544d58456) (ReplayFast.packedGroup 6 0x7cc06380f7092a10f427f89cc81ef057c0ab80f715d21c8c6b040f78846074c2b7855f09a2273441c8835070e1aa43cd84ff0ab6183c14b80f703fd10d61d581d30abe13444f981f309ba10f421a84ff139a271c25384c1138513fe3548efd0fda1af226ec1d30abe0eac4f981f109fe13e428a84dd0d7e279c26089d68d7f10cc26d8ae9200e1c8c3fb8de50f26271c26088e089ff074c82883ab0abe1f4c0f88d611b9e0e24391834f06aa1d5c6f38ae9134e27344da89bf04722a0a1d5c1d30abe145c0ad87cd03e21afc38c867715b61e447398ec3069e0d7c5768db9168902ae08b8ad109b610cc2898d670f522b6c3d385f71ba21e943c08afd09262c4c1d590b70abe07bc1d4815b0926144c79e8ed7031213fc05543ab89b610cc2898d670f4e37444ce899b0c5e2ba457540ab8abe07bc0ad8e470756068c1af807d0dba1bc405580f895d3379c3bd862f15d12bf626d84330a26359c3d28d8315fa12ac6b090bf15812ba6574900695fb136c21985131ace1e9c6e88e370cae2c4c560899515fa2b0a589c4db0866144c7388d6695fb056c3178aeb9cde1faa574c4df1b892b4626d84330a26359c3d38dd10f4a360c5688e831ac226743e3899a95a3136c21985131ace1ea456d87a51b0620b66b0882d13212a0e0e791131ba90e5606683948ff307643fc47039f761c0c87e4a6f86ae373a52ed0530739280e26181e50f5a0374283850d225e3aaa2a8c56503b21aa41c288e71c861d643ae875f0eaa37446f381cf06e23c7c6ef86bd05e6183c05486290aa1278e1ce8e7d1769276e2b289da91cf159484987799cbe0e72389c8ad00ee1c4c3bc48e58cee3a92254c4a9180122ae7c684ca8ac718bc25785628e3b379c6e88d7a8e2f129c24a8b6709822dea356c1d920a116b629b81d916ae12ac31787ea83fb1aa40f4c56512b21c747a6412383d207f409185590b5a0e146ab891302022c4c3878b3b0e2d16b609181e903fa06740ec8559054e0e141a686ad122604045c386a90e1e2cec2d685768d5b07a46ab81fc8a632ba4162418f8a621ab474a818f07ae1e5231bc0cb20ad16b63d287a70eaa37446f38e1d03e61af46ef802f0b5a0dc41b7860f0c6e43f20f4c123070a23142ac8ac7159207a435481d91c221d541b885590176045c56887a70e1737446f382ee854314fc2a4846683fb07f423b812283fb048c4f68559070a239c38789e3093e412c2bb41a783b23d32091c0bb034e048c52181fd140607940c98ccf071a0844489811314ba12845328e4914ce191c866870a83fb0e24150891314ca12dc0fe90bf14b90a86532838f1c9212fc3238a5d14ce127c86690a305ce2892091c1a70176048c5ab85590542244c25b8f1d0f4a1e9c3d88d831ba21d9c6b08a9f03261a9c58190c906aa0b9457542a18ab212fc5a7849f0aee1e946c18d611aae2a7a0f4c9130203412c78e40dd81ba10b40f481010541048e05d81a711ca156457e8a8314de333c1c690ab122603cc0898b3b0aee048c3d887670dfe02746678913071a064c0f281e70a5226ec4558eb91dcd2a0e2ac8ac71656244c25b8f1d0f561f5456490c906aa29e41728e3720822a0a595c55915a21eac3ea8ac9097e2af424f8e370c8e3f741738a8295fb2cac5378ccf071a42ac0798113199e244c59d838d032607942ac85290aee048c3d28afd0f020a6c0d08e37215a191c28783cd08f62df42638b30967712dc2508b7c95fb2c4c2638afc9657156405d8ac715260d4486489131c562b462b885771556127c6c08abc956b42ec24f8a559dd61d924d8c5bf15a1217e73b8b3a90b7382471644f7891a02720d3c4f71362069c23f8a42834f146c0d3847f14ce410c3d587d50e1e297456c8a65093e191c385cfdd13762892380c0dd1cd9069e0c5851b060e11fc42d885f14ce280c821835707121c2c3d28e73034e2b846c1802903b6077483a816700a61c024edcf4d0a6e25624d8c9ef1392239c3878ad913c6191c4f6849f219a3f744d889bb85361eca473c983132e23961c48fb089ef13dc28d88e5146a299c1a98dc891cb11fc27bc0bb130627bc4dd85591cee0d444cb89ed2192244c715901f0fea127c4e9810513c511fe7068d5e869b0d441c28caf1c8613e427b834d0eb902ee05d8b4b070a239a05dcdbb156a07945b886b307222b645ba856916e62394489852b096e11fc5dd80ba91cf2dc46dd8ab50e1e2dd45b98b6d093e412c80f48e596e236ec55a88e5165629544738d5f13b6084c5378b4b1b971aa43ac48e794aa0d446dd8ab50f521ec456d8767220e42f472189db070644d45a548e596e236ec55a88e711ca398c4ed83571bf5372671590429b772dd41c48dbb1c2e2d2a6ddcb7116e638dc32b8b6d093e407c3d28d831ac229526d5cd4719860abc61748ad8a3a01dc4564d9986ba40ba6c8c25d19ad35ce6088c71055a318a6b3d0ed0ae9355621e88d49a6b01542ea8e5a9a430fac46c448587460e94242809c9a3b0be46d148e1938a272447089c29a0f02cc1524ced8072329e2db8d0e8ab715b42ad4c9182c205644e4441f8e76107a301c603210a320600d800d01cd31de2e4860298e70cb47b64c698ca638da3a9cc690ea63202634cc691922096463e4c6984ba098463b4bd997ae09745ec4c67991a2f741358c9a98b712dc334430d991a))) (q (q (ReplayFast.packedGroup 6 0x193c32983930e1e35c440889651c1244442668961093634b223ac3650a52256c4678b511c12128c35191110bca17ec5a2866709ae0f3c3e787d10a1e1e046e883e308ea21fc652455b8722138e454852a81c3013c07084e30ab6355c1d545a18aea1e943d88d830ece358485e8a968757144c2af85750f4a360c6b083aa8b2b0d54573455b809e355c2ad85130abe15be2ba87a50f621d9c6c18d611c662a8a2adc3650a52333c1e1c5130abe38dc63486470cae193c2ba809d0f4a1e9c3d48d830f0237446f38e6b1ac2224c5678ac11c123fbc3518e130bca17fc55784991bee0f3c29a83c289c703840278d571596138c6ab8acb09ba355c56584ff97120bb45ad44dd9c6e31a432784dd09c73b7c59e44dd91fe240429483651c123fbc3518dcf06aa17ec57b408b86ca14a42ef82131ae2022c6e1858d0b2a08a411388a30c0e1d4a241cd8306aa37a21a1c3551b9d0386027855f0906144c2ba87a51b06358407042fb8c621ae4472866281c303846ab85130abe15d43d8876704820ba41a140e18a26157c2ba87b10ece0e643d587d50f52355c26880e10d9a1344289855f0aea1ea43d887670f561f540708d5704820ba41c540e19aae14a471b8c690c8e195c327809d05f6225c0708ac285f738dc32b8647073a0d3c1cc856b1aae14a41208347069214041e682fb21463f7453b848f0962024c8968aa885f7056c17d4483809e38e424144a787121f0a241cd57022e157c5668427154211ee1c2843d8d5207641cc875d0ebe1d546e88de706e2424c3924427884a2a540b083510cfa0e7459b875e884b38dc32b8abf0c9e191c6348891111e14a41b28e091fde1a8c70985e50bfe17ec5568a7b0936402c12043f3959a2a846e58a9487e30e2c53f43c39e9607c21a1ca7b14fe29c41a0c1611e7d0bee71b8657013a193c6348e091fde1a8c2fd82e70da9056e1168f3b10e903662f2900a809f056c02780d883af149488186a281b3157c0eb80d90a2615d43d287a90f62360c56d87671c6620b20ebc55f1c6e191c32b80d90a2615d43d28d831ac2266c289855f0aea1eac3ea87b10ece1e946c18d61132a2674851898d04820b944c540d99c722662027c15b009e0fcc06c85130abe15d43d887670f4e379c6e887a50eaa1ea4387856b09a2075c41c8835139a279c4fa891703b20e1472186a9113e073c702860d1e9a1af417983410686120c1ea850083af0364289855f0aea1ec43b38e330a26157c2ba87b10ece1e9c6f38dd1139e24444ed824113560b944d141899aa239f485e40d987e6272c1c2821d1c8902ae5a18b5b16862d145a1849b16a1013e055855f02b6013c28985750f621d9c06c81891c6627320c4c15b0a2627d456c86470722079441d8835107220dc2af85750f4e379c6e887a50f021ea42b584d10e1e1eb44f3818505ce26d438e89df140603744eb8eab09320f3c6fb802508f6140429a8533084a109c34981f10d761e7c0ab84df0da6014c1f840d981b2144c2af85750f621d9c1c9870f031238cc4e741898abe144c2ba87a71bce1eac3ea81d71ba21e943aa811705ce0622120c355073907b61c28a8283af424c4ac89c70d4a3b4c85141899356057e0ec87c7070a1b9c354837081b32b6432383910d66079488f85130abe15d43d587d50f621d9c3878c690f5a193c04e850701b205840af89e91382038624f8e0901c1057e1c881e50f5a141c06c816107221c3c56c864f18d2191c35985130abe15d43d587d50f621d9c3d389bb03ca1eb4283809d223e0e741a7835502be428c7ee871d13b212c450189d082bf26a436a8e0905f6057a06cc70f15b2191c289855f0aea1eac3ea87b10ece1f2433b80d913d2127c070c39d216a199a06cc7c90a26157c2ba87a70bee138c2d98de71ba21e943c081171cde07b40f889590d7a00cc29a81d70c5e0364375876f075e37dc17389ae809f056c4f8804f13e6272c1c2855f031237f4849404f8156056c4f8839103ca136c38787ad0a16013c2b48430809f0e440f287ad0a161c3c4f28e8f15b2193c63489f30c8e1acc41888330abe280c06e8f2713aa3aac3e9849b079e03844de8e0905f6384c1e18241094e10f40a8813d009d129e35987150e361e043ea84751fba10844d9904f0a9d10f673781f10a6a11d43c18de712b2062221ac2e70109060e24d88ac815702ac0ad81170abe38e44ce899b1326266428985750f4a1e9c3d587551ba2379c3ea8435132207643548385030510d625f8e37132a191c85182e713190bbe73b89bc83070bbc1b8415b82b6060a1d5cacf0fa62a5a0afc6010b4103de2558664815703dc055815f1332056c28b855f0e9e07c40f681d101a607ba0ffc6db0d7907be3598a85071e35aa0afc0f70156057c0e98e0720a206220d1c677200d062617389b282bf074c2af815b02be07c40ad85170e322b6c3c88e73107e3b0c1a7835f0cee2be46dc8b6a82bf061c0ad851703a615bc08b855f09b6134486187d3190e07c41c186770cf61c5438c871b1c92360c56d87910faa191c7598e73034607bc761818906be00b403e86e50f46057c0ff88db167a30ec57b41ff8c5e198a0afc5f30ba2174c3ca40f7815603dc4cc851702b61d3c0ad85170abe3a0c5518aa50c5e39bc35e87f70e22387a07bce07075610d44f9842303a641442af84d103e2) (ReplayFast.packedGroup 6 0x2e0c5b389eb16f60d5c24d851d0e260ba457a441f878238542c142dd85ba34c2206c2af18290f5e2a382108787064c1088d7903a2393c65243ab889603b21aec35d07390e064a590bb128502060ca808103990dbe1a88e2a86930584234846b076e3afa1a3c1e5071a35aa1a0c35514fd0c3e2dc8e4083fb1de44ac41ed83ca0e343d64189870a04020b0c63b0c71056e1c9810d8e1e3d0404e841e81c30e440f2838081b3112c22c854e80c70d544d2404f8cae02747094007809e038406c8007021a018c1d5410d81c2013c06c800700c6144c2af810d0add055e6b0911c824b35845678a87154629f411c81ec821b0d9429483c280c7018c08685130abe1c3c1c985750f621d9c1b78121032614a41b3812516820d345af41258a26157c2ba87a71bce1f4c59a8b2509420e147028d2d176e19dc266840d0d4504861ce83510b2904364a8834112e5018e03183651ae2144c294855f021a1c3c6b881930a2615ac294855f09a215d43d287b10ece0e641ce838506920d1c1aa88d316a62bbc3ca8189079e194c3278b471c124442086c3930e1e064c0f286b30a56079c88f88ed01e605c42ba81cb0f6202443b386ff16ca4042031c51312e6410c3d887670ab638cc4ae400781b2038402780630436043409080f50abe001c36383830201001e25b85130abe15d43d587d50a52191c32b86650cce17942d285130abe15d43d38de70bee37443d28d830f5215ac2688d61219204041a78349068e0d443518501153221dc54886770d760f3c1eb87c909c214dc0ab800703e50486289855f0aea1e946c18d6112821f4c498410d8a26157c2ba87ab0faa1e946c1810d0a26157c2ba87a51b061ec43b381210abe144c2ba87a51b061e9c6e88de70f621d9c6b0810104820e145528a7313b60b945404121873235841c28932821b0d9429486b3071e38dc3238657013a043425b81a70cca08ac88f858103a2129c0ad410d9c6e358432b809d100a24e424f81a680c70364070804f00c603d40c985130abe15d43d587d50f621bfc3b387a70bee3744294870f07261b1c323865306de043425b90c90cca199c1a786250bca1a8c33b87c909c205440b083a72022072c079806b1ac608440908f6f0a82151c2a581e30182143c88d846d07c622ec0488dac821b144c2af85750f621d9c719894b0682257a031c04f01b203842ad83930e1e0d946b881930a26157c2ba87ab0faa1ec437f87670a5204340fe84b7079a069c363854d1616084403180f3061e049433b806b0f92054489943cd873209041c2889c83fb0e641208385128504361b28d710326144c2af85750f561f543d887670f4e379c6e887a50eaa15ac29484d10312043425b86a7034e0e641c282e5114d06261c986c716160f341ce839902bf0d241a38794821b1c3c1b28d71032614a432386530c9e043417d815f05ca251a086c95f102a0e142e940d981c2013c06c810d167a062476f8aca83132cf40b080f50abe1c3c1c98b8916fe1b1c33e8647166e1c7c3e9878316b613d429580f308fa14d42998de11aa104362af810d1596137427f410d97120d9447f89010a52064c38783930ab62d6c1c281890d8e15346ff82110cee043418741898ab62d6c1c283930e1e064c1b288ff1202194c32785d315ee0d5468840d981c2013c06c818903fa38e41f941fd83fa2cfc76f8acc83fb38e4213418986de0e4c07a86c71ae2064c2af8189084a07f41a783670d2e0e744f1875f1ba20bac16682d9041e08446b181b903a20bf477d81f3113622fc59680c11c2618ec29841fd81ea0e4c36381fd03d23ffc16c84751ac60bf20f4c35503d106265ae8b3f03b20e140c441fd81ea0e4c36384251ffe0b9416c82111ac6074417e847506a22c8c0fe8afe88eb341466b834b1a2110964ad8dcb129d0dbe07a83930d8e0b6429541e986a22b9206cc0e1009e036410d836503d20dbc2128b5d159a2be41c384831ac110961c58355191907a6070804f01b2157c1b7836508ea07a45ae8e3d159907a671c8aa103b20e1435481e907322a143ae875f04721d546e88de703d90dbe71c8424861f1b1c58585450a29069e32386530c9e216a06cc3930e1e156c6b8819306ca14a42af80d90d8e1514352854d0d621abc585821100c603cc0d3806708ea17440ec838507321d743af87630eaa374437d836f1c3a23040a8913300d60494251830f170117463638b0b0d4a15144678b5d15da0d543f786770a2b1a8c0eb85da834f157c23a851507321d743af87551ba2379c0d38227119e07b448241a784ae17ec35186771c1217841ed84cd07321d743af87630eaa1e046e88de70df61aec5ae8b8116d607643fc8371034e128c8a080c319d623340924515879a157c2688385119e2d745a885fb0ada1a8c33b8e090d761fbc1ed8de706920d1c5a285150dad11d64ad83850ba103663878d7103260d94294855f0c8e194c327847501b20e142e8838506ca14a42af84db0ff20e6406080cd0ebe1d8c6e88de70faa38740a891330c021a8c33b8e091c0a2412300c5e51f16199c331848f094618942348b6e8ba310f44b840d992b6233c5a88aed1c12128c12080d90d4511d632786530c8e1c3c6b8819308ea07641c285d10ba618dc17288ae8ba70d942948e090d4644442fd839909ae1d7c2878dd107c638740a88ca48ba3)) (q (ReplayFast.packedGroup 6 0x389c0b7c70f013a0e4c29088cf169a056c004800b083e203c363816f01e90e56031897112de018c4ad8521084e109448a868f02ea304c1b2819305f745ac5fd41d78242001c031891303e6075a179cdf1219d07ce09180cd0ab2433c3d38dd11e3207cc5ac844516ad075e0038b55000e018c4898b850aca07641c282f313d6075c1ab839485e7001c0318913033a0e140038b850aca1aa45c187591bfe1fe41cc80c90eba1d7c3aa8dd11bce073c70e86bd05e643f431486d883af001c23e8007170a001c2138b828347134c12885670d6a3ad20c7c16d02e61cea090c0630ab5037626985350842186c2a740d18ace1fc2063c0cd088a14b205ec54103a241ca055ce43195e1d7c3b384f31ba2379c29c84371e3d01b6255806d0aed022e25582fa80db1e9c6e8877b1bce0bea031c063017a022c05580f50206355c1c9870f1ac61b1c04e82fd00da034406e8121018e20f470a40dd937e0d344e640c7822e355c38780c7013a04843e388251c2903464e58e031379031e41580d113b901b6290882b00da031c6af851b0f4e37443bd8de702a603746af87a915b611dc8838b2682a7357c3d48adb08ee441c59240dd83461402063c0f50d8e03740638b5d1c062cfa06ecb5b1c062cf2063c647013a14841ab80dd1c2a10c43af870d0f06390c5918b511e1a108c24a906280db01b46af87a915b6441c23b8b1c81571c3c04e83931aae1a3c41581170156031c0688121139a27d44f3883703b20e1435484930fca15dc2798bc50f4a32bc26284fb069e191c0eb4121822e20ac0688521095615dc3d38dd10ef6379c0f489cf0d5a10d2068c9c513c2277c4ec81d9070a1aa424f8e110aee1d543d3870b06e1031e41589cb13e611ec4f840ab8e1e0e4c23f806d01562d6c5c481d90d5241841738b1681571a3c290882b01562d744818907170207641c283570ada108c24a83970eba1d7c3c08dd10ef63c6470e80c701a205440a98dd309de14fc1d386c70882191c3158dc709f613d427e83d50d56063a055c68f0a4220ac31784310ebe0d5c0558120886337443bd8de703d23cd424a8b50824309047218aec81570d8c6118db91e62131468f8d29070a02aa036cb4d16f2109c5bb4063811602f4031806d02410bee803867703d318bc27f86bc8243333c56c86470d6607941c8911f0a4220ac387809d05d238541b486a30bca04840f482fb13ea0b9c27242fb8956145426e41e993be1df44ec412183d227cc4f889dd05ce10c2036c06d1abe1eac3ea87b10ece2b6432386b303ca0e4488f8ccf0a4207b43878185013a0ba470a83690d46179417d812109bb12ac33342fb9abe1ea456d82fb220e2cba17dcd5f0f561f5428d87e90cce127c594406d8a4201b456c86470e1e0ba417384e080db2cb40ac835111d223ac5bb8b7915b2191c667882b05d20da457890bb0ebe1d843b18dd11bce2b6c3ea82fb00d9018e41584dd00c514567c285768a0312ac31787eb09ff371473783a70ff513763478fef15b2191c35981e50722447c667852113761c3c0278c2308fe137427289f5010a27a42558633221d139627289b5134e1c743af824089cb18bc2558f590aed13764d689e113b218f44ef41f19abe1ec43b384eb0da9018e667868f1fde2b6432386b303ca0e4488f852113761c3c02781f1184613844f9806309b913861ab84dd17122e0457c8085092a13ac31984e489bb10c458b844f8e3a41da218c62f073a1d7c3b1871d0faa3fc458641f1905627745bc8b7716de2c241ab839d03fa1d7c3b185371ba21f540f88fdd02a22d841dd84ee811702f400380bb0862022c2278d5709ba11dc1e68c911641113e59c8b851b962d52045c0070862113c04544dd93da13744f7444f8862355c22789ef08ee2d62227c0bb089e27b426ec7c71391113e05d84770a360d5c2d68a5d05ce2c0a045c00717062e145aa808b084e27aa07bc62f01ed10c62b48ccf0e1e07b42858430817b355c05e43cd9c1e357a077c4c30f69037600388ff120a154446740bd81ba10cc00383cd08fa0b9c08185670a420e4c6b184bf013a113c2ac80bd03a21534363865309ba03bc7a944dd84a2148489c868f02a213a40f88dd10ebe0ba41ce8607215d02f6290844f0206159c1c98d63097e02743d6820d033202f407a8f530d8e03be70a8825069a208a05ec56709a6094424184bf013a44e4347858309ba159c269854f01de10b405e816f044e3dac40f444f822e27c44e589f30aca11ea1e6c00705ce0f32213c00706ae15421e6c433084e040c2278d5f0f621d9c3d48adb0a360e4c6b183cd0d8e138407a43cd8ace148425f809d09c23d4c70a82e90799138689c81511c3d129e2748606889f113c2b3852102060e4c6b184bf013a153436384a70ca6094429091390d1e054427482e90c0e1a8c1a78321073a226c3af804f1ba224146ea88ce889f159c12884d302060e4c6b184bf013a1eb410684830332113c36384dd8a92050409b846a889f159c29084d30d82153c05e844f094f0bf47a986971e5238548448d99117d113e21691390d1e05bc2c18227115e113c7b5442782462e0c213847516aa0d5c47340dd800e0372241cd930c7d11f609189ea88eb048c5c2442782462c4206ec1ed0a1a388c04e8197033206141c680dd03ca10cc3598ad9223e280c011841f0246) (ReplayFast.packedGroup 6 0x1e9c6e8877b1bce140400b412182422a5c892899a82430864290915f1c6e048434b8e15103621e484488b6824338dc32b8c690a42457c2ac81531036265424f85770f4e37443bd8de7017a07a4090899282a731a41c7852122be156407a851b1abe1e9c3d48dd10ef6379c56d8501017a447c0909107151d04862908567210e068a064c0ab14de0bba055cacb152a26640ac8acd111e048455080ab0d0e1a2c0f740ab952a26640ac81211542159429080c9156e18bc0a984f51c6e191c32b8abf092a371c05587828193223c29082510ace3d5444d81ee8117063c03180c907021a3c8b5855905f6061404581d303ae0ba41c481fb1b061e9486385770a32074c2ac8721066e0d0c57d43379cca12ac579911116c5075e0458c130a420d9434786a30b7a13b40eb82e9066d076625585770f4e02ae6e8877b1bce07a2045cc130a420d9434786a30b7a45ac2ac808b159e225c55d84ab0aee1ec43b382ed05d22a941a08e42811745ac609852106ca1a3c35184ed0716022c5518ab9070a02ac1aa82e907e102ae35481d90ab215ac055408ba2d61a3c276853f06ca148435185e50ab2304c1c583bb022e0ba41f882410ebe10f46e8877b1bce022c54d43bb87060e143638a9b0c8e195c2558c53219a2a721c5c5bd03ad0e0603180c9031e38e408b800f033707c42ac838b069e0e040abc68f0a42146c6af819b224e1e943d38d831ba21dec6f38156871707c42ac81250703264423d899a824b1a3c290851b1abe066c09287a50f4e0d7c6c18dd10ef6379c89381578a02055a0f8c99d08ee2a92092c68f0a42146c6af87a50f4e360c3aa8dd10ef6379c0cd85010e3a04920cdc68f0a42005e1e6847702a238ec54d400f8d1e148471b86470cae003c4ce8ac3112e357c1e682ed0f4a0544128878109de2aec24883bb1561003e71b8657071e31a4290915f0d1e3fbc359800f069e0d8c00b899b1126357c78982ed0f4e05441288dd31572413c38e81f0802f156400b89951316007e24f8a550481003e71b86570c8e0e3c634852122be1a3c7f786b30d461794007801f1336224c1e682ed02a244f200fc0170efa265200bc5590a42146c6af87a70f6237443bd8de70ece02f428084eb223e068c53a400f8a421a3c3518e370cae193c634915f1fde134c6118db90bf6075c00b800f003e38a40cd83e30811032671c80c8866f0d0c1c541d78a8214fc1c7911f05d903260c780631596075c3478c1300c645ac55b836502ea2b344478521000e1a8c2de82ed154207641c286a91e6a154483087ed06aa2a143aa80c907e10bb67f781ef809e38da0ebc18f039f018c4cc8219159a1594565868f0a42109c1ab8aa1191a0d8c53d82410ebe374405e868f1fde22444478c6903de068c2278ab6831f001c0c7806302470bb409181d71c72073a0ebc2ed024607fc2b2833703ae217a0d3c12303fe159471b86470cae069c255862f0aee1e9c3d58de70faa401c4728660866f0bb409181ff0aca2b1c54984ab1c6e15dc32386570f4e1ea43d88abd1bce2b6c3b381a5200e441c85d8aab0cee265c8888a7885db2b1473b8b38831f018c003818e839f0e04564418f831e07fc2b281cf02460e046b08d830f4a0bb42bb833716ad0e0656387c7153d07fe5648b8508ea2e1c2ac81d78956459a0c7ce370cae063c0d3cac717062e1c5be8d610246124c221418f9c6e063c1b2852903ae0cdc71c8657013a191c4458ac5034e2af20ebc123039f38e4562418f831e05dc4cb89eb13da27bc2558e71203d063e71b864702ee08640c781d7066e073c70c81fe866f12ac38b41ff86ae323a0ebc18f1c6e191c24781cf1c15069e86681a6839f1d8c3b287d51c4a19946af862f1709063e5638e85170505de091847d14de2b120b7c76709d5054e0ac85651cba387c29b81fe82430e143ac90712179018e090806303ad032619b81ce80c7018c064815303260bec6b885590e1e0e4c0bb818f070a0d3408088c3166a12840b7418f82a635c40c982fb0e1e0e4c0bb8559031e2d7c2638b26831f064c17d839301ea1b1c3878d71031e2c944698b5306a2385425090d722461ec468a876706ce0904577418f83260bec1c980f50d8e35c42ac852121923c74063835106aa1e9c45c8b1d15c6374470a8e3b083e063c1e1417781ea1b1c0bb8385069a25444a68809093e05ba0bbc95d12ae257c405894b093e38541a8901f22461ec468a876706ce0e020a9c21d0726389c1ea821d07263d042ac817705fa3254645833d2192054c4e6417787260874290868f02ee374c29f85410d8e0b64106417782a205dc1e6882502b50f561c9821d1c4e1484488895d12be202c0c5851b1abe0f340ad91470f4e05444a58dd10ef6379c407868f0a0225521cac89b009d03261ca8063000e0f540c982fb1ae21c3c1c980c916ba2e244828b81070a128c0b742fb8a421a3c0ba8c1306ca0bea1b8cbed0d4505be07a8d2d0d8e385489140c9833a05bc061c3850d5207642b287f90c6e1d641cc80c301921d743af87551ba2379c0e783711baa1c0c35e416f8aca0e4c3878d710a422d6c4678b51018e128c0b78b4d0ace45ac07a8b230d8e15741a88e15224634521eac063043a0e4c1ea8e2716b90f562b2870f0726018c10e839507aa10cc06384cb16b62dfc1c2849719450f561c98063043a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c602a8430825b00fc19b8411099a027c09690a88a63306c610825f179914b65ee8c15023e3262295c5210a4a1c1a28ec53f0fc1145629f8ecc8a03001c4c344ff8a822e8227ec193042113ee0038a1689ef001c53444f5843a0832279c5bf1b3513965f98c05055a2f321d2c8fb175d0e8e2ce83a5009e0e8a270c1330076403226eccf51a320aac65b4497862e351223dc47b22ba335a23dc47b04b63d3c65b447b97c609645fb447788ee11ec68b82591985125666382ab1a0112462488d3907da2ffa248c3e707d2300a23fc47f1a8d028e09980a2890b2f8c60282ab17e50c2e2428cb50616317a242c309062a319223dc47b08ed11162228d4088f7098412e8cb684a711ec1294481989e303c1578c3c8887110c672447f99860aac67e447b88f609741318be288fb30f41558c4088f7330c601825b19c511de6718cab04ce335a23acd4119820abc616444f997e0aac67c444599f60aac660444399560aac669443d837e06c428744378c0a133221ac76f105d0f361ba86730609045605383cc80c304540308d9c8863009c03e442f99d2337c26f8c60884f027c0518529223501860308114884b2f0c5dc84df172d10862378004883f177435080648717017401d81350715103e2e785d719c510360de8c9c87470e8c27b440987ca0f1a1f9c5d70c963eb21eac2351a75070e0e183d4879b009c08c83cc87e316dc01c825b00aa0fa486e8fa487c7014c08e80fa81870fb406143d588220e0488d80a2879b3e9c31080d6825b0164096433788220cda13ec05d04fa0e021e1c027014e438c81d80d6877b06f410e43bb80563cbc0ab40ed82760b0407642ff88220bfa1c5d15b013e103c8154381807604d47e0437191421ce21a6c6591f510d0e2e282bf19a10d060198d8b075d04b6096809e866f17641438e8685ff04fc26740d5814e046406a42eb854e0baa179c5a50bdd0bbe2c485970c7d09362c08c9c83ff308465b82a919e907f664e840d18f107d66108cb7055e3462093c6fd024d07ce66283091a1907c60a581f483d3331c61982a91a0107860cb81e10f5907660f288ec83af00dc29e41d39c761d02044c0892291073e1c3881c834f00dc36841a5890a10ba0cdc68d1845063e01688ca82ef16a445841598cba3592070c6b301c1055e01589b882a710fc5994125857e454a091c02d111104860238fd081bb3dec17f40c98b0a4462063d0651d79030e1318c18817b02b4841409780d6302a036c47311ed018e6058c00803f0e8c1d284f6802f025c6be400f80e22f6a003c00f00c6005c003801f024638e407a80bd0ab214a403680c306a2432456785590a5203d406183512192224c44a834d1546134c10d80c7217a168417987650a322ae47128aaf0ace435c6d483bd218a2b02063c893112a0e0c36386571c2a448c56084a121ae323c3d883670ece090453e40c3952e21ec43c81011e3a432425b83830f560d3c36387d50c8e3854716406d81ea02f42ac8529043624fc4a0893100da0d441a689371266031c3d8876701860e5a063c567100a201c26985770fea127c49a89391b520ef486240c384a224fc402880709a614a41c186c718d2195c70a9123127238ec24f8c8f06ce1a7c814892f00ca31ea05ec529043624f45658a95111e2b341f983510aca031c07a839d156e1d743af82510f02374406180bd0d0e07ba05ec567159624f426984e9017a2ab472b84b52246419c71b40c39ba215940638ab70ace224444783830d8e191c32b8e15157e13a405e84a3155a0374240401f803e048a055c389102d007e71c80ab003e1564061899b098e263a061c55906ae0f348648159152d007e48791251261003e03180170436001c007852906ca022c71c801e81170d94294868f02ea45ac60983710389007e4898ac5034e07ca007ce3900c6005c003801f039e030c00780c9069e022a064c5590336055c864899a8187003c0f8408b801e066c09280c31321007e48981ff02ee158c563401780c6063c0458017024238e400f406d8ab201b200fc01f11262b3c44a8a970ab214841a68aa31c6e191c32b8e151582032455790b11572124c2bb87a70e3a0b9c54340c98ab206947c38ab90f4a1e9c0a98e3a803f007c54c834d154a156471b82e90cae29fc55a8ac2803f074c2ac80c905d222f485d87651c4a15dc3fa84ab093e007c25f84c1154d007e554801f110e42c2064c1d30ab214842698c691c6e191c32b82e903b20d3c34b869f0192007c7a18e3b035e42740eb401f9566007c53a41d78ab205440eb839d0ebe1d946e88de71c4a39bc35e865f0aed07666348e370cae0274323838f03a607648328e1483b3148406486a30bca075c2c684a71105075e8b487630eca1f5471286670fea127c55490b11565074e2ac811703a638dc545824d0879074e43c887b0ab2148432386571c2a2a44064849f151e15dc8588e3b0f4a1e9c546815382a21e046e88cf08243018c0c7808b1c722b2c1f98acd152a0d442b28891111e148471b86571c2a2afc1748a7b04821d7c6e8877b1bce04847378151214e2adc24a81e8824307f41738a84802f063c04580631c72005a064c55903b1005e0648017133a449454c40178242005c5518a971cb2266a00bc5210ab2054c6af80170f4e19dc6f38b011bbe2a2a0a9c991069a263a00bc51b1abe) (q (ReplayFast.packedGroup 6 0x91e153824684870a9c1214643854e190a152c2a7054918ee31d8084847f08fc042463f854e18fa260c00714c9124e385815d800e13dc315802102ba29942ab8389031a0d4485c86fb072e146433b876514a23894274901f14b21afc249892b098229820aec4f702ba0082385c007140e1c2c6ab862b0326001c17d8a6914ca144c2ad8a47070a4112385cd570a920084315819306a2001c534839d0eca389486b8cdb1ab22984528901314c91c068508022835304cc0d446db99ba2ff46958d2f0bda34c2210c0071235038e6ca842080230044071410b8022042a348c0112209034600880d0811300440444161802205820d1c01103451a2e0088ee683b300440ec414980220522326c0111d5517f60088df88ba3004488140c78022031a2cfc0110bf91676008864c8b37004470445998022267a2c6c0111af1008e00880228b17300432e8c028ae716342cd45178a06142c0e644f989f2099c6c844f99956098465b44ef8022167224bc0110ba10a6e14d808487430b341624399892e33021b1c00714010d661f2860685cf170434842e5857a09b47e741a1800e21420aec513217102e605c86da81c3155c1cc84f9124d02e605c800710a2001c115822d02ba0384420415d86a20e240c68ad303a208ac11681a0817302e411686db0726380a05cc5db0172073c083c00710dd039e715909e8173001c420409d85ca0212010c0071471007e008822b017100767be88b5211a091a00cc2e70109004608387010022001c40c40118b16039c003815110da0e840ae884f00420064008801d10ba145c00f8701013a08742b987a915b613bc421818706b20d8c42344ef8022167c0ad409d8b16039c003886d02a20e8443880210032004400e885d0cee15cc3d38de7208e214c85f809c8743162c38083a10a42216427788710ae6215c33b87a70c5e40f22c5c007100515ce34587db0a3612dc2b940e7800e21b434587db0a362b7478e401f8b32162c31f80850e02004400e80e7043a007c8a747018e02001c40183510fb61a2c864886c8e03001c4278021000e0064008801d0742304c42e859f0b161a2c6b888430d020bb442946ff860a0cd2162c2c51ed6021237dc38921651b56176868d13620cea042c007010a3f140428383070a287435981e5042f1b1c166837c82df05bc3d84085944e085c04286fb0daa288a37dca29095612c45108d81143d1b5624f8a288c43155c5a44085810a066e28d85790c421ec2042c0850336286c80f84a18f621d9c85e419b92f2212425089f906ca14a435e80850df6407c3d887671cca1a0436a819b143912866ab8217894227e45138217217e28740e7808489431c3c10bca23123a289c250821713f21bfc1c9884b10921c041ab835506a225e436a8a1b01121c0e2668d2c8e030e6c3b28e25203e021237fc91d1446289c10b89f9070a156c50e46fd8eba1d943c08e251f3d066e0cd82ec8df7001c51246f1800e297a375c00714ad1b9e00388688db7001c42646d9800e2112253c00713ed074e19381d2803f0b34165801e869318c47f6425184a2129a071c0e30ace0d22342c5670d09005e1da84c3002d03be1da80ee820f167c08346d799b2349c1318bf88da3218471088de8d9b0cec0a583328d833a2c82c459d8d6636941be42498b3a092235fc4ad096e296233ac589060113b624f84b712490a7e7aa8da31ea5079e0f381750a4613b458c833b066a14fc1d0823d03a619d414f46bd82ea148c34786b122220e8e19d86bd06690a7e832829e83a70c940e984ee820f027408383a28d7b0c948a24349876a13a407784c30d0e0d22105c01504151aee58586c68747162c1d146b982e2071435ac03f007a0cea358c17506ca1a3c609916b0e820cea356d0030d264524108854701491aae1168e788d4f15c425885eb20dd107e26988d686c70d8c81243c39c6e0b343d940c38cba030a1c5c119078509e613c838a84f709ec20f41d78626075a31cc0070c71156612d855881ab009c06a434d8b4a0d32077c52501dd138613a84e08d43098c69a469995be321225dc05509751a4e089809d0e7502260c9908f02d605c439d80888d17001c432467d800e2812331c5411ca919860038a068cbf154c08042ed83de1a24176465189ae013a327c9ff1c6228f2325ca6d130e1e3c51c463986ae0d444bd4637800e298a315c00714d918a60038a08829f05ac0a7462186ae398230dc651046d017e02f843c8c1b001c4fe4601800e24822fdc007123117de00389fe8bdf001c49145d18e0211a20c1c5eb0eee060a1ccc63107322e6c2978ad6801f0d7c00741a1871e0682076c45b01d9124624885d086d30c7c1b445e198820aa461e45ad8b5a2f320bbc02d02ed176e00388628bb30c5468a45d399f2318c26f8d028ba334fc60083eb1a6d16b65f982a917c5168667e82a91985065e0cb90f08b3b003417e4595982230ac26f8c348b0b142c0e545839756254c5c6457f998630bc1548cfc8aeb32f467b82a9185115be8aa8c148aa315445ee45598556156215dc0b305763c3a2b6ccfb1ef230b22b4c2bd1e1d15961f284ce825f04bc64e4563828232722afc2d51a61157609b8c9c8ab315fc395880c8aa3305408c8c388a93001c495453d80b62b5229cc03f202d109e34c84268a671a848ad84279d16109a047c541011d) (ReplayFast.packedGroup 6 0x10945e18bad172e2ef45ca81451772075c01b819d01462e2a01bc39f006e05dc364876a80ef151c2a28fca80df01bc26984d90d2e41fc13f806f03761c3415f406f84fe0cac18f832d03760afc03b8bab000e01ba03bc5c5057e091c00585470a8a1d7c164837a80df1714123802509a603343838223177210945c68bad172e1d841cf8a4d142602a40a2806f00ee058a0ddc53b09a60334383854308da1b42066c1bb0d2a142428182c3083a03342e5873b019a1a64161c1bb019a101c34b850b05860cbc6bb80cd09a6321426184648587033438f823e837706ec34f80cd0376134c642871d0e3e1afc1b082c308c91c7606681bb0e3a101c34cc4d3190a150c284853b0a061a6415e846a8e3b03342e584d3190a14242858503083a130c13f87c5205244cc23242c38a12140c2618798837703340dd84d30a12140c34c8bbe837703340dd8db90d7d06ee31281ba847f02743e241bb819a140c15e8bcf0d4503360dd82c3047e0334192832b044e0ad415f871d16361dc65d78bc917591c760dd80cd065e0cac47e42c38a0606ec066832b065e0c9435181538b7e1c72066c1bb019a0cb428581531aee140c28484170d7a2e720a9c343019a172439d80cd0b920f945dc8bbf057a28ac5c68bab02a602a45e340cd819a0b0c2848503104e0af420d8133212d17862818c26819b109426985030a121dc420b841b09820b0c05d848f0b7e179411384d70bc22e740a08913019a299c5e581ef1485178680e85e117251dc61a187708bc3134c2f0842501751dc616186d189a6109405d8bbf0bc330345c641bb8586142428185e1082e2e740a0821b0a8e150c28584cb022606ec7c646bd828208722f0c5090a062c5420a813f08ca00fc2a38711056a150c2f0822709b2021c01180bf05b21aae2a2867585aa1b1a2f0c5090a06209c15e871108350b0e2f082c30986150c284853b0a0619d423686ab0686106a355c28305d519d62f087710586178426185090a06106c31cc28105d517862a1853b057a0afc2364465843a2e72161c5430a1214ec281846508ce105c20a87170585174e00389828b2b318c1548c5e8b030cec46f801089db34641568c2089c30fac865802d22b112ae25584ed0946297a1f0c325204504461f08111090d12ae276892884c334641308ce488fb0a942c385970039107e2d88c83193e343c61c43bf8a16142426c87e8873b11f4627437d8b0232a2122cd47180a09ac68c414989c2403401f82c4820b178460740f78b8a012412340d18b2a0ab42e940218486091400686748023001c51b80070022247c08289fb00420e2475190bf1465008601080070022247c08289fb0fba0e1c35540118042001c51b80071476001c1ce80d1002228d407b8a2d0f4a360c3238657029218f4519414981ea001c08289fb05360e3c077c0ef06f903de08280070d0227ea008c007073a03443d587d50c8e28ec00880f7146100460038a3b073a041406887a71bce1e943c08d830c8e03d44fd8011145e107c077c1d11ab9004605c81a300220efc3ee40d1817235643fa8555146a28bc518814901de03421cec007020a27ec1c4818d1c6e450c3ee41058042001c35e897b146e146c08285790f621d9c31c839c820b12ac25b84b1093e28c448f8a2f020a28ca35ec963000e355c48f8a370fba0e14355c007147604062ab81008aab155449d45338d9a1b421d1c02d07450cc61b286bc851f1aac05c41c3866202e209ac1350385060e24d8182850f0a3c299412d850e04b238ec6ab0e391fae0038a4a8fd301a40114779864a1c6205ac0b50ef106966b4820b034912a603a84a889f313e45f345858c2202b414c44e98a0616120d1c0ef09d205240d1468780ae23c229cd0270a72072a1bcc3e7006616a421d837888af166436343bb800e0eea224c45708911486003852089d31a1c27447e5800e24320b6c16d004519a62f58668883f134c2b3841f0a9e413451947e1a096336a3c3c7871bed1f760038a2c8fb7001c52247d38b8a18fa325c64b14c91f3e69887cd868a33923e3c5c50f3d14862908a5f0936293a290c4b1093e292a1d1c5a907d61a82153c29d017d074e290868f07460cd419d860503a506a615381a88f870a9c63947b5854e341a00ec2a700391e7e1538da68ae70a9c2b94085854e3da2008c01101091af615386bc8d231a4404243a3854e0e8a0f3c1e701091e6e1538ece8f2b0a9c82e4793854e3f3a1d5c2a707550bbe15382ee8f230a9c760416182c20212241c2a709050d1e1a380848f1f0a9c46e4783854e3d9a3bec2a718ed1de61538f0e8c070a9c3014777854e32023b1c2a71c5d1d861538bd28c470a9c311475f854e40823acc2a710251d5e1538b068eab0a9c6e64139854e04e23a7c2a71b81184e153861281e30a9c0784741854e3b4239dc2a719a119fe153867e8e4b0a9c3ee4721854e3e7238fc2a71bb51c761538fe281bb0a9c06e471b854e3bda30fc2a70c3d1c66153901a81d70a9c0754717854e3f3238ac2a71f851c4e1538ef48e230a9c7b2470d854e3d8a37dc2a71e551afe1538d868c8b0a9c32242c38586021215fc2bf010908f611e808484970a9c12542bd857a0212160c2c1010903960728084856b0ad404242b98572021215bc2b701090a7614e808481bf037c042423984720212122c2a70489))) (q (q (ReplayFast.packedGroup 6 0xde1638ce480430fa421d8f9321c50076010812f189e157400e82c5058e33941668d4d198a30c4053811704b623cc01b401d806e1354602801d0aba30c40978c4f00320ba435f8d3b08760fa4003838a803b0074010c4d51809007612b812f189e157461880a700a6009c0108d470b7e007467f82b5058e0b3435f871b048e33946a68d3b00160124110825f0bae0e7c6388d190f860c7c6a78d0d0b6605143368e950da618243a682f7054900760108d4704ae0a4c2df855d0032091c0248695003900860358257025e313c2f28263048a33941638cff0042006201bc5631a81008635f87c30eb234ec6a78c7109be00dc0a28d0d063e00822d3cfa719c916960038a608a07050c0bc434b86963432274c3070a0613a463845a3868a34c22cbc69f1a3113c6414832b1bda353a1e3c3e507d60f1c69d44d5827a327224bc635092b001c52c447d8d660e3c24a44498fca0874494831d1d0a17ea19ad0f50c010cbe6db837306ea112218ccba517722e545e08ced1751090e09b8243049709b4175424383a6338c125819f048631ba125c1d319c6092c121c3250485092e0e98ce30496352c09b834f074e31bc26f81d3066a425c2788dbd0ba5092e1938243867e342a0e9c0451e4a1df412184d504961c7c12b8d4b0b12168c13f871104da345c60181d3065e1c4c6264169863205a2197cd3903a6338c02a802d073e1adc67182211a8e33f430780ad065e0b5c6a4840f1f4e1ce46c786cb0f3a16140a1866d06d60c0c685432f868a34ba0e9c1371935069e0ca853d039503461b28dbc81770c142cb82a4803b0b142df871b01761a7c00e40bb858a089c176401d85061d5419a85bf003a15ac06e401d85061d540e985bf048e1afc38b822701760f94183800b08fa007433580d1034d02ee006800b00120bac24b80bb098218cc2d281410d8614142e9847d06ae0cba2d2c6b917c2174a24bc4c3092d069e6388d4f034e34ea256c4af095a13da0c0c1790d0a0602042c03b015e02122cec13305d50b7e17082df041d16460158c4b12123382075c455008e03aa279c5c106ff186431f41b3828206ac0d881b30a1a141c00c82e906fe105c35f858086ff06ac0d9858103660ba41bf856b0032141c38d84f3136238dc00e437f83660dfa2b5c5890b22181a20fcc9d18f243fc20f431186223432278c56709e1145e359861e8a070c6c66242e59f062fa432c82e518fd13b646a843b1aaa34920bdc5a902f513a60dc8db0816b004c05a44c785120baa1e7c4331149057e08b82ea8203291c0af89fd07120404524415f82be291c4be851b06ae039a0afca47098e290c26885130aa635643d284e9124e28f42b58a470e1e29041e7815f01cd13a632f85130706039c428835106aa00440448a0e898f064c5238a4905f6155c2638a2c82db05cc0b644e185160baa26ac0450b7e092a262c5bd0fc5125616686c684df001c255402184de00820bdc3eb02f511b60038a1488cb340c1548c348863116c3214127824e1f620f6c3c303da38dc1c7906505da1a3410d821906ca36f44d885b9026e0e820f6c5070a5207b410c410b821640540114425821635ba1dfcc4f087231221d2c3930d150dfe28386a286f7313461f8bd10bda3122197c4dd0f260c2e2768cf485cb09a412e8bee8587098c63a426b85960b120ebc4951a9906fe5eb826b18f906ee0df81b1205505ee2ea85f307d61ef43e0876d0dc6432c0678430829316a42d385a51aa503de10a824c817f351c4528d3a814704ec84b40a1861640ba042c059004501de0ef856b0aae3bf435487a50f2e410c391916080df001c4004013819a021403782810266004c2b4406f810a0af4413804500de01dc2748b9f0df6178203bc085104e1ca403b806f09a603343838bb917160e945de83eb13a5021628585030a1203342698707010a01dc2a1853b08da02ec050806f099e2684262848d044e135c4d8859c8143238c5c78b9308722e42042c08500de2eba042c08506ae01bc1a184e900ee134c2e94085857e01bc28180f70df62c1203bc0a3017e021405082bf0292191403b4149810a02fc79280a300de028426b84d90dfd02fe04282bf09a6033438385430a7602fc2338642817f2e74050806f010a0d0c27486bc814702fc16680a2817f021428480a309aa3f6430c8763057d028e05084d3019a1c1c2a3854506fe2a2421240a1810a0d0c03784d309b201240508149057e03dc136828304ae0d0c26980cd0e0e1ca409b9097033a10cc5dc8b8b177a2ea402a84e08143021415f80f704da01241a182270142028c16c80be8293145c0bd40bf844e02141a18049057e03dc13680a10d56028e2a38543017d028613682830a12135416685e2810b134c26c80850142028a05fc0bf077d028e04284d3019a1c1c05183270849028e26c84d706020212050c049064a0602042cbbf010a028c050826d204e01bc06688fd0bba1dfa050c5430a76134c066870708da01bc05081bb17190286163826d00de03340a480a1027a3fea0ddc4d3019a1c1c274800717720e948244163800e2602051c06f0ee1021615e882700de140c03b86fb0d4501de03784d3019a1c1c5d78425175a17241728bc880df01bc13f82bd008a20840788bbf00de0af413f8045048e161c042831f00ee1ed45d5875918ba209c26980cd0e0e) (ReplayFast.packedGroup 6 0x1d0c87d87450e8e11c423986e10dda1bdc6a090d101f210cc0fb84c907ca01ec0ce806e81c7095c00e82ea80633bfc123401f803e301401882d119ca097c2cb4031803e30146a382630061036600e80c385d60af200fc257000a007c01bc59d0579007e1688c31000a007c12b801d05d60ad467f80a91a8200fc6498059013e0f945df8fab0e8a1dbc20682611a8e102c69d803308760ebc2d98c9d1a9e06c4213401f9862095c002801d05d60ad467f80a905a2001412b801d05d60ad467f8059007e027c2038d3b0822351c1f282611f5620a44b587451a9e10d46384005998a00dc002801f0186301402c826b04ae2efc1c08d4704ba099c0978ce48187096c018403582721ddc06c83751b11007e662801f180a00ac0028037003a0b441658ce5058a3eb405787390e5a048401a8d3b0b6e08dc0aa8cc5003e301401b82d119ca3eb439c872d003a001416582c5024200d439f87a30bae34ec00e84e11a8e16ac042c3eb0be500d622a80470f35007e01b8059000a007c6a3828d070209aa00fc037006a346400e801f05d60b5413a87ce803f33142d58037006a346400f82330e560b441658ce501c633fa01ac005006e331400e8bbf12d60a242638c71006a0b441658ce519fe0b1407181350e563a846a34005806e3314323801d1a82030c6028059000a05644b58289010a131c6388d47222a00d42d585cf1d421cd43d185f107ca0f9c04f80411a75056666280851a8e09740184085803a2efc16582c500760a1a002c037198a3464002825900630b4467240059a3200140f88036800b33140188c71006a070c01b80c3180a346400f8d410c8e0074162803b010a050c0028d47222a16ac2e790f900221cc439a833b0e0a1e8c2f883e507ce3b1469d819d0b8e0f2426d8164800b0074002828d0e560bac0ac4031806e030c6028059198a007401e80311a8e07cc395828d013e0bac20583d483e700c46a380c3180a00dc68c800503e30b6c672834505b900162378d95006e007467f82d1051a33941758004806300dc0618c051a32007c6a08cc50b56173c32e8f45198a08cc11b80310cfe30c200fc059198a0c1c0f98315017231c401e814b003e021416241599a32331411a8ea1046234ec6a38cb1062a102c12240c3806e331406181f105a205646728d19068a157a0f8cd410c8e351c88a85ab11dd05660618037198a0b446728159059633fa0acc25b01c61cac1058f968187350401b80c30596331401b82d119ca096c015801d19fe0b14057807902b2138468c40799f5a1cf4371861100aa01fc03c849d096a0fca061ccc50056350401b8647003a351c88a85ab0b9e09a41f685f10f7a1cb487c82eb05960b1406180af19ca09cc0aacd19062a05520acc01d033e05563c88c708243055c11a8d47024234ea097c2791a3100de01b8c4f198a00745df812f180a00ec0aa82b719fe1d0c3a2872f0d9e05646a0822103e2339413e900f04f2351c2038d190b5634ec133803917c9088612b82750b4d07c65df8fa704b2097468c81351a8d05660978c05006e055415b8cff189e1d0c3a4875b02b2351c3a286cf198a3ef46278ce504423e9a0aac647025e301401b803b189e00742ce815504ae09d41468d41222a339403686110d6e33fa0aac12f180a00dc6278cc5003a425c390859d098e10cc69d825704ea346401c85b719ca3e9c6878739060e0c540f9876d18e207c426d83b2825f00dc6278cc5003a00ac0aa82eb0eee425c12b8433069604bc3908d471a7616ac2e783eb1996432a097c25704ee33947d387390e5a1db4090812f1a7631c42db83b3008608dc26d8b1e8697313c323801d1a82122408e8473000e24920aac2b719fe02b43a187450e8e1cbc37b81571a8e055411a8d3b0242350417bc47307c5055615b8cff0e861d14397815702aa351a105c5b50d36353a0aac2651a32096c6728bbf04f504be12b828b04ee048468c8ce51a760c546534037989e331461882c5025e00dc60280530232029c00e82c719ca096c7d3873d0dc61bdc44c80f9033a07dc037c215193900de01b82c5003a104414682c7041615ac672871505360b246988305069500de1628cc51a8e01bc12e803680df01bc69d8d4718620b140aa8c0507d6438c36e8d951f4e00da0aac2c5058e01bc69d839f198a351c2d58c310062029c10f801d19ca015c7d38d0f0e720c1c39686cb1d42050c2638d1919623e3c0f9406f9a8e007417b806f180a101c1448bf1193901be662801d04d201bc36e86df1b2a1cb47d3815719ca09cc175406f803a30c408c806f198a09a402985ab014e22641bc8c7102aa339413982eb0775055601880a7043e3e9c687873902aa1b2a1bcccc504d230c444c819d0232014c018801d00de16ac053821f00960de46728fa71a1e1ce418385030d950de616382c485ef33146a385ab186200c41628d1904ce0bdc60280370232331468c82670b5600c425d8d0f11b231c465883e50f950bde68c8cc5003a0104203900f19ca343c18a8cb1048b1f2c638412f8456313c61880a70c8e00746a0811b08e604bc60282451a8e44541bc8d3b00820bdc68c826711e6339413a81a5834a251217bc041003a0a240d28966848b313c6188d410236029c1638ce511e6088612c8596825f313c6a08c310236029c6a0812f04b600da097cc4f11e6)) (q (ReplayFast.packedGroup 6 0xe1427b84b501f30e4c07c40ef800e036c259855b07261c3c08084cd070a34b2075c0eb000e29aa075c0eb01b6001c1c98a490c561ecc72487f505c20c743d8913103da1d9c4c4835d002103ae06d862b1c6a1fd206dc0db000e294206dc00701de17dc1c980eb01b60e142718a3c81b703bc2fb839301d617bc06d84b701f31c3c38140ef81d617bc06d800714a6155c0e78a3d0d663b5485f87ea81d7001c07586b314a6036c07c8ccf0bee42fc1c78e370fd60354323901f0c7a1e9414d8d8301dd03e600380db14a625fc7f987a51b0603ac35990bf071e38dc3f586470c7a0d1c14d80ef0bed03ae0038a5301b628f407590f512fd03ae0038a3d1aae17dc1c38e111b06193a071c09d005d036e0038a4e805f11b406d84a7000e00bc742897681b7001c06d83c3141d036e017846d000e25dc87a8a18805f13ec003846d0db2036c508849f143200bc71b864701c6246c0408a0d06de407a071c6b309f6001c23681f90c7a0d1c4fb402f88da001c50c855709f600bc0e789f71aae062448d40db800e11b438790bf094e00bc0e78a1881030d9429486b3071e1b540f68d1d02e2020406340d9832205ac0e540d58a42001c5288a61093213da061ccf900f2337a05fc01105fa380a05ecd231a5210fc46a4085868a0cf466a406f8b0e163a036c6310001016610c856e807f16b408e81048077000422188a5089d00be0038a0e803f02e41b2828e803b065c16a8f40800b16ac12e8dae8007306c1568cd28003327400f80011a9a007416b8d31024200046a6801d05b2313c1668cff05a633941758257000602f42ea8d4709c2001200fc0030002353409781f705ae0b6416982cd1a62313c6728cff00ae02b407c86f31b1e0e1414a400380023534017803b003e30c40018ce50002353400e811b0232350464e8c05007e0ad4140833719fe351c16b805904c206f45f88829050a0f942038149002a34ec019806d0ed611bc14a8369200901b64148d4f105e0ec463884db09e205fa02ccd310002353419b8d470baa33fc02b824f0e72363c14a9005068a34640de8368807f00041d08d4c8077007c0008d4d003a0bac01d8c0505020e8201dc01f186200046a68119005f0b64627401f803e000c6728d190002353416b85a2803f007c6028c9d000235341668cff0006339400e8037198a00ec12d828b05d60b6434d8c4f1a9e00bc2bd403b803e301400e8037198a000c6728d470076425c00f8c05000633940008d4d08660b6462780bf023a11546a0403b9eb6055a01bc27f0185007e64e800319ca007c15e8cc5007600046a682cd19fe00745df82d905ae313c69880050d2e353c017857b04ba0a1c6a3402f998a13a4188401f800235340018ce5003a0b5c263802e800b0d1468c400380020b4c6a64001800200dc002801d049500066728037003a0bac02c803f180a00046a0801f000a0a0c6a38d5b07da01bc627806d11e615f400186a080df00046a0803f180a00141418d4707da016403788d9186101be01b800500b200fc60280011a820a0c6ad8d47074634ec02680f080b300fc602803700023504002811f023a30c4627804501e101460cf8078807f00dc002801d0c7100de0008d41000a00740288c31007e00dc08f8c05193a016414282d51a3234c416887cc806f001401b8c05003e00741408420806f01bc6728005056a00dc67f406f85a200fe0288c310002350400f80050c8e007462780a708e6046c3438ce5007e301402990fb01b100fe113803f04e20692028c2bd00090006002801d00020ad40288639180901460028001058e339415a801d05d60a0c6a380511a7603ac02685cb186202141e3806e810b001400082b5003a014469d80eb18620b1c672801f08660b2c6278007022901be16588d90232313a028c00500020ad400e82eb0506351c1638ce5079e001400082b5003a0bac1418d47058e339400f8f2d02f630c2000c01f000a33fc64e800104fe0a04141826d1a3230146a38ce5081e015401b8fad0e7a1cfc37187a300a201bc69d85a9010901be00f8005003a01342e5871f07960f1c8a88c7102ea0872028c00519fe00041408c0504da339400f8fad0e7a1b8c01b8283081e09fc00e8433017e1154618802f05aa313c08c80bd113207dc0ce80f6805f168c68c40018c22001400e82eb057a30c405482970e8a1d1c36786ed00a23014000802f0866001c06d402f803a01446028611000a0bac15e8c3101520a5c3a287bf003e3e5426782ff1a760f946a385a91215000600f801d000200bc0198fa518e234ec67284071f7101463088005003a0bac15e8c3101520a5c3a386ed006e33941688c4f000e035201bc01f000a0af446680a91861007e0028257003a01bc01f801f189e089c64e8135006e014402b809b19ca06c4167858c806f007c627800504ae01bc01b8c3101c6046c6a08c9d003a0bac15a8cff0e861d1c37b80a7026a07dc07e8471007e089c00e821d077a132c26681b1025a021c2c68d47059e098209acc9d025f007410d40e3993a095c00e806f05d6007c6278005056a33fc3a187470dee00dc61880a701c603e4090c1f70435038e00f8c4f000a095c00e806f193a00fc5df805100ae026c0dd8ce480df0014071806f01b30ad467f406f800a095c00f8c4f01b2038c6028c31004e0464029801d015a) (ReplayFast.packedGroup 6 0x9610a806105d6009400081f5058a1c7c136827f00060c2c0ea8327067e33cc1568c1e83eb085403082eb04ae02940128001058e0b2416682cb048a090413082590232014c6198c1b1f5a1ce4396820b0c5a196461782830516101460b81f50056343c18a887318221f2c61a420b8c16095c47b8471099a18141054259842a018417580250902311c38f827f03aa09646214261842a0184175802500022f345fe82af17c61c7c13f81d517ee09661938084848b090c5e68c0717d61f7c5e84243823a047c60742419802092c62542158482018410a8455008e009435b80a5090a111408e871307390906120821508aa172c38f8827044e00940ea852b0d1236cc2cd8599009e1b1c164842a84831c7c383868f03a9085684b806181aa01820f3c2cd0305075635f827f050614ac351406180c200a401280010742060c32d8475033b05040fe418398660abc66340d585d2079a030c2e90d7d0096030803f004a09042e186430f3e18fc22983b507820354174818281ab16b460382470506162c06a418381b61afc0378f7f07da15fa030c241014a190c229852d004a0ed4075821a807f170c1bf40258482170c01f870707920f1400580250096114c22e844d00c218641668e370549018606d8f7f0b5a0fb43ca86230f3e15fc895806f03d20c3c0ff825700a201e4030819f0b2a304203cccd30552306a030c079183a318c08f84bb0b6a1a54681405198be32cc0288caa807f00fc2298642807f09042e1864308ba028c01f818300c200bc12282c703aa367a030c2e908ba170c051844d11f2090417582451b3e08ac30c8242807f09042e1806104b20294175852d04ae00fc16c82cb05a2080c0f48f7f0b5a085408f819d183a305c60d802b00f100fe052837f007e3dfa12cc2410b86190c22e80610052028c1bf879f1efe07a432e857f0c0a00bc34f8fff08f501862e186430772090412387c706fe1e1412c82e9016e151c12085c3014a14b4101817f00c109663e3828304fe09b417480a50aa20b8c10282151b1a141437d8db88497047408c8c2c8147151405142458306160c6cf42438a12135c2cf841c8483118432142358836036a051c54d090500ee09d80a3086603b4390803b059a1adc0218235059203d4363423584a600bc1488361060e0b2c10e841e807711fc01d848481f304ec01b82bd008a10c400087210ad20aec05880f905ae08cc6018d1706fa090c69c40f98e26093407c821a846719646038ce70bda34f2118cbdd19360fac64b422199fa0fac67c420b85e630ba0fccc2b074630ba0f9cc4d07d631220f8c11d188507b667c818f1881079e08b8077026e04cc5ee802f03ba000409d8c990cb6327c166824d003107764108c7904d2099464d869f1919076e0c9815c83ab2e945c5825b1751073e34f847a8367344c68a83e71a2d068e6038d3d07d635220cbcbeb19be0fac671415d832e1c020a8cb150e4e072a09ac2bf08d104b624f9108822b0f6406d40a5814a086c2fd8115118a180208ac38f07123252052c12d000e24b408a80eb0a4a001c494892d0aae064c0528367222202640ea867702a238143e487f312261d4417d87b70021029601780a5001a0e4c1b5838506aa02fc1b28d10814b01dc0c9800701d6149449487ff026a029428f84ab124a0e4c0178193000e1ffc2c680f30dfa090209ac4d907261ab2077cad30d060e5a03bc549005300a438586610c56001c0778134805313dc0d1850102ba0d94014862b000e01dc26086b106621a3c6dc81e7005e291c1aa862080ef001c27b815d0346140437386810102291a014c15d0346140406a84950c5615841c186c509ee001c433886b036613042688d590a261e943d387a91b061dec735907501e601dc2d2903101b612947578881075219dc33d867901a217941f783f507a632ec1e880290a6a076c0ee8e950c4e110203bc007084601dc1c78a4683670bec045868f0365068e74284f681ab03540d181bb8c561c2c09a41a389ee001c06a8a07199e140428d81bb0f621d9c17484eb005d035600380d50dce073c52381ed034613020f6c007039e291c27b8d590f4a360c1c48d5d0a6e0e3c31587e7002207b464a41cf800e13dc0e7868114c9073e06a86e72162140479188f5002106ee27b90430c5503560dd84bf09ee03ac0038a0701b6146453080d50af21e946c187810f0d06ee32381bb09ee036c28c80eb000e281c2bc87a51b0638c471b8a46837712fc06a41a59a4e096467740bd89da02f20c4cf8304d20b0a0c1c0cd1b3d05fe2929116819b134c066870682f7328463c831b18b1025604a80da82e312440b2c41901b5056604c80da82af3c1c2aa415588523bcc06d41498bd634fa097ce51091503e627e84f481df22a409740eb81f203bc07581491aae04d20a4c70f01aa03e407780eb000e036c1c98d57020605245228a5f130a0554323818302710556363854d041a0e1443e4149872614642ab8f570f4e379c0a486c70d4a424400c41498aae191c353813985d200ba09ac00709ee140487a8a4681f303e407780eb000e04be359834707223a042838d971ac6333c46386b303da0c047c782ef000218c424b864b0ace0a7a07cc10301df03bc07c812d8ab6180207cc0071252036c49584b1070a03e208ac00712521f94224833481df156c07780db0fb6)))) (q (q (ReplayFast.packedGroup 6 0xa2c610887300e5012608b813100fa0fa46164027804a30ac0018c170b6e00240308855004e045c17582570092036c1f58c2f0b720c3c1458c1b184201fc687879f186501fe18b8073862a0c2461a8c110652307a024c027022e0bac1f28605009101be3b987750e661b9411b835300fd0126013811705d6095c03080251856000c60b85b7185e01243b587731b2a1f043d78c1b05a6242c619404980120184012800310aa30ac60b8027022e0bac6178049186a170412580f3219610cc32087410c2e22aa024c2570b6e012411b87330ee603f4865404984ae0c5c610827318363e8c002c73f0f460012013c0a5009202940308003182e00940b882e9005e099434f8c2080130184012800310aa00041628009004e11d41f4806f0596090c062406f80020b14037811f02461dbc3c583e9087244040f3402780060184013819d058a029408c806f85961202013c027004a000c000800900c2215403783e500e6045c09880c58902014c60b82c500020b1c1668c1b0306096c054c7371f5901ce60b82c500020bac12b8277059a0b2c60d81830902015410583711f5901be00182c5004a012405284cd11a20b2416682cb025e15042a8850d0422086a013c025000636ac030800100120fac01382c48093050460a4027858e0512004cc2b055e32fa001c009004a009c024800302e201bc34f853080df0a0c0174049804e01840048c1b004a30ac1758257050630bc3d783eb0baa16a47cd4003891e08bc0018625004e0acc3a587d100c2002460d8055004a30ac01681170262303c0378c2f03f20fac131807d0dba36547d38664804f01840048003004e012434a80610012000c01380490e36171411382ef0d3e054c17680dc809300940b880a9032e012409881f28093009405282eb00ea01cc06280cb019e09fc0698d390092313468b8cfd05b20b540d186111f5a1ce46c7829906d608943bc864518de05a46a540d3804a0bac13f83eb1892344c16a83451a5502a605482eb04fe0bac12b80a5019e034c66f8c3f19c616a416c90cb19ce1dcc2e785f481a70bac12b80a5018a01540698049189a345c67e82d905aa35243088fad0e721cf46c786e305324544112877918dd034e02a82eb04ae029406780c50f5e229439c873d01f631246898d8f0dc633e416c82d522a234f46958c6b0c221de414c836d1a1102a608b8131189231346908c3e804f01840048025023202940138171028202a4641811911b2326a054c0d30149009e0308119014a000c141806f004e00ba037c283015201bc3e940a98986190a013c0030c86018400480a9004e338412f869f1a29009e0138ce704be1a7c68d40a98f8e000a013c4330232029c013812105ed00c624784c30cd2036a001c00900c200940008003006205c40a28167015204920b3c061001200940188001000605c40a28c2b015203ea0a2c1451856337c69c80fb022e23620a2c125022e05040a28c9b1a42320a0a2cc2f0bda306a092c2eb059a0b2c0928c33181e30bc60d865900a6082a092c2cb014a012408c85ed187d03ee052811905963122069c02502e202a60a082308093029408c82cb189900c60018283059216fc123800b059a145c363400380020024030802500060154018802d015216fc14182eb048e045c0248d7301a615b409183e90eea1b9403d819f0d3e0c2a069c28301a60baa054c025000200c4004800300c217b4054403198560ab467c400984da0b1c17580090062034e0a0824c815333f41568c2e806309b401281710b7e00c2004c26d0b8a091c0048025015209b42e28247001203ec1758141005e00a426180d301b503ee3c7825481a717ac1878c9a81533efc0b84061804a018427285ad044e171407d80a917d60b4c1678bdd028205c42e88e40815303ec0308bf309ca16b45e681d517ea04940548bd50e320cac0fa40a9981219b40128bff0b6617141cf8033028a0c4c05484df0866034c0b387410e12301c30887b8824b07545fa80610b5a139409281f5867e2fda0eac0fb00c216b401281d5064e1c6c12c41d580c216b4272877917aa03ec5f98bcd015203f62198642815300945ff8c09022e02a40198da10eea1bbc07e40fb80c216b4175826d04fe2fac5fb80fb02372f4416a811a81f701842d682eb0506300c1368beb0baa00945ff85a904fe2fdc12b8bcd014a033c5f980a9044613941cf80331b0a015c39c86cb01f6301c16b811b868a2ff207dc76d1b1e088c0128bff073e18442c2879d06d60bd45fa87790c8a2f546d08c0880c300945ff8bcd00662e2c0fa82cb0c322f44030874f059a0b1c6038beb01f60294175811b04ae0a0c1458c0117c62fdc2db8d0f062e0c541848c0917aa0cbc5fa40fb83ea0b2c5e880610c320b1c5f58057059a301c3a78433179a029c0128bff0066045c0ea8c0108e603ec090c6f30dd203f600380d680c300940b8821505d2095c0128bff180616a45e682cb17a2029c01980a5019e15441638beb00c21ce43b683af07ca00940b88c0304ae0b1c5f580610e7a1bdc1658bd100ae1334238812101f907d65e6802500020b1c5f581f51806091412b82cd059608cc5e8805705e509660ea8170848b00945e6800103ea05c410ac1d505d507d61578be3058e2fac14182eb059a0b2c6038bd10fbe30040eac14117b901861658fa317a1) (q (ReplayFast.packedGroup 6 0x183c05680570baa3e8c39c8d8f0eda1e7414c866b06d6144432283e118122f546d0863305e500260028003004a209c0b8813b05d609b400082d70db600dc0108027001219cc0424027827602d422c9096801300140048227009d00860148d168013000c1668005004a209c0b8813b05d609b416c800106f60b5c36d85890b9208ec0e9802700120082014cd130bda335a013ccf90bda334a004c0ad001100860028003004a209c0b8813b05d608ec0e985c904da00dc39c87af032e3e2406d40098002183c0e98d8f0eda0a641b5836d0012180c68440098bda05dc66a83e1085d001600282d30006001416680090c26093409b8005059a184c24280a505d60b641ce811d088a195c21b400980060094010400580120b1c0024009800600940048021807605c2004c003000a02cc012802d05d6095c145827700122ffc5f18c0717ee2fac01c85b705962f4468783150f222f52004c02d05d609dc14580050006009416480091a36339c1a28d3280130bac14582770592002465b8cab068a32f2004c2eb04ae0a2c13b82cb001203b4000802119063eb439c872d210202cc3c88c5480430bac12b828b04ee0b2c00480ed000216c401580b30f22008401383191a1e0bac14582c904ee335c66e82eb04ee425c1d58459010a1ddc0598ebb0175009e0598791060e237c050867100520c545cb8026805319c45d780278eee00d41b98302804300ac6248c3f188630dc2db8fad062a3f52004c0a501661e4400480010c3216e43208433004e047461e802118a1009e87f8d37198233846a18c4b18da16dc2ec8d0e801318940048027198225a46a18591062a31b2013c11d187a31441df802198920fc461f400983e23452002c003004a00140108027180e34f40048029026e327a014c5b700560bac84b8257051609dc219845b1a36339c6a1805507d201bc1d74009804a00840048002804f00840028003004a009c004802517fe00e42db8b8b000600a4175909704ae0a2c13b846317ee2fac3b186150f062f5418a8d0f023500a6001813717b9009e0028003004a009c0b88029005a00ac1758257051609dc84b843300f200c418a8d3719c216dc02a8fa51b6a43da018c02b00f20c540cf80c3005616dc1f4861a80530084012802702e216e40028003005200b417582770062010c84b843308c60fc45d48c6101461e0a021cc4b18da02bc3c84031814a04745dd8c6d0f22425c05884630ead00b606a8002805334dc6358029026e325a014c043014a04743898c48804f00840768002804300140018025000212140eb860b055600ac67c839f004204ec1758257004e0e74029802919fa08842e78659069a1eec3d08648805309341ce813b05d6095c00082ab0b62075c305821f09c209dc26e84430bae3e946878739060e0c5418483170f3a02e46318cf31a0619ac021814b1b6e3f4c74c81d8804f0bac12b802b00020aac2d880af05a2110c02a85ed1f4a11fc39c84e10e5a137411b83150f22318a010c001055600942428cf919f610e40f682d107e2110a002c003004a2f8c65f8cc719660e7c01686110446001400085af0042009c222872504ae09dc22180550bae3e9439c8d8f0f3a19ac014839d015a1614365836b05ea050c1828cb48053009465f80050042000c5f18027088a1c9413b844304ae01547d287390e7a1b8c3b6828b09ba04ec057802907ca000c09d8025197e1e4462f84cf0866368434a8cc8805345443c88c5e804f0004091818f0ed630f46ca812905a20bac22182571f5900860128cbf000a00046598be3000605c423f813b07d6173c32c82eb04ae0d343dd87a10c221922002c025197e2f8c0018005001303b40b84005800a03b46604005805a32cc1f48005187a04a405782d105d6095c1458cb70f220142002c053015a047417b80a50dea04dc370807d04ae0772001c02500c2000c42a8009000a009c0108cbf187a00a401881711efe16e43cf81e908760fa40538053023211cc17b86f50de61be43b786e10dd21e341d783ad00f6035c25c85b30b2500c60108003005200140308027187a046402480a48053001403080270006008461e8119014a002403980290c4a0a4c158874b0fa2186417482c7005e094c018874e80e7002430c80250ec605c2010c073004200ba03ccd151a26346c1f88cd680430ba403c8021004e001403080a502320b1c1648c3f18860d1462340798042009c0028061004a01e405282eb01f60464067828b04e630fc4528c4c80f304e4039c02100060b1c23d869f04a5008600282a9000601842c1802104d2099412d85a119ea09ec03c4021800a01840138003020a046405282a9004a33e42db885500423dfc024c14122a9009e002800900c20094001885505960b4416c82d503d215d40138131014a0bac067825700920aa403c8cf9114a3eb42db85a10e720a2c396876d03fe21cc11b83b308ca0c1c18484db05ce3e02024c0cf197e32ac45285a105160d140ff402780060b2c16c81e905a20014030802510aa05c47bf811f004e32fc65583e9039e01540544027855201e467c843b07e100160138c0f05a2009c60780251856000c60b80611836096c0248c2f07d60b6461980051f5901260308003182e306c12d8055004e303c0128c2b0b6e215416c8c330bae093c39c873d0e5a1b8c11b804905d6) (ReplayFast.packedGroup 6 0x5362e5804d0ace036c09f8239019a089c1b2814d02d6053e0288022829b172c026856701b6150409f822701fa3b840c981cb025e05340a740fd8b96013409f80fd031105362e5804d027e0334113818d029a038406c418d834e008a0c5d16b01b506262e5804d027e089c0118195031604bc06d81891291062e0e390290399062686990291c75060e15f84fe82ef12dc25186f082e7017404d40ed83563ed2003c00701d905c6003834082db001c4c2416985960b6404e816783d215fc32e8f7e82af0a3c34a84f882a701cc2874145802e01b401341439dc2326208ccbf9023231120a0c0bf1931028634b80a0827f009429180da827b01e4585413b9afe352a09cd0bf009104be03e812e826f14340d880d6826740ac033807f01ad04c61c7804882130e3c075401d803a064c084810d00461a4c167807f00f601a2097c07f004504b614d8048825713642a18547054e008a094c07517b904960c98eb680a30654028411b837202fa058c11b017e3f4c1c98003035219fc05884fc822f114c20440d58a0e143406a4101808a045478240fd82d606440e440f985e20ddc02440458852011207bc05d013d03be0ac800281c314f4287809f016903160de8dbd013210f203bc003003101be2ab834880c3171c06d405180f6143a024c04900a21f6c07e807701ee040400b81a10a46064c2698117005e39943b28e25004e155c2b88095038e143c0b9807b03b603e40b6404980c201243ed40518fb6183403b87db1d0a0184294818d071203f400b802701c2155c02887d701de40cc28c86770c5e01bc062868480a30d3c1aa8351005e1f74028823902ea03647fc40fd800e1f6c52185130aa603f43068389124d03f63ed80770fb60124030819301ee03f208bc051227d03f61c980fd041d04061c187db009201840c9807701fa03dc1074077800e040202bc1150915012602b80190092009a02bc007002e12dc0cd838502010126001806b00ad005e03b801703ee1c2c05f831d002e07dc0dd4045822a121a00bc4f70cc2001c00b8045148e077c1c38ae100921402022c4f70cc2001c00b80770aae011204fc117013d048e08b856481bb045c06e409b822e026a090c1170995047e08b8a0a817f045c10e40a5817e0292046c08d0149020604080a4812b0254052411d8282029208dc1370149041e09d80a4820b04f40524103827e029207fc133014903f608180a481f70ba405240f981fe029207bc213014903ce09580a4805b00b404b40f180d60622076c2ad2241028e29f80a281d74194277409f87ca027a06ec3e50999036e1f283c881af107406d40d5882a036a069c41701b5033e25e80da8197101406d40c7880e036a062c3b501b5030e1dc80da817f130c06d408d811a036a05dc3ff01b502d61fd80da81670fe406d40af87ee036a056c3b701b502a62fc80da8133100406d40938826036a048c5ff01b502261fe80da810f102c06d40858822036a041c40301b5020604180da80ff021c06d407d8122036a03dc3dd01b501e61ed80da80e7149406d406f800e28fa030c00712f9015e7f9851b03160d5c749405587be1952029c5092059014604980a48033006405240498e1607dc27b8007092601dc08b821b004e022c2ab84c1008a1a0452340458d663b5485f85a480870694666403b87ce0fac6004035840200d201bc343000500d610182050b1900c628583d6805b00b4656825f0d3e32e2016c26504b61a7c66c402b800604fc31c40298502000a013c007002f005c3148027063a0e4c7138a48802f00a431b8017014a0e247518a6a802f18ac535802b0c520e2400b8d831c62357452481d10d660e3c10b402b804e00ac1c2831d149100ae07580290c6e18ac535849f004e00ac52d84c30726328a015ca6b0c5600a431b85550f621d9c732802f0bbe26241ab812c805318ac01580a514d61c3c0148628805729ac01580eb0c52195c016802b0fc2036a015cd6d0c56296c015898906ae15543d8876707360e243878628805718ac52d85550f621d9c3d28d830e1e195c314802b073600b61c183871c922922015c3d90cae3fdc0138107069e442c0158099012200bc011835b08f205ac008402b8e1e18a40138d75217e06146f28a48804f29ac01381070c5600ac31482130e1e0e4c0c980eb04de18dc4b18a49070a00b43b286fd1c4a03cc6ac8d6314ce0bec05f402d9cca0e6c017835101120042015ca6b004e041c0fb8389031a086c0148637093e005c6c18e3103f6292429780810aee128400840178eba1e947328d590aaa1fd40178a6714b6005c06d4029897e42fc52d81571491009e4c4818b06ae009c52483850052000c0358a6b072e146c3b4402980320872013c0270c5200a414d87b28053009c31481e5071a08740f087ad03321acc07580c7011a000a013c1f70431009629380da8043001c4ba40098d2a1a7c36640058ffa036a001c0050006009441381710276009c02282eb04da002401086b701e203dc1c982e2804f009c0108003004a001441381710276011438581f70d6e3f4c1264027800a000c012882702e204ec175826d01f100860018025000a209c2188170801300940018005104e05c400485c508b61d02004c003004a0014413817102760b5c16c82cd05d609b412b800106f600245ff8bf317d6300c1cf85af0446))) (q (q (ReplayFast.packedGroup 6 0xafc1828015001a0024886809b00a5013e01b802b0016027402780dd005e005c015803700aa02142a840558056002c02584331872325c60a8c9b014e17a40b8404f805e005c067842900aa17ac1ac8c9a805700dc05f8ee10326002c1c9870f01ba009401580b901ea258c363804f09ae143c05d808900b61a5c1b38395005e019c124825280b73b8405f81930d4603d404e8fff005e14e427c402b806e02fc770870f01ba00941c9819306ca00ac00f8dbd016e022436386510a1d00ae01b80bf06ca002c34a8689013a00dc05f8ee103260e4c38780dd004a00bc015804f05a6089c23b402b805e002c02586c70d76145405d8067057e055c363813d08ad006e04e800b8056006c22d800b006e057c02d80ef01ba1c3c770856e80b702fc2b7401b80160b140588b0e80170514229800b08fa0122005c4f305de00dc0af836b00061d7c144800b003616047be8180806f00dc081807680b31a743604057809a04d201bc01900ba006400180fb0032015c35f8017005e00dc08280f300de02b40fe879f00b5015e07d802f002e006401b8469054215cc001810501e60d0c03780570102035404a815d00b2020e16682c90d8d01be01385eb00de34fc2bf849b059a122437840718d3e1412034c53b0a86119a01bc037003101865b48580806f01842dc879501f60d641778573006e1a7c34a81ef0b0209440018f7d012a05f2030c1450031017607f800280b7005c2e186bf06fe059a02bc08d01860592020c0170032012c02084b5095e128c25b80478dd6010e0aa86f08083010c16a80410032012c026805700b62eec023869f0d2a0a3c22b80c9040e03b42c040478096010c00c80571776016c0238041013a01340178ee1017e018c103813f01c1016e00b804b0b860172021c0190096010c030814280af012c64c4043802e0064025805700320274020806900b6012c64c8043013622140db81c307261632021c04d0096006404e8041008e01a40388c99002e00bc05f81bd00fe17ac021405b80b6064c04d40718b7a021c7c58359023e134c0c980c880d3012c0308047013a0134600802d005d018600b80190096015a023c2d10096005c00c804700af12d402b8177002d011e0208017013a006402580470582018407b8087222901860258047013a0b046008017009a00bc88a8cc10d3e099468a405d8b7a4452023c041013a0064025805d01ee011a02ec2d1009608a4020809d0032011c02e80b5025605cc21e8c98808f0b4412080188083012c00c8061008e0104168801700d20902030c041002e027400c804b009a00bc0308069896a12bc25b80c30dd501860168c0080a31a542c0404b81c6018402880cb018e013402580191dc2014a030c0510196031c026804b00a6013400c80510196031c025806909f202bc03082d7006225b405f40698596044c090845308aa0b12030c39300a2031c0258019015e0b8c6b1822b053a1c3c09080c300461934034404b8032014411482d105a60b3c0258061017e13f42a686c680c302bc106810d0a96030c2468120809701340288083018e032c00c8017059e0b1c0258ee101f2018406280a117be099403840c59dc206fc5eb807180e20084055816c814309a45ee4061838a071c191817b00c1022e16882cf006101861b280108097006402880cb015e031c041804d009602fc770811b035613e416882cf0062143a025c051009a031c065804b00a602bc04182c7059e03e40a58061119205e427383210d45018619486a301a206bc872850e80a73e0c0788bd880a3014408e80511dc21c3c06e405181420134028805301160b14083845501d1014614d8051002e003404584d9002a013416382cb059a006404e812301ba00bc04f84471dba0154172850d0989014602880538082006404e8129005d01460298051088e0312029c0a10456008c0f5864d05be006409180dd021e42a2028c053009a018402880168143033400c406180c2004405085bd1bd61a5485380da80c3018419c9095079a0c142a7858908a21022050c3070276362405040cd8016022c02680cd0245014e029804d0096022c06280cd88aa0a7416240c582460062029c04b0116013400c812308aa111c162822b013a0b1c16582cd005e005c06e85eb0216430402a8053028e027c2628f828117170c08b40618d1e0182028c5eb01c500d677080350a9d013611f8051190a03f40ba85cb009a1024066808b0d1e03148998ee3003103f60288239004e03f400b862f057e000207ec02f02c61bac0b78ff281670d5401740518032014405f82b50472014415e80b3009a172c0bf80cd0a7a026a059c02f009a172c05980f9063e0c9c19290a701b614b40658c6681670b542a840a58d4602cc2874051857a0134028814f012a172c09f8239019a02940c980e0814b01440a78087012a3b840688051029e08e40a680c7105203f421682bf08d50146028814f0b96013409f8239044e05ac19690270cde03640e281cb032a064c3488ee1014a147409b80a902c105ae028814f0b96089c05bc3651b7a02a42cc4051857a053c0a685cb009a04fc066836500a2089c06c8023085a153c05b81e302d63b842a8416b814a060a0a7c5cb009a062a0a6c45f0a8214fc0a682b5214a0b5416c86c6829b05341b285cb009a159c06d8095027e033411380d9029d) (ReplayFast.packedGroup 6 0x164009858080130014001800d00023b8405f80070016002401e802f0326300403a800f0022034c00a81b900362ec405240158d3e072a008c193180200bc03a800f00e230040c981b90d2a007c033802d02a208f415e80d9184a1a4c08c400f805e059406b804d0a1201ec81580968017001c0594009800214a405f40018006003464c80370002045400580090326044c104820f0a9626da004c005013a0024001802f06aa00a2004c003001a3264000800b000a002400b87b10ece003c0ac807d00fe00bc7328383070a04b4015400f8006002400b87ab0faa003464c80010016009401b8115000a012c11a85e500620054013400b800e000c017800b06aa00a4004888d0041002e001800d007a3262001c033095a001c017800302da05041af803a800700fc00e800f000e176c00580370002000c05d807d00fe004401184250016195c01b4011a21a11e40a5830d0021002e294801d001e001c0178033095a00140a1819306aa002a01fc0bf0a523b840c9801d001e001c0178033095a00141aa803d00172ec4693800b02661b5c66c825d197201341a182bd017900760078007005e00cc2568005003a02fc0de81c1000612a406b816500ce0134031401d869e00cc256801d028200ee01b803b0e1e19f201dc033095a050401b816d030e00fa00ec34f001e00cc25685db000a3264000800300fe01f400e867d206e077c0968048801f001c0178033095a00ec64c80370002021434f800f0f12064c0c2867d06aa00fe777813880771a7c01d8ee1007b1c3c01b403b806612b4003802f06aa345201cc5bf0b761602003c09d000b001c01340038002000c01b804b022a0012000c001024500de0008120802f155400b403581ce005a019c0010dd500c662d8016805302ac00b401b8002187200ac62f002d003625b8016801717ac00b400980020d8a003c001002e190c03640018002005c003803700121b1400681428013002400a800b000e010415086c68013195c0008017000e00dc0bb81428003005c0058001000e00dc004804d00820b6404e82d305ae00bc018870f0ca605dc129814100be3262004c007002e1c3c01b81770282001c00a82a100160e4c36382d90012049200ac01700160b0415e80e5000e00dc04e802f002a05dc0a1801b017e00a40128193001600040038393222a2eec16982d90a1e018c27e80b5001315040044029806e05dc00080070291006e00380370016039404e802f002a05dc64c40158016027400380370852044400a84b5013e315a00ac0070201002e0038037002e002c0018029002a19fc00d4015805202c400a4029800e00dc0af80030052002c0ac81408053001c005803702be000c1408017000205a400dc04502ed002e01b815f0052005c01b84b50002001c69f8017006e12d4003801b00163dfa00dc03702be001c00d803b04ea0a241d380170bce12d412b800105960b346608ce1189644546a181b30072343c27983988037005c01b84b500360b3400b8001000e34dc01f91148037001c7bf844508c234da000c69f000100560038c98800300040018007002a3454600801b198209940714015806e005c0038433096e128c25a81770cae011a007c0bf001e05b2000c28d002e001c01b801b000212d408f80150d2a004414785810d6a06dc0ad81428003006c01a8007010e026401e800100d21a540d685808003021c01e803702be006c00080df0d2a0a3c09780330d9a004201ec03702be006c01a803d01ca1a544598060807b00dc00d8035000e01a429e809b007a014201ac037012614a408f401b800e00dc413828302be015a000c0170002006c01b865702ed006e00380370002003625a84a3096e010a004c0070a96023c1608466800300040048007006e057c141800d0ec611d4005c0b11931002601b815f0506001c22285b90c26028c09886c68003002c15e80150022000434a83328003002c11682bd002a00440048691058200040038bbb1982345415b8cfb0d3a14f46df8c01189609942ac802f04ee338200ac0070d2a0e6468a400b800e00dc0a1800b05720052005c00708d2013409682c4800f005c01a801b000e002c0728037009e027c035802f0182123c2f580dd2182191c0938666809f00d4003800b057a015400d80e501be01fc05d804f0452008c26c819102a5013e05d8085005e013c3a98b99036a054a027c02f010a01fc4428476806b001c00582bd00aa006c22d844b08b20394027803700b60094017805d046a01e403d80350d2e095427c4035804a08d403d80790a1200bc00f85cd0b3200d4032805280bb009404480a901221a5434f801f0b3217f43c4850f1dc213642a383a480b700bc03a80dd0e1e3b845ee405580aa01cc003800b006e02fc00d802f057a1164072804f00b60174748809b173214f202ec05300ce08d202dc6950d3e38a40304055803600bc01b8075023e02fc5ee404f8016012a024c109009100ce1b58532805703ac02440158f660122006c2a30091002617c8048800f001c16c800b0096001c004863b0a2a19d2003c00b001218ec00382c5009614540414007800e002c02580090c76198c01b80bf024a3b82003c0090016012c31d82b50866325c60a8001191200cc00340098056002c0258037013a00bc02782d505960b4416c8e4901f21b1c28a80f50d5e)) (q (ReplayFast.packedGroup 1 0x1400c400180023b84003802f001602fc00481bd000600340c981b7001e004421e80351a2a146405d40119766004c0458ba304ba2e9a007c0390d2a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25818 : (runProg 6 (evenMask 217) (s25818,get4 s25818 0) p25818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h87 h88 h91 h94 h96 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have good : Claims4 f s25818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3979 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z751,(R Z5065 u78 78),Z751,Z751⟩,⟨Z1873,(R (R Z6850 u30 30) u94 94),Z1873,Z1873⟩,(R u124 Z2669 124)⟩,⟨⟨Z172,Z4220,Z172,Z172⟩,⟨(R u88 Z1027 88),Z5211,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2038,(R Z7310 u16 16),Z2038,Z2038⟩,(R Z2970 u60 60)⟩,⟨⟨(R u87 Z329 87),(R (R Z4696 u112 112) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1304 u91 91),(R Z5441 u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2225 43),(R (R Z7602 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3412⟩,⟨⟨(R Z510 u78 78),(R Z4913 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1518,(R (R Z5845 u112 112) u126 126),Z1518,Z1518⟩,(R u49 Z2496 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R (R Z6992 u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2726 113)⟩,⟨⟨Z191,Z4292,Z191,Z191⟩,⟨(R u87 Z1082 87),(R Z5263 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2058,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2058,Z2058⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z375 u16 16),(R Z4757 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1336,Z5602,Z1336,Z1336⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7745,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3460⟩,⟨⟨(R Z586 u16 16),Z4939,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6274 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2521 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4122 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,(R Z5141 u78 78),Z929,Z929⟩,⟨Z1964,(R (R Z7098 u30 30) u94 94),Z1964,Z1964⟩,(R Z2783 u120 120)⟩,⟨⟨Z247,(R Z4452 u112 112),Z247,Z247⟩,⟨(R u88 Z1137 88),(R Z5294 u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2082,(R (R Z7455 u30 30) u94 94),Z2082,Z2082⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u88 Z399 88),(R Z4782 u126 126),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u27 Z1363 27),(R (R Z5648 u120 120) u126 126),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2317 109),(R (R Z7783 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3517⟩,⟨⟨Z610,(R Z4989 u126 126),Z610,Z610⟩,⟨Z1775,(R (R Z6590 u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2553 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4168 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,(R (R Z5174 u78 78) u120 120),Z998,Z998⟩,⟨Z1988,(R (R Z7206 u30 30) u94 94),Z1988,Z1988⟩,(R Z2861 u64 64)⟩,⟨⟨Z286,(R Z4608 u120 120),Z286,Z286⟩,⟨(R u87 Z1190 87),(R Z5325 u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2176,(R (R Z7533 u30 30) u94 94),Z2176,Z2176⟩,Z3353⟩,⟨⟨Z478,(R Z4871 u112 112),Z478,Z478⟩,⟨Z1453,(R Z5791 u112 112),Z1453,Z1453⟩,(R u45 Z2337 45),Z3616⟩,⟨⟨(R u109 Z657 109),(R Z5034 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),(R Z6775 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2617 113),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u111 111),(R (R Z5071 u78 78) u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1877,(R (R Z6854 u30 30) u94 94),Z1877,Z1877⟩,Z2681⟩,⟨⟨Z177,Z4228,Z177,Z177⟩,⟨(R u88 Z1032 88),(R Z5220 u126 126),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z2046 u111 111),(R (R (R Z7323 u16 16) u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u87 Z340 87),(R (R Z4704 u112 112) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,(R Z5483 u112 112),Z1309,Z1309⟩,⟨(R u107 Z2232 107),(R (R Z7698 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3420⟩,⟨⟨(R u43 Z521 43),(R (R Z4919 u78 78) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u32 (R u27 Z1578 27) 32),(R (R (R Z5864 u112 112) u120 120) u126 126),(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,(R u113 Z2508 113),Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5098 u78 78) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z7001 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2745⟩,⟨⟨(R u1 Z200 1),Z4340,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨Z2062,(R Z7388 u16 16),Z2062,Z2062⟩,(R u45 Z3115 45)⟩,⟨⟨(R u88 Z382 88),(R (R Z4763 u78 78) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,Z5625,Z1343,Z1343⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7755,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3467⟩,⟨⟨(R Z591 u16 16),Z4953,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1742,(R (R Z6366 u30 30) u94 94),Z1742,Z1742⟩,(R u49 Z2525 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,(R (R Z5146 u78 78) u126 126),Z933,Z933⟩,⟨Z1972,(R (R Z7138 u30 30) u94 94),Z1972,Z1972⟩,(R (R Z2809 u23 23) u63 63)⟩,⟨⟨Z258,Z4524,Z258,Z258⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5301 u126 126),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z2098 u120 120),(R (R Z7459 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3317⟩,⟨⟨(R u65 Z437 65),(R Z4811 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1367 27),(R Z5723 u126 126),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2325 109),(R (R Z7788 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3525⟩,⟨⟨Z614,Z5006,Z614,Z614⟩,⟨Z1781,Z6638,Z1781,Z1781⟩,(R u113 Z2557 113),Z3818⟩⟩,⟨⟨⟨Z139,(R (R Z4174 u78 78) u120 120),Z139,Z139⟩,⟨Z1005,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1005,Z1005⟩,⟨Z1992,(R (R Z7257 u30 30) u94 94),Z1992,Z1992⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z295 u78 78),(R Z4629 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5350 u126 126),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2202,(R (R Z7537 u30 30) u94 94),Z2202,Z2202⟩,Z3373⟩,⟨⟨Z485,(R Z4889 u112 112),Z485,Z485⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z5807 u112 112) u120 120),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3620⟩,⟨⟨(R u109 Z664 109),(R Z5040 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1850,Z6790,Z1850,Z1850⟩,Z2641,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z776 u111 111),(R Z5081 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1882,(R (R Z6908 u30 30) u94 94),Z1882,Z1882⟩,(R u49 Z2694 49)⟩,⟨⟨Z182,(R Z4236 u112 112),Z182,Z182⟩,⟨Z1039,Z5240,Z1039,Z1039⟩,⟨Z2050,(R Z7357 u16 16),Z2050,Z2050⟩,(R Z2997 u126 126)⟩,⟨⟨(R u87 Z345 87),Z4740,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1316,(R Z5494 u112 112),Z1316,Z1316⟩,⟨Z2242,(R (R Z7733 u30 30) u94 94),Z2242,Z2242⟩,Z3437⟩,⟨⟨(R u107 Z542 107),Z4926,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u127 Z1614 127),Z6078,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2512 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4102 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R Z5119 u78 78),Z904,Z904⟩,⟨Z1939,(R (R Z7005 u30 30) u94 94),Z1939,Z1939⟩,Z2749⟩,⟨⟨(R u65 Z225 65),(R Z4352 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5283 u126 126),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2066,Z7408,Z2066,Z2066⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u88 Z389 88),Z4771,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1354 u94 94),Z5632,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2307 45),(R (R Z7772 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3493⟩,⟨⟨Z596,Z4960,Z596,Z596⟩,⟨Z1755,Z6546,Z1755,Z1755⟩,(R u49 Z2529 49),Z3764⟩⟩,⟨⟨⟨Z88,(R Z4146 u78 78),Z88,Z88⟩,⟨(R u87 Z968 87),(R (R Z5161 u78 78) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1980,(R (R Z7142 u30 30) u94 94),Z1980,Z1980⟩,(R u127 Z2830 127)⟩,⟨⟨Z265,(R Z4536 u112 112),Z265,Z265⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5314,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7480,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3324⟩,⟨⟨Z459,(R Z4834 u120 120),Z459,Z459⟩,⟨(R u32 (R u27 Z1414 27) 32),(R Z5733 u112 112),(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,⟨Z2329,Z7819,Z2329,Z2329⟩,Z3566⟩,⟨⟨Z618,Z5022,Z618,Z618⟩,⟨(R u43 Z1792 43),(R (R Z6739 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2577 49),Z3827⟩⟩,⟨⟨⟨Z158,(R (R Z4184 u78 78) u126 126),Z158,Z158⟩,⟨Z1018,Z5195,Z1018,Z1018⟩,⟨Z1996,(R (R Z7261 u30 30) u94 94),Z1996,Z1996⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z299 u78 78),(R Z4644 u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u27 Z1257 27),(R Z5392 u112 112),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2206,Z7558,Z2206,Z2206⟩,Z3382⟩,⟨⟨Z499,(R (R Z4896 u112 112) u126 126),Z499,Z499⟩,⟨(R Z1490 u30 30),(R Z5823 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2456 u64 64),Z3637⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5047 u112 112) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1859,Z6803,Z1859,Z1859⟩,Z2651,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z5086 u78 78) u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1886,Z6939,Z1886,Z1886⟩,(R u113 Z2714 113)⟩,⟨⟨Z187,(R Z4248 u126 126),Z187,Z187⟩,⟨(R Z1068 u23 23),(R Z5245 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2054,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2054,Z2054⟩,(R u124 Z3092 124)⟩,⟨⟨Z354,(R Z4751 u78 78),Z354,Z354⟩,⟨Z1323,(R (R Z5501 u112 112) u126 126),Z1323,Z1323⟩,⟨(R u43 Z2247 43),(R (R Z7737 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3454⟩,⟨⟨(R u107 Z556 107),(R Z4932 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R Z6234 u16 16),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64)⟩,(R u113 Z2516 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,(R (R Z5123 u78 78) u120 120),Z920,Z920⟩,⟨Z1955,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1955,Z1955⟩,Z2770⟩,⟨⟨(R u65 Z232 65),Z4426,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1125 88),(R Z5288 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2071,Z7447,Z2071,Z2071⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z394,Z4777,Z394,Z394⟩,⟨(R Z1358 u94 94),(R Z5638 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3500⟩,⟨⟨Z603,Z4980,Z603,Z603⟩,⟨Z1770,(R (R Z6574 u30 30) u94 94),Z1770,Z1770⟩,(R u113 Z2549 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4164 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,(R (R Z5168 u78 78) u120 120),Z991,Z991⟩,⟨Z1984,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1984,Z1984⟩,Z2841⟩,⟨⟨Z270,(R Z4546 u126 126),Z270,Z270⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5320,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7525,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3328⟩,⟨⟨Z471,Z4853,Z471,Z471⟩,⟨(R u27 Z1421 27),(R Z5741 u126 126),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u45 Z2333 45),Z3595⟩,⟨⟨(R u45 Z628 45),Z5029,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1815 107),(R Z6765 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2602 113),Z3831⟩⟩,⟨⟨⟨Z162,Z4202,Z162,Z162⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨Z2020,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2020,Z2020⟩,Z2952⟩,⟨⟨(R Z321 u23 23),(R Z4676 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1286,(R (R Z5410 u112 112) u126 126),Z1286,Z1286⟩,⟨(R u43 Z2214 43),(R (R Z7598 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3390⟩,⟨⟨(R Z506 u78 78),(R Z4906 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1514 u94 94),(R (R Z5830 u112 112) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3660⟩,⟨⟨(R Z746 u16 16),(R Z5058 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,Z6842,Z1866,Z1866⟩,(R u124 Z2662 124),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R Z5067 u78 78),Z752,Z752⟩,⟨Z1874,(R (R Z6851 u30 30) u94 94),Z1874,Z1874⟩,Z2670⟩,⟨⟨Z174,Z4222,Z174,Z174⟩,⟨(R u88 Z1028 88),Z5216,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2041,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2041,Z2041⟩,Z2971⟩,⟨⟨(R u87 Z334 87),(R (R Z4701 u112 112) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1305,Z5458,Z1305,Z1305⟩,⟨(R u107 Z2226 107),(R (R Z7603 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3415⟩,⟨⟨(R Z511 u78 78),(R Z4915 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R (R Z5853 u112 112) u120 120),Z1572,Z1572⟩,(R u49 Z2505 49),Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4070,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),Z6994,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731⟩,⟨⟨Z192,(R Z4294 u112 112),Z192,Z192⟩,⟨(R u87 Z1083 87),(R Z5264 u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2059,(R Z7371 u16 16),Z2059,Z2059⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4759 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,(R Z5603 u112 112),Z1337,Z1337⟩,⟨(R u107 Z2272 107),Z7748,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3462⟩,⟨⟨(R Z587 u16 16),Z4941,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6310,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2522,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,(R Z5142 u78 78),Z930,Z930⟩,⟨Z1965,(R (R Z7128 u30 30) u94 94),Z1965,Z1965⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z249,(R Z4454 u120 120),Z249,Z249⟩,⟨Z1140,(R Z5296 u126 126),Z1140,Z1140⟩,⟨Z2088,(R (R Z7456 u30 30) u94 94),Z2088,Z2088⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z406,Z4788,Z406,Z406⟩,⟨(R u27 Z1364 27),Z5718,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 Z2322 109),(R (R Z7784 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3519⟩,⟨⟨Z611,Z5003,Z611,Z611⟩,⟨Z1776,(R (R Z6594 u30 30) u94 94),Z1776,Z1776⟩,(R u113 Z2554 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4170 u78 78) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z5176 u78 78) u126 126),Z999,Z999⟩,⟨Z1989,(R (R Z7218 u30 30) u94 94),Z1989,Z1989⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z289,(R Z4616 u126 126),Z289,Z289⟩,⟨(R u87 Z1200 87),Z5341,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,(R (R Z7534 u30 30) u94 94),Z2177,Z2177⟩,Z3357⟩,⟨⟨Z481,Z4883,Z481,Z481⟩,⟨(R u124 Z1454 124),(R Z5794 u126 126),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u45 Z2338 45),Z3617⟩,⟨⟨(R u109 Z659 109),Z5036,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1833,(R (R Z6784 u30 30) u94 94),Z1833,Z1833⟩,(R Z2626 u123 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u111 111),(R Z5073 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1879,Z6869,Z1879,Z1879⟩,(R u49 Z2682 49)⟩,⟨⟨Z178,Z4230,Z178,Z178⟩,⟨(R u88 Z1033 88),Z5236,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2047 u111 111),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u87 Z342 87),(R (R Z4716 u120 120) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1310,(R Z5486 u126 126),Z1310,Z1310⟩,⟨(R u107 Z2234 107),(R (R Z7700 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3432⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4921,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1584 27),(R (R Z5994 u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2509 113),Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5100 u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z7002 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2746⟩,⟨⟨(R u1 Z205 1),Z4346,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1102,Z5279,Z1102,Z1102⟩,⟨Z2063,(R (R Z7402 u30 30) u94 94),Z2063,Z2063⟩,(R u45 Z3124 45)⟩,⟨⟨(R u88 Z385 88),(R (R Z4764 u78 78) u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1347,Z5626,Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R (R Z7769 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3488⟩,⟨⟨Z592,Z4955,Z592,Z592⟩,⟨Z1749,(R (R Z6414 u30 30) u94 94),Z1749,Z1749⟩,(R u49 Z2526 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4132 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R Z5158 u78 78),Z934,Z934⟩,⟨Z1973,(R (R Z7139 u30 30) u94 94),Z1973,Z1973⟩,(R Z2810 u23 23)⟩,⟨⟨Z261,Z4528,Z261,Z261⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5303 u112 112) u120 120),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R (R Z2099 u112 112) u120 120),Z7468,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1371 27),Z5726,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2326 109),(R (R Z7789 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩,⟨⟨Z615,(R Z5007 u112 112),Z615,Z615⟩,⟨Z1782,Z6658,Z1782,Z1782⟩,(R u113 Z2558 113),Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4175 u78 78) u120 120),Z141,Z141⟩,⟨Z1009,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1009,Z1009⟩,⟨Z1993,(R (R Z7258 u30 30) u94 94),Z1993,Z1993⟩,Z2893⟩,⟨⟨Z296,(R Z4631 u112 112),Z296,Z296⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z5367,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2203,Z7540,Z2203,Z2203⟩,Z3375⟩,⟨⟨Z488,(R Z4890 u120 120),Z488,Z488⟩,⟨Z1466,(R (R Z5809 u112 112) u126 126),Z1466,Z1466⟩,(R u45 (R u43 Z2383 43) 45),Z3632⟩,⟨⟨(R Z665 u78 78),(R Z5042 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1853,(R (R Z6797 u30 30) u94 94),Z1853,Z1853⟩,Z2647,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4036 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,(R Z5082 u78 78),Z808,Z808⟩,⟨Z1883,(R Z6922 u16 16),Z1883,Z1883⟩,(R u113 Z2708 113)⟩,⟨⟨Z184,(R Z4238 u120 120),Z184,Z184⟩,⟨Z1042,Z5241,Z1042,Z1042⟩,⟨Z2051,(R Z7358 u16 16),Z2051,Z2051⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u87 Z346 87),Z4745,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1317,(R Z5495 u120 120),Z1317,Z1317⟩,⟨(R u43 Z2243 43),(R (R Z7734 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3439⟩,⟨⟨(R u107 Z545 107),Z4929,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z6086,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u113 Z2513 113),Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4104 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R Z5120 u78 78),Z905,Z905⟩,⟨Z1943,(R (R Z7006 u30 30) u94 94),Z1943,Z1943⟩,Z2750⟩,⟨⟨(R u65 Z226 65),(R Z4356 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5285,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2067,(R (R Z7414 u30 30) u94 94),Z2067,Z2067⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u88 Z391 88),Z4773,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1355 u94 94),(R Z5633 u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7773 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3495⟩,⟨⟨Z597,(R Z4961 u112 112),Z597,Z597⟩,⟨Z1756,Z6550,Z1756,Z1756⟩,(R u49 Z2530 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4148 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z969 87),(R (R Z5163 u78 78) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1981,Z7159,Z1981,Z1981⟩,(R u127 (R u87 Z2831 87) 127)⟩,⟨⟨Z267,(R Z4538 u120 120),Z267,Z267⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5316,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7492 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3325⟩,⟨⟨Z460,(R Z4836 u126 126),Z460,Z460⟩,⟨(R u27 Z1416 27),(R Z5734 u120 120),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2330 45),Z7828,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨(R u45 Z622 45),Z5023,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1793 43),(R Z6748 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2578 49),Z3828⟩⟩,⟨⟨⟨Z159,Z4192,Z159,Z159⟩,⟨(R u88 Z1020 88),Z5197,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2006,(R (R Z7263 u30 30) u94 94),Z2006,Z2006⟩,(R u113 Z2937 113)⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R u27 Z1267 27),(R Z5395 u126 126),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2210 43),(R (R Z7579 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3384⟩,⟨⟨Z500,(R (R Z4899 u120 120) u126 126),Z500,Z500⟩,⟨Z1509,(R Z5824 u120 120),Z1509,Z1509⟩,(R Z2457 u16 16),Z3639⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5049 u112 112) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,(R (R Z6809 u30 30) u94 94),Z1862,Z1862⟩,(R Z2652 u60 60),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z5089 u78 78),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1887,(R (R Z6950 u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2718 113)⟩,⟨⟨Z188,Z4254,Z188,Z188⟩,⟨(R u87 Z1070 87),Z5260,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2055,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2055,Z2055⟩,(R u124 Z3093 124)⟩,⟨⟨Z357,(R Z4752 u78 78),Z357,Z357⟩,⟨Z1327,(R (R Z5504 u120 120) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2249 43),(R (R Z7738 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3455⟩,⟨⟨(R Z559 u91 91),(R Z4933 u120 120),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R Z6238 u16 16),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,(R u113 Z2517 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R (R Z5125 u78 78) u126 126),Z924,Z924⟩,⟨Z1956,(R Z7062 u16 16),Z1956,Z1956⟩,Z2779⟩,⟨⟨(R u65 Z233 65),Z4438,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R Z5290 u126 126),Z1127,Z1127⟩,⟨Z2072,Z7448,Z2072,Z2072⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u88 Z395 88),Z4778,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1359 u94 94),(R Z5639 u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z7778 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩,⟨⟨Z605,Z4985,Z605,Z605⟩,⟨Z1771,(R (R Z6578 u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2550 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4165 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R (R Z5170 u78 78) u126 126),Z992,Z992⟩,⟨Z1985,(R Z7180 u16 16),Z1985,Z1985⟩,Z2843⟩,⟨⟨Z272,(R Z4547 u126 126),Z272,Z272⟩,⟨(R u87 Z1186 87),Z5321,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2155,Z7526,Z2155,Z2155⟩,Z3339⟩,⟨⟨Z472,(R Z4854 u112 112),Z472,Z472⟩,⟨(R u32 Z1424 32),(R (R Z5743 u112 112) u120 120),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u45 Z2334 45),Z3613⟩,⟨⟨(R u45 Z631 45),Z5030,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1818 107),(R Z6769 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2604 113),Z3842⟩⟩,⟨⟨⟨Z163,Z4204,Z163,Z163⟩,⟨Z1024,(R Z5203 u112 112),Z1024,Z1024⟩,⟨Z2021,(R Z7301 u16 16),Z2021,Z2021⟩,Z2963⟩,⟨⟨(R Z323 u23 23),(R Z4680 u120 120),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1287,(R (R Z5413 u120 120) u126 126),Z1287,Z1287⟩,⟨(R u43 Z2216 43),(R (R Z7599 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3395⟩,⟨⟨(R Z507 u78 78),(R Z4908 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1515 u94 94),(R Z5838 u112 112),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2490 49),Z3672⟩,⟨⟨(R Z747 u16 16),(R Z5060 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,Z6843,Z1867,Z1867⟩,(R u124 Z2663 124),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3982,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,(R (R Z5068 u78 78) u112 112),Z753,Z753⟩,⟨Z1875,(R (R Z6852 u30 30) u94 94),Z1875,Z1875⟩,(R u124 Z2674 124)⟩,⟨⟨Z175,Z4224,Z175,Z175⟩,⟨Z1029,(R Z5217 u112 112),Z1029,Z1029⟩,⟨(R Z2043 u111 111),(R Z7314 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2972 u60 60)⟩,⟨⟨Z335,(R (R Z4702 u112 112) u126 126),Z335,Z335⟩,⟨(R Z1306 u91 91),(R Z5462 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2228 107),(R (R Z7688 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3417⟩,⟨⟨Z512,(R (R Z4916 u78 78) u112 112),Z512,Z512⟩,⟨(R u32 (R u27 Z1573 27) 32),(R (R Z5855 u112 112) u126 126),(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,(R u113 Z2506 113),Z3684⟩⟩,⟨⟨⟨Z35,Z4078,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1904 45),Z6995,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2734⟩,⟨⟨Z193,(R Z4300 u120 120),Z193,Z193⟩,⟨Z1093,(R Z5266 u126 126),Z1093,Z1093⟩,⟨Z2060,(R Z7383 u16 16),Z2060,Z2060⟩,Z3105⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4761 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,(R Z5604 u120 120),Z1341,Z1341⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7750,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3464⟩,⟨⟨(R Z588 u16 16),(R Z4947 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6314 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2523 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,(R (R Z5143 u78 78) u112 112),Z931,Z931⟩,⟨Z1967,Z7131,Z1967,Z1967⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z250,(R Z4464 u126 126),Z250,Z250⟩,⟨(R Z1146 u94 94),(R Z5298 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z7457 u30 30) u94 94),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u1 Z414 1),Z4792,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1365 27),(R Z5720 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2323 109),(R (R Z7785 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩,⟨⟨Z612,Z5004,Z612,Z612⟩,⟨Z1778,Z6605,Z1778,Z1778⟩,(R u113 Z2555 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4172 u78 78) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,(R (R Z5179 u78 78) u120 120),Z1003,Z1003⟩,⟨Z1990,(R (R Z7239 u30 30) u94 94),Z1990,Z1990⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z292,Z4626,Z292,Z292⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5347 u112 112),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2178,(R (R Z7535 u30 30) u94 94),Z2178,Z2178⟩,Z3359⟩,⟨⟨Z483,(R Z4884 u112 112),Z483,Z483⟩,⟨(R u124 Z1455 124),(R Z5798 u120 120),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2339 45),Z3618⟩,⟨⟨(R u109 Z660 109),(R Z5037 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1837,Z6786,Z1837,Z1837⟩,Z2628,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u111 111),(R Z5075 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1880,Z6875,Z1880,Z1880⟩,(R u49 Z2687 49)⟩,⟨⟨Z180,Z4232,Z180,Z180⟩,⟨(R u88 Z1034 88),Z5238,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2048 u111 111),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u87 Z343 87),(R Z4733 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1311,(R Z5489 u112 112),Z1311,Z1311⟩,⟨(R u107 Z2239 107),(R (R Z7701 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3433⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4922,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1612 87),(R (R Z6066 u30 30) u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2510 113),Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5116 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z7003 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2747⟩,⟨⟨(R u1 Z206 1),Z4348,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,(R Z5280 u112 112),Z1105,Z1105⟩,⟨Z2064,Z7405,Z2064,Z2064⟩,(R u45 Z3125 45)⟩,⟨⟨Z386,(R (R Z4766 u78 78) u126 126),Z386,Z386⟩,⟨Z1348,(R Z5627 u112 112),Z1348,Z1348⟩,⟨(R u45 Z2300 45),(R (R Z7770 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3489⟩,⟨⟨Z593,Z4958,Z593,Z593⟩,⟨Z1753,(R (R Z6498 u30 30) u94 94),Z1753,Z1753⟩,(R u49 Z2527 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R Z5159 u78 78),Z936,Z936⟩,⟨Z1975,(R (R Z7140 u30 30) u94 94),Z1975,Z1975⟩,(R u127 Z2827 127)⟩,⟨⟨Z262,Z4532,Z262,Z262⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5305 u112 112) u126 126),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R (R Z2100 u112 112) u120 120),Z7474,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3321⟩,⟨⟨(R u65 Z446 65),Z4831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1383 27),(R Z5727 u112 112),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2327 109),(R (R Z7791 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3560⟩,⟨⟨Z616,(R Z5008 u120 120),Z616,Z616⟩,⟨Z1784,(R (R Z6722 u30 30) u94 94),Z1784,Z1784⟩,Z2574,Z3825⟩⟩,⟨⟨⟨Z149,(R (R Z4176 u78 78) u120 120),Z149,Z149⟩,⟨(R u88 Z1016 88),(R (R (R Z5188 u78 78) u120 120) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1994,(R (R Z7259 u30 30) u94 94),Z1994,Z1994⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z297 u78 78),(R Z4632 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,(R Z5368 u112 112),Z1254,Z1254⟩,⟨Z2204,Z7543,Z2204,Z2204⟩,Z3378⟩,⟨⟨Z489,(R Z4892 u126 126),Z489,Z489⟩,⟨Z1477,Z5817,Z1477,Z1477⟩,(R u45 (R u43 Z2393 43) 45),Z3633⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5043 u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1856,Z6801,Z1856,Z1856⟩,(R Z2649 u60 60),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z5083 u78 78) u112 112),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1884,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1884,Z1884⟩,(R u113 Z2712 113)⟩,⟨⟨Z185,(R Z4240 u120 120),Z185,Z185⟩,⟨(R Z1063 u23 23),(R Z5242 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2052,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2052,Z2052⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z348,(R Z4746 u112 112),Z348,Z348⟩,⟨Z1321,(R Z5497 u126 126),Z1321,Z1321⟩,⟨(R u43 Z2244 43),(R (R Z7735 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3451⟩,⟨⟨(R u107 Z547 107),Z4930,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R (R Z6134 u30 30) u94 94),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32)⟩,(R u113 Z2514 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4105 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z5121 u78 78),Z906,Z906⟩,⟨Z1947,(R (R Z7007 u30 30) u94 94),Z1947,Z1947⟩,Z2754⟩,⟨⟨(R u65 Z227 65),(R Z4362 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),Z5286,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2068,(R (R Z7435 u30 30) u94 94),Z2068,Z2068⟩,(R u109 Z3150 109)⟩,⟨⟨Z392,Z4775,Z392,Z392⟩,⟨(R Z1356 u94 94),(R Z5634 u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z7774 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3496⟩,⟨⟨Z599,(R Z4962 u120 120),Z599,Z599⟩,⟨Z1768,(R (R Z6569 u30 30) u94 94),Z1768,Z1768⟩,(R u49 Z2531 49),Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z986 u91 91),(R Z5166 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1982,(R Z7174 u16 16),Z1982,Z1982⟩,(R u87 Z2832 87)⟩,⟨⟨Z268,(R Z4540 u120 120),Z268,Z268⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5318,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7513 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3326⟩,⟨⟨Z462,Z4851,Z462,Z462⟩,⟨(R u32 (R u27 Z1418 27) 32),(R Z5738 u112 112),(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,(R u45 Z2331 45),Z3589⟩,⟨⟨(R u45 Z625 45),(R Z5024 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1801 43),(R (R Z6755 u30 30) u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2579 49),Z3829⟩⟩,⟨⟨⟨Z160,Z4194,Z160,Z160⟩,⟨(R u88 Z1021 88),Z5200,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2017,(R Z7293 u16 16),Z2017,Z2017⟩,(R Z2942 u123 123)⟩,⟨⟨Z309,(R Z4656 u112 112),Z309,Z309⟩,⟨Z1273,(R Z5403 u112 112),Z1273,Z1273⟩,⟨(R u43 Z2212 43),(R (R Z7588 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3385⟩,⟨⟨Z501,(R Z4904 u78 78),Z501,Z501⟩,⟨Z1510,(R Z5826 u126 126),Z1510,Z1510⟩,(R (R Z2458 u16 16) u64 64),Z3641⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5052 u120 120) u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1863,(R (R Z6830 u30 30) u94 94),Z1863,Z1863⟩,(R Z2653 u60 60),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z5091 u78 78),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1888,(R (R Z6962 u30 30) u94 94),Z1888,Z1888⟩,(R u113 Z2719 113)⟩,⟨⟨Z189,Z4270,Z189,Z189⟩,⟨(R u87 Z1071 87),Z5261,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2056,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2056,Z2056⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z360,(R Z4753 u78 78),Z360,Z360⟩,⟨(R Z1330 u30 30),Z5600,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2251 43),(R (R Z7739 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3456⟩,⟨⟨Z565,(R Z4935 u126 126),Z565,Z565⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R (R Z6258 u16 16) u30 30) u94 94),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64)⟩,(R u113 Z2518 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5139 u78 78),Z926,Z926⟩,⟨Z1959,(R (R Z7073 u30 30) u94 94),Z1959,Z1959⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u65 Z239 65),Z4444,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1133 88),Z5292,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2076,(R (R Z7453 u30 30) u94 94),Z2076,Z2076⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u88 Z396 88),(R Z4779 u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u27 Z1361 27),(R (R Z5643 u112 112) u120 120),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2315 109),(R (R Z7779 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨Z608,(R Z4986 u112 112),Z608,Z608⟩,⟨Z1772,(R (R Z6582 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2551 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4166 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R Z5172 u78 78),Z993,Z993⟩,⟨Z1986,(R Z7184 u16 16),Z1986,Z1986⟩,Z2846⟩,⟨⟨Z277,(R Z4548 u126 126),Z277,Z277⟩,⟨(R u87 Z1188 87),(R Z5322 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2171,(R (R Z7531 u30 30) u94 94),Z2171,Z2171⟩,Z3351⟩,⟨⟨Z475,(R Z4855 u120 120),Z475,Z475⟩,⟨(R u32 Z1425 32),(R (R Z5745 u112 112) u126 126),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u45 Z2335 45),Z3614⟩,⟨⟨(R u45 Z633 45),(R Z5031 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1819 107),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2605 113),Z3843⟩⟩,⟨⟨⟨Z164,Z4210,Z164,Z164⟩,⟨Z1025,(R Z5204 u120 120),Z1025,Z1025⟩,⟨Z2022,(R Z7302 u16 16),Z2022,Z2022⟩,Z2965⟩,⟨⟨(R Z326 u23 23),(R Z4688 u126 126),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R Z1301 u91 91),Z5437,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2222 43),(R (R Z7600 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3397⟩,⟨⟨(R Z508 u78 78),(R Z4910 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1516 u94 94),(R Z5839 u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2491 49),Z3675⟩,⟨⟨(R Z748 u16 16),(R Z5062 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1869,(R (R Z6848 u30 30) u94 94),Z1869,Z1869⟩,Z2664,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3984,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,(R (R Z5069 u78 78) u120 120),Z755,Z755⟩,⟨Z1876,(R (R Z6853 u30 30) u94 94),Z1876,Z1876⟩,(R Z2677 u120 120)⟩,⟨⟨Z176,Z4226,Z176,Z176⟩,⟨Z1031,(R Z5218 u120 120),Z1031,Z1031⟩,⟨(R Z2044 u111 111),(R Z7315 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u87 Z336 87),(R (R Z4703 u112 112) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1307,(R Z5479 u126 126),Z1307,Z1307⟩,⟨(R u107 Z2230 107),(R (R Z7697 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3418⟩,⟨⟨(R u43 Z519 43),(R (R Z4917 u78 78) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u32 Z1575 32),(R (R Z5858 u120 120) u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2507 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5097 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1905 45),Z6997,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2742⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5277,Z1095,Z1095⟩,⟨Z2061,(R Z7384 u16 16),Z2061,Z2061⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4762 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,(R Z5606 u126 126),Z1342,Z1342⟩,⟨(R u107 Z2277 107),Z7754,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3465⟩,⟨⟨(R Z590 u16 16),(R Z4948 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,Z6362,Z1731,Z1731⟩,(R u49 Z2524 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4128 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R (R Z5144 u78 78) u120 120),Z932,Z932⟩,⟨Z1970,(R (R Z7137 u30 30) u94 94),Z1970,Z1970⟩,Z2787⟩,⟨⟨Z256,Z4520,Z256,Z256⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5299 u120 120),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R Z2097 u112 112),(R (R Z7458 u30 30) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4802,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1366 27),(R Z5721 u120 120),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2324 109),(R (R Z7787 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3524⟩,⟨⟨Z613,Z5005,Z613,Z613⟩,⟨Z1780,Z6630,Z1780,Z1780⟩,(R u113 Z2556 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4173 u78 78) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z5181 u78 78) u126 126),Z1004,Z1004⟩,⟨Z1991,(R (R Z7248 u30 30) u94 94),Z1991,Z1991⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z294 u78 78),Z4628,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5348 u120 120),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2201,(R (R Z7536 u30 30) u94 94),Z2201,Z2201⟩,Z3372⟩,⟨⟨Z484,(R Z4885 u120 120),Z484,Z484⟩,⟨(R u124 Z1459 124),(R Z5802 u112 112),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u109 Z2360 109),Z3619⟩,⟨⟨(R u109 Z663 109),(R Z5038 u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1849,Z6788,Z1849,Z1849⟩,Z2640,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z775 u111 111),(R Z5077 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1881,(R (R Z6892 u30 30) u94 94),Z1881,Z1881⟩,(R u49 Z2688 49)⟩,⟨⟨Z181,(R Z4234 u112 112),Z181,Z181⟩,⟨Z1035,Z5239,Z1035,Z1035⟩,⟨Z2049,(R Z7356 u16 16),Z2049,Z2049⟩,(R u124 Z2988 124)⟩,⟨⟨Z344,Z4734,Z344,Z344⟩,⟨Z1315,(R Z5492 u126 126),Z1315,Z1315⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R Z7703 u30 30) u94 94),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,Z3434⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4924,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z6074,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,(R u113 Z2511 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R Z5118 u78 78),Z883,Z883⟩,⟨(R u109 Z1931 109),(R (R Z7004 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748⟩,⟨⟨(R u65 Z221 65),(R Z4350 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,(R Z5281 u120 120),Z1114,Z1114⟩,⟨Z2065,Z7406,Z2065,Z2065⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u88 Z387 88),Z4768,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1353,(R Z5628 u120 120),Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R (R Z7771 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3491⟩,⟨⟨Z594,Z4959,Z594,Z594⟩,⟨Z1754,(R (R Z6534 u30 30) u94 94),Z1754,Z1754⟩,(R u49 Z2528 49),Z3763⟩⟩,⟨⟨⟨Z87,(R Z4140 u78 78),Z87,Z87⟩,⟨(R Z959 u23 23),(R (R Z5160 u78 78) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,(R (R Z7141 u30 30) u94 94),Z1976,Z1976⟩,(R u127 (R u87 Z2828 87) 127)⟩,⟨⟨Z263,(R Z4534 u112 112),Z263,Z263⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5308 u120 120) u126 126),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R (R Z2101 u112 112) u120 120),Z7475,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3322⟩,⟨⟨Z455,(R Z4833 u112 112),Z455,Z455⟩,⟨Z1413,Z5732,Z1413,Z1413⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7792 u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3563⟩,⟨⟨Z617,(R Z5010 u126 126),Z617,Z617⟩,⟨(R u43 Z1789 43),Z6724,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2576 49),Z3826⟩⟩,⟨⟨⟨Z151,(R (R Z4182 u78 78) u126 126),Z151,Z151⟩,⟨Z1017,Z5193,Z1017,Z1017⟩,⟨Z1995,(R (R Z7260 u30 30) u94 94),Z1995,Z1995⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z298 u78 78),(R Z4636 u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1255 27),(R Z5369 u120 120),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2205,Z7552,Z2205,Z2205⟩,Z3380⟩,⟨⟨Z495,(R (R Z4894 u112 112) u120 120),Z495,Z495⟩,⟨(R Z1489 u30 30),(R Z5818 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3635⟩,⟨⟨(R Z693 u16 16),(R Z5045 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1858,Z6802,Z1858,Z1858⟩,(R Z2650 u60 60),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z5084 u78 78) u120 120),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1885,(R (R Z6937 u30 30) u94 94),Z1885,Z1885⟩,(R u113 Z2713 113)⟩,⟨⟨Z186,(R Z4246 u126 126),Z186,Z186⟩,⟨(R Z1065 u23 23),(R Z5243 u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2053,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2053,Z2053⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z353,(R Z4747 u120 120),Z353,Z353⟩,⟨Z1322,(R (R Z5499 u112 112) u120 120),Z1322,Z1322⟩,⟨(R u43 Z2246 43),(R (R Z7736 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3452⟩,⟨⟨(R u107 Z551 107),Z4931,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R Z6198 u30 30) u94 94),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,(R u113 Z2515 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4106 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R Z5122 u78 78) u112 112),Z907,Z907⟩,⟨Z1953,(R (R Z7044 u30 30) u94 94),Z1953,Z1953⟩,Z2757⟩,⟨⟨(R u65 Z231 65),(R Z4364 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1124 88),(R Z5287 u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2069,(R (R Z7444 u30 30) u94 94),Z2069,Z2069⟩,(R u109 Z3151 109)⟩,⟨⟨(R u88 Z393 88),Z4776,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1357,(R Z5636 u126 126),Z1357,Z1357⟩,⟨(R u45 Z2311 45),(R (R Z7776 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498⟩,⟨⟨Z602,(R Z4964 u126 126),Z602,Z602⟩,⟨Z1769,(R (R Z6570 u30 30) u94 94),Z1769,Z1769⟩,(R u49 Z2532 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4160 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R (R Z5167 u78 78) u112 112),Z989,Z989⟩,⟨Z1983,(R Z7178 u16 16),Z1983,Z1983⟩,(R u127 (R u87 Z2833 87) 127)⟩,⟨⟨Z269,(R Z4545 u126 126),Z269,Z269⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5319,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7522 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3327⟩,⟨⟨Z466,Z4852,Z466,Z466⟩,⟨(R u32 (R u27 Z1419 27) 32),(R Z5739 u120 120),(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,(R u45 Z2332 45),Z3591⟩,⟨⟨(R u45 Z627 45),(R Z5025 u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u43 Z1802 43),(R Z6764 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2588 49),Z3830⟩⟩,⟨⟨⟨Z161,Z4201,Z161,Z161⟩,⟨(R u88 Z1022 88),Z5201,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2018,(R Z7297 u16 16),Z2018,Z2018⟩,Z2946⟩,⟨⟨Z318,(R Z4668 u126 126),Z318,Z318⟩,⟨Z1279,(R (R Z5408 u112 112) u120 120),Z1279,Z1279⟩,⟨(R u43 Z2213 43),(R (R Z7597 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3388⟩,⟨⟨Z505,(R Z4905 u78 78),Z505,Z505⟩,⟨(R Z1513 u94 94),(R (R Z5828 u112 112) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R Z2459 u16 16) u64 64),Z3654⟩,⟨⟨Z724,(R Z5057 u78 78),Z724,Z724⟩,⟨Z1864,(R (R Z6839 u30 30) u94 94),Z1864,Z1864⟩,(R Z2654 u60 60),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R (R Z6983 u30 30) u94 94),Z1889,Z1889⟩,(R u113 Z2725 113)⟩,⟨⟨Z190,Z4272,Z190,Z190⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨Z2057,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2057,Z2057⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z366,(R Z4755 u78 78),Z366,Z366⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨(R u107 Z2270 107),Z7744,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3458⟩,⟨⟨Z579,Z4937,Z579,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6269 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2520 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4116 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R Z5140 u78 78),Z927,Z927⟩,⟨Z1962,(R (R Z7086 u30 30) u94 94),Z1962,Z1962⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z244,(R Z4450 u112 112),Z244,Z244⟩,⟨(R u88 Z1134 88),(R Z5293 u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2079,(R (R Z7454 u30 30) u94 94),Z2079,Z2079⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u88 Z398 88),(R Z4780 u120 120),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u27 Z1362 27),(R (R Z5645 u112 112) u126 126),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2316 109),(R (R Z7782 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨Z609,(R Z4987 u120 120),Z609,Z609⟩,⟨Z1774,(R (R Z6586 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2552 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4167 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R (R Z5173 u78 78) u112 112),Z997,Z997⟩,⟨Z1987,(R (R Z7193 u30 30) u94 94),Z1987,Z1987⟩,Z2852⟩,⟨⟨Z283,Z4600,Z283,Z283⟩,⟨(R u87 Z1189 87),(R Z5323 u120 120),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2175,(R (R Z7532 u30 30) u94 94),Z2175,Z2175⟩,Z3352⟩,⟨⟨Z477,(R Z4857 u126 126),Z477,Z477⟩,⟨(R u32 Z1430 32),(R (R Z5748 u120 120) u126 126),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u45 Z2336 45),Z3615⟩,⟨⟨(R u45 Z634 45),(R Z5032 u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1827 107),(R Z6774 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2613 113),Z3847⟩⟩,⟨⟨⟨Z165,Z4212,Z165,Z165⟩,⟨(R u88 Z1026 88),(R Z5206 u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2032,(R Z7303 u16 16),Z2032,Z2032⟩,(R Z2968 u60 60)⟩,⟨⟨Z328,(R (R Z4694 u112 112) u120 120),Z328,Z328⟩,⟨(R Z1302 u91 91),(R Z5438 u112 112),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2223 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3399⟩,⟨⟨Z509,(R Z4912 u78 78),Z509,Z509⟩,⟨(R Z1517 u94 94),(R (R Z5843 u112 112) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2495 49),Z3677⟩,⟨⟨(R Z749 u16 16),(R Z5064 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1870,(R (R Z6849 u30 30) u94 94),Z1870,Z1870⟩,(R u124 Z2668 124),(R Z3978 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25818 ok25818)
