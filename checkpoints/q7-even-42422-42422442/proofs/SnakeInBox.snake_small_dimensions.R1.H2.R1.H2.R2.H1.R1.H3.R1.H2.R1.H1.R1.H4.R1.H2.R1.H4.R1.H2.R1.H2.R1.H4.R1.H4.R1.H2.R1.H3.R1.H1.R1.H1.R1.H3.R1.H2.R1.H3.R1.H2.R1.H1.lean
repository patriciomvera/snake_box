import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s39369 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 9002839868166017318962) (lf 155653)) (node (lf 1008911880453030032) (lf 98966650126366) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356211743) (lf 116010289201200) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 792711605111881742) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370117) (lf 3342701) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 123158724870216) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 1098994319501459506) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 11007164452) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175837705) (lf 13087801408) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 918839882200645672) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770998051014) (lf 6125057697579801018376) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 134706483601589) (lf 6567788577942053109796) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330428896601853558792) (lf 9664004112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 1004392885984198664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 828750301762093068) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 828753598149492774) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8781695115361749106744) (lf 1597587)) (node (lf 1026915284114751620) (lf 13690830888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200686117047) (lf 1004399484933111844) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 134149948997646) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527523827993837576) (lf 14966833214) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16846250155) (lf 882798996190953514) (lf 16846250155) (lf 16846250155))) (node (node (lf 97317584773261) (lf 16644595832) (lf 97317584773261) (lf 97317584773261)) (node (lf 3557187605) (lf 7822230229749414133804) (lf 3557187605) (lf 3557187605)) (node (lf 1745107) (lf 747672312182259720) (lf 1745107) (lf 1745107)) (node (lf 9298276040562678857908) (lf 6567833613938326896676) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 119309428007061) (lf 918813493921382416) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638497305) (lf 950340894631034892) (lf 31339638497305) (lf 31339638497305)) (node (lf 9150593986187708924056) (lf 765688907835981836) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1148555360443547838) (lf 8560081977201117233194) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 13153992772) (lf 10000375941)) (node (lf 26940786663433) (lf 138550008840236) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194036617376) (lf 1004400584578973734) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7047258181) (lf 90169885884436) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 878301992559493136) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600049) (lf 1144001175226744862) (lf 7449600049) (lf 7449600049)) (node (lf 5302231115) (lf 15973736558) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 11812470832) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 8265006136212335362102) (lf 134702322573461) (lf 134702322573461)) (node (lf 9002984002601856041108) (lf 8560117987306438590472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 8560145024297365651492) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 122606285078542) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810587) (lf 104463000387596) (lf 1810587) (lf 1810587)) (node (lf 3293453) (lf 104465013653546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 116560447045686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125907840344261) (lf 950357389721616432) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 104463537258516) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 954870333587488792) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 9150449838557864919070) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 720657313366704136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846315699) (lf 12751994942) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 1008918479804039244) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 9127690248) (lf 2023641) (lf 2023641)) (node (lf 1121531563521802424) (lf 6567833615037838524454) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8191210140077751713934) (lf 1116976278524985368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532525) (lf 14161133582) (lf 532525) (lf 532525)) (node (lf 8389369933) (lf 87970460336142) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 101166881374256) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 104465550524466) (lf 1138821)) (node (lf 1351843) (lf 112160789856286) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 116010826072120) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 8560117990604973473806) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900799099506311300) (lf 3195253) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288703013) (lf 113263388508236) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 1044951124375568440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 828753601639153702) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035244958226898321416) (lf 13691805772) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602945179827) (lf 1135012667535654952) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 6789140484234552836104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205973) (lf 8560036937906308562980) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988168) (lf 105562780467216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 950360685572194312) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973286937) (lf 6125057699778824273932) (lf 5973286937) (lf 5973286937)) (node (lf 16980590812) (lf 8560145025396877279270) (lf 16980590812) (lf 16980590812)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 134152767569976) (lf 2483101701)) (node (lf 3691323431) (lf 16643981352) (lf 3691323431) (lf 3691323431)) (node (lf 139650863194294) (lf 950363985986175012) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990887) (lf 792721505279934484) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 138553498501216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 110514274869385) (lf 14161576004) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590572) (lf 1071950180540858410) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 792713258540826760) (lf 17046986878) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3825639461) (lf 9371756731943835041836) (lf 3825639461) (lf 3825639461)) (node (lf 1744981) (lf 765686708812726280) (lf 1744981) (lf 1744981)) (node (lf 8523800691) (lf 8560081973902582349860) (lf 8523800691) (lf 8523800691))) (node (node (lf 119309428007049) (lf 6641602564839673528336) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524816023593) (lf 1004393985764278284) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 93467883945996) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 8560090984400371990570) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 884816) (lf 13221666949)) (node (lf 57727112241161) (lf 109963242962996) (lf 57727112241161) (lf 57727112241161)) (node (lf 869299194036617376) (lf 116009617686566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 93468420816916) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 1008913528579162128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436199) (lf 7600869293167915466782) (lf 7449436199) (lf 7449436199)) (node (lf 15772262603) (lf 720652915320127496) (lf 15772262603) (lf 15772262603)) (node (lf 1949928) (lf 1071954578587369522) (lf 1949928) (lf 1949928))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 9150503894947532996662) (lf 134702322458773) (lf 134702322458773)) (node (lf 729111) (lf 7231979435594699227144) (lf 729111) (lf 729111)) (node (lf 13872496543863466164280) (lf 90167201890340) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777399822) (lf 116558433779736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116998273120780440) (lf 950357387439915022) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2056403) (lf 9395896332) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 1044928579286925354) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 94569476931722) (lf 139650191573046) (lf 94569476931722) (lf 94569476931722)) (node (lf 125908377247941) (lf 1044957720908464176) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 130851816718356) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600770206283894702214) (lf 13087522846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 9150503881753393463326) (lf 4362477609) (lf 4362477609)) (node (lf 990904631520952460) (lf 81372987424776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 13154648132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893331) (lf 1135030264486920288) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 9150539929242110165056) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 6272532573176966791180) (lf 1728663) (lf 1728663)) (node (lf 2056315) (lf 8560081975002093977638) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910161) (lf 7822194189957278826520) (lf 106113677910161) (lf 106113677910161)) (node (lf 1024045) (lf 950356288330924052) (lf 1024045) (lf 1024045)) (node (lf 14832804045) (lf 6272631653468280750094) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 104465416306736) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 855785089639366712) (lf 1138823)) (node (lf 1351717) (lf 136350046027806) (lf 1351717) (lf 1351717)) (node (lf 516127) (lf 14966587472) (lf 516127) (lf 516127)) (node (lf 1013431976714764448) (lf 8781505941087655018510) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 7315267629) (lf 138552156323916) (lf 7315267629) (lf 7315267629)) (node (lf 57729796874311) (lf 1098994319904112696) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 91270203408422) (lf 16712016073) (lf 16712016073))) (node (node (lf 79724190736521) (lf 14228676692) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 1117002666804314152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 738665112927502344) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461493) (lf 6494019616045590200356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88520954929289) (lf 116557896908816) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558553) (lf 1044951121154342920) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 6789140486433576091660) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529118) (lf 1044926379995037734) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 107764890763326) (lf 4630618117)) (node (lf 126455045701766) (lf 100067101294636) (lf 126455045701766) (lf 126455045701766)) (node (lf 139650796011678) (lf 1044957720103157796) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925315) (lf 1098966279941685268) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 3506559) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288686631) (lf 139654889193596) (lf 3288686631) (lf 3288686631)) (node (lf 128106595131529) (lf 1071984268823871592) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788191944442740780) (lf 828759099197292592) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 3422724115) (lf 3422724115)) (node (lf 3557072917) (lf 7600923348458071916596) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632852) (lf 6789194527430081380360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 801730900873592868) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822186296669536392) (lf 7527172381168909221904) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 950367282910494732) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007691) (lf 9002803818478277361676) (lf 1007691) (lf 1007691)) (node (lf 3482023) (lf 7010591503803715354666) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 15972810860) (lf 2617319431)) (node (lf 31338833158153) (lf 123157382692916) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 14966636582) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 96766955749396) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080514063) (lf 878288798956634136) (lf 2080514063) (lf 2080514063)) (node (lf 4228177935) (lf 8264961087021922041886) (lf 4228177935) (lf 4228177935)) (node (lf 1679437) (lf 8559919828922833928200) (lf 1679437) (lf 1679437)) (node (lf 15973810352) (lf 101165808058424) (lf 15973810352) (lf 15973810352))) (node (node (lf 117110136316053) (lf 954870335600754742) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 9150593966940080570422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778263) (lf 882780299124572168) (lf 778263) (lf 778263)) (node (lf 13872496542763149099064) (lf 11006738468) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357615247) (lf 139648178307096) (lf 88521357615247) (lf 88521357615247)) (node (lf 417835) (lf 1004407180038225934) (lf 417835) (lf 417835)) (node (lf 2056347) (lf 9396125708) (lf 2056347) (lf 2056347)) (node (lf 3375385) (lf 7010564485504485965872) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654337392778) (lf 116561118134336) (lf 128654337392778) (lf 128654337392778)) (node (lf 8412634141899923931268) (lf 14161412144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 792723705108496420) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 11544059948) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416572945) (lf 9150593953745941037086) (lf 35737416572945) (lf 35737416572945)) (node (lf 120960037978252) (lf 792721504474628104) (lf 120960037978252) (lf 120960037978252)) (node (lf 112434676557187077582389300) (lf 127554087125096) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671546515) (lf 5829855753602429288464) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 8265096218100487585864) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 78074720927756) (lf 2023623) (lf 2023623)) (node (lf 17114833147) (lf 6789203551122010554406) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863905425) (lf 9297978751853001097240) (lf 123705863905425) (lf 123705863905425)) (node (lf 8389042221) (lf 1044951121959649300) (lf 8389042221) (lf 8389042221)) (node (lf 794719) (lf 747675608838094862) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 107763951239216) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 107764488110136) (lf 1204363)) (node (lf 99517413499013) (lf 12080021544) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 1728672) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 107761669537806) (lf 942183) (lf 942183))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 136353267253326) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1044951124778221630) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 792727003643379754) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316511015049) (lf 15033983072) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639475) (lf 1144037459110920232) (lf 3825639475) (lf 3825639475)) (node (lf 44535388905489) (lf 6789149491433807593480) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298276040563618513076) (lf 765702101975515172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101715631349909) (lf 139647641436176) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136281) (lf 1098994316682887176) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 91268860657676) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 11140956198) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 12751568958) (lf 9463472261)) (node (lf 31338833174565) (lf 113261241024556) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 1071979317867429924) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 6567779561946705330196) (lf 1597603) (lf 1597603))) (node (node (lf 112711552835723) (lf 13087408144) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259879) (lf 927828389891735582) (lf 4228259879) (lf 4228259879)) (node (lf 8560262138234951729288) (lf 134154579509356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8523735119) (lf 1044931881311469616) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 98966985670696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9371810779537410097204) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 7010564463514253410312) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 8560118002699601379364) (lf 17114783975) (lf 17114783975))) (node (node (lf 253979) (lf 10200875032) (lf 253979) (lf 253979)) (node (lf 136901614297241) (lf 1071972719187050508) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827037) (lf 8560117989505461846028) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 101166478721066) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 105565330604086) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 122606955888682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867796758692) (lf 9002812830075578630164) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 87420906365067) (lf 878301993096364056) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328842870677880846) (lf 7379562407478526738462) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 59928820162573) (lf 6272532570977943535624) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846332147) (lf 1044939577892864062) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087250813074) (lf 1135014321366990912) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930791) (lf 8265042170506912530496) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038938879508502) (lf 1044909887320621064) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641238713) (lf 6567806593440074252326) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191075032088930599054) (lf 810731499300388888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1007659) (lf 122605076840462) (lf 1007659) (lf 1007659)) (node (lf 6510321741) (lf 747685508603494414) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 7231952435987167510576) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 116010422763570) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 90170691551268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 13087703092) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 864791188308672552) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 87970057682952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320661) (lf 15973220462) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 9150269686876188377104) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 950340894362599432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 738678309214519308) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 97867675353126) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008894837821472912) (lf 9371846792941266337816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 532543) (lf 14161182740) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 765690009226657806) (lf 1843423) (lf 1843423)) (node (lf 3506479) (lf 11812044848) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 101167015591986) (lf 155655)) (node (lf 303139) (lf 100066161770526) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 122607358967856) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 8781442890692871716878) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251149) (lf 136352864600136) (lf 3020251149) (lf 3020251149)) (node (lf 15503843527) (lf 14161428530) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 765703206855852070) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361882121) (lf 13423108168) (lf 44531361882121) (lf 44531361882121)) (node (lf 7717969971) (lf 954868679756480552) (lf 7717969971) (lf 7717969971)) (node (lf 999912930287337614) (lf 6272631650169745866760) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 6789149506826970382372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573011789929414664) (lf 94567664025616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 1004393985495842824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 87970326118412) (lf 8120967257) (lf 8120967257)) (node (lf 139105000128732) (lf 9002839861568947552294) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 9003056044246666379320) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 13825065000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140200686117023) (lf 950357388916310052) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 738678309751390228) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 138552693194836) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877768) (lf 116011630952516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 93469226434602) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773257) (lf 16912769148) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852171315) (lf 8264952087519248678956) (lf 7852171315) (lf 7852171315)) (node (lf 1728707) (lf 9002758780282980319240) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349897) (lf 1008885487810969616) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279119913) (lf 122606285062156) (lf 66524279119913) (lf 66524279119913)) (node (lf 761939) (lf 8560054939110678544396) (lf 761939) (lf 761939)) (node (lf 1148555359906676926) (lf 792727000153718826) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 13154222148) (lf 11074117765)) (node (lf 57727649128487) (lf 139649520484396) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624272048) (lf 1004403883113906214) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852630117) (lf 91269397528596) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 878307490117713936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485327) (lf 9371720695450234617886) (lf 7449485327) (lf 7449485327)) (node (lf 7181279307) (lf 16376291444) (lf 7181279307) (lf 7181279307)) (node (lf 17114718415) (lf 828760198708920370) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182836929063844724740) (lf 918841537910636588) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 9150449851752004452406) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 828737105475076104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440295481) (lf 855774096402137124) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 34636696870935) (lf 109961363914776) (lf 34636696870935) (lf 34636696870935)) (node (lf 864792845495992472) (lf 1004392886386851854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 882782500026875916) (lf 2056415) (lf 2056415)) (node (lf 3326221) (lf 107763548586026) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 950360688256548912) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 9002893894868871446548) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955787) (lf 1008913529116033048) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288703017) (lf 9298023791147809767454) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 6051198663690790535176) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 107762877595716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 9298077853035035983936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 134149546344456) (lf 1777815) (lf 1777815)) (node (lf 9187586568371679461560) (lf 6789194543922755797030) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521357598865) (lf 1134990677302902808) (lf 88521357598865) (lf 88521357598865)) (node (lf 1024065) (lf 14966439950) (lf 1024065) (lf 1024065)) (node (lf 15101305045) (lf 1071944681774759950) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 7231979457584931782704) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 11946033202) (lf 1204357)) (node (lf 1368227) (lf 113260301500446) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 122607895838776) (lf 516151) (lf 516151)) (node (lf 1585320401457315920) (lf 8781478919489890746382) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900803497552822404) (lf 3277173) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1044957721445335096) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 882796797167697958) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035389073414974177288) (lf 13825761358) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602810945683) (lf 1144019866924613672) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523156041) (lf 7010501413119470108680) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641205941) (lf 747687705345048612) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330573028832560971784) (lf 109960827043856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 1004403881100640264) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901657) (lf 6272631652368769122316) (lf 8120901657) (lf 8120901657)) (node (lf 139105000128732) (lf 8781505954281794551846) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 882809985938522174) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 16912449576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656606) (lf 1004407181514620964) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892547) (lf 801728704534691860) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 96768634470540) (lf 139653010145376) (lf 96768634470540) (lf 96768634470540)) (node (lf 128106595147913) (lf 680016) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 1098971778305130538) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 792721505079378060) (lf 17047249022) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825639445) (lf 8265096202707324796972) (lf 3825639445) (lf 3825639445)) (node (lf 64327135043605) (lf 8560054936911655288840) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 96768029491236) (lf 8523800631) (lf 8523800631))) (node (node (lf 6789122479188201341064) (lf 9371765723749927010320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023577) (lf 950356287794053132) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 7231916387398939181068) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 801734199408476202) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 15972810832) (lf 13221798021)) (node (lf 31339370061861) (lf 112162266251316) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115221553312) (lf 1071979318001647654) (lf 106115221553312) (lf 106115221553312)) (node (lf 6778560549) (lf 7010555462912068419604) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 1144021517400522768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210703) (lf 8264952079822667284510) (lf 4228210703) (lf 4228210703)) (node (lf 13758980235) (lf 6051162634893771505672) (lf 13758980235) (lf 13758980235)) (node (lf 15973810352) (lf 1098976176351641650) (lf 15973810352) (lf 15973810352))) (node (node (lf 117110136283283) (lf 878307492533633076) (lf 117110136283283) (lf 117110136283283)) (node (lf 828761849185206420) (lf 9298077847537477845046) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 680007) (lf 855758701360300040) (lf 680007) (lf 680007)) (node (lf 13872496543863466033208) (lf 11006509092) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613777367054) (lf 123155503644696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1116998273120764056) (lf 950360685974847502) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1728667) (lf 1044912086612508684) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 11409391658) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (node (lf 128654404575394) (lf 109964048269376) (lf 128654404575394) (lf 128654404575394)) (node (lf 117111747289221) (lf 116010288775216) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863))) (node (node (lf 927820697673220230) (lf 1335336) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288670225) (lf 9298077834343338311710) (lf 3288670225) (lf 3288670225)) (node (lf 112713499443340) (lf 738678308946083848) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306045013) (lf 127554087092304) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671562903) (lf 1144037463741677664) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091735) (lf 9298113881832055013440) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 6493893502061884063756) (lf 1827015) (lf 1827015)) (node (lf 8523849851) (lf 8781442903887011250214) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954577) (lf 8264916047727113371672) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362510381) (lf 950357387842568212) (lf 4362510381) (lf 4362510381)) (node (lf 16980353237) (lf 738668411462385678) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 882802289357127728) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8560145035292481929272) (lf 1204359)) (node (lf 29140078370853) (lf 138549069316126) (lf 29140078370853) (lf 29140078370853)) (node (lf 1040447) (lf 127558315409512) (lf 1040447) (lf 1040447)) (node (lf 123709958095008) (lf 9002866869972572291086) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 139651667968076) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 14161477688) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1071947981517602854) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 88520417992845) (lf 15033172003) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089970077883973778) (lf 1135017065582231592) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 44535523123217) (lf 90169080578056) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664330421) (lf 6567806592340562624548) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715631349911) (lf 123154966773776) (lf 101715631349911) (lf 101715631349911)) (node (lf 66524816023607) (lf 1044957718224109576) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 8560027917512914272268) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902398014) (lf 1098969576328790054) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 1044939574134571070) (lf 2483200005)) (node (lf 1035927981061849222) (lf 105564659515436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581121) (lf 116009483468836) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 10738630676) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259883) (lf 819741997224230942) (lf 4228259883) (lf 4228259883)) (node (lf 1044953874296258756) (lf 1099005866588143720) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 855780696961564720) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 7852171301) (lf 7822284277342989189172) (lf 7852171301) (lf 7852171301)) (node (lf 134704738771141) (lf 7231916385199915925512) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 9002812838871671652388) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161576584) (lf 9150485859658302554128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614297269) (lf 116007872626700) (lf 136901614297269) (lf 136901614297269)) (node (lf 614427) (lf 96766418878476) (lf 614427) (lf 614427)) (node (lf 3514795) (lf 8560118005998136262698) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 16375513196) (lf 4765048839)) (node (lf 57728185999397) (lf 136351522422836) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 1004403883382341674) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 6789203541226405904404) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 107212584583192) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600039) (lf 9150404802561591132190) (lf 7449600039) (lf 7449600039)) (node (lf 59928820162629) (lf 630578721870413832) (lf 59928820162629) (lf 59928820162629)) (node (lf 1900720) (lf 1071957877122252856) (lf 1900720) (lf 1900720))) (node (node (lf 117110136283269) (lf 954870336271843392) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 9372062982216054931510) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974919) (lf 8560172030501967134728) (lf 974919) (lf 974919)) (node (lf 136905775554793) (lf 130852890460196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014166282395) (lf 711652306692849688) (lf 105014166282395) (lf 105014166282395)) (node (lf 417819) (lf 950367283044712462) (lf 417819) (lf 417819)) (node (lf 9224371956932425629850) (lf 134149814779916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 801737497943359536) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3260777) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 14966718512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 801730904363253796) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 9298167906335885885470) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1695823) (lf 801728703729385480) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 1099005863165591656) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 684626310882066448) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 9298113888429124780108) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 6493920523659648335884) (lf 1630359) (lf 1630359)) (node (lf 16980599027) (lf 7010564480006927826982) (lf 16980599027) (lf 16980599027))) (node (node (lf 123708011454617) (lf 7600959361861928157208) (lf 123708011454617) (lf 123708011454617)) (node (lf 1423205656265392172) (lf 116008409726996) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 778319) (lf 8781397854696597929998) (lf 778319) (lf 778319)) (node (lf 3457321) (lf 11811815472) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1044936275599687736) (lf 1335435)) (node (lf 125906229502117) (lf 12214255656) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672799) (lf 1826976) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 9530114062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 138552290541646) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 1044957721847988286) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 801734202898137130) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773263) (lf 16643981347) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339638579237) (lf 7379508371979579588652) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 7010510420318724866056) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298276040563618382004) (lf 8560054952304818077732) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 119307817394325) (lf 7084261372214724771856) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542185) (lf 14161084424) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711885001) (lf 6494019602851450667020) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824383) (lf 6567833617236861780010) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 130854635290686) (lf 10000343173)) (node (lf 22542605918217) (lf 116559775957036) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389089) (lf 14161313828) (lf 106115691389089) (lf 106115691389089)) (node (lf 8929278100447367282850) (lf 6789140490831622602772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 878288798419763216) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288653839) (lf 1008893184392364062) (lf 3288653839) (lf 3288653839)) (node (lf 1044953874296258696) (lf 1728620) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17114718443) (lf 96767761547312) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 107214463729704) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 9298077846437966217268) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 8560090965708674318344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 828752498637864996) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 94568200896536) (lf 10671579283) (lf 10671579283)) (node (lf 106115288703129) (lf 1098994316951322636) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 828739304498331660) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 8560145027595900534826) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 109963377180726) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 1071979318270083114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 97866467393556) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 878307490654584856) (lf 113809185431691) (lf 113809185431691)) (node (lf 11142328850567661961230) (lf 7527136360068471586846) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 51132458639373) (lf 6493893499862860808200) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 104464342941758) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 1144021520621748288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307680295) (lf 9298059838636526469184) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 9127460872) (lf 1777875) (lf 1777875)) (node (lf 136905641107641) (lf 7010528451209908797478) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140627843104918) (lf 819738698689347608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228276267) (lf 1071979316391034894) (lf 4228276267) (lf 4228276267)) (node (lf 8389402717) (lf 765699907113009166) (lf 8389402717) (lf 8389402717)) (node (lf 3522841) (lf 8560118009296671146032) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187370119) (lf 3195245) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 112163608428616) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 1044951123972915250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1044925284241702948) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 12215148598) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460881) (lf 1008906378532012072) (lf 12953460881) (lf 12953460881)) (node (lf 100949364644900102929432590) (lf 1044923083607834632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320629) (lf 16375873652) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6715326495144419672198) (lf 9297843639466133225488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 116009215262728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 747685508469276684) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513322) (lf 7010591501604692099110) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1008911880453079192) (lf 9298086838244058185752) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 122606553661476) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 8781415869095107444750) (lf 1827023) (lf 1827023)) (node (lf 3260721) (lf 130853695766576) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8560145031993947045938) (lf 77978150488493595035746308)) (node (lf 319523) (lf 105563719991326) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 116010423418930) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 96766553096206) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (node (lf 13893165191) (lf 1004407182856798264) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 792724804620124198) (lf 16712016103) (lf 16712016103))) (node (node (lf 44533509398541) (lf 13423370312) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 1008911876090232872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 6493992579054663139336) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028053) (lf 7010510435711887654948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028832560988180) (lf 98965710602256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515577) (lf 1004399483054063624) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 1044923083876270092) (lf 6510288921) (lf 6510288921)) (node (lf 16980590836) (lf 101166210285606) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 872488965) (lf 3293509) (lf 127555697705016) (lf 872488965)) (node (lf 8412526040113556504708) (lf 14227767336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833759) (lf 950360687451242532) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 747685509006147604) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 792728653582860428) (lf 139652204838996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135754527527676485861384) (lf 1071972722945146948) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1126030764498567338) (lf 1044928582776586282) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 29140480991253) (lf 9150395803058917769260) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867)) (node (lf 8523817079) (lf 7010555471708161441828) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307817394313) (lf 1116971880478474256) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279119897) (lf 1004392886252634124) (lf 66524279119897) (lf 66524279119897)) (node (lf 761931) (lf 765688909715030028) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 9002803834970951778346) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 134153572876356) (lf 13221601413)) (node (lf 31338833174537) (lf 100067638165556) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624272032) (lf 1004407181648838694) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315693637) (lf 6494019607249497178132) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 900827137522073616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228210727) (lf 6715425577628246376478) (lf 4228210727) (lf 4228210727)) (node (lf 5302214667) (lf 16376389748) (lf 5302214667) (lf 5302214667)) (node (lf 1144045712696983758) (lf 855781796473192498) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645083369476) (lf 1008913530458210348) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 9371810780636921724982) (lf 134702591025317) (lf 134702591025317)) (node (lf 729159) (lf 9002839845076273135624) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 104464611000356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960965571011592206) (lf 112160387203096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1116998273120780468) (lf 1004393985898496014) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 107761535320076) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 93465736773674) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 368683) (lf 136351656640566) (lf 368683) (lf 368683)) (node (lf 125908377215173) (lf 1004403883784994864) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 9932767252) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955783) (lf 1144021517937393688) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477613) (lf 9371810767442782191646) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 6789068426640514777096) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 1044942876427747396) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 1135023667417153620) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 9371864829330008408128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728711) (lf 720654015100207116) (lf 1728711) (lf 1728711)) (node (lf 1121531562716496056) (lf 7010555472807673069606) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 106113677910169) (lf 1143997876691861528) (lf 106113677910169) (lf 106113677910169)) (node (lf 434221) (lf 116009215361044) (lf 434221) (lf 434221)) (node (lf 15101305037) (lf 10738581518) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 855780693471903792) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 11946262578) (lf 1335429)) (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 122608298491966) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 101164599672846) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803498022609030) (lf 3309941) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416805) (lf 123158993305676) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 116010825646136) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 91270203179046) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750792) (lf 13826023502) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 819754100241744018) (lf 918844280247222312) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53331750412365) (lf 7231862342004387381256) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641074869) (lf 9002758795676143108132) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88520954929301) (lf 112159850332176) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279136309) (lf 950363984107126792) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272277) (lf 6493992581253686394892) (lf 15101272277) (lf 15101272277)) (node (lf 16980541660) (lf 104464745218086) (lf 16980541660) (lf 16980541660)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 8560172060188781084734) (lf 1409392645)) (node (lf 100066766635142) (lf 17046683688) (lf 100066766635142) (lf 100066766635142)) (node (lf 139650863194270) (lf 950367284521107492) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892515) (lf 828750302298963988) (lf 1892515) (lf 1892515))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119165653132) (lf 138555109113976) (lf 95119165653132) (lf 95119165653132)) (node (lf 128107668906181) (lf 127557509677160) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788191944845393964) (lf 11409817642) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 792721505079378056) (lf 878296495940796446) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 7852204085) (lf 7084369478396991160372) (lf 7852204085) (lf 7852204085)) (node (lf 102762974726248130400632900) (lf 765686710691774472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 6789203550022498926628) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969714099905612644488) (lf 8265006115321614434320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279021593) (lf 950357387305697292) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 792710505600253964) (lf 1007699) (lf 1007699)) (node (lf 3318163) (lf 8781451913285289263146) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 16375513168) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 113261777895476) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 1098994318696153126) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 792714905525813268) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 10939990040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600043) (lf 9150395795362336374814) (lf 7449600043) (lf 7449600043)) (node (lf 15772278987) (lf 6493884492663606050824) (lf 15772278987) (lf 15772278987)) (node (lf 15973810352) (lf 11946688562) (lf 15973810352) (lf 15973810352))) (node (node (lf 99516071190661) (lf 878307492667850806) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296319140) (lf 9150512902146787754038) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974931) (lf 8560145008904202862600) (lf 974931) (lf 974931)) (node (lf 113643491687329514818043960) (lf 1044925280752042020) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 86441664369572064459407374) (lf 136349643374616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 1004403881503293454) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 127552744914956) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 130853293113386) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 112163071557696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172896167502018) (lf 122607358541872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 747687708834709540) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 1597480) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477585) (lf 9150512888952648220702) (lf 4362477585) (lf 4362477585)) (node (lf 120960038027404) (lf 747685508200841224) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528305913909) (lf 10738303056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893319) (lf 1144052856904466556) (lf 10268893319) (lf 10268893319)) (node (lf 135802505339063) (lf 9371900858127027437632) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023647) (lf 639588118269378572) (lf 2023647) (lf 2023647)) (node (lf 1024123) (lf 9002803832771928522790) (lf 1024123) (lf 1024123))) (node (node (lf 123708011454623) (lf 7084369463003828371480) (lf 123708011454623) (lf 123708011454623)) (node (lf 8389140533) (lf 950360686377500692) (lf 8389140533) (lf 8389140533)) (node (lf 16980353229) (lf 90169483231246) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 8560172052492199690288) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 104465953177656) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 139648580960286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 14966587500) (lf 8523341855) (lf 8523341855)) (node (lf 123709958062240) (lf 104463134605326) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 3020201997) (lf 116562057658446) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874309) (lf 14966784056) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1098969579281874982) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 15033720928) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089971177395601554) (lf 1135019264605519912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412305) (lf 6494001586253917896712) (lf 53331750412305) (lf 53331750412305)) (node (lf 134705544077493) (lf 6789167521225479897124) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462601) (lf 136349106503696) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 116007604420616) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 738667311950757900) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544365527102) (lf 11140726822) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 12751339582) (lf 4630683653)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 122606553235492) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 6272631656766815633428) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 878285499884830736) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288686607) (lf 864777994169024542) (lf 3288686607) (lf 3288686607)) (node (lf 972888033719779464) (lf 15570985064) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523735147) (lf 882802294725836848) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 7852171285) (lf 9150449850652492824628) (lf 7852171285) (lf 7852171285)) (node (lf 134705007206597) (lf 8560081958509419560968) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783987) (lf 97867541135396) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822190145161560200) (lf 9150512881256066826256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288719513) (lf 116007872856076) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007643) (lf 801717706734059532) (lf 1007643) (lf 1007643)) (node (lf 3547567) (lf 828755797172748330) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 1004407181917274154) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7010564470111323176980) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301739535) (lf 878296495538143256) (lf 5301739535) (lf 5301739535)) (node (lf 7449403407) (lf 9297978755151535980574) (lf 7449403407) (lf 7449403407)) (node (lf 44535388872717) (lf 76974940848136) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 1098979474886524984) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 1008911880586788928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 7527172407557188288576) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 882780301003620360) (lf 581655) (lf 581655)) (node (lf 136905775554745) (lf 134151425392676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 105014166282383) (lf 7379409281792660979736) (lf 105014166282383) (lf 105014166282383)) (node (lf 1007667) (lf 1044951121556996110) (lf 1007667) (lf 1007667)) (node (lf 1810525) (lf 720657313769357326) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 8781451916583824146480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 950360688390766642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 828752502127525924) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 13087637548) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 9371954882630858309662) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465414) (lf 828750301493657608) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434676557187076642734132) (lf 15570567272) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671546503) (lf 7084234350616960499728) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322675) (lf 950337595827666952) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 666609717912698892) (lf 2023575) (lf 2023575)) (node (lf 16980599019) (lf 8560090982201348735014) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454609) (lf 7822320290746845429784) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 1071972719723921428) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 91268994875406) (lf 1040479) (lf 1040479)) (node (lf 3359023) (lf 127555160834096) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 12348686392) (lf 1597579)) (node (lf 810742502000967812) (lf 12885426216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 1004393987374891044) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9530343438) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 139651802185806) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877828) (lf 1071979319612260414) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 828755800662409258) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 16644333688) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 7527082324569524437036) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750363153) (lf 747672310303211528) (lf 53331750363153) (lf 53331750363153)) (node (lf 9150688575524852891828) (lf 765702103854563364) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 101715094446217) (lf 9150296708473952649232) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 14966390792) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564270233) (lf 6567806579146423091212) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 6789194546121779052586) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 134153170223166) (lf 11074084997)) (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691323553) (lf 14966620196) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726437) (lf 738671709997269012) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 107212047712272) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485351) (lf 1116979577059868702) (lf 7449485351) (lf 7449485351)) (node (lf 1044953874296242312) (lf 1826924) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943823) (lf 1071953479075741744) (lf 16040943823) (lf 16040943823))) (node (node (lf 46730922074131) (lf 100066497314856) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 7379562420672666271798) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117540287063797563540) (lf 97865662087176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 9002839860469435924516) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 98966247473176) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184565) (lf 14161117196) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810635) (lf 101164465455116) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 855777394937020458) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 112162400469046) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 14161362986) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9002839851673342902292) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 900827138058944536) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567661928462) (lf 7600923336363444011038) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59928551661581) (lf 639585919246123016) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846348531) (lf 1071961175657136190) (lf 16846348531) (lf 16846348531))) (node (node (lf 954862087049461892) (lf 918844288233209928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 9371846814931498893376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827033) (lf 1044909887589253128) (lf 1827033) (lf 1827033)) (node (lf 1121531563521933528) (lf 8781415882289246978086) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843104910) (lf 864774695634141208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11585104751532353863706) (lf 1098994317085540366) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 6241820749) (lf 792721504877281294) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 828759095707631664) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251173) (lf 113263120072776) (lf 3020251173) (lf 3020251173)) (node (lf 13893181639) (lf 116010422992946) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 90170691780644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 13087719478) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995944592) (lf 1116992771199516712) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644899552838074382) (lf 87970057912328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576213) (lf 6272640672762163413028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 9371630615761105649680) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 122606285029384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 765699906978791436) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 828753596270444582) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079184) (lf 10603528222) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8523358271) (lf 122606687879206) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 93468018163726) (lf 2089183) (lf 2089183)) (node (lf 3162419) (lf 134152230699056) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 855781792983531570) (lf 1106053)) (node (lf 417827) (lf 109961766567966) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 122607493185586) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 8781451897892126474254) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379382255801213173892) (lf 3178869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 139651399532616) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 950367285863284792) (lf 15503777927) (lf 15503777927)) (node (lf 15638257865) (lf 801732003874881574) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398537) (lf 13691543628) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617462112403) (lf 1116998268757737512) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 6567779555349635563528) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028021) (lf 747687703466000420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252196339615170568) (lf 100065222246416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558581) (lf 950357387037261832) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 10738565132) (lf 8120901705) (lf 8120901705)) (node (lf 139105000128732) (lf 7231979452087373643814) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 12348915768) (lf 1409359877)) (node (lf 1368103) (lf 15033172008) (lf 1368103) (lf 1368103)) (node (lf 105565935550622) (lf 1004403882979688484) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925351) (lf 765699907515662356) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96768634470564) (lf 136354475212896) (lf 96768634470564) (lf 96768634470564)) (node (lf 128106595147973) (lf 1098994320709419076) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 93469226663978) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 720655664502898824) (lf 16913031292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 9297969755648862617644) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 7231889363602151653384) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 7231916400593078714404) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428072601) (lf 1134986279256391696) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953443865) (lf 950350790235832332) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 9002776796880513089548) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 96768432144426) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 15570108496) (lf 11074183301)) (node (lf 57728185999399) (lf 105565196386356) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624206496) (lf 1044957720237375526) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693605) (lf 765693307761541140) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 918841536031588368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2886000655) (lf 7527082316872943042590) (lf 2886000655) (lf 2886000655)) (node (lf 13893214411) (lf 5239505895649074839560) (lf 13893214411) (lf 13893214411)) (node (lf 16040927409) (lf 1044932980823097394) (lf 16040927409) (lf 16040927409))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 9371846809433940754486) (lf 134702591025301) (lf 134702591025301)) (node (lf 974937) (lf 101164197019656) (lf 974937) (lf 974937)) (node (lf 13872496543863466164312) (lf 1044925280483409956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399830) (lf 113259898847256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1116994424628740248) (lf 1004396184921784334) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1728715) (lf 76973062357004) (lf 1728715) (lf 1728715)) (node (lf 3440913) (lf 11409162282) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 138550679928886) (lf 129204227498123) (lf 129204227498123)) (node (lf 117111478853765) (lf 950367285326413872) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 9932996628) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 10940039198) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288702993) (lf 9371846796239801221150) (lf 3288702993) (lf 3288702993)) (node (lf 120960038027460) (lf 9002677715489687502856) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867093) (lf 107762877825092) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691241495) (lf 1144030866671910996) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669491) (lf 8265096213702441074752) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 6051171644292049518604) (lf 2023635) (lf 2023635)) (node (lf 1121530463204868280) (lf 792724799251415078) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 123705863954585) (lf 6641602569237720039448) (lf 123705863954585) (lf 123705863954585)) (node (lf 1024053) (lf 950349691261059092) (lf 1024053) (lf 1024053)) (node (lf 16980386013) (lf 6125057700878335901710) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 8781505959779352690736) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 134152364916786) (lf 1597573)) (node (lf 1466531) (lf 123155906297886) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 14161281104) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764448) (lf 855761999895183374) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 900803498022609028) (lf 3252619) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288702989) (lf 136353133035596) (lf 3288702989) (lf 3288702989)) (node (lf 40136939708425) (lf 1071972722139840568) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 1044926383753330726) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389090457605734408) (lf 14228414548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089971177462849698) (lf 1008916274136809512) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 44535523155985) (lf 8560027915313891016712) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461525) (lf 91270471270436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094462613) (lf 113259361976336) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 1004407179635572744) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368585) (lf 6567779557548658819084) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 107763280150566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 9002893917958615629886) (lf 2483134469)) (node (lf 126456052375714) (lf 98967589650476) (lf 126456052375714) (lf 126456052375714)) (node (lf 1144019871287656606) (lf 1044951123033391140) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 1044923084413141012) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634421388) (lf 139654620758136) (lf 96768634421388) (lf 96768634421388)) (node (lf 119310502109321) (lf 127558314983528) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824868412175078228012) (lf 801737501433020464) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 792721505079361672) (lf 878307491057238046) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 31339638464533) (lf 7527136372163099492404) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 93467615510536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114800375) (lf 7010564478907416199204) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576596) (lf 9298023783451228373008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719541) (lf 950360685840629772) (lf 106115288719541) (lf 106115288719541)) (node (lf 679963) (lf 792710507479302156) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 97867943788586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 15570141288) (lf 1006706695)) (node (lf 57727649128485) (lf 116560312827956) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 14161330214) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 9002803822876323872788) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 7449436175) (lf 7084369466302363254814) (lf 7449436175) (lf 7449436175)) (node (lf 13893197963) (lf 7231754255613330292744) (lf 13893197963) (lf 13893197963)) (node (lf 1949872) (lf 1044936279357980728) (lf 1949872) (lf 1949872))) (node (node (lf 117108257235077) (lf 954863187500105782) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319124) (lf 9371900852629469298742) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679959) (lf 104462731952136) (lf 679959) (lf 679959)) (node (lf 13872496543862660726840) (lf 127554355527716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357615255) (lf 138548666662936) (lf 88521357615255) (lf 88521357615255)) (node (lf 516139) (lf 950363984509779982) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1098955282677858316) (lf 1663131) (lf 1663131)) (node (lf 3293461) (lf 134151828045866) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 113262583201856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7822338331541218279556) (lf 1098994319367241776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 765702107344224292) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 11543085091) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605713) (lf 9298086841542593069086) (lf 35737416605713) (lf 35737416605713)) (node (lf 990904631520952460) (lf 765699906710355976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329169461) (lf 1310800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282175639) (lf 83572547584016) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 9298276011418640646208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 639588120148426764) (lf 1826967) (lf 1826967)) (node (lf 1040507) (lf 96768163708966) (lf 1040507) (lf 1040507))) (node (node (lf 106113677861009) (lf 9150404799263056248856) (lf 106113677861009) (lf 106113677861009)) (node (lf 8389140525) (lf 950367283447365652) (lf 8389140525) (lf 8389140525)) (node (lf 1135030266232471756) (lf 7231871352502177021966) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162407) (lf 882802291236175920) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8560172056890246201400) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 11543085096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 1310803) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 882783597659455502) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 7315234853) (lf 123159127523406) (lf 7315234853) (lf 7315234853)) (node (lf 44535120437257) (lf 104459175329854) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 11141382182) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417992841) (lf 15033172035) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 1135030259721961512) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 6567788562548890320904) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298276040563618513108) (lf 7010528450110397169700) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88520954912905) (lf 138548129792016) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136297) (lf 1071972718918615048) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 90169349013516) (lf 16711950553) (lf 16711950553)) (node (lf 14093884494345342271550) (lf 127554489745446) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 127556100358206) (lf 4630814725)) (node (lf 26940786663461) (lf 112161729380396) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 1071972720797663268) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 6493992585651732906004) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 10939924496) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485355) (lf 900806791724859422) (lf 7449485355) (lf 7449485355)) (node (lf 1044945627757707400) (lf 15571083368) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735143) (lf 96767761317936) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 9298023803242437673012) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 96766150443016) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 7010591500505180471332) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 122604942622732) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 97865930522636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 8781478934883053535274) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 139650057355316) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412161093) (lf 1044957720505810986) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 8560090972305744085012) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301854223) (lf 878300893584719896) (lf 5301854223) (lf 5301854223)) (node (lf 7449600015) (lf 9371765731446508404766) (lf 7449600015) (lf 7449600015)) (node (lf 59929625501773) (lf 720654014831771656) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577896691) (lf 12349341752) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 1008913531800387648) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 7600959383852160712768) (lf 31339772796967) (lf 31339772796967)) (node (lf 974871) (lf 107761266884616) (lf 974871) (lf 974871)) (node (lf 136905641238745) (lf 6494019617145101828134) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014031999119) (lf 7600770210677578252312) (lf 105014031999119) (lf 105014031999119)) (node (lf 352283) (lf 1044957718626762766) (lf 352283) (lf 352283)) (node (lf 6510321749) (lf 738678309348737038) (lf 6510321749) (lf 6510321749)) (node (lf 3473689) (lf 97868346441776) (lf 3473689) (lf 3473689)))) (node (node (node (lf 84122371432583) (lf 3342697) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288703019) (lf 138551351017536) (lf 3288703019) (lf 3288703019)) (node (lf 1630279) (lf 950367285460631602) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 855774099891798052) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 12080930868) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460909) (lf 864790088797028392) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 882793497022201864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028083) (lf 1310828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 7379382255796850196496) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 1004380791356112904) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002143725928598) (lf 81373255860236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 8781451911086266007590) (lf 17114816755) (lf 17114816755))) (node (node (lf 864779649745617040) (lf 9150485864056349065240) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362592311) (lf 1098994317488193556) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 7231889366900686536718) (lf 778271) (lf 778271)) (node (lf 3457327) (lf 1098975073887158320) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1044936275868319800) (lf 1335443)) (node (lf 1026919682631049378) (lf 13422362664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691372703) (lf 1004396186398179364) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 130851414065166) (lf 1925349) (lf 1925349))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135164195684672269221896) (lf 14161526846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 855777398426681386) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 16643981379) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557187621) (lf 7600869300864496861228) (lf 3557187621) (lf 3557187621)) (node (lf 696403) (lf 8560036922513145774088) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 93469494558756) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119307280490633) (lf 900799095143464976) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023605) (lf 1004380791624548364) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711884953) (lf 7010528436916257636364) (lf 16711884953) (lf 16711884953)) (node (lf 1148555360443678942) (lf 7010555475006696325162) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 1098986069003206724) (lf 13221568645)) (node (lf 31339370061863) (lf 136350985551916) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115288670369) (lf 1004399485067329574) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 878296495001272336) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259855) (lf 1134993975837786142) (lf 4228259855) (lf 4228259855)) (node (lf 1663051) (lf 1099009165123027054) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1098975076840013872) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074117) (lf 105564055535656) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702322573477) (lf 7822284278442500816950) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406036) (lf 828737103596027912) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372063017957968363702) (lf 101166076067876) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86871821664394) (lf 100065759117336) (lf 86871821664394) (lf 86871821664394)) (node (lf 136901614280857) (lf 950340894765252622) (lf 136901614280857) (lf 136901614280857)) (node (lf 2056413) (lf 855760902262603788) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 8781505956480817807402) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 113261912113206) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 117111747322053) (lf 14966669354) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 101165002326036) (lf 7047274567) (lf 7047274567))) (node (node (lf 113809185431687) (lf 927848735823216664) (lf 113809185431687) (lf 113809185431687)) (node (lf 11142328850567259275278) (lf 7822284265248361283614) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100344827939109294114947140) (lf 78074452492296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 1098982773421408318) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 954873085252239432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855654) (lf 7822338327135587500096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 127552476479496) (lf 1777863) (lf 1777863)) (node (lf 1121531563521933496) (lf 93469628776486) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843072142) (lf 918817891967893528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 532533) (lf 9530138638) (lf 532533) (lf 532533)) (node (lf 8389369941) (lf 855771899660582926) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 9002839867066505691184) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 116561655005256) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 1071972721737187378) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004648) (lf 1098968479770247204) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44533509398543) (lf 12886237248) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 1144014369366392872) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 10738532360) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576181) (lf 6494001601647080685604) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 86871082516496) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 950349690455752712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 792721504743063564) (lf 5973385241) (lf 5973385241)) (node (lf 8389566573) (lf 8560118003799113007142) (lf 8389566573) (lf 8389566573))) (node (node (lf 8265006124671624741008) (lf 94568603549726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592311) (lf 122606956314666) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 7010555459613533536270) (lf 1826975) (lf 1826975)) (node (lf 3227955) (lf 8560118010396182773810) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p39369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459488a81bb004546863b591a10c0546e62c0851d0c0946de2f5853ea2ef205440c88a910ce1f744329177038d43e629090f8a36b451c0b18869038e1f9e40e87e6a367179430751b188321e4a8d7c5d10f0d46b61998f34a3571f841b091a9912e20128d3c861234b225c3ea51a38e621cb431d51a1836a452a8cfc815103222a443387dd10ca071c2d48606a23f447c453519d8d8614028cdc5fd0846076c2e887a0a2cf17c40dc860510ba22a40b1841122cd45a68b487dca33316142f881b92302071a8cbc7790eee18ea8cac5250eee1b8a8c9c5f10a2e18128c8c0e10a05463e29085e90a7d4636290853ea317117c29d518982ce450a8c3c5210a7546164338864a30704dc1865181a0de06128bfc1632285023e69b808d811a001c047517d8bce1e1a898c68b226145ee1c88436a2f317dc06881caa2ef152430351758df61c2c31d51718e5e17f437b87030ee245c28b9c5f70822071a8b8c79f22df1aec35f863aa2db167c0d7516b87160d8289cc5f5227145a6454885ca2cf1f740e351658bfe107c8b1c17703b544e6303885d11521f744539138a2c3167c897515f837a03640ec47d38afe147c3e9480b903a202a8aec86510ce206289dc59b0d221d92423d13b108d456e3b590592296456642e91579152229a8aac6910da5454e2f68788a2a317d439584030f25453e42e9058a29b06241958182a29717d4395841b0f25452634886d0a28f161430351378bf244da8a2c47d0975228645188a0a28717dc1fd81b9038d4506423882b914620aa89ac59f078244d2424c897109144fe28f85790a6244f68439058a277228c45547d38a62061442388a30fa544e60e385570f2544de2cb9128a26b07940b581aea267199c3cf51318e5e17f4342863b0ef21aec3cf512f82de06ba896c6f70e0618ea3f2c8670fc944ae3998760a253179c30851278aea1d82892c74b22472194433889aa2431f7488fc8a9102944760b7873b06f9446e2fe872f0f4142be2fc90aea2331c3488bc5910ec144560de81daa22717a422f853ca2230eac2c58188a21f133c83f510d813642c2885c6770cea15da884c73b0f4143de87886db004218ea119c20b0cee08ca846c20b211a0dc42bb867721ed4236105822f078a1cc484651078c66189c02c8230a20b0104065510391361f6643387d8a203026c061509b8ca614e4390480f8c9e426c34940cd8146174a064c0c9001203323f4c80f0fd143ee10790faa1ff194c38c50fd8cda43323d9c55f0ac21eca408c883102143ee09b8341216d43e62f1853ea1ef019411850f5814209b222ec44d09ba1172879c00701cd43c6107833b0db60c42412c85b104943be09b90ed80820552875c29f013609a2874c4e50ba5439e34b86aea1cb19a431d426f853e09ba871c4810045116e226852b08b5438610786270c5e08d40098314a1bf083c0088019046a18a418a50dd8d2a1aa286dc09301ee02b286cc58f0aed08ce0328232a11b19dc2bb4767809242323afc75f0ac21d9a86bc5ed0f0d435645488908f531ea4002480f911e203a869c6a10ba54346447887c9113222444f8870913b163c29f47fd913a1ff23edc1890f6b1ed43ed50cf8ca21b4a25ec5cd09d905163798145097a223243cc6950cba21ae354878d8c3621e444e886a8f0b1e142df878c88eb113c23a488b9106222a866c05f0461432e116822f0022189c13850b580260572440c20921691ebe3d788808fdf22743f750c98412012c32b8222a18f114403084ff0ce21222862c2090caa1b6c112800b062113c610490c50442187430f84f0a18b001c00482310c4e09b23e7c44f0096195c23847ad889e012c32b8472897b1eb43e74003840e091c1ab84bd00060c12278c231002209b2275c4f10b7a13aa861c4cb09d921fe43f87c190b61f02860c7bf111e208285fc2090096195c11050bd90fa42ee44787e88067191c0198216a1731a8c052826ea16f1b6c18950b58caa1b6c189800b044942ce1638cdca1631a7c13650af8bc6163430750ad8f8a42ae45487dc81df15643f0889710a503b6076801101dd42a636d833f0e39276e1d483930756276a4f6c397075a27b2853c0a50ba5429636d864d0e2d428e392874f105f10dc44a8897102d1ece2fc879f0b9a14023d8c89911361ec43d9882f0fb2128c2aa8186a1432214417509f8bf2131c28150818bf6420284ec09b053e030a84dc4ad094e15da84cc3150c5e09c284bc6df041e0dd418a50958d4209b2849d06303c242460de8022a11f11fc2408234897b198411544b7897a157c25b508d889e14e4329847493af03444eb469d8d3a1a6c2e9508b8b3a06c24ebc0d513ad42262ce81b2a10f217c842c8a3108d138626084e090831ecc42050838b2a17e483f85bd0c1915462ab85510f25420623e8506a0ff11f42fc8502a0fb17e42f2860ca0f7131c2734abd87822af283cc6e1062541de68a8d31048e34d283ac69f04e141ce2fb858b02c60eac0e59071831241be3ee88a90fa141b639d842ca0d70ee4834c59f0365419e2fb81b90ede0724832c793036b1f9443388b0835706d42b181aaa0c705c40dd81e0a0c30f8451e505f86020d8282ec58b07321d2a82dc4010c0541662f885790bae181a301c167038d02762c286028133026404e85d2a0af04dc18842158406085282ac0410189) (ReplayFast.packedGroup 6 0x82c11a4269841a09a2307c5f90c1d08c61058230845f082c117422d841608b22a1c5210a8514f6290853c8a8314842a0446f889e11ba238c44f08e1140e2fd85028c2b17e430a448988a21222138c20d04e109ae106826a84db083413645058bf61412280c5fb0a01141e2fd85068a1317ec28447a78bfa1e9a3cfc5fd0f3d1e8e2fe87a28627083c1894315841e0c52188c20f06210c36107830c861f083c1875057841e415a835c16f20d5077e2ff81de83b317fc0ec41db8bfe076a0eec5ff03b91e862fe87a08f4b17f43d252f18b2a46ca977c7712235480e2109202a32b1cd48ca50fd841643f285cc20d217113c614e84f0a5db165483e50638bfe418a975c16903594ba601f8084a5cf19ec3af52e58ec21d7c919872d23854b8e2cd86910ec54b863bc87770d7e44c48ba875e83c317fc0f052df861218ea96ec47f0aed4b6e0e285b309ed4b660b2809d8b0a17c40c491a701394b5e2c292d320b14b5626384eca5a71f6c434519982c64662968c59b259f1a443ae52cda3ca1d2a965c03901094b260b283628a771484387853aa2671ce489952c78e1e1bf48b752c58ee24422931c14124c54b0e3348692a58317ec23e8576a57f10648e652bd901a1f7a95dc1af036605248f6515f8bfe457a95cc06908aa12d2255c4ab0aed4ade2958c6ea56b19ec25951b38bf246ca868c5f90b361852410d0d1104120ae23c84e1093e20ac41a51478e5e0efc432c7610eca1bec89847d58be2451c432886110ce225c44d87d524c14ace8f7874ca563036406e8022a4c3162c1d680710cfa4982303c5f10c0d4abe04181ad0ae612ea956c3970e4e1d2a90ec16324394aae20991cca553131c953c5e509cd48061d8815124014a962fb8163038d4a8e288925ca37b08248de52a18e0e1d8294fc07120e14a7688f8436a53704ec8c65299827606ba94bc5490fb94a563ba87730c7546be2e091ae905b225c4165293a34e0602948c58903114a3e3b89152a51b179c3095261a4c20622945c16b03c6020c0d6528987fe10da943c5e723c14a1637f871122dd4a0e3a78891114f22a42fa88a70f254a062fc91288fff223c3ff527f9152229c93d527d8e661c1c1d98760a4f71dbc8d85139a27249e62a4854720c949de39983b90ec9484e2fa876f0e4a1d3c90988908c2717e40f586128f8f01bc3e352758bfa1b0c3cf87a30e76109a939c5830ede105489c51918bfe11f48c85271872e49be393874ea4db0bac1148e848a7f164c29f51098bfe1094884526b8bfe1b0c070879f0ae2141a934c4c10a1a160c2f8867d08ae11e424e84f724cf20e441452118ede17d49085265817a008a297c51f0a5d498e37687d28c1b17e430651f78bee47da3eec5f7086e205440b88a9112e1f7444a81c724c3155c3a748058fc2225c4029222a4bf0ea421b47c7a46a043441688970f8d497623c84a2a4b720e43e251b78b2246da92cc2090699495e3978760a49b115c24e51d58e0a4752913c34d249a0d3a903c4090e4a0ea42fb81630b16489c90351b58bee46d229fc7130a7d42c610690b0a4ab058c0c25253810604b2928c06b0311180e2fb841b0c05493e12e8d12a49b011c110524b835606b40b783c4a3a717dc8e9519d88fa4672924c59d010604bc0968097019601140209247896a49162b981ac903b39440cc8fe08f9720743e549e7874e0e6c4f35243a34a1f1a41cc8a91071062e01c80c28303062c2a48180a4831064911523f8bce18462fc81e70c2148f63ae9195226148ee4008814a473469440b51b78a4246da91bc5490a8e0d8a8c5c5212315444e2909112a46b19f42c3806f08f2144c25151278ac6449a919c7310d0a1d7229dc4650a75227629085eb0e262272918c2e9080e10da917c7070f0946de38291b6a45b205421b453f8a4217ac29f522982d617fc0f181d9036606bc06c9228a0ef3da412e9076a4570bac7b25229828e47b2910c3a92441489e454881511221f4421b874f04b60622912c81b086d488e1148362a4430ba421b521f915e1fde44287f6a43b1db43929216a437148429f5219808a04a290bc41520cb17d4832437b8b160dea90ad1ef0e95484e45488a72423104c3c9520f8ae615c41be520d8dca1e12905c4c70ba5482637e863aa24b160c82c86ed224947362f885db0ed64732903c7dd114e071c2da879286f70614881874a86f30de42ba837aa40b058c3e95065a0ca071a901c73b23b548060b791ff8b2606ba8edc5fd23b547f620f83b5088947ee1d78444a3f3147c3738530a3ef071c890d121086d47d62fc86118b3218428b1c5c10b72458a8f9c083211147c62fc8612a3df421444951ed80fa01dc01151eb85f6112a8f4c3b5036606bc01d91ba901b228c40651e78a3e115c29648019152200286ad0d5100147968ab8890909f22a44278558a3c71cd439c863aa29716d48a551e18bf2165430651df863e39d240dc81d10354776457883f910a20fa8edc7710f4147660368188a3af1c4c8eac5eb0f0d46862fb841b2341474e20b8602a0bf1c9c1c6905ea3a30eec22551cf8be21c9c3b7840f239b1e4c8ac8606a397102c77051c987923b5a29fc1510a7d471e04c8022a38b1dac8a551c38d1646fc31d51c18aaa060a8d8c5f50e5646c28dfc7750f0546f6328821ea37717fc20f91bb00aa077a8ddc5ff083e)) (q (ReplayFast.packedGroup 6 0x3942a0aca2f0dde2902a04c79f0f421acc1fa940909f5504e0de80e303b1504641c84f6a81f12242bb531982ce4c62a06c0d310a5502e29691ef0e8d4fce1c293f2a813210c3f381c8a80f01540755405904e226a9dfd3bf0389500e329846ca803226c9ffd1850c0d4ff636c87189bc3034c6f053fb812e030a9fcc38d0e954fde42a874aa7eb15c425d53f380d206ca9f8c16f03654fbe23e8500a7db461430453eb8e5a1b8a9f4c5610aea06b29f3c04508dd4f962ba81aea7c7173c27653e1808a194c23953df81a607229eec47924e94cce2eb85790a2e115c99953db81be008a9ecc05f04694f5e33e9270a7ab035427b5395a72a1e2a9e9c72f0ec921963978864a7a345a430253cf8ee24f36397879ea79708a413053c98e564cb29e3c65708e93a367758e8d047a39e29e2c57503654f0e41f8862a78305ac0d953bf8aaa13da9dec40d03724be29ddc5b303894ee622a852ea76f165430a53b588aa1b948c3537d8b1e17ac889845f26f94ece21281daa7630e943a553af8b9a1e2a9d6c0d310d94eae90a8530a753105495253a7808a11c29b6d36d115d4e9627a91dd0f214e8e8d2935ea743025c063539f8aea076a9cec47901a64d7c9cdc82d0945470625284a30a5647029ccc5df02821bbc29853978aaa06229cac5cd09dd4e4e39d84250f4d4c660dc9318a723021c9c7c01302a94e3641f87e2a71705043e951cfa52a174a0c1c53103061b942aa91cea713155c3a55387807e00e427553858b9a13b49c1c4e727030114239537f8bce18329bec4e709d6132c02080c2a6f320e48ab9378a6f71cdc18486e2a6f313d49bbc5b10f214dd62da8792a6e742ac8ab914ba296180a9b8c63b26df133435e850090af215c438536d907e13e29b5d34920814da63b587250f214d9e068841d039606d43c953658c521c5a9b1c4a522834504296532582e64c929b0c0a121614d7e3f0883d21b94d769a6910320b94d6e8f1879ea6b31dbc9abc7250f254d5635c8796a5371b9494d526f873249ba9a9c47d0a0548ce91992950f0d4d4622b933ca69f132c274534d82ca0e640c4534b8e4a4732429c47909ed19fe33f885310e14d2601f846ea27f05e489f53478fca072a9a2d29522a54d0e2cb860ca68342ac42e8606a67f1dac3c0533d8bae1b9c82c9087a10e14b299dd1590c0d4ce68ee84f4a66f137c41b884aa66b13ec8ee8794a66714bc842885f0c094cc60b88022a65f1c94996c76b0f254cae21481dea6531614305532780d2127a992c30702714c8e3298470a64347bc296531f898e140298ec47909f51c862f391f08e371c84310871aa637165c30a53198ede1034832448f8e4e15fc28f86e70bbe41744488893109e4214247852ca62f130427b53158b6613da989c0cf03894c460b88138a61f19cc11a530d8a861f3c1a9530b87aa16da30dc7710f4511ee23d861aa6131cec3d044938926213a983c58f23194bfe97f8746a60b178c2c6860ca6071b9c82e52e7a5ce0622980c04b0cae0892973d1a525cd4bfe2a9849ca5cf218430552dba1564b6642e860aa58f1b0c95dc7710f3d4abe963879ea4eb130427a5273a30e46340a98470a4d701242385241898e140a90ec7050ebd473e97384a2a2e7058c8b947b98c9e11b2002c0050f7d1ea63998762827b009c09e80730f521ee28e1c47d0965451e2c89146a3770e5496c51b9807600fc29e519f82f245de02d8576a2cf11a48c351478bc6183289fc173004543de34291c2a1bb17cc96d50cb8b264aea84cc59f228d1f1e28987c6a12f49ac93a509382ee46ea833c5f1233d27b62f891768f6316243d848a98bfe424a451c59d255d227e0dc921c912f06e493948958e564902447c58522cd22162eb913e9107160c8e7487b841e43da43bc20f213121be00c909690db105483348678be246e242dc20d2195216631e90dc84df0834137445d8c8a1172101c3a913d900ce1018032839317dc0e4460b8be2182a182c207060911662268458842f080c10b44f78be613da298c51f0a6114b628f852c8c1317c430447938bea1e4a0e6c5f7039907162fb81c4839717dc0e547958bea1e523c8c5f50f211e662fa879889fb17cc27e44fb8be613ea27ac5f309e913e62f984f8904f219c4134005911e0012429c89f10a51ea644f87a8903f227c40f4857913e21ea41bc885106d1f2644287c88fe722143f94559912e156242ac897112921464518850906b228c41a45b7915216da3fac8a90fe9204e409887688f7216c23d47bb90b61eea3e6c8830f99186e437861a90a721b430d45b790ae16da428c8590b6d15664298558904f21542ac47ab90a2156223dc82708f500163d58004a5fb1c9490bc76f0372485a97dc6610457081411552f982ce071e2fb81c6a5ef1614302c5f10c09462e2c785e923154bd60b581da8f2f17d43cb505d8e4e417282dc5f720b514ee2f5853aa26717f489952778b3e49da945c59d251544562ff9114a5e707d48f85161877245828c1c20f230544a62fe9128a1eb083487a50cd84164332886c20d221942a632a90a8a16f083c85b4881867e2202862c33f2189423e105908ea12b083484a5079841e41e283ac20d20e90896104822484470824111446d889e11b2239c44f08e51b8e29286e28273149c09c421f8412087a110c20904410876104821c846b) (q (ReplayFast.packedGroup 6 0x27d2a65c16502c6280aa64c7270e4a29a2a63d39f0c1e53162b0856323354e7e2e085bf08464e7ca61c4230f4148563739214a98317948f852b38afa4acc298504588ae1b9c8225215a42a14b282fc16720bd2cae0a08b2aa97f1f94404541581ae50540e64e23863e388a82fc40d20bd52f62ef87d2a303059c8c092f8a977102c1328fc09e23374c7fe828b1ea936366c6828904fa0a546cd4d8da97636341418f10a97709dc1478d8a9f4b36c41418fa4a973011c112c65504492d4e205841316a548162eb9204a96f058c8c092a4a96b012423a409d80da0272a59c5a70c0d52c633586690aed52be2eb8530a93b195438e51ad8c9a1e123f4c7e907e5403e80783232359403e8078f54a937526ca4e547da8fa1812a4dc323293552b62ff85fd08614eae2eb93aaa93b527476554ab8dda17749d54cc5997a1dfc6624e1381a2384aa54c6e9294f1dac9668792969f1c943938b4ea94b1d2c891d1230c09528e0698cd6a9431b7c82b549f801209b2595c5df1655527618f8e7ea9370ccc73954998b52169c832500f863e403a405c80b1165525e2be86e70bbe4eaaa4ac16506f5524e207905ea92341748f2927aa91f4b3493d4cd79aca335c0808ddca91b1a441de913b0ebe15c438584bb29174e642595489875a51aaa43c7a10f461cd48b794858e221e12a41c50d111d4e1694385e7270a454aa40c67d1abd50fe0b3943ea8ff0edc399913aa8fb229c42e547ba2d25162a3cc3ad00d606020afc5ed09cd05660af800b02b151de2118442a8eb1b9c3a5547390ba455c90854718b361a442594b2b82ca1bbc59552e18e5e1e8497087a4a8df1c94a36c0d110d951ae2099014a85b165c895c3b7225550ae2f3944ca84b102c80a541b8086030a9b1c06b021927a60508022830728cc0c181f503da260c4ff89bb147615fc4f49287146a45e451f93631462480c52187250afe147c0b185f70ede4ea40dc84150fbe1f843f28559116211dc23c879914721acc28084bf098e21442ee8a36a6c74a1c51a806d02c64d343e890ab287d45e62f3934293d327fc4c18a4113d228fc9b18a31113e290c210873b0f421e942df86b30d86478451c8a3508220344289847922f250569c684faa6c715fc4ff898302c64ef43f091a524a2285a4f4ca410bbe15fc2cb907d146e27a451883b70e6644ec3b08765146a1b9433d806d08ae14649b149e99482177c2bf851f02c627a4a0a8a2f02822cae1c587d293d3165c0b188f511e20ef44328a430ed6106c39585f7287e1f843f28559116211dc3cc86b30d7228e428088838b7a18320c1ca33165628ec51e88832406290c0c18a3f0e4a416442e915713d14e061d2912493d3480c9088a428307220c51e8a3b0bae26ec4f483b70e6644ec51a938128361474036886710be2184842882d234a48bc517814103054e064419203148626ec51d8a3d0ede0edc399913b146a17c42eb851f13d207040dc93a903f21f7c85582fb10a2217425f94590a2e28dc2f686d309ce13b43459380910728f451d85d7137627a45188165284a28fca16941b13fe220c521877108461e8c3618a390a2a50ac50b542d946227a451d8a3d038207e407982fb285a1dc49de90ab10ba51648a98a370a1a28e436186cea84b28c40b288f511e251ac521872b081e48bca128a2ea8d745c43c25251875a4942a2dc09b04d9511e82c9429a6e62172a12c14107160c040c28361283320043e8517982c645e29ccc03f08e9498622985d2965727a451989bb147628f4520942524c2290c82c886110aa2cac51f86e70e4a1d2c1d68a16965726ec51e905910be42149cc8a2f075e21748558733227628d4a0c8b2b283627fc036841f011a5182a0cd3a9137549865208a3b08421cec3d29419147e1b9c99e845520b20f9c4308a2f10aa469450b83af24c20eb42218a3528521b1c03484b6a833108439d87a50d8628e447a88f10f421ddc8b78a4114760edca2d9131146a1d7c288870b28325162a12ca41147a28ec4dd89e91462519451f94471462175c397946b283627fc21187a50d8628e428a9424a8d71db439785f10bae147c47a88f103724ef43ef90ab210a214442e9399097e516451783bd2276219451a855f0a22515c51c53b18dd24ec2a34c6550e2d519ea1c8606a8cb4c0c8919058a8c701bc08654618826353aa2fc2eb1a6d517620e9178a8b71cbc1db913aa8b3175c30254578d861402a2ad0ab10ba219aa28d4510311514e8b49058a8a351143e8544f8e4a21b2a26c7710f11512e0b1876b0e4a4d9aa24c76b0e564d9aa23ca43257f1cac95f5445a1564ef2a21c73324ae10843b287a10f4a1c2c3339196a3631dac8d85441876e1e843d292570eca1de43bb86670c9a18eaa1fc41722f150f68cb879ea8774164a1cc40d0372217485592f8a86f06e4a1ac4110391452e40491a90fca22b48a55433837210543b79138a863010c112542f8e4a1d2aa16ca3b229e455c855941b1462452c521542b80d60eb404e5429a0b2218442a874b0aae4b5a9ddc0d3277613e2a13d27b1485509650b806b237628c2a11c0d30389508642e90ab22e706e48b9541f8842465c3d053a983724ea2a0ec4171461506e4c18b2b83d227fa4f5c24d1fc127a64f589e90b0a2caa4f5c57f0af227aaa0cc85f145e42149cc541780d646ea728cff10a56) (ReplayFast.packedGroup 6 0x250e01f864f096211c249ec2a10086032a45fc22908323dea43dc72523c909fe90192ef0ee2476c3d187350e722c8c49e89a9002e188c00e80210c62003c3c487850bd6179c2f6952904fe110c17b80cb044209b418a8f5884ff188c38e800f0c62007443d8f75077641d47d486c7087e0bdc17d80cb04fe250c50b8945163e22fa7d4c433088e3c8415381829eb309fc47a4f2f8cfa285a687cf2f1e723c241228d0e9e5f3cbc11c82511a3d3cbe6a0823b1efd3c4e46988d111be237445a80d30f8d3c062f585ed08e924f610682090c4a083c59191db0e6a1dc43d192ef127a1e243c286c70bd63c841538fb10e3934ee0ce8154927b2c8c106820f0412082c49e8d3b1e263cbc1628f00927b480c49e840b041e2c8c8044d3b9a760834105820f047a3d6269dc20d041e082c69d4d158ca61e12682cd05049e090c12d8d009a0b341412a823d1a2926a63b887a323b61cd44d48fa90da536d67ff90049a0b36d468250059e560a546d94fff8512448a7ddd0f301893ea68d6916e9eeb19541a2871c9eb7002c06249a99eb649a4a4e89a89a773ea47ba82c52009345e69d8255047a345a69dcf75047634ea72bce731d0e08f476349a98ee2476c2b09543235a2c8c2b887a325de480c8a986c305ee0bec50b87890f0a179c38886530caa12cc4d48f312a3a3eec19883291eb208f411d8e571ffe34ec0ce81589eb33dcc1e78f58a93b5274934555186a604dc18a549d84e62c8c3b887a324061e143888655293a3cc4a8e827ea93b0becaa85269a3b61cd43b88f1da2de1e8a6cacd9505060a5478e4d959b4a09f46ca47e98fd2085a7ddcf2f079e3c4a6d0c2851b413d6e8ed8739240608ba6dfc0090032055a591d49d0ee2480c8ed87a3164636fc3c287111f7649a41e88f5aa4d31ce41174dbf879a36fc8ed87710f4652743c48b230f0a1c447dd85ed0e6a367c7f292690196006c8b75269a3b61cd43b887a3001a45ba7f2c01d001e032a7ddc20d0d3e49a41364dbfa93a1dc43c48b230bd636fc3d18fb11e620f443638fba9f6310cc22384430776060a6dfd49d16461dc43d192030f121e142f68f311fca03246cf8a3106ae0f447d88345142e08f478b4d9f9b3e3ef41418dbe9b3f0a1414d8d9e9fcb0bec7f25557832e02127f2d49d1646110c2198771088e0eec3c487850bd60d140c18f259e4a0a241488f429e4b3c9414b8fe49eb70f347ad5555879a3f02a4ecb23293a1e141a28443053a0f34a68c3d11f8152763b887a305ee0a9c157869f29a149a600e91e29647476c39a92ef289a17ac59186251d1b1c743c24b23a89a17b42f385eb2aaa476c39a85710ac21dc43d192ef0d86527417b82fb0d8e285c3c2871d0ca612ccaae89a8963f146c74649a9964226a45918b25163a2c7c58d80d524d15276a2685eb2aae55548ed873525de5274aae8a2ea93b0a9ca4e8784aabb0c049018a30aab71f2c434555983ca076aaabd1db0e6a1dc43d195572ab151ee2bc947aaab33cc483a801d01361e148b78655055d555e3b887a305ee3cc2940c1f3250135f632a821e9af335f413e8d78aaab1dc43d182731e62476c39c9203045e5554180840b04ca3d6c1148a18aaab0f94522555380860872aa8d28f0191448e6cb82931ea13f4e6c38ef7050e3ab21edc3db1d593e6e891874e9e631a7c1354db584923bfa6c7ca530602299213fcf9b1b1e0a0413f8db49b1f3cc41438d8e9f373eac78982991b393c867cd8f211fa609d47984f2184f60a047904f9b9f563e6c1468f12aa9f01040ae554d8ce64f62aa5c6690e7d55262c18606aa8f49fc30355458ee217ac3c455438bd61c3c3c1554189f254fe2d28604aa7b1e8c3d28739232d54ee2ec8604a32717648c945ab8b561562a9cc0e501c6008aa9bc0452a6b025c06255338dca462aa98c09b018954be2c2851d00da182c8d3934caa5b011c2a14acd959a1c9c562552b808e012c29e5529846a1ce433987a6a933059c3938583083649fca4c8606a4ff49fc42e5429a852181aa4ac58328cd4a6e42a91a52535444e2c7918b22261b9409d9494aa4f163c8a255258bb61812a91d445112154863f1883f0fc217dc06984790ab216ac27b551f8b16061294dc58b20ba4a6c0c254958e4e5252a8dd1872a364632a8ec30f0dc21b7c3d0551b80920552a8cc76b23cb1d2c8f28790aa2f4a549fe5515a21608d20bac57302ea140ca89c4cf0045544628385050ae6173c0f0550f8b1e444aa86c43b1d81542e136869f0d9d542615a82c31d51541e02080450a794ce635c847909824ce43cc52b1a9ca4ac2a82d2950f114ac69589091a9ca077c0ee81752121540e35c903aaa03478c3d254ff812e03aa04ec51d013953f636186d0a9f7161430354f990261fb2a7bc76f28f953d675783d11d3153ce2e684e6a9e3028483a54ef89ce173486b54eda8a64be2a75c48501be140a563cac70a1a2b22a74c62f0e394eae39293aa9c4753a41908e22a9d338ac1988e72a92749ec4059492a9cf1cac8e654e5837605c40ed531183764c42a71c30f0dc21b6c3c354e1881a059c82f94df837220243f281cc9cab102c72a54dd8e3a1954a6a54db80720312a6cc50d29af130427c54d5854e534e15794d1813609c2a67d05f297e4ef2a5ec141297940f6373903ca66305d499854cd88ae398a4fac57d0b0e)))) (q (q (ReplayFast.packedGroup 6 0x2ff25dbc5fb0bfe2eda5d4c2d30bf617fc5d48bb797a203b408d8c0c975310e4ac84b9f98aa2f34ac842d385a60b4461342d385a2310c1798a3305a610e45cf8cc1059e317a5cfc6c7142e2ea45cf82c718a6091c62b4ba9983a567c5c54b9f98a20b5e2fd85fd05ad0b4e17982d10bf617f462a82d318560b3c1638c9d188a0b5e33982310d8a001cae342d384220bcc6218a330bf617f416782c7193a311433986c70d8a285c88395c3075e2e2a168ccbd05a62edcae082f305360a5c16842d3976e570417985fb0bfe028487a80f12b12187c003822117490b461688bc3173e13c48868bc505a62f6a168c2d705a230e48868ba8987330e42788c4a976f2edc65055c185e617f42ff8ac38822104c5614ad78bfa17fc205841315ad3216134826b0012571a5dbc5fd0bfe306c21e842c974b32145d28297176d56262fd85ff2b112fee60a829717f5316613e829718b1311e352863a970b170c2dc878b068a311a5c0cb81170956b6313826c988f311cae04c8b886e447c3cb4c4785220a2461a4c43886617f42ff842d2b5930c600680ca984f317c1428cbc983b309c60e8c310472311a60ec24704a63072613cc43191608f461355c78c3e0882ae0c5c30b7231b43c582972b8156ee04d8268ab731944adac0430441564e08d80ecab0b19b4117557f8cda0da41174c41988231caabac1b9254955c63288c94993717e42b785ff0aba55fa64ac03d0441321614a8c84971756e46138b8b04aa322a642c29b186931a62958aa297270ecc2174b8197022e4c1268c309703093c5c04c5b94c2103c5524c41992a096465b4b8598422e1412a8c68987f2b7c22b8ad897ff034c5e04b8f8daa04c418247fb8cda0d7602c82348613102c20983f916890bce1798bff06120d74117822d18b619b402c94ad187d0d761ae8b8f066e0c245ff82f30bfa17fc3fd8c41188a090c15e82b119363274ac28c5498830ae41e68c4098b70b04ae19570971f0bccaba8bfe8ff756d4217430985e62ffc18483af2ae90c263fd8c5b06ba086c1048bff05e617f42ff842d0ada15bc1be8ae50612321412c825719362e3c8838c6498b7316c3fdc3b10ff5316e2b6856f2b220e023fdd5bb18350d765ff82e105e61fec1ae9593046e316a0ffc11d03fd564e1798bff18a20d761ae822f045a19b402c959318622e0612d8b80ab27093c126959286bb0b841ae83af06d22b94615824f049a57225ffcbff2b22571aae4cc9b15722e3aae3cbff2b8b3284572c5fd0bfe2b92ae1c673045d57061a28c2097ff0bdc6394bd7828e4c925e6c43d17fd2dde5e68bc304a609445eb8ab916ed56062b6856f2b0156fe02f822c987f2e3c12d8c9a97072e0c61f8b85047630825c1cb83046e09045c04b839706093460e55bd8d2a1aaaaddc5f90bfe07eaadcd5b904ba094461855b99726094c5c055b780760222632c66d2b510d761ae95bb2b72319411c82512b6d56ee1ae8c21184e08fc12b8c1d15722e02adcc237049609346218ab9171556de1ae8c3f15722e12accc0590461564e117822d0cda01645c9558b80b208b2abacc9504ae096411f8b9d196e314455cc059102319b411847fb854e5614aba87fb102230741278c469023090c11b8c308ff73084634823d187d0fce2e185b90f110bceacc9593157210cc13983f310221fec1798c7287e756642198273062e17f42fc85ff144e27f41f995af14592ae62fd85ff01e62ae4ac54c5b983a0af461c4ac183f20bd42214ab395662b0420b8afe957317ec2ff8ab8978f56dc5e382d718b556de16682cb17b556d621d8c1aa6331cac98c5599943a5644acc8ca0ab672c8c3ca55b190ba4c2e1e9930aab5f176ca1955ad87f23282ad5c5f90bfe07f2ad4c231002e18eaad3c5d72865569606b81c8a2730fec3b785db2271568e216837cab43068c0fd4ae587f210442098ae4ab3f0164acec6730461566e2fd85ff023203b2115c051045556662fe85ff080e1014560559781e603b25d4d57517512ae606880d51571565607980c4ab27563465082f72b2317f42ff842cab1f0164011558d882617f420885ff15812ace20784151565562e0768be2ab1304540765587876206caabac5fb0bfa1a7caba55858bf617f434f95838cce1b12ac0c3af070155fe0d881faaafb182430585a50a8a13daabdc7650ec21a148ba5579867a06c24a2c3b30e1a2512a2cc57928b155de3958579239955d633986c4aae719cc86655718bf617fc15982bf18b62f6c050805f01e10d761ae8c8b18ca093c613435f8b3e1d921aec35d18d2094c610435d84960964618421586be155c1ae402980520852ab7c06500be140aab6d0bd0d5555ae2cc81f123654b6e069851525b60722ab4c6b90f29559e23c851109ed55962cc81f3035d558e36d8310aac300e40889534aabf38cc740832f1dad55762c885eb0e0a461aa94c6c109061402a69c5e9098e527623484e6a39f17b48e753798962193c01f8472928b167c0a8918f128a1502934c5810a22181204fc135013e008a8f2c5812a49448e2c0860a90f318f443c50f385f21b32802c58108f2144435c860b26f221727ffc5450aaa18148b481c69f6305dc20f81e903bd3ea6393867d0e993d669e184f4964722bc458883f230a13d42a28604963f164c03e814f035926a6a69826a928b1ccc0b787630362) (q (ReplayFast.packedGroup 6 0x1074a54562d8caa088aa54c725295158ae3738e20ac5342aca1f562787321c9c42a91a920ba0d8437282ff069d4d6e361935a85133e9c1448f1eac4b1f848d29250ac470a9c3ba89a8ac431c94af9561f8bf611f464e561d8a3211e4af454ab874a52aaa7ec67d0bba115c6d8535ba1d653f42e684cd0d1a4d6ab0dc50d09c158661fa8446ac2f035470d56158b06176437690868cf311fc33c561385ee110ab08c4210885583e209947cac1b0864157560b882a4d62b04c42108894cfe37386a7267d581e13b8eacac0b1dbc28d947ca7f31c9c9fc560388ae4102843c51708ae421c30256018caa1c62986d18d0b1e4c32affc51728f957f628d953aa9d3187ca7455fb84120d2a298c6ed0a6157e633d84baabef1764a7d5255882a53da8d3d255234e53eaafac5b5039157ce0b19216abe3101c94e932eabdf001c00480e6abdb16548a255eb81a2101489081caa1471024453854921454a5e0dc83fb252e5792af4c4c101a60714af3d38d09ed578e85591572bc557960dc83fb23ed498e2ee9262914f1c94204843723ee20542da88a6abc71024af0d3570b6a4a92888c3fd253a345a593c3df07c60f84593500787f6058caba906f22212d16393872516892cde59b86e90dce2cca59bcb370dda2daa6fccdeb04fa37e27d5cfab1f7a0f448034fab879e0f347d555df88a2148c2bb5321a642143453e55dd816a02ec01152eb8b26052497553218a16145c54b4db18afa4c826b9cdb10a5635caaedc61f0c4e1a4aaecc16902713c9e79382971fdd4f962b093e4abaf05b403355d58caa1e0aae9cd4f206e09547a255d1841e082c1bf4c5982de31640d952458abe4912ae7d0291cbe14ac80c4c558902019a615c08318aa30aaae6c4bb096a572e3278474ab9316741e281aeab833f1c1e8900aab53147c2ee8850ab43243c4888022ab3723f447d8022ab1b161c2f084570dce45068a0849cab0f05bcac347498e92151c3a85589a2ae345aac0c79723ba535a990d3210ea155960b6807b035955662ca860eaaaf178422b9214a957162c0a094aaaa33157c30745ad8b5a4d5aa89c60f0abe158c28194c78b9e0762a5ec20b2b5131961058c649f530e5c7d454b98e4a54629d5c583275551ee37794bca4a3162c928535d8b164d729a8c58126a1326e2c58c9aa8e300ecaab533d8af24cf2937c58b24dd4d362c5934c98bf17f462f45398ca614e29efc76b22a14ece0b59558927b026c49e5381807a08724fac58b13e94a060508268a33b05dc9d950eb8bfa467286cc20d21d51176018845c9fbb05042c285d70a62211485592a4967b163459e4fb58b324a0278ec1ed298d394e1a494b88a77163c29d4d178ede0ff49ab4cc5876a05bcab24cc18a0e14142429512997b07cc8574ca18e721cd48cb8f1c993b148486c44f58a2211e427a454fa15617dc3b691430372153c2db4c9b8e4e0e643a64c7383c605ac0d9915f23d931b6260956698bf148c228859f0e5e15da62cc56106fd315e078812a98ab18ac3118bcd0d252286118837e8f0322ac450878098a716342f1918698a30f04397835e9897113c31a86230b2614f48c381510e3131163bd85d298870f042cf925698831dac2ed85830e4a51f261cc5d10f1130d618f8d169857113c228859d0971309e20a8c218f26307e2ab81c6983b0bd42254c15801e00745e880ca9827084414b8d94981b302c7da828d1f39302e13a82811fb92ff62fe852308a22e8e39d8ba297b710549ef4bd1889e114c0af4bcd889e11445e3c0830b3a12d25e2c45308a2515a5e0c44f08a251c25dbc59f24f92ea62cf852308a21ccc5d1c16f0aed2e7e0a08910971751ec0e34b858282394a5bbc17707012d9e383859f077e495a137c09b04dd2d86392938096b3036c2678502967b178c29e45398a7211ca581c6670d3618ea572c16703892b5e3f388b326a926b62d385b5236915ae3f388b30f290b46ac28b8083ff0b441798c43146607fc2b58c21052e31b22b5c2f3188628cc0ff856b052230d22b5c2f318860a24519455d935a2d8428c8b5885af30f41448c7283ff0bcc6218a3305a242fc16b8ad706860d1458182210c3e15742b581ff18060a4460a41ff8bf217fc0d181fe8ad717e42ff95a115c915761798c4314660b44136809b15ca16e41798c4314660b445c2855d0a7a15ac6628b6a9607157417990bf0b722b5c1a1853d188628cc16885f90bfe010c01e8ae503f60efc1d88b030ad717e42ff81fb07620efc1c28c430bfa2cf453c85d70af217fc2b58ae128522d0a59ec5f9188629ca2b5c57d0e4a15ac2ff855d20b2218442a874f0cf612e45b3949915f219f459e4b67956a19f456c4b038bfa17e42ff8b6d16ce2b7c59f949916d12b5e1798c4314660b4456b82210086011c01e8c9b15cb300c1478ba295af170c2dc86550ca21e1c6628c4116110b5e1798c4314660b4416b49ab960e2c0c3738b0885af31cc13b8c5e85a710344d542d185e60b4c16883f515ca2b5c1d7958117165704ac682d716ee0b2c62c8c1e85af0b4c16883f505e62b9456b83af2b022e2c16b8bc69717566cac68b9f219a43f430e822117152b5e2088ad6973f17ec2ff8b7d800e002407842d385a22e7c1698ba9176e564421e8b7d2b122f025becb7d05062e8a5bec2f31782302cacd8b7d142e09741228c1321fa) (ReplayFast.packedGroup 6 0x5c7c4399223257229b4538935114b2020c923c727248e0e5c50e52b9a4465c7c4398a6d10e61d0495c871b166e3bea95cc87302de0ec48f99350a4474ae443989c0a3a7059c20b9222900b059c20b880523a55c7e95c88732e2a27042c196d910c221542c188a32e3b0f9c52348a3a402054450e8a5924e24f5c33d88a314d55c6e0208156a5734ae44398a76838b210c3f381c4ae3313ac05f8a32ae2f16fcb5b54218fbe45ca95cd4212e2a5304a10971510e64ae453c91f1276e3bbc53685bf14d6142c84b8a6ea57321cc95c9557875a287295cc87328425c5439290af14da162c0b185f70bc229c43739557257229aab8ac87314e50f6e1ed8ecca84321cc53b858b28425b629a8ca7126a229aab89c40d23695c36b86889aa48f16742ed8583292e485409d8455248d5c462109632ae1f22b442a8746adc70e8cb71563f876205bc0d593e52c7d47e6997884723f15c368c296e6a0e3058c83881c4a36b176c8da570b875e112a8d3c5db234d5c262ed9705a84253eab7fc055004551d62be9474a7af161c9eb56f3a632299ab62d059154521ceb7f887293f72a8c5428457152127c6a59935690e721ccb7889fb07c627c42198741239127ee4fd83a928a70f8c515512187c6273a4fdc3e315625b3cb7983e30866514caf2912102c6033cb6280d712f627ecb4685cd212d514e1f196f4a3ef10040b391f690e70f8c554945307c65c141fd858307c65b3c18b85f72e0e1c9c0b393bd2dba5b7caf287e121561b5442a91a910ba1d3c1b190590c16181c31f82430cc21bcc2d1888b0ab221cc2488680ae0f0f8c53357058726299aae3c04301360a84ae3826c91131bcc4448680adeb0ba45155453adea514ab81c3fb085a3b82b7ac3e32dea5c061d48a2aa15b42b40865453ae020f8c1fd89cf1546514caba570187c65c0409d89cf07560fec8cc570187c60fec4e78a2b2aea401c855807110ba2a14afb950f15215bfe3c784091dc210cc0e0842cadfb08a474b487f90fe1aaab7dc5832db221a440d969190ba20048559690adf30bb408656f78c46008ab7ad6cf2de70ec476b56f18b321852897c3b1225d2f6e0dc8bdaa573165495c56ef94fe142c54a568f88ae5a3c9ee4467aa0e0312026c4672372541ca95804caddb1ecc36185bd0b7e1404b75c5710f3d4f7628593dcabc7160c204872502c6578c4d696e990ba5b6c83256e78b065b62b72c13b23f3177c8fc56e38cfa1d22b70c0bf025d54662f29519263d5b76393816706c220248c287e52db95b7eb4c8891113642ac8c296dda0b65b6e2d48606a7fb1c6c2e685bf293a4ff2b6cc5db0c0d3d662d884790a223d62b6bc5db294b160ca5253898a924e22b6ac3e314a943fe29e90ff23195a4639383932d215b4e20281c8ada33b0467f824d1d015b3e1f183df14a9428e17490a293e30e4c1d589f0ad9b0ea41788436ad2310040b39690ad970f148f956c98a1a4c5ab47d68f2d855b1e22b96c2ad7f1024b5f56a389825a8ab62c0d105da4482b61c57d0bba14b2b60c3e1142d5afe39288a70a9220bab5ec167114d4b7639e92dcad57034c26096aa95f70ea41c98afa818f0a8406356bba37206c297fc58725fd5ae63b896b7884e1e82b5ac2f92cfd5ace23e95ccad631c4437f863aa81715f4a0556af8e4a10543b7967526ae22b442a96ad865a1d1aa04c0d7281144860dc83fb224207229fbc7251a2e485c456854927ed5aae0e5938d2d454bfe296884b210a428444992fe905f20bc3a556a98a1e1382af5c2ed0726059caf556a788124cbaaf8c2ed2be15a963738780ad47143c27b540d8a321304a0650f98b1a43e2a45c55324e950162ca847d0969438e22890e2a573147c2c592b90e9611dca0253b588fa1654a4595eca573162c3a58893113642143ec852d257206223a8c855105a1d449da849cad43205c21b47b38d861ecc30655e98bee57a2b4fd16f0f3d5a7639d879eabd31304069850f2bd207142a5969b90a21f7ab4cc72707261d2ab4bc4c12b515a5639c87a6ad271074997569183960d8c15d8436abc30bb4af551aba156455caf0518182c6460497c832123555a3e41f884aad1b1b0c282568b808658b2b44c3311e79407e2e38508a02f18ac31a873f2bbd311631a863108a631126dcd01f1b72137480b5687ab3206cab42c0972d070154073568187020de439b8312acff020c09753c780964f1ab3ec06d19fd59ee0468cfeacf319f4b3a56779a2a11b2b3ac7250ede10549415243a4860432b39c3432ce3011c111566f819e4202aa8d551069959b604b80e6acd7187c310877aacd304dc189566782c64d9ab32c22d045e018c88556638b1a43e49918b3cacc308c4031837c814b0294138565f89023272b2ec209041a0a92a91d52320b9596e1909002a61b1c4c98651f98afa47e2b2cc2f70895595e2b0856306f9595636c877aaca7034c27b42d3882a0b4ab28c05501091e063b58780ac9f10849844aff8e4e1c9457f564d8c3e18bc38b564b8caa0a8cada5649875a3b5aa5cc6b92971591e1b98314ac8b0de41c081730625590e329804508e9590639d87a48f031e04997563faba247b2b1ec4c10a1a1ae45918796ac771ae406a94d688f71bac23d56398a1a54eab1bc0df0259031e04d80c6ac6b0bac70253db81b64f6ab19c2fb089158c686484b6ac5f))) (q (ReplayFast.packedGroup 6 0x29b428b953b10c22154b90d3d714392d7eb93853f2bf206ac03493e50ee2161ca99879f0d6629bc288847916be5c842514b5f8a2220a4416883910c24f745af572787622962afcc13b14da4ccc53845ad872e225440085ad112211dcafc9270ad831c9c1cb91d2acdf05a40a381aca7d3228c0298f752d5a15f49f48a7914da29cc53580830b3a561c52c81672cde224442e96c12a765c6633d850d228a29bab37c41d0e4a42ac8ab879726ae1acc35c85b514de59bc0e656c1a4e228729f4c8a300a63dd40e0853f2d8215842b88a6b010612ec25a93e90d1a52d2b60d6b902de0ec48f98a6aad5b14fc5385675ad5a1d3a942c77126264a143cf5589815204baaabc00d003e0552a99c771212d5116372942ea60f1b94983518da31a150c2c787ce994332843d04b5fa8b22d7a7bacf7500a62704b108a789eeb014c7ba8741079251127bac0531eea1d041e59445a88a3b5a7bac8a300a61cec3b887410f3e54cc7608a1d288a3dd41718a32aa670be47988a33297b3ab41428ef6a88b555c4e0543b9d0208dc74b5401826e4ffe023815ca7ef209c76b4539809214e2851c819230a448a58cc55f0a05209e21a8ec08b5b1c9440491a9104e22b42d644c39122130c44d49d9ab1221723eec16f0855168629e93232319014e2d088a30e421f7402989d916320e7c5168a27143250cc29f85d714492c663908a271632448c42e91571a2e28b258cc721080a2c6433d85870a2e28b43928665086e0b8451085ed0d9a1acc3cb88ad10aa1d2c372878b0b9a13b405f96c09633161c85196751631428e2c392831459276645187210fba014c3b890971dde289c2888a228fbb228c4ec80530e420ea433e87dd21462aaa3eec405075219f42c382e90fba5c6421b5297a7fe2062941c72523ee1d3c2d39400a3ef1c9494151338bda02fc96a49d99146014c33e848b0e821dc477a9133235a1a4a2d0c8a30e424a5c2d089d91372272c4e884090cca48c24ecc5a100a647dc51395e31459168645187210b42228c029848b0e824a5c3b8909718321dc42fe8ed707921cec3d0879f06d60da435f85771d2e431c2448de5002241d41638eac8b431d042d083cb1dae0e7c1d483ab13b1476e33994bc8b43228c3a080530916168438985eb23b54a5e1d483ab137147de0389006a3b71dc43c1405380a6418639088a293e70ba47f049f199fe3a0411d8e968ccb160c332491782ce10040e54913a2ba416244ec393073e2912026c59d029e0132332c8151032130e8ab918513e111ee39291248607083c105838280a722748ed9297114627cc1fd81b9010617dc489891714c6059c3938393277a533c8fb87df0fc22944170906110aa46a429f96e106c20d8c54f8a8d07aa0c0c28f857d0bba21442ac969909861304332805308f527ce2ce80832b0e27ca94bc89d23b6228c94b95330b06020ca2285d70bb250ec29f972b073e4fdaa1dd43b07262982a22c60728662174a228a68aa671674041816f2b0e47cc1c297270bae17649fbc3df14ae293c525953327ed5c9ea1983df14ad4a5e44e88a3252e5c9c1ef972b8b065cac2eb85d9149e291452595332dbd5cae303885d21564ef45225727810614fcb93943b070a0e4c8f98161228642ac42e905914c150ee0dc943b2e564ef48fb83e121560b8442e96e120b228eab95c3fb037229842eb89ed086e0f8417096e1146150ee52e943b15155c9e2c1859d01061764303885d2156450c0b091f3035a0d1c3c25297913a1674041816f2b0e47cc1ef83850bfa286460c8cff211a3a5c1748249252d5c6640c85a927fd476e4fc91db0752287a8edc89d11462a041fd81b90a7e29fc2eb89ed086e0ba450f489d91461c8444e5129a25215848ed57038dca43e246fc13b296d227644e89cb113a058c1d589f32bca418446f82e10756228c3a08f758ee23b5c8eb87850d9e1bfc7ba86bb29a927ce1ef8a5091bf058c97e8aaa913b22744f988df07be26f2986c39f0b061004b6f83232db9237e0e0970311464c3442e88692156206c0dc83fb0392237cb8c83a913715c661fd843705c2233406b95f7a6b6271a46fc0cf08a64d4c06b88dea61b160c82c860713921764389918b1389227644e89f2a333345423a489d8756058c44e83df200e0f848a195e500d228bc85582e12dc22174afb8a4a913b0eac0b188a307f6401c1f091432bca466403490ab05c204ec42e889d2bee416454596e114754c1e2f59306a57317ac98649f987be29224f9d2b91502416442e90ab0bae228cb8a81b907f650cc0e489f90ee2425c06b89f2ae2b416442e90ab22fd4ae654092b914fd4c4e3b890d6a573228c2f589c32bc651345435247a142218a451c873114629da911c5bf0f41228e95c92232ad65c544518873248e4c4c535448d8afa147c3a3940b1122226c4279185091a1812989d7210afa1b9c2ef97190fbe224c42f874724d229bc2639312ae4319f450e53138aae4c4c392968d14f14c4e0dc9312ae33177c842852d08aa0fa4b8c5247a572488cab5971510e6228c041859d248e2964ac3971cae3f0e143a748a3a4465c7c95c97272ad621ccb8a971d14b21c9c2c188a3143a22441cb9720ae530be41575727a40221ccb8e5725883a0722b91d27111225c8640091d2ae3f21cc53852b9a5725bc4911535188f2142c24f52b9ae2a) (q (ReplayFast.packedGroup 6 0x2174830883921b9307e85591570f2a1e5c2da8c1e8aa3102440a881920ce455c8c294b30aa15bee8ab90ab083a1544a2e56e990ba1822b6ecd6d02023802588c41d2db926964d2806d16215b7e1c78436adbb1dacab49347116215248c296d8a68f55a445880d7268d59e63e891a521562184b3c56cba78613dab57c6b90a2a5502b56c395112958560359614ad2346143f29679a9f616a495256758b0a058c20d872b285226b42d49064acbf1cac832563f8b22463ab1ec691096d469e2c291a6a7db4fb445851bb80e246eab0ac395031157ee32984e6abf31074ab455e5802e007422880e70a05568e345875ea62b20e485580d3039607242aa9314ab0f058c0e5553f877a110a16dc0d105da0b6a298c5830a61522e286948aa8cf1764a33515da2ba182aa34d0ab1661130e2c184c2a35726b40b185830e4a46acb7453e98d1a4fa2063c043018d4c3607a8d4e88034c342005435880a48829f9c5d926834d0459853e98d0e18ea9dfc4ed09d6132405290c9055949862919260a773058c1d595e4a0b71b0c9734889a77222c232fd4690695168e391965e8923083cafd44018b065b7c1c984012dba1b540b39067086e5bec39385f72d22181c82c860b0b52168c82d87e110aa46a42ac874f06c6124431f865f04862222298c5d70a614eee2eb852c85df0bbc1788a16a773461430553ab8d661b42973c4c70a09482e2fd920a88d711ac29e52afa04e0a147dc52638a3a01b4973524b8efe4122902c0d32776155427d51c7882246d2598c1b91661128e03784a2a25f131c9f750cb80da0432830c7e3215620fc42e953f09ed3f760e482db0fee1f8a7a3c79f0f421acc1fa8b39039216a42d98605278613e25a0c5150bb2181442e90ab10722d026acc8392acd2d7e2d4860496af1cec21087a49683130459fc0d3277d2ce63f190ab107e2174aa04b33898e515a598c0d128692cb626390ea960b048436949558906141a49fc1b91fb9228e0a092048ea3058c252c3a524c512362f684ec80ef35647a3823b1f21014e45184a500ee16b42c38053251e291c50e875114f101de2d685871eea1294ab5805300ee12345a08b050e4e19f41cb9722891b3dd403b88a3094a16b4029853f0bee2964538893f143a059c39385d7112219f48ab848d0dca49ec9898a7880ef228c7ba84a52ad6014c0e08b2d1662255c4aa83b102de17b45998077016e15848f6928516bd2cce27684530b9e132c03b91ed033e4c92598c0531eea228c29f84a514e2175c47f8901165a16b42c385ed00ee157c2b0819f250a29e43928b3109da173c26593252c7d2cc648080b7022258fc99285cf24aa140c2888a6e965b014c4518f75094a55ac539853f14e2175c1d881ab027616b42c385ed251e29e4392841524aa1dbc288935714de22ac83d9085277116b659684a51eea1d045988b570b5a167404183c5249647cc2b98169096a118c0ae45ad9eea2d5c2ce80831146129459880530bee5ab452c857d02ce105c9478a790b5a2872598cb2d1eea1294ab58053114605bc5ab80830b3a47ccac381ad070a04ec94793ab14e501deac3912f00fa01dc0a38023165f132c05b84ec965b3dd42c988a30a7e12943a08b2d16ae020c22f84b50ae65b2a596c0531eea129445185ed02de2c7c2c98b570106117c97584b509ce132c47f90e2894b41842524b0b8ad205b48e344a5894a014c5394af7890615da3a8c3a32cf112960298a6d00a63dd43008b3f165a1d44252961514e1252e33e83a30e9d12962c18b2f1666145c2ec933308ae181409d886110aa20b457b867d093a5c7c252475180a629b43a880530bb2252c2c18a79285229624a5c5830bb2180459685170c0a252c02988a30ea221843b888550bd6160c52c93f90dca1e0a4a5c0530c022cfc523493fae4229623a8c05314da17642c180531eea180459688a30bd605bc59f893f12961d44392851724a91d462c185d90a2e18144308855161619f4b3a85530ea1252e2c185d90a2e18144308855114617ac7ba8053167225244a58af70e4a19f43a78751070a11dc23c90cb16b22cc249fc5eb0b2605bc29085fd0e762ff42bb8477127e29b43a8c5830a2e1764302875110c124fe3b885eb0cfa24fc95787828ea320b42c9875127e6128a596c053165a29ca5b6c1b503992cb65968b6d16ad4eae5388a79148e1bb49d54b6d80a629b459f8f75010616740298a7916da291a9e2c5d92c792db639285d90b064954b8c96ae96af014c5354b2d80a629cc0298f75165a020c5354b2d965a014c5364b2d967e228c2c187711eea014c3a08b2d06aa0f140d593c50f3e1acc3618b570b3a47cc2b984bb096a1a343b380491e021e0a596c0530e822cb445187710e761e7ca9986b327d217642c18b6ca7d3014c5374b578bb22d5c5b6c0d70a1a535c9e18604965b2cb457c83c507463b5a5afc3072b452cfe0298a7316be4fa40298a6d1eea228c29f848b167e01f423780530a2e176477184570b0e2db43929254967f014c59f8a6c968b19f43b791f6967f161c02985170bb2181443088552e42161c2ec85170c0a218442a8f75114614fc0298b3f266604ec0d5838507622d143a7867d15f12cfe59f83b12bf206aa5afc05316be29ca9e2c56127895c7e03485532e3e06aab93cec707a23a925afd3e90b0e3dd4451805316be) (ReplayFast.packedGroup 6 0x5774b5a4ad18bae17645454acd95ca1304b4d42d183de020c17a859d035a0b4405d8047055d0b465688acd0c3e07bc041859d05a206b48f983bb15a6057256ac3e714a52b4e00c82f504e258c41534ad18d1a2b360f791f30776088c17a82a703de47cc1dd808305ea16740d682d102ba00645634acb87ce293a563d0750d9d2af616881ef01060bd4b70859d0c4a003400f8475158e0eec55e815d03592af6041859d15792b1e041859d21122af62b984b485a30bd435182d095771c9c40246a3841a082415342d198560b422d1c8fd081a23a2168c1ef01064bac17a96e10b3a5e5405d80b52bba438c35181512eba0b442f58bc70ece0a9c3c5877504e10b4604181ef05ea4bacbca95dd2c6e05b48f983b5070a1a8c0a880bb016a438c85796e10b3a0b442d18abb157a298c5548a51144e1ba41149253096a017c3b38f92957b2af42ec8583158e299c52f8a4501ae130437486052dae21742a99410958f1764041859d0e4e12ec33d8abf8b063e6a55eca911496297437487272dad2aee2d182d1010607bc17a92eb2f2a5774b1b859d0d46054405d80b521c605b48f983b5070a42bcb70812d0976033c33d8abb0b062af4393874f1122200455f850d2d82288255fd6c114452af652f850d14b92aeea708a628b470b4404181ef05ea4bacbca95dd2c6e16743518151017602d4871816d23e65d741da90af0a425b8455e85a3025a12d402f8767157e2b445658af3157608a43748f6d1e1a09346914abf958e0f9c577850d15d5168e041816d23e60e14351859d24a612ec25a805f0cf61d9c2d18acd15aa2afc1148f66959b160c2ed860510c221543a787490dd22b322d1cad115962bcc55d86e904523e4a168c59d010607bc97597952bba1a8c0a880bb016a438cbae82f52dc207bc0b691f3076a1484041859d157a0b442d19665045e19b45c08a288b4705b48f983850152020c2ce8c55019e037c25a90af08aa28a45748b830b462b4a574cb4916a22d342868e791d6e093467c4ad382ce105c8e98803101220d43f281cd0b522a64553961b151d2af62ff80dd2cca575a168c1ef02da47cc1da85210106167455e8ad315d208a457882d12cc92bc662a80df215e2bb4578850d1ecf3474783824d1ecd5e560f796b4aebb4324111865109715d6e0f78c1ca9c353845284619aeb65d72115c7ef0ffa08ac30c8304af0f47f42118a4514325e1cbc5579383ca05ac397919aaf23167c1e0809f836606bc02a803b013d5bde10496f7044540de7f48f8d0486090411b90371a9e3d14bc7c03d2f1b1944111578b8452102c7c657898a4e14840ae578780be08b48fec1e523f95e1636d830eaa8705ac8af81d9025a06ec8f64ae583722b92904c2ed25111e0e2f5954324121e0ab38c3492ce15e0e31e866109361a02bc0c1a301095dfe0508270aefb0154043977b801203aabbcc06f0a32356abbbc1eb276d486e2c9921aa00307cc0c14c1198223ccc194900098230c6418f8f3c981f303c60885d2aeeb0e2411483011ee127664ec97738b06182aba5c83922ae5d2abb8c39d28f55dbe2c583ab0e955c0e09d9702a3f7107c8fd544188421cec2c89440aedb08a416e55a38e621cb431d912d2b455dae36193cea917455c41c86b929161e42bb4c5010a0a12140735767a1625d960088230aec7167c3b040ad805a02b2bb0c3452c595d7e7918f3904863c0abaece711cea096473d575baeb6093c1258eceaeb73ae41298eb0a2fb1dc48be57598e560d8ababc6a104d55d560b581e521115d4e41c90ab167d5d462ec851b0c115d3e29085250e3d432e28e90caae9b1cec3d3574b89f613e42a99376a95f0384a5781eb0b7a170428197498ae60762ba3c3b523e55cb62d781cc99171ae420382ed1915481615e8436838b1454902885d2e5a0712ba2c1cb039215542ab85b30b6a13f48ee8798ae87126422c5741861a0c3c0098629046938ee72e83331c755cfe1e0835eae7b0f042cf816f20d645843999277225643ec55c837ea4531accb474c73877e48a40dd8c72a00f0fec0dc8583200e4a949dc90ab020e4b62b9dd3bd22d25b9a32fc65f069d424e0f2816f076a42240409092ae73310c62887a10f4a1b6c3268b02acc30de431487372cc15b4e0dc96d2ae6b05bc3999734ae6f1a4493b573587725742ab2d17126251a3e3478689232d49e60dc876f24f2182a5afc1cb039215245af5205907242ac902546385e2518a59cc7e3167220fc2a284fa838b182430585a50389544e28a938da62a21749c651678e1216448b354af83d6544a7d4c5871f514eee2bc94aea1c315e49dd46a38b3a5592052c6a30149437e1b990df21c209c294dc399253547062c491c0a91b166ca46448f82ca123a889c399222554862899520a673142c99c417582e205d2a21c3bd2885507e39d941e9057142c415514d80da4532b95c5810a3a034cb95573389921a92b7dc5912df55cc619f86db0e3d5cbe42e95f5883a57d2b7dc7052255597e0768e1a984f06e48ab90ab0ede309ab29c1672cbd57d685595f52df54e3606985152e32182c2d485a50a8a07249c69652838b15240e255f581a257d2b96c5a90c11071606981c509f15cae23c9060ae471a2c3b15721a6f200fc23986530ec55c7e28e9122ae331454304931510b952ce23f84b2a1bb14740368d5aa0cf))))) (q (q (q (ReplayFast.packedGroup 6 0x3dca752c01d004206fc9304ea38c9a1c5c31486929d433ea48f796c69d3b146ca0b4531828214c274dcd7d0f093a66b12945c9d0707b44ff4e6f80d606e48384e279afa54b410e488d83d24672431c58500d60bac28a80d5021a1f143e4883910c65502445c57f2f9d221e0dc9180904b01b49218cf88ffb01b467c82ed01aa490a3f7c14114751bcebb480ec8de3140c362445b8c9e4e9a182c593230d00061328000800709247444001b04e09cc73786f30916222c75080011d3a3f4c02182911d32116c10e83431c4d0006c138e6f0de6122c4458ea10c8a60a475582731fa6010cadc8291065a1dfc110821d1d4a3a6430e874508b6389c19e8e9b0daa1bc4443888d0fde1ff441280031d063a8c22c800100560c14677835506b93a8e4458ea109a63a8a22dd5b91d4a00d422d582984e6195411080431fa5222ec138e6f0deb09cc85f422b826208aa379d8271cde09cc3798ea52b723f4a379d82919de609c7378273217e3a8424c86f3008e394c10e8eab06863a743bf825d0f0a2c4a379d82919de609c7378273217e3a8424c802b305a389c7e9845ba17e3a8432280432c96087475583170a56116c411888b0efe1bd437987450daa3a7419b8e9ab05360a4c16c2911d3160a6c138e6f04e600f47e9811f305160ae00880c2b0533964061582785023ab23dec0750f7a204c34058259cde0a1473e5823852e09f475349b189aa040c4d8582185060a54737581f938a02ac4b7581d932a02ac547581b9df63bd43a28ed6864f09cc064414582621b541938144b0330bc4b6f5817a17e1502c0ac2ed105d4a6e0b2929aaf9f0fec0dc97ce983f102460f58138b2a220c9f75811a1fa1d7ac07c58f011960361d59110aa5b012ca96580ba33a17449c95809a66215dac03c3b50e760e02ac4d58909c1601623c851309f54cd635c9334b0071dbc3ca58018d724dd69ba9458a47b1cbc91e555baab6518abffc72b26ed5ff628a89d8aff7160c39285b10b4a51f2bfcc2ed072619963328436a147428c21b57f78afa529e3738725294d5fd63bf8c6eafe71dcc9bd5377a4d21ae442e883922ae4ddc27a4f7583f63dd2a39d4732a915fc62f1858d0e1a314cbe59272afdf477493a57ed83ea42babf5c2f52fd307a422057e78b221c34bf2c3bd24ad58fe386963eafc7004406257e18a26214abefc6b90f315f762f585d2afb7167c1df81b098e7167c63957d983e25bc2bebc3bb18395f560689724afa716ec2bb53d19662146c9e857d1880e4f12be7c39d028252dab50d1a52d415f3638d9028a36b06e48da57cb8c9e1d72be4c59b258156ce2ec850d2b655f1e20994a8a6ab104c9aa53958bda4e52be2c59b097559c632a9670ae87083c10583789e0f28ac209827f14590846320974280ef0844783824900ed0846108825500ed5f0e3928796af8315c42af83bf0ec95efe7ca82d51c355a5611795c32d295ef62f4845f09cd5db6175976caf7705a40a3916caf73317c4ad5293a526181abdbc0592b6d07363938167081a161c06981b92a420732bdacd7f01ea33c25d1d0c101612da62fe8ba2966f05b48bb4b35966e2dbc5b486ef16692c2e0b48b0aaf67048408a81d8af6303847d857af8d8e579abd6c1bd03b15e9e1a497a6ad131c94b87960a9c7738ec19a96889e5b0ccc79657ab86463042bd4c4210e76447483c87a0af4f112c0d582f719295e9635e93eeae7f5cfc3268c42a18f167c397816b0bfe079c8fa85bb0b7e17042bb93cd218e0762bd1c5c725815e860f396f0ab270754ac9579f834e064c2bb579d833a00ec08c9650a0af415cb32536d8d7203549b68790af37179c3c457999072455c93a85530f215e5e1db873306f95e562c291ccaf2305bc1be575d883a4d2ab96c41d23555b5e1c491d2a82b11e4a0a56b5884607940b593b303be466c2b0809ead370ebc20f81e508894aae2c18725255558debc881deac63004c85b55b38d721304ad9534b8b064d2a2a5c7df0fc6214441f854b09f9586e2fb883d108615643f3972cabf7019411855e7a2621ddc9e655d78a4a15da8b6c3bf22d94dd6ba5885ca677160c99d8d168aa320542a889ed22ae151c9ba508982da01ec844553782ca0e640c25279a4f2309c42e53858bce1e243c293850b9a57eaa70c5e32372598aa08c0b90182008a9a7c72f0f49311e29185250b8e172462351d9a3b238b41968e30a3b30cac19a8ed4a1cf193c239508d84e609a282bc36f2119400e14b80329f3708cc11a80630aed3e4e85e82169edb12c46914f3390e6265272cc0110012022271cce3906620ccc18f8e589c7338e419083351e6538e671c83231c7d365600880090109362e6ca829b050a362a182c6d5060908ae1ab822a9ecf54dcab084b49e1b05dcba68eb78ba2078273cc1670395348e327869299f316248ec4c558b3a438c011807b096930ae079806d2cf52f1e211827e97070384aa14b8180aa53fa5a8c1bb03b12d360f991f49693035c20281c91ffe579a026c0830b3a17a422f950f009a12d40a490e3016e4d3a579c4092bea0bb491643db87b63b82578c28121cd0c6e18d832f064a400a18dce5f0636396a0a1c13102852bbe11d824d1edd2bae5758e4106423cd2575c331063e396a1a0c34120ad2ba6009801901d52b4e4488abd90025b02168cabd03de30ac168816902da) (q (ReplayFast.packedGroup 6 0x617e39998498bfe05dcaef57b38b92170c2bb577b8b7216eca5852a38b024a8ab98c0bd00ff01fc09755499d82090c74b55438d2a191c35490bd005130e62e08c38a92f54acbc651bf8bd646fc8c3844f0c751ff60b187fca847165c3ae52eb8caa5cc2933c0f71991494ebb0875c99df33bc1e88cf2a4870574919c0072ef513de23c845709824d4493384f6a44f0eec8ffc15123fd45663b7935722b25522655d227089e55723d5c5f30f5520a665588508f57142c23c851f0bba115c3d5884f106a20a4a1152278b2248ca810c3f529cd3ece2c294e69ef30ef48f54f73a4b2489a704c6e529492ca633e91f69637285c58d8355165207a47b996fc9637285c58d8e09072a26ea704c42314860fd450b822916361cac93d88ad23520d8c0b289ba9653285c106820b041e2c961148f78963707a417d8b1b0782112a590c24b1edd2c6e17d954303d2285c7048b2524861c9c58d8bcd2516494cb3f813b01ba0104a4b8b2107ce2502590c16b22be020c01192eb07ce2c8258dc1e92a86382450b8b2524863ecc114840b16360c048104b1b9636161c9098b2908465e1c8c05021842a200444893d714693ece33e83e71635382617d816b03d2457c1348a1706aa0eec8f982291f66382451f867d14693ece1cb8a3e9c135a847d98fdb1c120adc81056a1ab0a3e127bccf7907a23d7a592c39707122c92aa1c1e914822f1c741506b87be28ba741ce830f66290451e8a4320d623c447a85ed0f1217b42e685d10ee6123427397b30da61b3c3278b02a0d705dc0b58a31137641aca47c40f30bd41ae47888f5145e41ac51f948b8732161439587850dca523a835c5750ac617b438390d70eba1dcc87b4e838f6629047418a3d11ea23c451f8a43146e41ac5178c730e0e26ec2c2948b14720384aa185730a064ebe2de93aeaa8746bc0ec506b948661dc4dd816b0b3e550c518873307724584835984530921d82aa1ca4330ee26ec0b588f111ea0d54b508a3901c2550c0ef82fb085161de2c2948b147261dc518840f30ee28c4c2fc72b30be49eac3bd7b130d70f7c519548bac7221743b7948aad43176493d88b1230a14343044e838f663a0c51e8a31148628dc2c181770e4a17643b784132b6651f451c851701c228d4aa6c1d90b9e4642741c7b3147a290c51b85d90b061c9c93d876f081e22b4a3e91a90a1a145c51c8a3501c246442e78a1703b20e5c114816106c51ece520954d251a1eca3f7c8af107e4f723d9ca412a9a1fbc0e085e70f6628cc74191f08f671ecc4c1523982ca5a823d9d23f22f228fc4dd839302ca4a1c3d98a351486100c17692388fdf1fbc518554d948261e4c358fb503ea5532c35d879148261ac079986fb0de07dac35d87930d626ec0f88982b0d729042f3860d0b2e28fcc3b986b148561de52085e70fde61da91cc437247233e2b50c06d0b120e44b508188b0ef61dc30658798e422902c3bc5612d7161be2f3986e8fdf29043f7942b148561d69628a42b0e7165c93e554da60a5532c38c2391fb55fce37f97f28fdf29042f387ef30df166430647ef8fde26eac36cb3113fd619e22b8ff08fdf29043f7986730d758844ff5867b0ce2902c34c3ad1a8d1fbe0be9869146607b420f90af23f61fbc0ac84131cc161a639081eb13060bb4c069867a2f228fac32c5cf09cd618e0bb873b23356186210873b076e1a3c3d0585f901645aa249c1650e4e49bc249934ca2d70594180916ab0bb616482c585b82a21502c2cd46910b9615e4f88a16ac7f1cacbe8514f983e453a9b9c1512c7d2c9e84c8b26a45b100c9b98391245956269db8a34aa431cac3cb4c8b8e4a322aa11d35100d256222d7c1eb26351566a9085590b5e508ac2ac5af0ab155360fb843303054e662cb91e10d2244ec2f1875f0ae24e629d1c4252c814e7642788452d8d44a6069851308f2058c9d18cf8959b06e45664e099f663f6c15882b51efe55347045073aa5608923fec58900da4e723d9c5e70f6628e49438a351306144c4dd83ab00da41cc9628a3102ca1ff2839c9bb130610cc0fb89ff2252034c1fa9072b0a70754076539989665f143299398a28315ec22b850b08f24502b31c021001e0554b3158518d22167c1af85710ebe12cc25d87050e064e62c27c72d2ec56126acc9848b09b17b483d584b82de612687d837e86831b6c1a058478b7e1a92b43c16f2d0d611639886850ec9610e0b296ac910f0e2c44351dfa3be3b0ac20c6290e7a60fe189837cb07b0becbf4539180764e4282ac09720a960ee2f585910e0a4b92c1cc1ef23d508460158210b06f1084b2086bf283d60d634686d282f7005c010817b2bbd496e210838089f701b423c80d50a26043492d84fa8d1f1cbc2cd868f0ec960ce7bf824f1ec53dc61aa822907120c04c168f70ac6707bcb1958318a223df2c17c72f2bce0d7a948c071252120ae22b882ab05b17f4ae196650b924f32c14ce6d049e3a3a7b0c2fb088d3aae1148eaa9eaf3d5c1e88f60b04f0da4ae157cf809211bab0ac1f12635221e20d872b110d1fbe3f78a2eaa831614a96c1652c2948ceaae87050bd6345491954bf82ca5ab4a5f945ca74f474c930d4bf287d490e1f38b248f4b08bcae186750f492aee0dc8aba8e7308bcae18739257546060ef81dd0aea1744a614f73845e56fc116862b000e4242755c3010816) (ReplayFast.packedGroup 6 0x3c22880170b2a2e2a737c52308a216745e68b691cde3a4e48c9287310539be45c97fd125538460f18e0b82d647ca703c393251137ee2ce8b689be705ec4904d298e2605525a4c16b202d2376480817b121a2d244828dfb124222ec48488dd1a5224aa46ec8bb0bf2620c2f3877111ba3a9488488cf1be6624a701c9271242113c31a862312221c5c8224dfb9c06620c2fc8dfa9c0724844958d1711621f941f18927251a23a4bec93a9119d37ee94698789be7113c62987132cc534a63b783fd125d2d265a4890498db0fecad24b49923234a4486890102f624842ec84c10a2231b44728b4911d131b62c0963910ba455c68b892b10724f743598c6d019e218442a800f0042007400b88e12b364f5c47648d391ae234a6c5c0d31c3534a648083e312122f444934d1d817e13aa609c5e918952e7e28584c108f24f525c5c08509692cf62c583ad1cdd2536392893b8ede160cb07493783d642ba497c725267124b659e8e5318a523862128f0c91bb17f42f38771247e3a9245dc44f08a64a9a1b9c20103bd06fe212910902ee3ada0bdc17b01e622ec007801706e6021c48681bf0a2a18c400e862b11ba09c4075823111ae34748598d2891bb243428a88dd01e6003c00b808711c2234a471c7710bfa17b475248e180de356a46bc06d120923562bc908686e722ec0bd80f3089e003c22880170b361a4404284b8858f1c348c541bf837e24620bdc2c712560dcc45d81bf121a003c010801d002e22e446b817b119e246446a891111f20ef4470959b02ca236447288e90b462e2a470c37311ae23e41de88bb037e233c486891911aa3114c3b888f11d105ee007802102f65f9c0aa48d9884660f246bc8bb119e0dcc18b80210c6a0c4c45d800f02aa05ec46c8b9f11ad236639786350c460edc2109203304a0df246bc0210c6a0c5c189800f003a005cacd83011cb505ee39785fd089e164429e85bf0f42530c210817a91ab1444468cbc11209230e23c851120c10dcec428900858f6214163890085bf2174b1c42c78f1e22ec0df890d0c6218ac20986b90d8a22e446188e306e617fc16380cf05be05dcc2f95df0b36238446e851126e90b7e35c84130c6a00843158017062a236411a872b26aa22bc3fb82df11a20f447bb42df85be234611488d2858f18c400e82710c6a008431580171f620c5446c823511a20b1c7d68f5d06020d5c46b83bd1f6d0b1e13282c7056a235417a8f6a91a338446fd892f1be610e41588e0286e718ac31886c5003a09c445d890d002e234407880d7127638446fd826511aa0bd41b948c38f1e18ac31886c5003a09c448686b90826005c46180f1127624dc4968e111bf610f41b9ce0307a20ac470383731be524b6318801d04e2035c7e68265058e0ad449682f51fce3dac1b983d11fa924ee318801d04e218ac00b8235086238447c582c71f7d24de35c88c30c6200741388ea91bc6099406b9509125a0bd475e48c38d72104c0f4893711860594c4a4937883e3b72461c1e90d7218d4010862b002e0c5411a88c3312a3b4c76483571d25230e0078021003a005c1de959b08261cac9aa88ad235245acb56893a9177620445c88c311760794bc983c1004218d44a68355062a62044868631003a18ac00b8271046a03ac36280d5125e376c1648dd8925f381c70583571be522ee0df8c45129a62044868c1311762534609892f037e6204622890d11724ef43f388b324f65c644b548bb926a22ec49b85152719304e0df9881118625344868c510d2223a49de891911725cac4824c119d5a0f447664bff9826362a4abcc111e5a0cb4608492f881a103c49b48c3b10a24340df894d3102230c5ff892f02d65ee44ab8515188a4e369f6927a97ff255c28a840d27192536c40859f037e6214486801d002e612c461894d1752617c49780e903fa2ffac4bc01d002e07940b580eb03bd612ec40984b312b003c010801d002e566ac25c3c10b3e003c315801702de1ccca3f912b011208c4c2581b0b1036214b43c90128430f04c1c51618782167c39991612d0e612c8954c4592322f6e2ed989492a7095c1228f6e91cb06e447441bfb10a24040df81f32de1236e0078021003a005cad041bf837e6214480931b116b07b447441bfb10a2434c4b81bf120244dc2f3844f2aba1df40e085f903ea3a943b48771116a623426081b90be61774ad495e90fbe4ea446548b5898206e42f988e1116a2394ad487df17b506fe46d88cf12b217e40df81c10b2e254c4b6c5bf0c1906fe00e8021038206fc0dc852312da31142ea95e9117125660fa931a92a7165c2fc872f2c9e05ea46dc9590be606e426088db28421db4ad4988112a557a60b195e8b12f6244484496d8ede1db44b658958bae623262fc16b18bd624e0078021003a005cacd95a1117224244828165072215fc67c806d08ae1f5c8509350b123165c83e588f8b2e1d82c46c44f001e008400e80172b4255744935887a2fe42ac42e9886b11710949775889a30a621e82c8918b10b0f8c49383df245e23e2c41c3e3124d6206227800f00422cf4629870d02a9577e2c887332bbd137e3bf84deb0f3179cc3c587fa4fe4162c3ec70d30b561ee2c9853cb0f31dc475254738e4a51cac2dc59330b5609638f9126b047608cc1258778c56005c3998177083e08c41c04f7983d23de2672c07119c9))) (q (ReplayFast.packedGroup 6 0x400a75ec4cd2f4935de2298d7690e71df44394ea9807a5d82752c2a32b713a4e2f49166978b2f140744e5185da0b9c5194e1782ca589a701c0d52d5d37ce2f0933e9bc715f490a494b8b0e252a6f0c58b2761376e30093209bb302fcb944d77abca03a26b6c7911a834774c024d3d8e6219b41af4d359dae3b0412b8d310ff633fa698cec11dae08fc74b4867aab6219a68fc77f02892e8e04a8ba288bb190426e845d10421ac267bc0470686087262bc5190d55312e79c82491e0511ae2f4846a979b39447fe4b8b97162f3483b825904ae347a5e6cb8b1a323d8c12d8f7e97172e2c5e68241048635025e6cb8b1a6209247ed4b8b847e091c1228d34969f2e2c5a7975f047e091c7944b8b971660cc12582531ed12e2e7818eff04b23c225a7c237047a61c25a4cd4704763cfa5a0c21f043a2ce630f949e83bb4a040ee4b239dda137477140298c8e00a20eec1dd037a09a2570cdc920920a647a54adf82ee5a024b5ca19045229124b4cae315be1b9c57049678782167c0f293c092cb1dac4b1c41d268d25862be851f0be611e49ce495f8bce61bc8f8495d8b3207da49ac06b28bd24c61c2929892271c9c0b2884e921b461c1a4853c91cb14ac6bb48e383d247aa46ec4072695235e35c84070f2d234e46b8071118922f646988bc91b707d49db48cb80023aea464d74b2dd1151e28685d90a8e154c30293c324e92306041908a85bf16049ee883905bd22d62ec84c116465e643c8885d0a8e181231ac3ff22f518ae06b86b9083a2ce4ba245ad81ae5c922d5c4191f6505ee0fa94c081d305ec49088b501d224622d1c44f08a617a427440e9889e114c07485d50bb2139c48441b79a7a0c8467440e9921a16b407481b71172145400e801701aa03ac70d41b7919e003c010801d002e06dc39187270e4a566c495920308421e8449385d1111a23948e388e8836f233c22781b7120a23b41d6858308a2168c2d5892b1276484c209850d0cf624242598bd10b1e249ca5389108b5707a4227845308a2108c9cf94c5230212d425981110cf613a455f850d1211168e46783ad001e008400e801711ca23a48b98897100a42ac495959b10ba480cb738926836f06dc4958511111e23a4211983d070a2afc33e88ec836f144423c85aa81d316b448680e9179a06dc48284790a22168c49585ab8e4a1dbc49d86b90b4a4e922d1cbcd120a160c0f7800f0042007400b85b92b361c9c2d1816b178e108c493963303be0eec1f397868b47003c010801d002e566c47485a301ae059c23c85f315ca586c3f085ab2acd16e60f783b52e21136e17d81ef23a106de45a891881d322d42dc88c90b5a007400b80e903ca136c07585ad03ca05ac4868631003a18ac00b81df04e21b1420f80d5046a2302074c8b50b7206dc4b088c902f6243400e801701d224d40698635289e25aa31ac6350c46238c609896912c61c5cb1545b9921a22e42dc88cb082223a2465c8e50b064b6c47445b9917216b40f284db0b7216b40f2890d0c6200743158017083e035411a827101d61b14460cdd91bb60b246f145b9b12e16b226dc01d002e24c20dbc8b5121a136c2ce81b7037224642c185d9112e2d04b1c88cb10ba2ff446041b7916a24642dc84db0b3a003c00e890d098216b40bd85f30042005c2c1963910be23a42ff88dd122617040db95a92b42236c6254913922624ce21193b291bb1dbc3b6892b178e249a2dcc5ad03ca23a226dc8b50b5a243400e80170b72079447280e911d2003c00e84d1018a130422788b90a1e034cba98d6d1c2e217426d890510ce24622dcc90d116a16e446e801d002e03ac28796169263108c075918091bb113c46488c50a1a580a2dcc5b9121a007400b81c101d2237445c48c1a1564ef446048dd8a1e37822dcc9110b5a05ec2dc88db8b2623a42d6817b0bfe05ac5e39017083e625a2dcc8db1896164c47485c10b724e7c48948b58b5a22d40f994c1276e23744844913a2ca2d2246ec5ad197a3ed40bd8e03120922d62d6817b121a18d431188dd116a07d49db94c125e61c8485785c10c2a1c5c2b1890903ea244c499895f12ca3c748b281db0eda259c5a783f52671244e482844f0a16115c81f86e7124d22d64678b8b001e005c04388bb11ba16b448988b5001e005c043844f0042007485789052b4222e422b806d19ed244e498895d118e07b4b3e48dd8b5a243446e81f5171622ec467890902c606e4489890491bb06e40e085ad121a53049db88dd05c20bec7898163120a2424489d61d1171237646e800f276e0704486801d002e244c0748087294622e2489c8dd0382007400b8c5691bb003c9db94c1038200747f280c50b5a0bdc007801d002e022c078812c8c730ebcb0845ad9be62374480890d0b5a3aa47498583001e18d40108639003a18ac31180172b361c9c1c983f71226244475288cf07c6444c4938909237e1764704c50d1c113a965e688ed117214548ae98189227003c010801d002e566c1fb86010a523a945e688ed1172244cc0c4ea98b3a16542c78ea5801e008400e8017119e5684acd83e331121c9c493889b1cdf4834bb745ad9cde3a4c2d6858f0c02003c010801d002e233cad085d7310e4cec474892b258a620a2d6c6010916233c1d58ea50e7661240fd88e9200e16b445c4ea58b06113c228892b07fa4ad49414b8b889e) (q (ReplayFast.packedGroup 6 0x158c3e09126924b1aa43b88663139e21e43bb830f14ce0c044928b8702b22a8c0a08e54970f4d3c3b88923124e1ddc2c8916f0e1248f25c2c0d5153524963b888790cc61ddc1878a6706022e144e78aad170e2aa4a678a130d521fac53b8b89132e24942c7952f150924963b88777061e299c43c83010cc6273c5568b850e4e05942df90ff027624943e88801081645aa5c2c9cf14ce0e2c0ac83c7170a2a8a5c4c1e908163b125c3c77114ce1fac53b88791e3a2dfea678a128d531dc443c8663139e0fd43f58a770842299c2118a1303720c041c592a50fc246a410a82291455198e3b887eb14ee21e43bb85d11266284c3318421061e299ca678aad0b3e0f047b88a2a8cc71dc42e887eb14ee24cc5098923124e21e43548aad0cc62d5c5bf46638fd61dc453b892712461aa42e88933142621e45c3866316712e1e5568b7fa99e299a354c777269e31447818b028cc71dc43f58a7703de16fc2e889331246249c43c87770e760ed47b586a9223a5ce455686630e362a8c376899714263e2c2088e1296f3154c9cd886096eb193c326918696e705dc1c1957303c12ce61da8f131ed6447409b959f035524961d2951e90f31dc452a486b801602223ffc1ef02de5d1a3f5c7712d9d1f0632687648f7f47b40d6478d8b1a43fa36ac67109111aae3b1978f1c7d1aa60b7966903320df2331c59321fd196eaab8aea8c9705ac0f381da8c93011cbc64643aae65902226c02702890b0617889968517131c9c192d4842f0cb41958884840f11bc59c846c840b191c7c986aa8067191cab68032805f0ec40d84005800a00bc10282e101520abc50b4205805e4182098ca33015b0f8c5204093995a32e43a28c8c805f02a4057802f012332a426e8cba805f02a42dd85c7015e13bc5108005851e0014120823705c202a42e385210b7600bc8a08b7f18664de42778c2d09ba0abc51b402f800a08fc8ae802f057a323a017c28f000a457419b8345015216ec2e380af09de17243c58cbb005e0af465f402f840a1dfc3218925152213746528c770cc61a5436a886a800b313c002802f0cda0244ac58093185e0964612836506d2308c1e68c288127092c1278c8906ca0da463d83cd19310246048824f049a2e42048cb7f04b630ba017c00522ba320c62e9599045e0244017836921be0d2a048c091058230da048c24d05822e5a017cc29049a2e32002cc8318ba0244017915d000a0834bb28093172e43341618b748127148c293803d2b1d013e3bf8cb2800b095c12d804f051e00b4054833f068a31d46448207026243f40578bcb000a321a027c28f005a02a40568c9119660cdc87e80af19022f74653820702620016049804f21b6113400240ad8b7617243c580a90b8e148405690fd015e13bc10b8c87191a459c3bf84dd16e5085e2908337042e31f463b877f18d1085e01682070262085c29586491a3e32ea10bc28f19462f4c3bf8093009e436c4928004815f171c29085bb09da4f1a056c2e10d9902468ae865b0cda024412b825b191232c419b834518f632cc10386d5051e32cc2e485bb0f1632b434a877f0c861aa4492878c812319b48ae85c90b7602445cb8b9104b22e241478337068a2e1c5cc82070daa2e543c5877f124a21e2048cc8318ba00f42918527041a0164011885b014219b40488bd504b22f2c19b836917920f345e740918cda457404882c3196102466418c5d0c3a00f411085230a4e083402c802310b60244139802f22ba096405682c3191d02b61aa8317066e0d1407b80ad0f7e1ffc1618c7f171e32fa017d15d1906317410683170a46149c5fa802f042e19b45f8825b16f200f402c8023014202ba10bd15d17ea56645bc825b17e243f4057c2c3177d00be290802f17ce0a2c127824d17e22de487e9379177e2fbc04980f70c96085c3f587c117e602ba8a0c237228145768bd82e101520abc8ae51c786ca570a8dfc00904e145ee6418c5d041a1a7c8bd82e10da546061398f30a2f7149429186670ca218ea5f9cbf309ba2fba8aecc831e62317264fcb4f142d320e64182b10566327c8ae8c4e805f00bc0168be699070f446415167992214ac643515d8a4a149cb235141848630ba88fcea90eca1c72872c23f06ae2be2859c1172ca1421e290852727fd41de1b4958aa0db1494290864d0eb21c727d1c0390a46149c04b96fe9b5f17a42764d9b9b5e0a6c1428d9a9b5f36bc1418fa2a0c30a2c1498c32a08b09cc7298bfea07f1f3cb389186a02f086c15650038af6479a3cec5710f3a14027edc5192c053f562de85009f7f115c52444d589aa371482084d9208526c624b89b089ab3efc82484d51ba13efe26984dd1b913ede05080e69f6714646a84fb1886e447c3ca4427884e5a742164b6b96b6115c5b54fad83aa046cac9843d03fa5bb42164f8b802600640734f7f9c9234bc0bf8fb892af5eac4ab4e3f9c760cac194832d1c7d1abe3d786ae9eef41b42134dab8e6e43926b9cd731b55216623694032f95215e37396c68cbb18f432e885910ae1a022a8c4090aa13dae1da97a89ed30fec93c4f638b064a0a7aec58924c53ce65e892849bc7177c6f14f2d8b1654da794c5dd22813a762ec8e9c9e2705bcc034f0d8b1a5382784cbd12ac93c0e397973e9dff048cbc04af18c8e2bc246ac5d911a93b8e39794229da70444b424ec98662) (ReplayFast.packedGroup 6 0x22042b19796981b1ccc893838084f7303478a827b1e750dee146827b1c790c6e18d837b1c8139d626491ce9cbb52c43494e4780760552140c26304ea0a02064c5ed0191391610983a11e7d38d62078a44865f1954a18428198160cbc72282811c99302e6058f9c851b391c722828d1c6939562088a149c9f01148734e3b85c2041c07d96dc9c633bc477384951dd938b630e93649c570d146be4e1388423c4a64cc41119312ade0368ab69bbf1cec0bb83811b73602cab981de9b5f442cacc4d8380323d6a68fc72b19cf1dac672c16726cd329665f8ca5196643ecaaf4ca5994a32fe6728319197e0ca41968e732ce23b2a672cec323be0c841918e2d2ce23b5265fcec3065638aa659ccb306660cb473a4cb39daa0ca473f4cb18b064fe2652cca323b242dc0058bca9947011cb3486210445326606881b9039245a4bb9417982f24c22629cc5314552b7ea72817703be2b7cc2090cc991f05ccb274c898e5e05cc3d04c838776023263fc0d5266931ee207957698d307940b5963725e9314e4fe8a271436314cb9d8a2898a7286c6298a27037231a41be89b9081a06e462183e714321c34a768a2498d346845164c5387c62872627c59d228930de68e80bf1bb20aac3d680a51b5d30ce36786d30d7e3db25b6c5010a061acc0678b6d0f3130be574924289d30bec09740bd8b9e170405e80e109d200fc0934c2da2e22fc2614c1b1035605ac0fe4c25a34a385c09d8f2c97eb0f7c5294acf87f2102c2088ace97e7286c1d48a6493df2e5c4ed83a7071e27ba5f8c59b0e5e4b3a5f7c5670d3a468a5eacc5324d643e25e9c59f077e4a825e7c589105a46949cb849e97970cfcb164bbf8c8a00c422c4b97972e27744ed89e0972f2e5c57c8399160d2e5e1c889db15f92e4636384ba971f2bac4a04b8d822a53fa5c4c5910aed2e1e2f492d486d70dac2bb4b738bda13a2591cb231b052cf62e685bf29392b16205841115890b0e76e82b705863a7cbbf8dde82f31ddc39d964516ae19cc118801302f260fa59cce3f2cd2255a569c399202924963bb877922de540246fc399284921e6003938e8fa7034459e47b5817e13b21bdcf3f063a3cd20c0c59116ea1c243ae4173830205cc3da837b137a1f4c522842116722d5a3e9c7b50fa628642e8837b137a24cc5298397157628023f5cad324e11f4e3da837b137a23e447b87770fd505ce3da87770fa6060447b88f902e61fae8988c5082e71ed43e981ef030226143f58a5110f205cc529888db0b25b9a43cc5d10f6a1f4c499817310c70f9c500484d87ce26f23f5c7b50b7e2d343e9c37b030226f23dac7eb0302291a331c51123750dee0b983e70cc629440b9837b05be1fac523866314a2108c9a786b30d861e34526898510c628623c6c42303d23d82354c07125ad198e3f58a470b7e198c1c286a88cc70b7c2cb88f911ee1cbc3bb91310ec90b7e0b987eb0ee20b7c0c08a4714a6294478e8a010cc6108420893050e3640f4527466383021fac52382df14a23c7450081b914a6162c0be81730ee20f1c5228399081a198c52786e72f991aa678e8a0123c25bb49798a49149a44a44c246638eee1dc42df88df0f1913be0a08a7085bf05cc3f5971d02e6060416f837bae12280216fc37b084205cc0c08a5305be1ddc3bc87710ba216fc4468177130a0784b7380cf10d21f2c277966921fe163c524806d2196147408582e101520a3cbbf82ab145d13be210873b16e62d5a1bdc1730302294c16f85db0b7e29140b2839906fa28041bd81e92dce2614430809d2536163c524437d83725c4a1bdc18114a629141cc872702ca05f416f87770ee217442df842306fa076c372856321fe04ec1bd437d8ba216fc0ed94e50ac6546a16fc1730302294c52782df0dce1614b73933d10c2115442a91a50e924e2433d818900d2126425b8a4885bf0eb450c418187ce05ce3f5877110f229dc33189cf124a2e1c55683a502e60df454284ef15520b7c0ac871b15460504376818085bf1dc449189270b9a16fcc1b8b570d661b0c54d82df293a2a42277c7710fd629dc5158b87155a0df45428663139e01c443c83a50b1616fc78e8a13037213bcbf6899701a241c2277ca2b155a2a144e7807102b21c6c55181410dda339c979808c86fb1dc43f58a7702e621e433189cf170e2ab41d285bf06fa056438d8aa302821bb40c091e1155106063b88a2b2776175c3e98e31109a155c21f87b52566393c12d818086fb1dc449287eb14ee198c4e78b870d521ddc2df858f21fe59a49828aa906fa2a449fe918a86fb1cec3b885d10b9a17648758b5715362dcc286888f142505ce492873b0d521ddcb2288790ee2198c4e78b87155a0e9449189270fd629dc2e685bf16ae19cca0f8b890e36194c326817320f2004c1184173955a0df4907856302e643fc0aa9507237213bc25c8a91150a36e433e8a2a97131dc45c38aad124a1cec3548663139e21e42df8b8d06fa158c0b9951b02b22e245514b8d8ee2248c49289270fd629dc39d86a90eee59145ab8673283e21e433189cf170e2ab41d285bf2cd22e2455185430cae38ea5c4c3a502821bb472e4b87924a1cec35487710cc6273c49189270fd629dc43c8777269e0edca2098612c8a05645518a850ce60504a0f8b872f2e41e4009800b1456022c1d08ce48f830edc3e0912a970f)))) (q (q (ReplayFast.packedGroup 6 0x196c7fa823d04aa3dbc2a18d368cb70bec127824d046e357c2a18f968c570bec7a78f2b04b6090c6898f0f0a87016498786d0843f09ec0a9821f05020bec6c687fb0c56196c1e38a1723ae1dc45618eed03d210ec2a14ac3942e562c17d96d103d210ec56195d28ff70bec64f95c30da1196e590921c8c5710cc0c18a171d023bd41278ec08a872b0c15c8fe888f7114c31542c59fae0f447d3421f9d365214110800704f608b417d81531d3652141108047007a42fc219821f142e2e2c1a28e9f0306552477a421f85f6087a0a9c2c52b720bec0a9821f85020dea0a9c2fb058a1fec10491ad0866060c32d88f508f6087c2a191ad2572054c11045438bd63a6c67b90bf068a150a3fdd5712b7204ba162c28104f60bec7468d8d142e3c843fd828105f609ec21d82c496430ef43198caa858b561415c8fa71ede0b147f442b985723e341598f5e85730ac415c8fc08ff70a0417d8e8d1b1a09ec50b824b9e4a092c3fd8b211fc208dc7c24b2184722c82792cf3f1e56095c11f8d130ff63c3a746c28105f63a34225811d0512285c4f5c24b1e7e3cac12b8d12849727ac6a3824b1a6d27ae12889ea9e4719b43fd93d902593c8677687fb2da13c4e22884530a0203a2746c28104f60bec3c282890d9e1d6421983c7142e1c4c0c195c31dd9392e04d90950f1130c631486850e39305617d90b90d9e44342464ac7958e1402605c50d14152b1e9b090b90a050a061408ac695eb297452d8a5f1e5229823c1d49f04410a06140820d05f610cc36786d311461a7c9b091ad221a04a4ab88db5030623d43c14ac785020bec60549418bba400a49fc413081629a2140c28105f624fc3c287590d961a7c83a94d500125d8249fc2810f0a09ec17d83c7068a0abc3a8c09b158d0a0613d82fb089607a42218785041a10c45e287510caa0a0413891e300124aec35f96b104450a0617d82808ea30bec4d482818d761b3a13dc2fb1e460a042f5827b074a588c3c443a5aeae1e22144c265051109ee17d8f23054e09ec3a882810cb617ac90187850f121c3c3ba83a50c76228e36786670da5223e58286670d9d0e9631686c50d9d09ee17d83a5050217ac79187850f121c4c38787511b36083c3198f2104f60c6447b4751982a363447a465b8bd61dcc37e87868c57114428180e8874b0ebc789843b05025bec2f58f2303d2480c17d87850f121c3c37e877513520a9c1d28d8d182a2c14367866716061a4c7b0950f18610e96153862b074918ce107865b128118ae50b8ac323b640da1d2ca170d963194561903685033c8c78982fb086640f457a8f231e2607a490182fb086609cc1d2947f076e48bc0ac87851b6a2c1437b8703182a56ec34286cf050218ac47b8fa48c571b14319847b1402295c5258a4d1bb618aa1d2caf51e2607a490182fb074a0ebca4297f308863e2c1fa8f9d01d2223c23dc2fb1f250e967898af51e4607a490182fb02b23a341d2847b0ea2418450047518dca38fc21d8f2511461bb451489cd05c610740a08e4a88f7295c55786ed15490e96568920308f60e1422183f50ea2295c55783a513a11d463a8915914211d464518f6b112e24fc4e6447b8ea211ec7ad5071898650ba23dc8a308f6418620e8f6a91472a84b9689c888f7228c23d89cc8ea3285452b8aaf152627443a88aa49eb72804792ca11142a26dc5b08a0c9d1b0bec8a986d30ee646b47464af59eb63c4c21d8f2303d207d490182fb08662bd4792903d83060abc15380b5158d3d6e7898f5b1f3a056479181f505f610cc36786bd29aa26a40c18a51050309ec19582809f3b3c4c17d8433075e5214bf98fa51f17003400f8157092130c600d8c309eb73c4c0fa920303d20bec7c591530da61dd4ac186ce95eb10442098af49e470bec36982fb0d9e10cc17d8f1304123c8ca4297f31eb63e947ce80e903d207d49018b0322a63e2a7d2c6d30d9e199c35e863b003a114422982710a06044c155837b03053e767898f5b1e4648bc17d83af08860fd4bf99485041207a490180e9111e3e4e8a986d316061b3a447c88f15a22a644e68a8f29062842447cad122b22a745498a150a1a223c4e84f8b93963dc654f8a97141e2aac0dc93a90ede1f7c54685f32d2d3d6e7918f358e261e126d3cfa5051e09dc6d34f239d361e1432a8f230176088a791c2fb1d363c8c15582fb1c6d3c8ebc786d29c6f04a46d2d4f10d9d366e2e6952925290dee6cd827705220a3c6d2428d9d5a3b0415a8de485030a34140837b1c6d3c4e79a8f1305f6112c79187851d525d8405d81249e273c4c17d844b04e6302c79198229e6b3d6c1398f352502608a7b5c9bd1402295c8d58a529ec30564aab87829eb70bec7898f5b183a1e147549761017604ba7adcf131e6b0bec2258f23875e3a6a789cf6105f63c4c17d8c1d07e630e43c282a7075e0edca6a94e9014a1dd478ac5212fb93c4e50b8e811d823bb412583691dad3c0e50b8ec11d2e3bb412191bd1de93bb6a1d8ec0981756ec940812a84f709ec6054783a52a1e0a753c59f308a44b4ad19762862709a413580110032189c317823106260de273ec013000e0572605cc0b1e4509d60008e7d04ea3aea73ec0011d4d09d613a8e7c9dbb03842824ed584d24a0405181d89d97131ca944e9f8bd6150a73fd073230d38f68d589bc910346f4399875f0eca) (q (ReplayFast.packedGroup 6 0x16140ee9709141a107c0bb8c33154a1cec9d1910904ea466c35986c305be07a454a83af2c26181c4c880d524b628ec42e822704ca0b9c3fa82d89867027c55189c918662a8439284132f29346620f890f12220becbd88d191ceb2a549bb8a7e9867027c55181dd13925c24506841f076e51fcc1e8a7f13221474209903484eb10841db8fa483bb272404f8aa314c209d43ec8aa11cea108c0ee89912a5e29fc5968a950a2a102c81a41dd884607a461981dd297628ea73aca61013e2a8c3ec8aa10e4e2a9462d97948fb3243c48887d9084632241de92e08fb329842c28aa518b6539a13ac9c9013e2a8c1be8a0c813f09d44c890790fb2272473a809f02d60794550903d14c228ec76a94bb04ca0b9c7d38439255e0e5c51247d9a0f22f1c55287d920e62a84209858509861e143728a25075a50ba839c41f076e48bcb098a4f07ca28ea3ecc58520f22f1c5528a6118b61cac3ec8aa10732130c906874a8fb309d44c8922f149e45ac40487d920e541e613a8991121e28340dc907921960ed49018aa5082a5f543f388b326b22a842cf8733308a1f0480750cb941a298498c909ba51e2a9283cc991141a27242c2816320f229849018aa525fa4ea455087e128fe48bc8d28a7f229a293a83cd3bd0fc24694839d52d1449396e72d919c9f370ee439997629ed72f44b9a83b91ed53ade3d090cd1d6d3e4e17c80bf03c63e6c097819d05f234740f1928b1f253e6e0b58d1d017e078c17c91f31f2741e4839494f8bfa167c3978f932d6e5ae40fe85c902e60efc92b93d3308a3e6c4a75079825e04ac9bc8d35a9e21b324a8c4c90d89253e74b8ed71a6a5eec37d83151d9a0d5c4a78951226134d60b98c53279a1b1c69a409f83ca45942e883b5083e5d0c0b581df29ca2f448fd90d7013e42dcb2b503d85ee07948e8903ca0e71eb415450619a3a40fe9bc86d29ed73a9c3ba915297fb167cb9a8bfd1ed539d689a896700760f042cf98450bfe17b45e8922f2f12057400f81bb25ca3a9c3818e74a07b17b417b87890eea1dcca6e8784a01f2f449a24ac195821112801c425124a4422781c3b30e6617b45e8927d2fe61c1c2b195d11e053e969708c889f3b038482d4f939a3a02fc17c91550da61eb49bc8e37055130ce17d8d1d017e0aac6198e369f1705cc9e64f6b8842167ca218c889ec35154bea4f5b81825832794c3ff04520e3cc0c8815103220048c292370c0d3c9668e90c91bb13c8e1958335285d3c863d68dd89e0743dc3af4e8d81a2264272dc5d12211364e05b92649a3307a4b9892b09863100c1c885851861327e2c29151072225540b288ad116246948c28189020e182a49dc9910a3a24ea627c3b702ee107c39983812f2e45940dd81df23f642dcc084c3192aa10dc2d39296982b32241d992e0971f0bb491c4b3ba7de166cbd14b258d22020c6274b2187265af258fc5490fca51724aad15107224a724a3c955128d2c1658282970536364a582cdcb052a3d32561c23d1a3125563e7890c9293107406b9334928f54ac81f962d23191c662cc81e702d606b2319c92307c623fa2e7d6d5148d150e360895480fb150c0f4807d01c252bc2e7863305c2048417c86c7237a4b9ca88850521020fd485c8bff0e3228ca319c6cf158603840948b1d03d211ec36086bd128e252450b863313d60f2c49c8b04963b010cbc64b058d7a07a40708947129228cc52083ed145d2b0e0f48123023a5e3c6da82af13cf41ac519494984e60a2485c910d0a09251e17c94d489df13bc4e0488f8a2e448a38cca1713ce10dc40c9185137628f451b8a350b0a464a2e7c54303d22c1436486d305f242c42e7871917fe41aa38cce9b260213ac26a871916760fbc58e471987d60fb452045cf94662ffc98084eb09aa29b22a1c0e10c561b042a18007111e0be485882310e32173a49cd12d0f091c669c08043024d173e2e7812717fe00fc9c384d5146d173e01c982330ad168628b89c28a87038423d85a100fa0554107854280fb038423d81e302d618ac0ec81df0b9e41d4281807d0b42252417d81952f6204b438c819d08951c66104820b0c6e189410791350e3238e44a38b251271252610785cf0a0601f42b894eb20ea1b0c21496f72ba25cd4561819d129204ac17c8bff171d2526107811f15d63b044a482e912712b0e10785cf0a061704093812d248a0be48828c3920f6426c80788f680fb01f458f81272a9e4912447c12d007204aa3fdcad10c0d08ceae182330a0d196e2c292928c57038428285070b9e5d222d0c0e1004605d4a6394ea8a87082457588f685031c9c55f427b845208520cac2fb032a1b4a10fc6d70e7d06563c2827502a660e41e083b503de0bec10f91d1235a4b0c3498c310cd617ac2c994970f125e14bd9818f032a168429e8045055e09ec5758a2e84eb054cc1c83c1043e0bec36988a304e909ee09292811b1909d62f686931a461934a77421f82a60bec0f7967f043e02fc8e89835286230543ff86d31e4609d4781421f82a6087c1e09850843f054c0f782fb05a249220a9c2fb02a60a041538209055602ec3c2827b043e07a444781130d9e5d8423d96132c5a5ac435d843086330c641958e5a843f0bec0a98281054e1e1415580bb2ec230720a9c21f02a6010c2a194850441150e112878482a70bec140827b02a60a2417d8a170c56) (ReplayFast.packedGroup 6 0x2f1c8fe8195153e2a9462d94c9132217642c1960485bf2a840858275141a07944878911013e2a2c2f0876d05be29843938441153e160c1f38a4f07765ad45528c5b28fa146c28b89911c1629fa220c10b04ea28340f296f085bf042c13a8a0d03ca0ed420f83e914760bdc2204275813e2a2c08582df1f6a2a7c0ca89910a361764487891103722ff455083c11d4e1dd49178a4f1866298413a8c5b02ce4ef41808aa51ffe1f7c3f3876f0e565aac40688b30f320f7454a86b304c613343524c3397fa2a840dc810b05be3ed454f81951322027c54585d9240651fc5528f6114fd2ff608582df1f6a2a7c0ca8991013e2a2c2ec858327a10b7e16f810b17fa29841e08f0913222a8c7c98c3297fb0b7c551810b17fa5cf40f98a9e85bf2a8c16f8a6107ce293c78489911f26042c1dd8c329f2750e47d242df82160ed45508aa305be2a9420a8f9318650b7e5518c1d05bd40f60f796f09f4b042c04f8a8b03e65d4454f4f93821607cc9a58a9e9e13042c55183e907ce28ec3ec8a4e9583096c938492f807642d4044489faa620a9a414cba918d11f660f797d682a75cbcba8410b813e2a2c3ec810b03da4edc53f8f1d154a1dbc2098153132214644e4806d23e24c6c2e08aa122ca29845608d5b0732293c641901c82a716bca578aa1125e2a52085ca0d1052054c4c8809f15161f649438a7f0a322724036890f12222cc406887e3107e1f24a06810b021a2a5405480ab05c228ecbcd82af219e366a414caa310520bdc16f4829941a06e4551876d013e2a2c2f089c90fb220a44c895e9152a5bb4552889f154245544c889c9013e2a2c53f8b6d80da14647844829941a06e455189c902c61f6404f8a8b03ea4bcc4ac93b70c2a16f42df8aa114fe157c2b08829154a5bb43d0879f152a5bbc1fa86b3282920a60dc876d0bc217dc20a8725265e2db44558a952dde13044144f09811a356a6c5c0072fc5307617b893b8c72323a436c1f518391fee6e882851b511f6654f89c90b0a027c54585d912761f6455187fb178e2a943b7886d14c2316c560872b149e51f47bc8f9290db2f1c55283b7083e48bc0ac8a4f0826398419590148ff71f645518a9f1392161404f8a8b0bb228343fd943310ba2a948558f088fb32a7c4e4893b10da1f644e48acb1b162a7a436ca9f1392027c54585d912762834a19837d154a298443682de9f27146c4c84f6baa5a5064c21493b813e2a2c54f85d912762a8c55081531322146cba8885d21563c244a68aa49e73187c10d94d49e132f1c9018a0d277a2982781c2f503d25c2a49dca9f13922a84565809f151617846c58a6102ca0e641be8a0d07d228ec17b8f0303d2264428d893a9e071c9c2238a2507ea108c1148aa506c6202c9ac4e4f8d8618aa6c5c3af2e12283420f961305bd3506c268d151b3532869aa8b578d7203546a0495191461b3c65084c712a12c9ebea81b52d25027e59385e5169a2c9ca608b2703da027cc488b56813f027c552494f883e0ebc220409f89a2027c5938f1d25da53040fa899114fe253cb768a9501da144c6c54ca18da6139c72784ec924b24946504e8d9e625d5c9e64e75877a322268cc3af191d2d5e4e48a0d2c422a82593c4d1013e2a7a560c9c9291e29824a7ca9f03da283204fc09f151524eea0b8a2490db10841db8ac085b329844878911226a259c63983c1149e460c512958b2ee9077604196e0813f21b40ee809f14e21cec48783e315463ce416c486d813e29c455283fd164e2a8468b88b3103621b44c896cd144921b64368a0d013e29c449d894e90db2a945938aa10e4a21b4746809f14e22a945938aa11a2e06e489c8aa311621f940dc85ad07c22a548998a3a964f253c04f8a7103ba3dac593494f813e29c455283fd139216141f18aa30bda253c55083ab09861c9488883e10e9628ec372878b0b9a123405f82ed1321253e04f8a7107c62a8c0ee8f0305b30f7c52741dd813e29c453083f703ba272416c894f1a322a842c183930e4e2d5c4c88b2726261b94c0a4d1994e2243c7848b2787c62a8a4a7c2d914c207744e4809f14e2243c4888601141a253c2008aa0929f253c7848b2685b329840ee89c9013e29c41fb8aa50ede454445887e52312283416c8aa116ae5fe44c84b5794e224ee7c983e114750b6604f8a7114c22a943b7915111621f948c48a0d1166206c0ee89c907ee0b644c8981914490b66538890f12223e4c6398a3b07d6293a0eec09f14e20f8c551909b02ca0e442c283f70ede45443958c31115a46948d4818906c60904512409f921e24440ee82d9076a2d5c506809f2d6a2a9204fc2d916ae283420f81dd1222243c04f8aa318d22a848498a7f0bb61c9468c893a96af0b640ee809f1546176c73a8aa50b722d5c4c886c308225c6454a4e75813e56bc5514bfd8bb62ff4a198aa485b3077404f8aa30eda176c487891114c20b645068fa51542160c39383e7149e0eecb5a83bb03ca05ac5528c5b28fa39d44c885150a3a2a5453f94130b3a5d5484481af0076051cad04e7583ca243c48882fb1c222e0c73a4fa583ba0b6450681e5013e2a8c1e08c33acb20b7e1f48a3a85b3298404f8aa30bb60b64a4a8aa085b329840dc81dd013e2a8c13a91a1154909d61e08a61121e24446218c5121325e14ac28a252eea293a0eec09f1546176c48789111392))) (q (ReplayFast.packedGroup 6 0x4eeebab87a2971314845c44b038ee646b458149478b1a251a9d9d64d1c5a1b129d8ca2b0452299a4e9c0d113a54e9636e873ea73f53a48df539dac5a46fc57841a5834a06442bb539b8412468c87e91750dc70cdc3715399802200240454b878f9e2e1c3d646f98df2445a9cbd29713f90b061608a76a71f4e3c17682e913014e46869968ea71f28741758988a71b434c53b5383ab72087411083bd0e161d7a135c27304d5494e9298764a6eb1ccc1d9913aa6e317fcc045365a66207820ebc66f0d8903c605081d701e14d5633386510d251bc6a78869f014a1bc289fd13f06fd4d3e98f93478abe41f2039c5670b921e7a012c02500e54d16373809e8fb7079c3ed533fa60a4f1a59bc089011a167c59b53398c8e55b40144471891611c299ac41f088502c614e869f0f05025604a828701614c8634f826e806f56f401b882108b14c5e150910ca627068c100530f946e143451c530981423af413852fb89a629ea97ac4d314414bc61b88576a1830a749b040b380620a4c26e8bbf218202ca972c98b08ae264296dc981137201b450f52d78dbe552a1acc35925f51eae2bd87aaa59f42144a05299a5322722961c26513754ae64e1806f13714ad63858474a4f303545374add87f2102c52c4ab787f249e23edc16b0fb51a86350977e93ab014c4e649d3956e275403789d2956f01ac55b499ba4ea266c06a8adca567099451952af94525fdc51552a795224a86bfb8a8ea53b2a4c543850b15394a664e689d12fee273a94bc9811372288c8948a1ea527034406b898ea5132824503845714194a165498457150d4a0e209840d14d149f6b1089caa4f3104c53c52759312034c53750d394ea1b9c5384b3f89822cfa5b7c0a521a52b8e5b7805315c530fe61f8ada967f17dc42887df10762cfa939c2411e1d499e9c0821d008e06aa932c41f2fd1498eadd8288a4b7445c04f4ad7883a2b5c2d65257826e553a8cbc46b232d47a60f2816b23d1435686a894aa49b0be405f812aa493106cb2951b98a4246e2922c41f28d5490e405984295bf107c0f48adea48322b48d48894a47b104c8ae51a1a342587a90ec6b90a1e0354ac0521583da111a414c3b5083e5d0c2ff8828a4274334702520fa15e027a8fdc72707261d3a119d5bf046547ce07480e108f50c1e0a38307262147b62149014a3d706f40f0471982761c626e4d04127ce37228f3d3492f9e1c628cec727072620ba3edc7db0c2131b663680d71e1b46743f14ddfa7223c3245ac50d1169219e28e886699833c4c66049ef884a377a3e0c43313dd0c7639987c084570c7411551df84925e0a8eec1952a65328e19e8ca2977f13745df51dbb1224e62538c09f14e111ae2c9846aa12f1afc35d86c301d218ea315c6c31dba173431581e9212d47669e786bb0d7e5dac074912c8927162c24951d58caa5e9a783c3f51e0d30ae2458c2aa3a3101cbfc4b0b8ade2c2a489c58b12251176149845c84570914115407780d201da3fec5130ff9335e66b97b501f6499a233c5e30b1a0abc153809b08cd46ee39e91a0a373026423351ab8b1621548d2942f2e0651e28d0c5710e6e4dc28cec83f10a500be0b7802e99170eac645519ba60224b2576c0d101aa2bb23f7c6b90fde235a8cbcc552f79230e2c088c295ef17ec39e8af69193145435c88c898ab132ca87845f02923152429c4c110a51efe0b581e322be1efa8c4c3f9086d1c2639787090e1a1be439781732d3d461e94a979aa3074f6c84047098b221c24345875c90a7142c429516f877e1c348b751318d2244c2235c14f08d545be893916e92ab100c4aa4ae995d2418a8bdc4071a9d45c603583a7031130ce35c8c32a2df1c340a8987d077e4dccbed89430ebd45ae36193cc8c13143430494d8a2d31c349398b7522a12d665ac807ca2cf463c1a18dd8a2bb1ae43f795688a8f1ae42a397d0a2a31ccc1d987628c134f0c304514d8ee2475288cc7330766446227bc57b0a1613da790cd1d25e23c828a0c5e509d944d65a8807ca263020cbe2511d829a08641a551058a2e493287fc2f91bb2347436686910f5943f68d1957aa1ef1cccc4750df8d22470a86dc3a72461432e348859b238542f63999790a16b426c1bf428b8bca0a2a84dc577221657ea849d4a10aed422608c8826a0f311e42858839262d41ce0b991089b7305bc1d8842516ee078c6dc4fff8d864202102c03704093e961ff82e92dbd3e4e0f58e5a9ec3179496a4f098ee2521a75bd3a302ee109439d8b770ce63ada5bbc73b084a2dda705c1d50f4531a693b96b698b73a1475c824919e100e601c8e59018930ce06a976c982b0a9c58e82aa97fb004c0b4940e95e30a9cb4582aa9187035c4618c6c95971cbc0bb842506064e8c60a86c301d1259e1148f6e9223465c9e6490fa17a2bc2418c5cb03b11f6e2e081d88f330384920464b8c22170432546a58d860384a88444180da144c08642df880648e216cc5e50c21019e06e806684eb1a54019410b8fb620c204fc10b1222243c13a8a0d02d6079416f83c1226a259c634803b083e0b6404f8aa31d4e48bc0ae8013026a076457486bd099a4fbcadb409f813e2a2c16f8275141a042c488890f18d2107c16c89912f262a94530872b0ede110454f851b0bb20fd4a3e858114fe523456542df821609d4506809f15162a8416f8aa31f6a) (q (ReplayFast.packedGroup 6 0x291450093a71309568e2ed94fb80d6467a673c9b719ce273a969d70d1bc148ae1888956a21708a420b922a869f0d4c885834ea33f16140b192d329f5442e19e98169c2705442c9802f02de14842fe873b1c26467c8858230ab271b7c1a74d23a1f642dc43581b0855302fc68e91d5249a4324154456d817e0bccb2e8d1d0b4615b436988a308be348aac7c3af069d560e1cb82290e723e12ac0c3c10b3e51fc3998f9b02de06c433a837f216e21ae009886a92cf0bac4b35577af661e9aab9c39729dd55b62099568aacf145c8f244cf8b3e1a448a2808100f6008c07184cf26a5232606a88c8aa3f0be48aa521f9866487ca8f4c5598aa5ef2a03c3e7135d1aae372813b0d5606c288ad115280e077a033c0831c224a2c2ce816b03c6457c0a68147076220c4033556587d226ba92cd66512cd438e1079258913f227c15740678046438c033554d81c25532aafc78518722bc478a81d8aab75a2c3c255578af2551a418c5ff2b7e20c4b32554999aa36f412e8dccaa6f083c31282090c6e1c5c1a65533814a174aa98c043018953a611389469e2b1a84052977f1e2a53a2725c2891c9636d289ac177083e17fc1db8733294e0e025acc6c10d7a24e20b8d1350ae605c45ac513581c2457c89a551f8e561064bef4715a3165ef438087150b9a029484b93d8860705dc39d8f390605544617c80bf1a3a1b4c45182ab1eda38daa84c0bf27f9459e17c80bf1a3a15b436982ab26f238da2b6c5910e1a148497b91d51d2617a48b3856d0d3a55eaa80c3c9069d53f668e845f17dd53e611484191f1953be1758fe0a9cb36541345383a69a49bc56082491edd2b06560934c8c87108c5bb8643037d25ee1f4897aa25303cc89452c980864e0a62ac45318a9465e5e891969a8335048a94c9f8806327a0bac47b02e9475617c86ce928f0e6496440f18bc6251a02ec05d01e142f61dc90bc8df31cb437c4881876e2202355c3170d5545861a291d498ab11ac62a4d4197a235025fec52717f930de0f7916097df0be461b456d8ada2fba0bcc42102f12e8e1438ba29707078c5c14c2b82fa30aa619c419186518262ec8608a2d316448b44f21a15e3c82830c2f920c1329618b8ca4a9c3588c8a9427b872e09eaa6ecaaf154261fc53247c98b3a1f22a6cc6b32745531e35c84fa8aa310242a853cbaa3e4d3482c844ca5ef02fc9f152a385c64f2a923c11b0d9d01fe17c80bb00fd11261dd8448a3d71444951924725ed308694091eb04d1154640a85512156455c2d485a718415316a198a12a887510c4e754c383de48027fbc16b23fd3fbe8da8a029c9b39347f7852b1fed52ee2958eb4a94f14842c8909a8d530e5435454a38e1a4dee2c8875ca2a31c342c891508df71bec9bd4f7586fa27fa798c2ed13250aa6a7882a89dab0e5c9eb867d00de22643f9826096ab147428d8b548aeb3cc476a857527810c0e212830320050b2e0e08f74857f0afc1658fa6a943083c10683daa93f53f450b549d908a215a9ddc3e7155941e650393bd14b52fce5f9838f072628a23ebcf31277515665568a9b132e2a142ac89ce8f930ec40b7814d010206c215ec0d50a1e0e649a687d10fae200441c87c92592535c15e810c906741e44195497a60a027aa4ad12925b601bc4e15403a8061ee43af548d8f721b4a996d32d137a0e1c4df482b8af620aaa43c13b236e13baa27cc27108a25025dec4dd1779042e0b2810aa6a34c6c2cb91db0d22068c8a2410b8b12042c9a84d4b9a964d24815540d9aae335426e8d60a6bf08f4692532d87220e74522512982fa01ac96d47fda89e273a2abc479281a5aac41f8557115e4cb23a1c0d32cbd03be2fb81670e4e03bc9de41059b8240d40828fe88ab311e428985f30b16058c06991290ffa4d7c3a1855899431c94650548394de01b428980d51ab65df470d54798cf61b226b5c5df1ad544feae8958f227d51ae0a395d8a8bf06e459353f18b324fc2a2ac3e71309513e5589443ac42284aa20caaf082a284291ec76f247950f66788eb904aa39c2964c727259150ee1f6898486db01ac6ad436b86da0daa8d0c465234150e626580b922814fb62098c7e905717744154d6b8bc22a2a663c0ff020a331a5cbc1031ad5080e1018b96800733d40018ece93c3278428349f794de26242878a6c93c314142af85bd0c1d26ce55786b9153125e64bc806b00de27da4bcc9b300e225e24d2c9a513c134f62458692933f146c4cf4675ab3219d402c88112b160edc69e93eca5e30dbc9784b8182222e02848c20d08524242a18c08d2ca2166c01f84b280b7016c2594b5182e22d42896d12d0eb91e763488088890714043ce8483287950962b481b0a8474334313977ea83f19ccbb34d3da4ee34f411a46b1800e60aa356c27304d9185e35686170d61506e08e94daa833026c150941aa7b31e7cb9991e2a3bf4f646cf5177805253e48ef4b3780ae45da3abc03d2c591d4e37f909689571d4c3ab84ab166d505e21d8924a82b26bc0378b5aa81f1704c32402580a200929ffd0c90e264f1a25ec5bf09794f8e2e093e2a7fb454c2e6848ca1d3138c87453ed8eca166c046430faaa20c3a4efc121304526864d08b0d00da277a9eec05f17194f6621e8fd2a7ab0ecc3af53d18a32146c58753cf845e08b430e800704414f0e116822f002256b29e0d7570f3d) (ReplayFast.packedGroup 6 0x3e7e4db89c3082a574a78aca5713a22854543816322065b8a6c7c96f133225fc4c5858b0cfa5a2269cc1a70c060f1c69c841f02ee17fc3c28c3915e23c540f04d398c0607e41e381a7088e0da43c28ec11d2e3bb4120875719fd1d364b7962112fd180e20d81a7070a0ed47da903b0876068c0f2878515e21b94bc282630c06283c531910b154d180e3a694411b1e180c7e8825b1a711d3690a85831f3e41c2301c74d155e363c5328a110ede06e430192bd07b91d36a6485830e9a22448ab9359242b295c53494cf1429442ea678a50a077069c1da841b088e52b4218816b2abd106e0d3827f0872106c7f3c6a31ed747643c2441b834e55140d3827f08724a3c3c28af1273e106a398c229128d069e17b81a6856f2854500948f1405069e7f381a7056e165c1e083b7077a17e41c28731263610ec0f6910b1ed6525a7f3c1a7056e39d421d931a856f0bdc15b4fd7845229a2641d6c1137d2af650993a902c658921adcc8f078d0ce694982eb12fd0ade0d3835b06720ebc1dd951d056e10ec9db94c1215e0bac641809f2c1a49ccb0742b785d60ada19cc1a72dda3c741ad83bb1e7227d419c8997139e1f4c50949f581da265450880d12c690ce6b768f1d075e0eec1c2833908764edca6090af13ea11b404f86e71fae449439392ad1bc6224455e92889faf03b47028ff125264a2219cd6ed01d2249419c82eb116d0cee20681b92a4652dc37286e7027643e404f43399fd20f347eb833b06723ff487c9344856f3fa420982b69f3f10542078a02856f0adc534435b86b6069a6ffc40f29261524a54435b86b60ed46478dff1d33107c90a4dff870a2c7ca7d8e99142628045088a150b165f1a1adc35b1bfd3d9620989989bff17e41e3859918e24964a2a42b788160ada0d3c2f7034d1e865588a6714aa523c4e745418b0a551a0d3c1a70a820edc1da83af070a2aa452889cb154e162c64797c7155515061db83b5075e150420f842125a515061db83af070a34642a082eb0f422ac42098fe88f43176c1f38a5328e6295a2a0c9990826150215bc229056d069e0d387a1077a46326eec2eb24e63dba3d0c1a71552264c531947b154e08a417582b7087646341dd89cb2bca01ac55584231bba283a15bcf6510b6570cadf8f9f1fce0b3c6ff41a7834e0ef41e082b708763b0489287a105d640de4cb8999101625ba3d0cf8b0846570c93687a0856f069c1de9475224a102c81b885b2b863f0415b903aa8eb3fa42059455a8ea299a0d3c385034e0fd4a2a84232a1a0bac2a083bb2a3954369398f6f045257a2a2ad50d224a0d6c1dd82eb0f43265c4bf837d12dd0d6e1759455132d069e1ad81a70f420eec175951dac0625ba3d0d12508161e82892c2eb130d1e861c282eb0a83265c4cc89952bbe26120d3c447034e3ce4a8e87a52f15069e1c283c702e6069c0d1819903ca5a543d187a10dd61acc36187230e6a4324b0095ad0a8244921adc35b2b4a57a65338a6925562992ad2c40b1fd10d6e7f4835b1e721e947b782292a3b23f447d8924a8f7102c531435b82e65474b4a8fd71ede4ec41ad947587ce2912a1ecaab1552298c40589ca95ab2b54556527390b6570cadf8fa71ff60b3c702518d95520f9c5284ceba87a5694675825b1cf5440e8819250900f0d0c8c647e99c4a090c71746ebac22583c577927288375d8444f425f8b2a573209fd7ed013e15fc0fa82f504e610cc8e28a1314ce4ec45588aad0836251c4018807210a1fcc4a893b725e62a444fd8a850baa14bcb61867d00e204fc37587e904bd4716bf6809f28ea471450195e514214716bf6809f28f647145325475955e285453496c110022244a3a547b883a5fdaa25ca2d130227f4515944b14513a660b1947b15623a64556547b870a51eca4b4ddd85d6034467895e91bb951ee0b1947b2bf6107452b54fb930a26544cc897f29f6265a58fc9bd12de27344e789b713a25a4c20e88b1163e52a27b5d4cb2c2e15fca3d8f6aac2f26145008a45297e295a885c96f137e442c4db4731845e5614b32861d0e625d3c3ae4ce99ac6355c2958ce8ac23583c68982371a49583e69b8aef1e55254697685e512a158361a18345278e2f32a3ad4c928e95816169897eac07265c4c389952bca2662afdca5514a65fdc52b52afa55e28b2af4cd952d05549e0098310a34f37443bf8dd29bc31c946f0519f9562284c4e7967514cd2c461f38a56842b56dc10a8a15136e57a45094215842a299c5589675139d085610a91c5148a176c8e289bf233e532ca3d8b1100d201c404f8a5f14b61a44a93421594d2274452b8229082e469cb48832110120852af4ca031017610c20c880b27914906ad18a26a38b059c92091c4abcb610c20c91a9115a4cbaae8caad1562574450955df8b0652a2ae9c5871651435686a96d6ab6f28b44dc89fd2cea286aad1d5b7154d3dae533899715623dac4e752d3a5a62a9c1c28aad132a2844ad189cca5a70e1496989cb14a2283c5548aab29f7162cb1752d3870a53ec50a89b71402284c39292d2a9f753ec55895d1ae5a273aa7dc5db2dce21748ab969313a253ec4cc55b7941e2aa49d38aab235222b4b4952bf942a280c95f8a12a493160c30396e70b52169c5339249156156b64ca8a11038a2a62676c24319d95696a1e824f049a33ea9d3ca632d82283a892c09f224a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x506a478aae827f069c0dd8959027e28a409f81a703760e140ca88db143e5fb404f81f505ea28ac373817b14424bcc22385bd0b7e18541fa855f0ac24abca2b879f2452288a09fc141075e0eec0d381bb05ea0e1409f8195139a29940b297ed013e07d455692f302f64edc30a85bf151e2a0c2b082b7155e1cac3d58a99295e471215bcf1d2dda284454c81b908f2142ca04413f82820ebc1dd8317034e06ec1c281952fda027c0fa82f5056e05ec9db844707ea0ceca64841b14ce2a4454281650f562a6ca57813e88371b9cbfb8a6915262a1c20d8856867707d422383f525e617549db817b2fda027c78e96ed29960cec5338a91150a2a6c39387aa8677147c373876d067619f452d8a7b140e29f42fb80d715990cee57a8c9b1122200439842b7afda027c0fa89bf139e1b9c0bd93b7138a3a844e14141834e06ec17a82b72fda056404f81f5067627345298141032a05ec9db871b155a2a3ca468a830dde533219dc3c71a325fb40ac809f03ea0e1419d819502f64edc38d8447291a0fd4afd86ed0282398c1f389fa867726f40ca833a856f069c81e81bb834e06540dd41df937258844fe41bb83760eec1d783bd056e24fc18681df139e28ac5338ab1155a490c9ac430da87a289a0efc1bb075e0adc0d381df127e0ef40f482f5070a176c2d592af1e2a23ac5148a2d15fe027c3ad94f7081e53f451093c50a2e288c1868a1e8b571db40dd83af056e069c0ef893f077a07a41dd82f5070a16ac4df8a6511f629a43ad94c923ee5fdc33e809f14b653f42078a5d0c0b4f141868a5e8b5706ec15b83bd077616ac4e6880b155d16ae15b81bb075e53242c185db0eda0ef40d381df03d20eec17a8385127e058420782291016251c49488091002461444886052606027c2b693d715262a1c286835b953a0c36070817582ea55320b0c58313a24a649ac91f729fa22b433e89c52352270c9e28895138e0584aa642b783be1e340d341df83760ebc1dd8c5303be0adc4e78aa914ce2ac4b3a8a12856f0ebc1dd943d077a0ebc2ed82b7061a2994501889714d10c361de837d1422579450a42b7877a0eec4e889b72eba27320efc1bb075e314c1de83bb034e0bd40ef89cf1552299c5568a130eb64ef420687e12cf221548d494e92705077e1de83af03be2a9c5078a63274e202440087e511222b949eb80cf01ae2a047ff8a9683bf0ef41d783bb034e0bd40ef875b056e5c2450142b7877a069c17a837d14220df447488e70bb6102c1148947101220048c288910c0a4f5c9818a07013e1c549ad8c0b1411077e4db89cd137e233c4668c83101220043f2889115ca4f5c06b95f7138506ee0dd81df056e0f041db87a1061a28644de8a451016295a186c3b707820adc1f387a0856f108c73a41df83760f041db81df0f42213415b8a511fa2298a15bc84d056e176ca198b1083bf06ec1db8c5302e64f34ae18e7508760edcb7e94548377069c1c281bb078e077c0f4841f2f624594647830d155e2a9c54c876f082656cc97b8a8e861b0c345548a511556272c54b86e90eb652e2186c30d15622a6c3928413278a4bdc548430d81d2176c1f388f714ae2934958872526ee01fc52441df8376077c5568aa71422176c1ad9433155d077e0dd81df061a2aa45288aab1396283c6f08c2711210c363fe82a98bb60f9c52b94331401077e1ad81bb834e0ed416881bb28aa0ed449f8d8f070a2b540ef8aa914a237fc55541df8b06077c5588b451509077e2c1876d07ce295c5948a4883770ed46c781a703de0aa40b589330846077c0dd87a52f0e0c347558f9e85530ed4a2a918d1b1e2b540d382d10e4e0aa452a8a8521aa284a154c727034e07bc17a83850bb60f9c524867d157e145c1548a4a883747bc7d4440f843202ec157433b87ce273a0d3c5ab034e0cec20d8a1b076e28a468c8a2d0e4a103c17b8e98881f57cc4fe433b834e23ac47685ab0676103c17b979b290a228c94a440f8676069c2d5874b13720d5450c83c71a7250ac89b857f145a07b444389fc8677069c2d5874b070a28ac3a883bd14524024516833b081e07b4957920ea01316ac17b81a711d623b41c28f1d2dda27f494b8f39282e4eda19dc9b90b160cec4fe474b87763ed46c745ab834e289c3a585ab05ee069c50d88ed11d60ebc1db8c8f143228a451683e716c228ac04f85eb0f0a1e2438788a32a2d16ae0d38a270e96069c4c085ab0f0a1b940b283851eba287c8048bc7145a523ca488a19077a28a2804c8eb11da0d540be89fd2b6e548c6168a288b5723ac476835502fa28ac62990090b5628b2804c2f7084639d44928f39078d1d2e0d3874b0837106c50d474ba012069c51387850dca0e144dc83bb0782286451485830e4e1d2c448880122ae417c93d89fd178e28b2804c1a71e293f46a478aaa9f3f0f9c5334f159b1e0eec4dc4d8f94561d461f38a1888370ed44dc41a78836069c17b8785068a0abc3a882a68eb716142c58aa68837069c20d82f70f0a1d643ad875515e21b2c34f907529aa00249294d39813e1c143c2441b85ee106a67cd4d1201121ee943858d20fa180e07884668837106c0d383850c060f1c69c85e71d3221ec5578995142227340b193a90fc2469467c91e1150521ee30183c7034e34e474c841b070a5e6c94387850ed21b946c78f151f3e162c43d86b30d9d) (ReplayFast.packedGroup 6 0xb4c3c681ed14050b4e0a08a6502822aec1698987137e023c5e38a6914c6162c39288fb242251cc45788b10bb220fc8c28a5d1c06350452f42d395762b920a0c2d30f1a05040f68abc828319d4169808f11be2a9c3c294dd02821c4c52948df91be19d41cc878d157607e4047813f05ee584c7f0878503aa1b9470680fb26b9237e33a82d31326023ca4589988ceb2aec4e68abb05a6023c09f96130f0a0fd44e586e513a219d426185d71962027c38989bc85a706ec55d878d011e04fc5e3827f251e10f4169917d0dca26dc4bf8a1107324d747f0810101f636f47068d8b2cd90b4e3c6808f178e2aec0fc41bb83762aec56a89bf14ca058c53494c9242d06ee0e08abb027e06ec566843116a640544e68395145106ee0e08abb027e2b5421882d311be4c640dd89e485a7070421882d315a625ba572c1f90f192b5655d8acd8f1a023c3b881c12f3607e255dcabb011e3ed4553878d011e3ed40f28a63141e264ca1f87e123524e9c5134abb95761e340f28abc95771e340478abb03ca04fc5088a032b0627f255dc78d03ca2aec55ec13f0862584a55dc08f251e2aec59890ab10ba4164aa2809e9577261c4ca898d0b06519a4fad0ad2b0d086e09f83532b1e086c96f4967875a4e2492849538832487249acf852b16351a499c13f2042584a354c1650d5123b67c28d2504a23c3a446cf7d2036092469f4887872e4f5cbfb8b7090c7027c50995a715611eae5588aad0e4a265ca368a128f3b299c5568b7f14a91d6e5b7827086330c64b2d8e5e8d1f330c654852b17f1180e301934b07ce38d2301ca65139a180c3ad94e68c071064532437d86a604dc1a641a7a31a069c1be8a448a8351bc555408f811e28ac2a08c1d011e28b44c082f70f1a04fc34781f303da26e44fe816328965174c4891db285a180c3ef8a21143e1b94967809e8d1f023c2a08c1d145a1e34513868f03ca107c9558a2928fe023496d94608d1f023c2a08c1d0fb5150604785411455180e8ed98910c051506047878d0a8207cc0f68981143626e44fe81650f3a27f4476898105ee1a8c09f96ed01da03441f38e0d14320e64514859710c91506047878d1302286c51385db0d1e28b43b587ab03ca15044dc47ab94361cac67289fc8d1f023c50d878d027e314c0f2868f084626e446f8a288f3b5124516468f91da23ac09f842322361a3c04692db0816353a3a8c75f17161d5c5a7474ba73a53521afc59f02de42f47cd947f1a45071e4318a12811f1e3409f81c7011e0d7c0f981ed05ee110c1fa87510f3a165ca16989123b64464c2286e5011a027c3d589350e9626da3d5c97f13322634a27898a8f3b07b40f9874d0f5601ac3e9888714220bac0688d370f3a3812443c933075a4cbcbfb88ad2356027a3e9ca150fa62aba3a8c08f06be04fc17b878d03da07cc0e387510e66165ca16989123b61d9418e808d13d603c4b16871f001218bc1388c148ea31d44a77874d93321d344ca47fd8472344a3d5c9cf13a226dca2f89cc8f3b57bc85947518ffa26f44e683a3163d19d6a3989cc895701ac20986751a9d0d7e047878d06be07e420dc41f027e584a1afc08f038e1e3409f81e50836221c17b84ab0b3e1cccb09947f06be0fd4c22867b0e96283c5098a070b0201bc28e91e516f247323a5c2eb01a2484c3a844ab8f1a07942558a0f14264aac50844ab8f1a0794443946f0f55106e3c681e5038e04fc4cc8aab142a0bac06882f70836167c3a898452425106e0e3878d03ca28544cc8ab1111a2aba047c1c7011e1e340f681f3083629a45338987140644944df876b00d6599c17b94c91a6e29948aa808c883740dc20d872b19ce202ca5f8a128837274450a8fd7072a105ca1f87e1234a46a491b952c811f12ac0e3830d05ee106c4c39125137e01acaf49155011d106e0e384ab05ee106c81b44ab8f1a07940e3813f0956167c17b9845045e1d2c3a8896714051d4617580d11fc23dbc7028953048e57bc69b8ff500aa1e723a5c97f132e261c4c989990e56456c8a596d7013e45bc4c244ab89561d4450844abab46160c95f92830e95071e60e81c68673104480a424b9e9e40941288d5e838f1e3409f83391e3a07cc17b86a32dda2f1422183f5038e165c397876510ca579c125978d182a1aec8df41c793ea2aecab98a03137e06e40e343398f1a0ce40fc813f05ee51da19cc78d03ca0ce44cb8a6714262aa49de840d0372544c85594ed1536217404f971f2ea2164c5428a9108fa543c22f819709690ce63c681e50bfa04fc17b86a3178a2af42cf8c4318a24264c17982d04965e3436184ab28aa08a4af783391be92af655d8abd159a2234ab98a62959b55cc5014abd8836299255dc97f130e2aec4ca44ab9fc2092c63889531a6e064401e84aa95770e5c55d4933957a2ac244ad47f2cf5221e4bf8997132656bc4cc47fd875a0e8452947db944e28ac51695af13f91eae5538aad142256bc55747a5819e1f6a3c6c2f7027e112a3a8caaf132a299468f8aac8e974904924885d1002455c3a58a672d2629a23a5d4c902ce0e5ca4c8fd706c51cc67068df5047237b238ad10f29b51bb639286e72e1e4cba374c5c9252a19c49b845f78bb252922d5c5d922b1071e0b1925120de071a20dc2291bb90cee11482b785d63b520ddd2612d8105060a08a64834f4eec7cf83e716fd)) (q (ReplayFast.packedGroup 6 0xc3402e814b10da023c09f88d902f251ec5318aab1ef207a49e488ad10aa2a9c7088ff7110e289a0a5c05d10da283c0a5886d00ba023ca1089cb0c062a042c48a6302ce289c1ca807128a1052e02e886d154e21b402e8a0f14c606e43938179011e06543ec89cb0732112202ec179011e065417a813f05e607a446c894f1ef224fc02e8aad1562160c9ac88ad116246a48c2814b150a2fbc8c98a908297299c70889cf308628aa02ec2f3011e04fc46c82f503d205e44a7893f1ef2176c02e814b17de05842c281750ed6071c9e4872b02ca202c45688b128fa21548d29185034e0e6470b926f0276061c24d8a1e82eb0bcc047813f11b205e47bc82f503d2253c2ed805d02962fbc0b08a69155e2a4c54383990a2e0a0433e8a2c82c327444e682a91299052e179808f027e236417a81e902f2253c49f840f23e63de4274816106b6085404f814b11f6299452e94c90c09052e3b585850bb64f24395880b115a51f451488eb1442385c286814b14464f6c0ba4215842a299450d83ad2fed08563b585850bb61cac405947d042a28a21adc58505e6023c0f484e9027e05e417a894f11b224fc2078f7914d22abc5498929145a3f5c4a38809230a58e41ad416180ba0bcc047813f11b20bd40f48179129e065449f8f7913a226fc4e689b90ed61c941cb816080bb176c179808f027e236417a81e902f2253c0ca893f2fd647cc7bc8e111fee017404f953708622e0c5578a6515065ffc54c42f38a9205e404783a105ea54fc1fa942105e6065449189271426273c3018a852aea42ac42e8751223216823a8c751011e0e842a481952842467a3a8c179011e0bd41d0953f07ea15240ca9421139e284caba90ab10ba249c4918603150a0bccbf385a1a2ce168404f46a9938623544e24603811e0bd48aa45498bb604fc0bc808f07420bd4a9f83f52842152460e911926ea027c79c840f17de24e482c847310be2184842882d234a1d448da92891412281c7f8901921c2145c0388259238115262ed8179011e0e8417a953f07ea50842a486a91272180c45046a9827e05e404783a1284221b40ca97e70e5e027c89d905910ba42ac3c690790d52314a301c585126511264028c5287430e840478195142606e455681790892307455887252c161054458897d230a273c0f782d124022a1404f8bef0b43516428b8a9088930e840478195155a284c0bc813f14ce10344bb887b139d0e861d08c1d08921e749558c1d1caa2282274c08f05ea02fc2748d1d249a0aac2588d3488930e8460e808f0bb605e417a813f03de0b44900844917de027c1fa857908622abc5088a83034e2a3c999845710c2145c09d882d24aa06ac2a99326886315e42ed86e708621dac39286ed265e1e04a3e88ab210a14b424a92fa88632a1c46a8a92874325dc047817905ea04fc22183f50a920e8430189cc87435b9c42e8861215630943c642a98b42271210ad3c9115a215445590850dce1e0429692ad25e9017605f8dd91a3a49345c387ad055601748ff41c794ca296c52e8583299257fa0d3ca832ace2a3a0bcc17910da10c20bcc13f011e238c3d0808f034e06540e3947f02f228ac52a8a13139e2a141d081630b0a08520bcc17905511d464fe94331459085694f9172838f1e840bc95b7038e2aec42689e4838f023c0ca81a70f4208540bcc7a1027e023c0d3886d032a23647c581790e5e1b0cae18c532276071c53393b1139e2a1454d83953061071e09f808f05ea069c43688d9032a05e46298f8b2b861d4433d872f22761b0c3d085db038e26f45248a4d00e247aa0e3c13f011e069c7c582f510da23640ca817918a6570c35d872f0f4225c4426874b038d21361d08389137d1e860479421034f21b40d38431811e06548c641c79f063f7c11b824104863cf46a2978f2045069e047813f038e2b7c0478195034e25dcae8879d157a10c23cec9cd2882180e8da8a1088630f9c21841c7811e06540d389770f42180c58841a792ee04fc0bc813f011e23640ca879d038e069c4264abd8826395255dca57071229a24f2ca45140259d44de497d82c626b48324977811e04fcbad49718dca1bbc92d4939936e50cc4e848df9e26460a450c9d1236a2852436c08f027e21b243dc583184a1f8443096db25f11e369de89b68a933fbc4df44319402294471e8a5685ef034406a8a0a83774c149c241418bd65412047c141037645e404741bb85ee05040dd8733011e5bec3c6813f266a07e42cf8bb702de3e6ca3f9581308a348c73e88a0883717242e194b1252906ee17b808f02821e340dd813f088610c40ea86a304ff1e1491786cf08f6228c49c869f15e106ee04781410f1a09fc21e8fe682830bdc04781bb028215247da928710f602349c28a8f14525de45414141811e04fc0a081bb0f1a07b47da920308361524943808d0cea27f4b108a2c8ceb01acc344549811e1e340a0920303763ed40f6874c8837106c2a0c9b728de274220dc5e712e225f44b992fd0a9247844bb867d241a5a220ddc141083606ea182c593219254acb16830485a725fca1989988377023c0a09203037651045088aa7155e26540a9c91d2a26054c54c8d41151d06ee0dd8a0f0a82264a0ddc08f027e160c17b86a32c261e141fa86e503761c9426187470cf61b4a0ddc999142a544c9f98a9d1a822a4a0a0c1bb0282) (q (ReplayFast.packedGroup 6 0x421421096e5035516a628a876f2ff64db22a4d5891e3a328452144318866260c7288515086246222a0ca3911e21454288930f1306013451a4131947a15244c18541040214fc09845a187c628ca2a0c1e5019215044dd8a31146e3a7450b4549947a160c4c18a2f0a9228dcba8886110aa46944f381e5019226ec5188f2d07ce54bc9fc813b14824c1c51a4549945e260c51e986b0a83079406489bb146254bc8898a3489d34c1451d44ab889228ca234c3ab2be111261f187b285df285c17793628863205440c8839230a55f2210c09f1465105623c85110b02058c8339122876f09dc1488fca874312a4257857686bf0d7c7a882851e3d0d7e13e82971f9509a61348a1886b717ac3878b7508d21962189c06525e10bd66af823b1f2d0bce0b785210b261cf41f985770ce252c436442d5897a1e22167c2d51dfa0b3c6f342d585aa0b246f442d3987a32dc12a8b9c84d30f7c50e407780ee356a0fcc39b073e28a20c5c2851bd1053e0a78d67053637aa0a7c297052a35ba09fc05d0f0a608c8b09266819304fc02e814f075e0bd409f814f076a480c06483b700ba290c4dd8a3f2c4227fc0c581e91d05062e02e80c92406290c0a783b513760edc51f962113fe05dc2ff83af145e2d8404f85eb1c4e1c9447a88f1142e0e144c1806b0316023451a8d130a3a19f44a583310f61062e2f585210b1e14ec96e95048193053c1d7805d032a3a6c064843f031503266da80c91c95077e0a783af076a18040ca81f90317017474d81539d020a5c77b414f85e6480c02e814f083e062c5218a2d032a47f44e881df02a62aba0efc05d2406290c20f922f1102391452b418b8316053c20f82f300ba06548fe81df05a65bec13442d3932a28a44e6806b04ca104c7e094e51a9d09a604f82f3029e47f40ca841f2e8605dc02e922f2f2e51fc3c281590626023437290b715d2350435482651efd077e02e8433147e5bec0c18c4e8317053c0bb841f05e6480c09f805d032a47f40c58a17291226ea0c5c05d03164b0c2098c211f81062e02e81531e0e0994a398fc10baa0e920a9c05d075a40547b286751b2a062c1348dbd05063ee20a7c2f3032a0bcc90181df02a6053c1ad83a105a626644bf88b70b5217643928ad706bd0e862c183a10c0e2174a39946914290e862d385d7013e14fc1d083dd87ca295a1d0c41326ae22c41f287e5166228020a9d44102a626520efc14f05e65bec7cd809f0dca221409d8bb72b01053e1ad82f32406017430081f903be0e84a5e8c85029d0e863a6944102a72abc0a98a1083bf18040fc82f324061d043a681df145a1f4c4e841df83be0e84b2489b687430bcc90196210a810d7e4c78d4113190d6e02e89ff05e6480c5218a172866309c2ec85d7112228dc51d96fb147e1c94b1089bb0a7e28bc652894b03de0ce69be8a34861b581c46542ff848a35ea179c2f30c8604fc19c809f05fe273c2eb970514250bce09f8339013e175c55882f328e62ab2179c2ff067204fc4318177083e2ac402e8a4105e61ccc1c08f791456273c255899685ff47f417f85b9027e47f45098339013e61744cb42ff827e2ac41ad8aad0e4a1dbc1868339013e175c2bc851f1456017452085f114261eac0dc84152c1649540f787ff11562a1440688510cfa144425f826505c65a2454d83dd0dca0beca75952905fe08c41a68c59190a55c47d0435b86720d6a186c13f06190d6e04f85d7027e20a4a624339827e0c341ad835f074210c419c81e913dd0ce609f830d06b60d7c1d08431084228ac4e78aad075a0ce45094431827e2ab45589443083e60f21d0c13f061a0d6c30083a10c8607e4b0443a1827e0c341ad89cf14560d7c55683ad156249143d5435f827e4464186435b827e249c49185932986384c4a291e90f550c3602e82f594820bce1f28a5482eb0a6c7fc414b800238c2047c593011d04fe0a582fb1276052c17d83e9027e0ebc0ba42d183d2618a0a5c3e9029601741798983013e10cc8fe818313760b4482c8a3f10c21b9c42a91a512ce285a179c14b013e01741f4898330ba27fa168d47f22522252154c6e70dde294a0a5c13f075e0fa40a582fb0c7205d6932805d02e9052e1f4813f075e052c2ed805d142e0aa4b4d8643147e260c52189bb0b0601ac1d687d50c0e196c51a88610276163c42a9445069d0aa61f4814b0bb6017451f89ff1306160c9a042998ed622d209fc05d07d204fa10dceb104b633d210acdb522020a220e3d0bf1219069e9808e7e830f60846bc41799d023bdc14c8d86829744d402e9119191e052c0baca432b5e27fa0a5c733076e445c88c805d1afa18040a5814f05f605869318db4829f51fc1db81f91dae3a0444a825125b5052e1db8591308a30dc88c8733076e164488b805d1afa05bc647947f0efa0d7c3ed8d232b025cf421e89eb2f6e0dfa09fc3e7145d023e0a796ba80bb21b4047819500ba2aa402e817910da023c48c8915027e30747818aab141e17d43b5814b2842180c88c89cb15022fbc04f8f711ad645cc2c48a8d03721f7c22b95a9210a14b429784bf0dca04eca94912b0436157c9b7414b80ba21b409f8c1d1556023c0bc8f03141e2a9c93e805d10da04fc60e8aab011e05e47818a0f082a2a9c9ac88ab210a07bc168920115022fbc04f8857151904fe02e886d011e065409f814b11b2) (ReplayFast.packedGroup 6 0x28c42cd86911d7a1ccc896414594724c3c2888a350d2205144dd818513fe0f8c0778a410306454c3698e83024212f20c2d1b505dd051651c8511146a1a440778541010644c451d84b70ae2416422a885f210a438437292d0827b03bc2c2858113762c9451a4131804e28cc09e8a3107c603bc20089ff0e4e0e4c2c18a410306290c09884c326b245647b1942f137622b42eb863f02ca46948d4818906c211340c2413d804e28cc0a289bb027a27fc1f18a410306290c1ef8897145e175c29f8a3a830703bc8ee928f261d04f609e83a9142d05163008a3301de05f41d582cb13fe04f6056858311ea23c49628a4309864d648ac91111ec650bc45785d50b4a17642eb82e10cf61b9441f8a3714761b348c5878b0d6628d459e84f51b3628e2013c601146603bc0c18a43035605f42c2860b10ba217c430886910aa469440d81c5147e0b2c1d589ff086e0f8c5208027258a28c2013c8010b0a17c407780f311e623bc0b28f2d0e4e49bc82e8947269a2b041b0863f00a2009c1ea83d3028a147c2eb849310a228d409e84bf2322131451c41c5946606ac2c2860b10d2206c42e90ab0306290c0e28a3122fe089c4ff41c594663e9450b41ab8306290c519906b137606ac4dd85b9147d06ae05681ab13fe5dcc42e90ab01de5b4c06b91dd147106ae07788f511e231cc6dc8067147e28c451a872707260f8c520853f1476175c7978abe830728cc07788f511e21e3c4f3818313fe06ac4dd813118e6310451f41ab81de23d447885850c162174434880122ae206cc0186b3035628c435c8a3926b2484407085070a863b7451f87230abe173426683b30df618ec8ba9722835705941c892052eb1060e7b48a328263078c74140ef8306290c4c182dd147a04c451a851d067228c43958581083206ac19c8a310306290c20c872b13060b7451e8131146a14742c094f705ba28f40778a3f11e2176c6558a40835728ec2eb94f6830704c451a81c501de28fc0d5898311ea23c4bb586c31f162904af39099294626ec1f1818318550ce616e8a3d019228cc0778a3f07c60bbe1ef8a41245e28ba113d88b015904c60778a3f1306166c098885d215661b40778a3f0b3606ac23e81c50bf623d4478822702d615dc29384ce844f03bc51f859b05ba089c519813110d2206c4c18e51035611f40e285fb1376080431a8a3102ee30642bb422781de28fc2cd82dd147a260c0648a310262217443090ab22ae4694a1f89ff044e26ecaa08a16844f5e4ca1341c581de28fc3978a430e6628c416e8a3d1306071451a927f2e3d07160778a3f0e5e290c3998a3108321c8c2b0813110ba455c3cb86b30d221b22098c0ef147e0b7451e81ab13065d4482c8a371476117c86f40ef85ba28f40988a31019228cc05682dd147a04c451880c901de07f417798748263260c09889ff287e1f848d496c1142d04c607782dd0262089c21981c4844f0b7451e82271486260c8e88a32844f0b7451e80ef026228ec82c88691036260c1138393241103be1778a4301de27fc19c8a31081615d416e8a3d0b06260c8e58ead08464acc72883e3233a483452040ef93060b7451e8c17067228c41778a430b0606ac9de80ef215611dc42e8b332bfa28da19cc2ef14860b7451e81ab01921cec72d8a3313fe21cc9638a4085df1c9416e8a3d0b0606ac47882ef1462032451983fd267647342ec8a411a8228da177c2dd147a160c93d88b1230a0b7451e89832bfa5b6482c971f146e290419c8a3a85bb11244c1839d147e4c1416e958909d21ecc17785df0dce146422b8f2f25fd0e76224931b260a0b72177d4c1146d0b768008a32844f28cc0f282dc838b07940c141ab9472071452181ab1376089c51e82ef1306035428a85850c1621a43e582ed088228d447a88f108620e141d5839d147e28bc2cd886485df260c51e851513761614305885d215628cc0648a31287e27fc21191cb05bb28cc2118183026228fcbf38c88844f06ac0e28a431472260c06a822701da0b746f2930503050b7621981f71bc9089e78e84aa8357071452181ab0f66089c78e85a0844f06ac51c898301aa03b42248a3303e637920d5ca39130628f40d589ff0822544a0d5ca3d1472260c28a80d5038a290c2a48a3f03565dcc176843110ba0e141c987f514622ddc11383f929b20b720e2ca391306035435c82ef1376169c51e8515038a5d2c4ff885d0a925dcc51f45a793060bbc4dd86b901aa1ecc3b585a70a2656240f381f313fe28cc20481b5abf206d4ba245a78f661dac4c182ef1376169cac481e713fe25242aa89628b4f260c17789bb0d72035423c8d6d12921c944ff8549147d0bbe06a86b90c0a28f430189ff0b4e0bbc2878513146e56242f281ed268628cc7288a3f080e0eac7d842ef81aa1ae43028a3d0c0627fc2d3974b0f8a18e46b6958903da0bbc51946398b4e154c9f646058a2a1614ba592d88b4f169c3b587b3119228f2301c6b9038a058c51e89630ed61eca2a4c9830a9228ccbc98829148628c493d88af0fee30cc50b4549a0d6260c2a48a3d0b52290c2dccb67015916a628a84071192169c2d28c7f0aa64db22a4c7b303ce5624245851308f2431c5218421880e1dac63f41ab930628e40b58a3303ca152451e85830a2a03245188727081616a45218bc70846290488a83e72a4a28bc42f92270776)))) (q (q (ReplayFast.packedGroup 6 0x2ac2010c021032b2564bf6847b070a027c0fa82e3032a586495742e391b65fb423d838503ea108c02e8027032a530422383f525320b8c04f84ab291a124c33e9867151d12ae54197f71509124e04f8071092627ec22b92a0892701740138fed1a6655c4793447b83ea112a229c5df2d49114614d8f3b1e160914688444f852e113c6a182391a41113e128823b1f011136226829719a609446dd444d999636241228d9084df357414d828519a209bc695444988923d3413e8fc888930a5c1428f1a88830174642424b8496110412982551a8d11069278f3e88630174a2d442389b6102e17d805d08162d04074440b85f60fc602e8161004d0e261c483a3168509b60a2972904d906361f883eb14ed055618b8e3f12ae04dc0c68154880742c40a2418d831a38fa1eeca1b080227f20c6c18d19650e6e1cd8a1d071229621cdc39b070e286a1eac59f0ec50f4e63392b717d109e65e683bb04f20f066e988e51b890eee7e78e490a563f0a1dbc8ed169209143fe43838706365c14d8f5087070a5c14a8dd083bf0e0c0ef439d8b061024838438387be23da177c73b0416083c212817707050ab6062814483bf077c47f42ab841a0824b2e8d8d004d0a9e1538289004d077e02e802707ca23da0e4c72b12a506ae2df94f2827f003c10689e881d30874021818481870174add408782ca0e649e5402180ba0f74013401d80ba0f94013401794ca49ec557400f827e021c2f582ef01d217ec22784530a461144982800f032a515c78989190d66160c00b85d9003a0b2c02986070b26217429e9157031a15dc39180210b6a1e44495402181d2021c09f9305001e065448c82ef0b06005c2ec801d0c0e2174855847b019e114422994572e4a0724202895a803b003c8f988e8802f021c5e88908801f003c318801d04e1003e007801d010e2f44062813f0042005c0a28f352ded021e49383e31202030c043805d1fca246409f844f125a06aa061c08700ba04fc007801d0556030cbf68918810f032402e88fd010e0aac0ef89088557168c09f4087827e021c074800f08a6114400e8fe50186304c3cc88cf11d259d4a2b892a827f04fc45d8909055a03a409f8f130d6622ecb7682ab010e003c010801d002e248448289091256568419cd369108e215a156c0e9027e11ec268844f280a558426a413f855a240409f988285df021c49042ad92320aac5e280c9013e24ac63d88fc855704fc49341df889e135209fc13f05562f14043800f0042007400b892b124256844748919055a017401381df293223f2156c901055a453a09fc2ab089e2f443908d77027e135448442dd90364882168c27102890aae5e282ab013e0b4449591f300ba003c00e80c31232032447e88b905ba49fca2c42dd889e114c28d8b7312110b4615585e703da47c2155cbc5010e0aac48c892b124224043928d17115a2154168923f119d0b460438e6f12410aae5e2800f0042007400b892b2b42175c0438921267624020e2c4dd151504fe089847a81df53c40c24087810e2f14789847b23e61acc067813f2c2a25648bc8901119e23a4495892708121dac077413f810e47cc0e282ab027e240448c80c911fa59d447442ab919e0714b438086838b2f044828bc512560714074808723e617ec48c8581119e2ea45ed88e9285223f20e2c13f1232021c8f982d111d104fe5e2892a810f071448083e301d2113c043984d124d021e04385293119021e09f800f002e2f0404382ab089e0b7446288c71322115c6ab88d311790b76484800f002e008400e95a1055604fc00780171782021c22788d100da115c6ab42d188125a444d688b10f2a0ab63598f12855704fc4674217892a35320e2c05d003a003c0618623044201740d5413f838a0aac1e0805d004e085c318801d04da04fa155c927038a089e02e83e9004d07be0b9916a838b07bc0e2890107da249a0e2c90103de085c45c892711f24c6c0108017001e0074227987d2b4203a42fd8ba92b36246482c81c510ba58a447441ef842e44dc0f789190efa03a42fd8ba9001e008400e80172b3623a4c4694472ed624aa0f7c217226e2464622877d01d217ec5d4800f0042007400b8c5f2b3607bc495421781d217ec5d4800f0042007400b8d7718be079c0f28c451232566c480892b038a07beaab988c838b003c00e801701d217ec5d480212b36317c4958403089e539c1f6857911f261f4ad041ab8c6200741368144830b0dec155802683070edc7d382851ff105161568bff004d04f626484e68263085c21b40ef8ad6561a056ce210efe3872013c027015a28ca013c02701de104c52140ef81de04c44ff8f1d147a032458d8a308263009ca0e802707ea03bc0648a3d03ea04c45218d19088904c620e8026815b02b452183fd004d02b605689ff0822009a056c02701de102c1fc8a3105a228ca013c02701de065452080ad147a0324518813103de07a47ba89ba826303bc01382fb0896009c077819514820f9c0138a2f0776009c07780ad147a03245188b1b13fe065452091b5137502b6077819514820becbf681f512b2530451d9589147e112c51b86e7070a527a013c027095628f2013ca33004e04c451f813d13fe051405688f1030632ac5218d4115a250ca09ec14501de23d447880e10a8604f41f18a41030632ac5218d41146e2b4428b9547146a) (q (ReplayFast.packedGroup 6 0x2a442038a3720fe140c54289fb0ae201b428c8859011a354251bd89115224c6c0f389cf295e265c98281d5146e2a144fd806d0a32352a51bc69108fa50c4af64931afee24c48fc484f87c65bb4a578aad1562265c17697a1301a273a2dbc2ed3019070e2c387250ed617d42f0851f10ae21148ab85b7109e070c99749e9a54e2a4a255c4ab150d1f063e089e8946b36d410a8327008a4aa23c0c3bf0f0126c681a90311a9e26c46e048838a0e14142af8882945f28bc71d8d5a870f0e1c5324a33995e32b42e942939b0e3bdc1498ec09463156ca124a2f9c76331a20dc6670835285e1f18a1293ff142c82049ef880e5fda1eeca2707ba28a21eac73307a91516855885d0fc620fcb1c85452d910afeb38875703610ace15f8dfd05663812370c6e10ef5065e0cb820090db17fc436429994f229dc5368a73053229ba07fc0ff01f233323e0c0fd0f8127a6b6e8107172d27961b2974092a73c7c7a982c91e1d24960cc81fa864b3d2c73283252015152e2f9854a870305bc39990bd07720e047cd92772c6220421d0c6532e425d3c1d04911a0b2293a340d07314ad18f631e866104921a023e0ce3b2dba03d46d643e587ca0f8452347098f8229d233ac5cf2d9e0f9c53b438ba65a2704523838b14b118eea298a1c8adb2aa41f18a72890f416442e9157300507a62cf8708825b121c06e40d98c4e13242a4405780ae0be447990c901b215b43d640dd8c762e2206cc057017e0be447980d90252117c488405780ae04b406c80dd0bda1bd411081ab2ba904b62f686f509d606acb25878a80af015c17d89e680af036410489e703d22d44095812d00ae03640ec86f5281d015e02b867481bb010c01e812881b327a406c80dd041223cc025802313de17a43d68657017e0be42f690c9137e27940c2895325c6249434f863a93df27a417c87b5017e1324bbf818493d327a400586f5044213ac32881150da527a606c80dd0412008c33a804b09d5279e1f083e914ed27961a492eb262126fe1a18337262126ee89e90e08b23133c3c5434f8b221c341a749ad9d261c342c8817722a2003c86b427384e638aa4d2c27328b5100e139840281d309cc074474b84e6554a0b0c27302c1071e13981c6804f1d2c01341dd83ba009a13fc27f004d069e13981a6842b09cc10a46a38d46009a207c40f004d1f563ea802693073d6c01347b58f6a009a2b6c56d004d227e44f8026869f09cc1a7497daa3e009a02ec05d004d01fe03f802692f309cc9d049779e72009a4b8c2731d19259e1398e4a92c7538401343038606009a4add509004d254ea8880268faf09cc3eb494fa3aa009a4a5d439004d2526139941e8d6309cc358494784e64f0249dc2732b6924e613993ce926709cc9e1492d84e64b22495c273233524a688e802688cf119c01349279e42009a492d0ff004d1e0e13987829243305401349199e4a009a488d061004d0e9613983a4921b09cc563490984e624b2197c273065d2416899802692032fbc01348fd84e656ea103c273040d23e680b802691ef09cc5a048f584e633da479cd1d004d23c61398e9a91df09cc64a48ed84e64c02474c273237923961398d7c91c709ccbab48db9bb2009a112c273044923669df80268ad715ac01348d384e655c2468c2732b71233e1398c84919709cc9b048c984e642c2463d0f3004d231613993fa917b09cc9c048bb84e6542a45cc273250122a61398e52914309cc7b9489784e643d244ac2732219223613990b8910f09cc862488184e6425210cc219004d0a86150802685470a8c01340c18182009a14ec29d004d0a7e14f802684cf099c01340b98172009a110c27304410876139821c85fb09cc17e42f985f2009a065c27301950abe1578026854b0a9401340b5816a009a05dc0bb004d21eebe9860c90db05dc96e40bf817e009a432c16729bd0f661ec8fdc90c70ea4888413190d2206c098484d8a1e48742a98c7e90535eb401147ff88821ffc02e87850caa35f4ada87130e0e42a4013882905063ab47d7843d2aa920a66d483d11b6d1ffe02e87850caa56d43ff480d92f22692402c7fd013d1ffe64281848ffb1ff414782911b86373c2958d748ffb393414d8d728feb2234122825d1f211f6e142829b079a367220dc69f05c5003e007841a8283003c0a047d9801e5412374c00f0dd11f5600794108fa7003ca9c4067801e019a3dfc00f16b10c0e00783028f67003c89f47b1801e46823d5c00f1605120e00784828f43003c848479d801e4f623ccc00f27351e5e007953c8f23003c9b2478d801e24423c0c00f21f91d4600791ba8e7b003c8c34709801e1efa377c00f0e111aa6007957a8ceb003c6c94671801e366a32dc00f1d4d190e00790028c77003c8d14639801e30b231ac00f124918c60078daa8c47003c7844605801e2e0a301c00f3075177e00796b08b73003c99845a7801e5eba2d1c00f1615168600795e68aeb003c9f4456b801e57722a4c00f239d150600795168a47003c95844e9801e4b8226dc00f2131133e0079294898b003c4324493801e45d2223c00f23c5108e00788a885c7003c31d4023801e008a0cac4c11282115c353933680430bec211805d004e11ec1c2819513a228b44ac8aaf00420ebc53482e311b62a1c038867d1f5222643f992a285c706544ac8aaf2fda027c0fa86e70e42) (ReplayFast.packedGroup 6 0x2094c4881bb0ab20b643fb890d05a203044a882e10152074406785e50bf24c1430692ed0ab623cc08487c510722574364869d1362482cb35828a93631b1471689af89de356c54d851315092576412989103760b6497688f3260a179436390e71d464d3c27384ef097e2a6cbf08a8492a315649828950875b27041d68a74929710d450e490da70e42ca168d2ed0fee0b4427593050f590b468a084c912960b42479c0f32929231607992328fef20943fb884f83da5302412c0f30bca2094263884f00ba41f42af909f2bde2312427c0f3109d231646284ec91770a1466c482581e61794306859925da03b441289d71c36271c28989c2913f17943068599298201740fb48258bca18342cc92ed01e60bdc07680f3011a44a466f4559a0fa53042cc87e50ab210cc0fb8559312206ec51b88bb113e15642f291e12dda06ec1d588f3150a2a6c28980d505da13ec41286b302ca4e8c53348f387c6156245dc5590fca06ec455c3e3132d227e2ac907d0b3206ec8904559a0fa16640dd85591382089c4e745598ab2227c3f2907d0b3217948f096ed1312520c535489f8376017478e83e91425156644f907d0b3206ecc4896ed0fca17948f082270ab1227e0e087e5109f41f42cc81f729811fde0dd89e68fcb17948f093050fca06ec2f292f313cd1f9647987ad11b5048e091808c8fbf0f8c54247b983760aea296cc490efe3132027c5c90b8e013c51944ef9ac61dfc6b0446796ca14645ae426380c228ec233930501be14b498d989103ce05643dc8a4709de11f4732940704c629b23e0cb630a322d6a3dcca3b0a5a4d0c2de936f2efe140a296c06108ce4c1406f97a10a59119e02e81ed08cd14b60ac871b166a291c2778e6a80c301842f287b9098e017483e855f12190186b7680df05b6018453c8a0528de2622030c06105b6037c0e1ca75228e29c2030c6f305b6037c0e1806126a229d2030c2db01be29b416d80df2dda29e416d80df13120b6c06f8a050a52070c37982db00c2037cb7680d1083a29d4535851908ae49dc2178e0f205657bc23741c385b6257c06f8a770de6166416d806101be5bb453c8989140a1dac39286e70a5235ac2be95f5164e4d9c42285b30aaa14b453681c308aa470c53546f381be0b6c0fb80610de61ee430a85bd16311bce0fb90af13120284af78fbb2d0657b42378a6d04c62c8a233c88d121a157c30a445b864e0e0a030c06105b70174446890d090a3edc16d406180c21b1c44187b9014216f4379406180c228d422d95ef113d116e22d87df0a05116e06f8061146a119c157889f008a11f44c4845b15b62b6461f8ab50a320bac7f5445b81be11f453580df131229b49c78abe84c7146453540ff96b62d8c5b589af161250547d9406180c219441068263007a5e3c07f845b21064d5222dd08110d63302131c0c701be039c4c440ff841a4c6c2cb81f711061a7c3c040e78f82356c51780fe80c3028403040df84c6213c05080df08b6018607380610fed1f7e2de87b98c1a25748f840df81be3d8222dc7e505f21f7c22d930511564d0c2df868b041a1a142cb88bb0f72037c15786cf0d3e106c3cc84d515220fb452548bbaf361eac36748ab81be22ac30685bd2a521a4c86782ae9157098c2af87f7a6de5dfa3f2c263111a24342af87e5023618523f2c263014222ea3efc2630b16232c364458b85f21b4a2c4c3a9074e2732255c4ab14fd116e984826281bf098c4278ed301be165423e9405008a4bb47b396b3022642ba06fc26301be116c13180a1109e131ca78976888b7044c05f88cb2a31037e131884f01423eec08a8d3504c6213c0508fbb01be22e405d40df88b6098c42780a11f76044c85787212636037c49e8ed32dda0fe4067813f0b1617542c4859902d206b4b3781b324ae1c6c1c2949b2bf6293a2c4c43313aa285c0b1805303962ab45478a8315421f7c2c48457210a3b9c3bf852c8b17098c42780a11f76044c8f8426384c6223416dd1810a09098e51f96ed04c60aee1f18ab084c75bb442783f905762aec23e8477147e098c2fa89b115821c9498288830d665f0c45588ad115e22c484287f70fca0b6c5098a09141a215c50342dba60a162c16d8a412fb2265c4c6898b10ae2642560c3f9057628fc51bc3e31559162e0b1858b30aa4a9207fc0ff19b526c6973894b20e90aee441869f0d662aec23e89b1260a6244a46931b0ae2157c51f884f2dda17e41068a3708660aec50a89d1156228b45528163074e0ba494297711fb23f8c5c98a56857715cc2af85710aca426c56096f50ed61e5445887e505d226e45108a2513fa287c22b958705763e3a560c433085a3fa251bd3053122523421981f1271e2b0451b898d1322619c4c54a37a91a28dc5488a8513f614647f54ac1942a2a4c4cc8a87157f034428c8e0093632aec23e884f08665bb417c829f1ec202941fc842d0a0a41d498280091cb211bc4d849d593aa26da55dc0a50a05290e036851908ae4dac6ad4a4193a226dc4e789cd138627244e28c1f293928feb76937f1106157c51ec6c10de1213e4278a3ba6fe157c9b7977f0a061734bcd484f87c6213a51cc08d14724ae46a74a39811a44a46a74a378ed61e54455908505da3ec41f683850ec21aa43728a4f14922504525484f909e4d0c2de93052636079cc488597295e5bb45588997139e))) (q (ReplayFast.packedGroup 6 0x42452540bd884a295c3b783f502ee29441eb80bd149a1ae4ab488af116220fc8c284f50b4a49a205ec43314ae077c05e885d22ae345c5298171130a147417690a30b9e0e1430187851a82293c37288d5149502f6a0981df2e3e223c4c28a4b01c2131c0ec8b5129d602f401143d794a216042128a570ede0fd42ff81df03a607543cb8a4d07ae5b6482c888f14aa293c52585430a42534c263854887af0fd42128a5708661dbc52885810f2e29340ea85f510ba217c4309157105a1e4c3ca8d170aa615343598a5325ce292c2ec851707ae2614100927704d219ec25143d79dba12fc052885107ae3f1a3cbc5110e872224ab446db8b024412354c0690fe9036630f80d88ce30c5c59c464393520a9a1c3c39f070d0d661238358838f07c452841a7838e069a309c92d00b916de17786428a83077c2a0441b841a106a270c26b00b91246356805c8907438c0ef44698922077a210c20f0db60b8a1bdc5e314190b7e310879882f7143c59f410180ba1e8207dc4830f2d03de287845701ee040407d883309c104360828115021210bc0bd810d138a270c4e3851922f211e421089ce821b05ec2178597020a0454084837b08d20b7c53e850f0d720354ba587c52252043216fc0f300da0b7ca638a9514be115c3998859011a355a234c2ed02290dee08a817b020a042454482ed298e29ea0bdc42f0b2e041408a80f30866042406f931b22f207dc2db817b120e2a443b583ed080e0bb44aa8a4b147229740ea87330766220c35e86a882f7042408a810501be16dc21780f322f20dec542876b07da0bb44aa8a4914b60ecc50f88f3011a05ea1bdc109022a041406f837b0b6d10be0828115021210bc06f84690b6f27244e289c308ae1464207cdc9208202a42074469820a045408484690b6e184a1bdc0f316d90a961bd82a48c272ab45508a8f150659dc7ed4469820a0454084861308d22a845218a8288d311a408a4613822a04242348a8e885f10bc08281150c26270c65089cc8c2704140848613151e48f4541461399160452217c105022a042453e8a951512271c54c84570a3201b41d58bcf115a345a207d3c7028904161f193b7250e04540848a91020a2a6c287840f085e101c81a442f83aa2e1470d440f953603cc3a18a12820b4edc943811501e610cc203810503ee284c9a882d915e50416084859508fa045407991e10b7a41fc7b393ef01be4edc94381d5020a3f046e086c705065b3c47c93b4825f212c41b88451072115c2ee96a901ea214a08ac109025e263408a85970f1e10cc2fc9305268626442dd8407081e262c22b86132f4210bca01890c885f1e3c21983bf0772415c4c3842f29f22602309c115025e45e44cb840f131625bc1f68985011a26041d3880b00e21f944c3440f825e04548bc8997081e25bc1f6898526ea261c4058980881f04540979179132e476c1df943a84db115c4ff412fafb204542cb85af22f24c14084812f07c6273c5098aa302c64ea41f0888b0fc20be452a91a512ee103c5158475074e4a4486f8a84825f0fe48bc93052fb20424097826d0c261dac0da8a8914fa2a541f7845705f252347f882e9144506d606b86b90369184e54889cf15362a14255c0d7104909b61f0897c825f16bc1fc91792fb204244db8a091426282c3b5915d07da281c50093751406202c4fe4115821220ac3f793050ce2285c30981eb295e170430a85632eee457c0ec81db07ea09b449389fb09560454844812f07de0be208ac115104d12ae4fd876b0f1e227c255915d08ae2a52136d3c727ce11b430f826c924f07ac774489f93d22a2a338d3052fb2042494692872cee26dc5048a1111ce281c9448a0d0e4a4104a55850b1402282ca4286708fdf20ac084898d12fe265445b8725113e25bc4938997250e262c982899129562614a4287ef131e19c6338979a924f227c4b783ab13de4c144c8489f8b3248fc308864b02d6079c4cb85e307ea24c44c8482b913e20acb10840903824c14bec89c9021227143c7843322424a1cb3b89c308ae24362169030913f0704455843312bd20ae4ca882b1506213e9438a3690574c145508109151e122c22b8433081207043c7842d07c20be4a469030904b3c34ac340f789ee03dc41547e58766351a3dccdb5055d1d3618582e28e1314644fa455995da26d406b899c85b35c045564289875257c20ddc209051105ee1d38d4682131f940dd817b02fa04242ac98911312213c3a641bb83760b6421989e685b304240dd88ab0ab21ee40bd98910376249c0f58a1702c6179405f92d505b22ab44b28a9885b305ec0dd892703d6285c903945282f71564c4881bb02f60b64412889f0e12249c4e789cd13a207ac50b84092d4e22cc40d922113711c26384889f82f60b6408481bb2ad622aa412c17b05b204240dd88252ad60fbc4cb482582f60b640dd83ef139d1c26084896e82f704242f281bb00ba05ec5a6897a85b30b644e08109037655acab242d985b22704ab5889e85b304242f282d90c2625d2084d4c1121a4c14084870925da2094c4881bb05b203cc364808d11e63a8c2778a9b150a144c5c28cdc921b4c14084870925da2094c4881bb0ab20b6407993b3011a23cc4d74709a68e427a101c2030e111fde62e8277050a31aa3a8c15706a10b46360907b2582482c230875127490a2e11e8d1a8213) (q (ReplayFast.packedGroup 6 0x42415283f0843b07b4b78810900ba03cc19383b503da42bc9db808d078e0b6cb7691f10c2a09e42de855f08724dbc28185012bde1b1c1738d9f043a0ebc13743c783da4edc079808d021201741c280ed078e102c17b80f301da337a205c0f3064e01ac4e9981f1ac90f1e079939684df2accb028413078e01bc33e826e878f2d1c2068ae6876b07b4857810904e61d0402e87212c9a0b9c218817885cf01740a282a705f60c9a152c05d0866069c53893c711ea1ff20d3c05d0b1a178c0d34279854a01742198a71278e23d413c427384e601720f6c05d03da233c0fa82258212116c02e40f18caa03c4b26878283db07d4084805d064e03a607487fa830f0a146e840e985360a0c7e540cd911a238c066908c8187103c02e818701d2030c084840f00ba102c079843d064e1ee420780e90816030c0f2c1f300ba24ac0ac809f11da03cc0848327087a07b40c287fd0de60894c29803d01cd03a620780c302120b9c02e840b01e60c9c07481f303da079420580f301860424207805d064e051437980ed029e034406a8ac881d3102c07980c30212103c02e832701d205e420780c30c96102c079810900ba0b9c19381e591ee2b146cf40e9881e030c22282e726360f1a061c0c303ca0b9c207805d076a03a4562874b083f107c142827d1e85107e78b82971f7903a6061840f00ba107c07482a6883f103c1da80c300ba10f43a59822876b030c0f282e7081e01740c28ac523bd030e20780c300ba23dc1c140c38186103a0bac1751b650c76226844f08a107960f2840f00ba061e20582e701e625ac74b8939045a24cc358818683cb294420781e505ce102c4de8a19148a1614aa087d1234a200443096d914aa2f1cc218a5685cf103c17380c914a2107c0f6916323e10b9e207840b01e6138417381f3197a0ed466293f1276e24ba173ca0109c2042418e840f00ba0b9c6478a4b14a6295c52a841d0d4e114ca4b42e789c228042079203250e102c068840f00ba0b9c08489bd1496295c524841d0a751386270840e8a7701b4384431d881603cc207831d09c30324528431d80ba04242cb942d064e0c74472930526fe1c7c31784e1028913d686586910b36451401f8cab1a82466220ac5191b91102e205840f82e2291a205c40b13090dce31387d883df095461d408782ca10dc8ce8815102e20644008855234a46141b0874f2db218fc04341cb81e60c9a0e3c109064d05f6260850d080a035c2a281cb16be1554b65417182e2261403e8a01017a05cc59883e32156295442e9545149e4164bcd8a5082e301f4500843307f207bc529805302fa29242078373149a05c44de81c70a22230c89185b31ab221721b9c40f00fa280421981ef14a6014c05e96ed06e607ea207c17d149201f450080bd019e035c52696ed2d1a416c52885bd097e292ca2685d9111e29542a7885c82fb02f403e8a0102fa033c06b8fff149905f60be89bd06e701f450081ef14a610cc02981c70802291405e81732d3a1acc3618a4d07c2182448c8a4a82fb01f4500843303de294c0be82cb250e5b520f7c07d07f202f450081df03de1cbc52680d706e6292431c96d486e702f40b9807d140205c44de97d914a214442c08f4682e301f45008415104a05c452840bd94ae01f450081df037202f45288f69184e50cc89c885d0bb2175c52a8a4b149e32ac52995e3137a465c52485112e3e29344c282a987c2241205ec07d0866045405e80f312bd02f608a810514920424525851900fa2804079840914aa155c5268263260a293c7df840e80fb0aa4528837314a6160cb6a807d148a02f452b927b115a0e2e42a920d2d3102f603e837314a6227452287272daa0aa452880bd23ba4a3caa28a4d14962b44286920d29490dceb6a82a914a201f452281df1956293c82c885d22ae49ec7b58a56855302f403e8433126e16bcbec928d149e1c6c1c583c714aa0aa481440bd930a0dcc52882ed00fa29141ff81df017a295cb6795450f0a293c37291d90af2467452940bd86e602f4528437380fa29141ff82ed2d9e01f45229287247e292491c89bc817b01f4522927b116246143b781df193e5d44b8f9059137a292c5248c55149d01f634080bd00fa29440828109022a292432580f3137a04346ef806d22f501f603e8a4d0b5226141b9850d14960e0602b83e111b50dce3b783fd00fa29341b989bd0b0a1d0a1b9c07d149a02f41b983f92a050dce03e8a4d017a05dc1b985d103b6078c27a43738d6601f452684330b9e1dbc8a988b5149501f605e837314ae0e0403e8a508703192c217437382e61b0c9c9407d82ee02f403e8373130901f607081e120c606f403e43738a76292430080bd02ee10cc079971f10ba455c2a180cf06e6345c1c08a528a872924b8f88690f961474a318a188a7705dc0ef84070a850f5e75e854c817b05dc0ef83f5084a295c05e8a4907ae294429d8a4d0a873af42a188b1230a4164527854d8a42163cb0f8af70e6e1ec42ba91c28a871dbc3c987951a2e1c8c3598b3b14a514ee1fa8425017a29241eb8a5114ae1dbcab488b1230a24442128a570ede02f452483d714a21ae445a8a4b03be14842c7886d2d9e057e22f918b02be14ec37e84c905c513d62d4898487af295c082d305020902f62128a57017a0f5c0f3842fa60a04321ebca5726364c14b78842e82e3) (ReplayFast.packedGroup 6 0x1740168a312ce2113c9c797f4806b000c29092ed278d001600186f5000900b62908003278e195c2e385250ad216ec2ad802d006a4de4027805d01661c7c38b83492fb641f43da844c8167000c29093c70b92454a01ac02d006a000c0258521278e08242e385270aca159c2b4855b097602cc027805d091a0a843ea80b918ba01ecb458bcb0e0e1ecc10183d28167156c01680350006148432b85250ace1d9438b40358006012cbb0402d8006012c01a80912f1a0cdc37a8005015e02cc0168c608167148400193c70dea012c32b8411015e02fc9c740af815e000a048c0030dea000c36980058a424f1c2e385bb000901e615186d2806b324c2908003278e172402790d700ba00d421a8a76809f1bd4001403580061bd42dd80030a424f1c2e38c71000b0a8c276400388960cac0028349067a000c01a80c700f2013c6338c612fea2a4426e8bab005b0a84016404f8916112c195800506860d2419e8003006a031c03c80b30b9616ec048814304b2095c11f804f0a5a19b4acc877f1731050e04880c700f20cac001805d000a0cf41a48343089614842b3814316020cb415092e318ba26ac2a641438916112c195800506860d2419e8003006a031c03c843501650246245844b065600141a18349067a000c01a80c700f202cc02e80910542317402e843516c60f4463b84d318f1024621a8b63177a02445d840b380ba318c6438c9118ea1dfc1e88c5d05422ebc26e8b63162a0bc405940c78b920cac00283490b761e2a03cc0350656000c02e8005067a0d241a185210ace15a403c837f197231ac646843525c626ac12c8257195a2ae45ca4079806a0cac001805d000a0cf41a18c6b191a31f421a807921ca312203cd5850aca156c25940358656000c002833d09160a8c14e803518b9000e13b829b065600141a18349067a031c04980790006050c2788c5c812719444504003865600141a18c8d067a31f462483570ace15a41bf83490ab61d8c0498cad00062bf213bc32b000a0d242e485bb0f16031c03c833d0686112c2b3856917762eb45d78bb1176a050c3bf8c5d09e20dfc5d383571696134c5d940c780f2031c5da82911755031e147829b18d501e622584510fee01e406340058ab6159400284b482870a141418bb4805b0f4462e400584ee19544778005065609dc1a2833f062e112c245805d0836317414e854f18c62fa46338c6118d62eac01684dd177e28845368823074e1f340a1441b865609dc002833f0836592c1e88c608837122c01ac453006a0f4463b4035806a0ad61e88c7c806b00c426e8ba3177d00161958277067e150c01a8c5d000a08247d183d1056a2f22002c32b04ee0cfc01a8c5d000a114a01ac32b000a09dc32a854f17422ed45d88035091614942b2855b052219142598bb30836134c5dc8459104256f2229c3d117590f4e1e88c7484ef12e41e9853b0a9e3174637832b04ee01745fb856908a62e642ab83372116324412b817f086a27722abcc5d0a9b0f44640445389720f4c29d854f18ba31bc1048fa308a512e629d8451889615942ad8ea5054612e408f832687a715341e985c90a4216ec3c5845118d501e610485270aca156c25a84b311a601e22a6c53b0a9e317413b854c8a9f112c49e454d8a76082415085431f46317415a8be080f301e42b545438aca156c25a453b889617242dd878b0a421a3c5458aa319760cb619684dd0efe329a196c77f17750cae19588bd06565e3c29285210ace156c1968655223d0cb62e485bb0f1601742ad832b2f1e14842b3875d2d9e14ea195c32d00ba0caa196c55b0aca23a425c432b8ab6159425c86510412149429085bb06565d3c38e86890fb10cae8438543081e0cb45fb832b19210cb6196833517d9150e2ad85650972421c2e485bb20da1e1c83696cf0a421a3c538453b966a330a270c7892e9d114e15a8bdc88a31dfc551444f98d632345ca8257129511361008c188897171c2dd84e6888b0dd41be813712ae030a218c43114f614744c644318a36145c4c54411844201721aec36506b910361a88e390185102e06183c7a16e0c6a1dac15130f50ebe193805c86eb0d4c71f80c285ff0dd439f4003991a091c62440018006234417f80010536360217fced11d22091467e40038006000474882471de10006000829b28320bfc664418b9bf20a5c0c543a5874a0a1414b8f18874b3f1413e8f4885b7340c1428d108317062c6fc42799b8e0a0c7e2426f84de368c14d8fc884df0a141418dca844b18548f88561244508762fc85210bc60332103c38311fa0d7a0f6c5e7074903c60f6820708960bec084805d064e05e40f68207089603c417d810900ba0c9c9db87413036576c32887831fa503c60f6820708960bec084805d064e4edc3a0821d0ffe03c47e9421d83da081c22582fb0449081e0f690af021201741da820700424bcc17d86150b7e15843cf918104f20a9c46886d2840f08740f690af013e0ed4084805d064e081c13789970dce3c444678da684df081c02e85e70ffe259a103c1ed0e4242bc9db810900ba09bc37a820705cd09be21c810904de08740f690af013e0ed49db898d132e25fc20892e50dce40ba137c1ed05b607b478e802104dd08760f6821d05b7158c30a42a5927e367a10ec1ed043a03cc137c3b502120174193826f0872076c2e091f084df))))) (q (q (q (ReplayFast.packedGroup 6 0x61410485a7030e0ecc21483091b3d061e37a88e9069e13ac0c384d507762a2a04ac651041208844748007012a48bc2d3881113ce0884004908d1fa610f460682a4830f0a0c0c34095919e0612018c03109ba0254322869710fd12e62c995070b45069e0cc8200834306840ce84ba8303069c0c044899e6e3dec11e90128303343c0c08ac31a11060612a8c4a804b3584821904f1ba23e640c0802488f709748274459859237d2229c1fb00ae0802228c6fb05c5113e2b093f487cb00741f2404f809e061200ec01d018505d6147817484f309e414d8da08423084450e444d8d52356a10bc2171ab640ac24c9032842f085c6a4849b2059085e24b821688971bf438782e286a30d440ef443b867a5002143cd27050e333a012c6410049069e6878253034d10e6544851505f2263220fc5850b0627321eac3b907a9024604893b682bf163c0af845f0d0e52ca20ec2911439106e0dc8a048823111c3d343f182d61f721cdc39b14f222fc52c429184522962147c28f052237421f4c11513310f4e22f90ca831b063420740258932198401286828147008c05190a687a31c3c37e82f305c50d4e1df97db11a60d4a1d7c3f52e9a2b3a145c1df004508961458224836b10740da438d8a42131ca6995290a910b6e9e882db0a2e268a1c4c0c311e2063202dc6f511a6016a1c3c8f312de262c03892da86af010c4bc434b86360d2c06143498db21504179871c85b72c3c4cf8b0c84fb0b6c14b827d1a590cb6038896e8657379407c8d8685cf37346cb823d1b31016e01e808d010a165402d42b5888a48ac06142ada04e0a6c6de42858b360a12145c28b1f1208ec6a6428b84aa0a2a142c75d0cf2124a112c2251e8109de2958a8a844b3c141248d0a843b16f4c234211872e29620fac59f0f0107b61a680c283cb0e1c1c48b07071a2be20e1cb550ab906ee7a78f0f0492344a0d3c24704ba34020b9c7f11026126431e4025893221c443a881f0f7608440558024829f185409083268287053c0a1843f087208920a1c14f00ba05cc0d388f502124f1c139880502e604240a1861f075e07d40dd805c82e70fc40a7843f038605140b985610c29070e0a7805d087e4364c1141bb934a0c320a7c27700ba071c00d805d03861cd40a781bb28561cec0c28145110e0794857843d1b3e1f6c7d541bb83da23f410e81e4829f06ec13b81c30e761cd42b885611e3a017400d95510ce20fc45628285111a22e486c91810a12053c0788558850b01740a2841f064e10f48d941bb8212070c02e8277064e45f439a801b050a07cc1568443030a423447b821d10de06ea156c28503e6070c2b0805d04ee15c421e87d7260a18349e385bf0f4603c402e83270036607478e805d00365bb436380ed0ab212cc6b7808d101a22ea142c27700ba0c9c1354277838615840fa861484d7233c7e941e5ac9a1c5c13586550289070e0e182fb08f5070e084805d064e3c74b7680ed003603c42ac810900ba607402e8d6f050a05cc6b441bb9b7e197a0c0d0530e8a413a0b9c05d2302251a0a1c93b00b9042e0858beb0662308a085c321063e2f9a063c8ab131100161a28004815f02bc32140b3907e13f2057c69f054d006e00d80b302163dac4cb895914ee02bc063410ba2f2248a057c01b0e5e165c7b580af132e16bcb8b9342818f077c7b596ce81671df400d872f0b2e01f42d789590c1a18cc2df96b7016602be1d984c480fb0f8c1f4805d1311006e00d83e3003610cc03e80af02125bb42cb91790c662a1454d8a9113f65b3c26284db07660e144e78a6711e6042a059c3e70185006e084807d015e006c78e90c72dda23cc5368a6f24f229c427b8a6a803703cc08485970166006c02e83bd2fca25c4193904508d2131200dc597003625b49e6401b8d7e1aec00d86c7263607dc26d820d03761a8a00dc1090b2e3b8c00d93d2816703ccb7680b3133603b4397807d0b2e04240578859018e050ca0c8e191ae2387426e8a6c82873e2c35d864301663e2c35f80f32dda030c0ef807d0e5e165c2fe931b0b4e07dc77193d324ee2ff4ab1819915d5031e0598f8b0d7e077c03e80f302125bb439785970bfa031c0a282a71b164c6c2d3848903ee4f4c9a185bb2f3d031e059817303be03cc397931b03ee031c0c285a718d1031eb458b1d1dc502ce644810900ba25c417381e5263501f6079872f0e824a1c5f891e1227643442df911b279a10ec35f86bb016607dc884807d0286031c53b41438c66124a063c0c314b2270459581c280fb47842df80f321a21cbc89d911b08762fc498293cd0d7e1aec05981f722120e142ea928707c61b9449189cf14ce2a8c2498165271601f2059d0d122761a441df81990346030c25b90c90ca61084575401b868a124c00d800d041a0ab2057c1090e5e178c0c097f117aa077c3774091a3b610fc8aa404f8d3e1b2a01ac733077205bc2cf85d70af2416442f908521c21aac297402d80ba1a5c322803109ba025453687c307c61aba002c5c90b761954270400380061bd40028035068a0cdc001802d0a424f1c2e385bb09da0a8462e82b50efe153201ad0c90005001600280030dea01740258521278e172c2e485c70a4e16ec05780bf01224de401a804f02ae08046078be516f63004604810702fe095c4b9404f8006148404893790dea02bc9e380bf000a) (q (ReplayFast.packedGroup 6 0x79479f40bd82422fea04fc12102a50256000818c812705a40a381b080bb00040f6401f85ca017400f8aaa80bb000402e82cb003e0aec4ad87850dca024a00fc01f00b9024e20083df017a14fc568933b14d22a941d8816f110a26ec09d88c12509017600081c103fa0b8441388731e6201741608a2a80bb1e14372839d05da2662012c00105f20b2c029802500ba3f84b5f881d07620cd4207405d8752289c000839f017a0ea417c82cb0e4a10242c1934b09860b644ad87850a7e28847fc86e5144a1d1c8a788d50cb900965f98021881210dc453855102ce298a00fc01f086a000420482cb0042160c26180530382009402dc001085900960009015124a0ec47308f23081d00861748a26803f070417483dc801b1dc4107800d003e08240ef891d16ce1c1c8eb875080030324000814300410006000805d06be017447e805d00020e0a00ec8d102e90006220801d004a0ef404a805d0dea1ffc30980c91212165cc228185000210f432a92eb1b3e0884003823106f20362012c0c9012a017437a801d121207cc08480f1013e607402d8327026604b41e080e9087e0cf42788093004904ce078805d0dea24240a1801d0ffe09cc32a833f0e2e59341108009026610f4356966116a6367a099c4910309025622080951fa6017204ac095019104b61478db281b303240a1893e8193017413280d9025a089c02e87ff1552032449c93b11ebd04b622080d9840e0172007c35f001d01d61078350806714fc1e883c4802b16241d6400f802a003c268877d00663c7c7248fcb1d921fb43d7861680671df41e78e611e8a3f0403a9038802b04240a2800f00664a3c05f805d1a8210a400a820b03be11a447583b104024b2c4f840338bda1e243ba8785251e003c0a280c1017202fc02e84d10efa00cc0eb86c5085a187431686670ce61ba40d5853327c21674257820101b227c467f8e971d023bdc8bb8ef4806717b43c487730eea003c26881ab1a2a1b246328953006639247e68fcb066209d2019c12d20a239a434b8032825b1a641648e431f3200ce198803281b33f1c7a590491cca01d64878ec8801f051406c800f00ea077c3ea80c102ba1c1409690d680eb0174099800f028a036420780c102ba43b42c9835b0172077c2dc97890bfe4a3c0af8e5d0f0a01d453a8a1d074604d41a49152826b17fc56e9665078a10a42444075a51e0fe402e840f03f2454c1a483c523d9003e08487850e26051406080d90dca48bc947813b0172017409a8d4102e6061c099805d028a02fc05c80c1027603643728713026a350403a816b0e220d1c15385ed0f1230e400781d927ba2e041db400f832e066c007824a82e7289c5398aab152e2a7c553872511ae15f41d492cc826b005448a88852b4104b63ba85c302ba43b42c9835b02da04b42674133828a02fc084928f00ba07f43c2842d21f60f6a06cc109251e04dc09985270026051405c80bf00ba17b40b985ff01b204d40cf80eb15d22d4421481a70402066c85a8445028e05241bb87370e3a19340c08268833f007c6a04135826604d4293801f0026065c435819f16a253fc168912e81b304d400f8527028a02fc09b81730bfe036402e822b034e196c100422b803e004c0a280bf16a23504a7f417380ba07f421683da82af1d643c240759a52055a028c6e50e262214550402b822a28b2012c05d055a0094aa4829b08f63582012c05d02e60d4c14d8d612086413c7cc80250056126402888e52ce201d419f8e670f6e08ac80643539b8a37446e68cd51b32191424c802b00a219843de417380ba0d4c14d8dc51b9a33546cc805102e6361c1ac843d1b810d4e6b0802502fe22a4733409186a60fa4a15809086a703c41a9809182120eec219805d003a26344ca899701220ef4000870d0e161a9c23692e5208510ce1f4801b13290fa61f48988877722ac078898886a700749178994869f2fcc1088a74869b05d498b8182863b164cc07419f8076067c042430f8b9a4e4a184c0551b2a03aa17dc2ed09f50b6ebd0808c856b122c29c42a5866e2792141c8d1054109163e793c7089e327203ec07d132e1dc44c9896f07be05c48eb8991048a5c544bf424587be05c4917896f0866080472d8987072247220f6c3df081d061e4428a2482b70d7c44a8382812b071c02e4049823e3a9437a84b6808f23f41c1404192ae07b2000c75f0002234402091170df21cccaa882b48083000446883750082011c024844506ea0ad4c27815a80930d3402497630e5a0c3a024c4452e360dd2023c375088a3e6cb8d40018d22000439990f7012a05145d283750f0a445c3b0855b019a011c27585ee808f012487340018906011c0c385a10852061c348868b00021b3c47782fb028a111472c8877110222849f582b4830f1a2c36381850f721a7c3c14001a24e1e1402386910d0a1a2c36782fb087a08bc98d9069048a00040c384ef13c6269c58990dd162d0006000831c848b13ac37a8178830f061c37a926b06e9061e4d082db1645011e34886850d160a0c0c38443224e0bec117838311a6088447486f5008e0d3c1a984eb048a0a9426a89a0854b1e146ad84ef162a269c28c8b12848b0e0c37a804709d6135454595cf19d209146cc829b1f310a0e04a8145181a2044008908c830f0e0c3458221008e061c3458221001242320c3c14511d2) (ReplayFast.packedGroup 6 0x2a9c48e8c55154215e411042fb954e08ac07d809d0a22160455784070f2e3d6430542e584562844172809d155e4c14bd0810c85cb0b940848a8f0456041455793b704ea4c140f381eb14ca2a844e6899502ca15fc06a94d7107a46948b8802a85cb0424547850f0a162654bbb80fa8167035c0da85ad15ae16c43f18553016509d600691e10b7e4422115c00114e9065655795a71421053626393ef01f503de00680f701f5014e000805281ef00040848a6d260a29c42ee96ed14de142c23c801b14ea03dca158a77271a56340ca968f0cf60be49d540f7800217745378a05131249d407b87c700550036000808f2dda042404e801b001a03ec53b8a7514da29bc0a68a590456178c49b861113122704036934d0fa220e493c88528457000453a872721a629c44a08961108a059441c89c10f4a214a0a6c001013a023cb768a6f021229b400d8a75001a29dc07d93a3260a1acc9c88a70813b0f8c04e808f001a03ec533814d1f26265a0a6c4252dda4e8c3258a9b0d660bec4e7409d800200344f383e3013a2a8c04780fb02125bb45488a9b029a024417c948d04d9053654d8b8504d213da04ec3e3001a023c07d90af07ee07ac0f38997171e273a047c001001a15b4006809d011e5c1c006809d045600ac07d867d0b0e49c444d9185111e5c7c1f0814d1522265c02b88da829b0f8c04ec0010056023c00680fb02e6296413a85db013a053433e839705021474288851713120a6c7ce80d8813b000413a88ff001a05cc2ed808f14b200ac07d81f913820e540b2809d131218ac331829a84eb0004006856c83db00044ed81ec811f003407d82ef04ea053404782b78cfa00aa0a6c001045629d2047c0010ada160433a89e7084a0adc0b982e52a4a2184416808f05364974015923500e226246dc89c0811f00041778275084a05dc35286c311c24e4cc0585bf04020ec41838b770fa60864047814d06ea38b486642e58002147428889890d4a0a6a15bc42507c60adc28e8511132e1a9454d42b7aee6217441c82b685a30fe4910802a856f06fc9d180cf0d661b0c98e8a9a83db29641cc89c083cb000447f400d8ee25e6c000877d03da079453a800d1ed507b6aa282b7258a4a3c07d8ad105a2145c0f68a7114c21c9c1c987850dca17da168c2b7258a4a3c06c890714ba0f7c1f08727072605c43c294850dca1bfca529097129e10c2160c6bf0d760aee2ef8784856f03ec9628a632a8a4a3c5468a9f0f0a1b944a0908511263ea401542ad8c46017214dc00114dd09ce000802b083a0ada134c06f005508ae1f181e583ca08ac556942b154d08ae00d8aa90036622c531914d153e1dc407d805d0e0e1e1c01587390bda08a4546967708ae3e3a0f2c1e5155a03ec9479545151e2a840f6d20d11a907960f681e5124609d453341ed8e5e07b40a181f917a6248a0f6c3f703ca273c1c88165139e03ec3008f5d00fa18ac54d85112dea428a0f2d22f028503ee13481e501f61d041f1822a81f72a0c13487df04d2240c139954514fe07b450392c514b60e4c393928f14f617741ef80c328565214540944d0f0a16f437286ff294a425c07d8dda84eb050c21283b309d107b6139826903da2a0413a83fb0536262c4e19513236a401c53e8a852ed62a0a14dc001053609d40f681c104e609a448181fd150a07e44398a82853709d40f68a8104e607943be928f0862262c64c822a84eb09d413481ed150209cc94791dd14fa05f453d41ed84e609a41f181ec84e7079454341eda8562a120f2c27503da2a042f3827303ca09a20f6c2690c0207b2147c001085109d63ef826884e709a40f6827304d2079c0f88a0713164c6452d83e313f22a14c39946f150509ce134842f04d207b60f68a8304e60f8c9178a8484e727e4134c00114d507b60008269150a07b45408d17115a215439282731cde270a139cd171162461429f905914fd09a646e8a8084cb0be43df86ce8263101c82c82ed026108d620382ed0cc908ae4818a85150e3dac5414227800208020c4c06903120e9c015422190ba2a9c48e96d920b2181c5568aa10bb2057c54741d780022654af1896f0a7e07b20cfc001038207f4204878f00b63b82099d71f116e32aa015c1d7044228b4203802b144e067c0998a2917e6160c115419f844e28a4099c19f0266075a113c02b144e075c11389b90b0a08845168407075608ae9a584c3285e48345154227833e08ac51481d7044228b40158a2728e60f7c2eb8226845700040cf8bb704d1089e512853f02e108860cf82211436075c47595450056289c9478ad1044e26e42c2860710c221547b5878514521b94393976e844f075c47581f91452067c1108a1b2a8a00ac513928f15a2160c303838b10c108860eb928f144200ac513873b258a4b1c4fe817d144507e626d814283af000450e402b8056075c516402b8002067c50e802b01e610bc0f9d7a112bd00ae000878f005628720f2d1f5215e04320ebd42b033f000431d419b9d7e52ec7144173800229da0aec17302b9065e1b295270469063603781b6830f42dc575417386660cc4735415d9eaa0cd4720415382a60c7c198823d1cae0d0471741539cda0c7c1988e87068238920a1c1df1ed604ee0008674826b2fc435f86bb092504ce1ef812da45e030a078c16f02d20c4206cc00114d9032600080c3078a))) (q (ReplayFast.packedGroup 6 0x47c20abc001156d054e30a91f10abe3f5209fc0012ce6002c1119761066e4c94aec9500822f044408e89e0821700044e040f1a60a042436986c901e219649da810b028a047c01c410b82160b6c030410b85f25f649cc88c881e34c140849349007e4edc84181172ac201540a2813f1dfe0df413140cd9d0233fc4f8825510223bd2063d24b209902f600080c6809f013c0ba804f017a0a9c44a86ce817b013c1a686ce809f1bd40278045013e02f2027c04f0b8a172c2e080cc81db00044f340cd819a03a2070c79b0c69013e000804f097a454c4f3404f89ca013c0708b2f0dea03b40908881304503b644082a681c31bd40228215008a02f684e835e809f013c10380038a42000c3d6404f8002138c272920b0ba607fc47682d7017a00040ff88ed018617fc07683eb13362f6414b8bc2804f03ec037832c800b0004002922f0186009c8bc820101c1009e17c87b9245e1e14382800502b21c0c06182230016009c85b8318804f1e149178157009e009a002c005245e056c2cf814302a603c40e181570772042c864963c8217000401580c30f0a0fccbc28181211e415c0d0810a82a70004917815b00561e140a180c30eae05140d38691250e5cdc03d958b031a063c989842907f2054c73b41a78f0a48bc3ab870303be39640d385e706e609c20e1c0fb245e050c07881570772056c0e190c900020fe42148216838703c41dc814510b603c41dc8157245e050c015815b030300041fc8429044903c6000859f0f0a1c14381922f03be6114015873d185259c473e8231076d00162cf87850e061bdc91780c303be0fcc4be82f904ca1ee4b3882230eae001c00581e916fa049400282bf01e20c620adc0010056167c3c28703245e050c06181df07e6056c4be82f904ca1ee4b3882230eae001c00581e916fa04940029845057e08c40b783f1073500163c280050eaa055cbcf86d50d95056e00081f3000248bc4c4802b0b3e1e1406183f302b6060407d806f034e070c614815707725e140859665186a341c1908ce2838700040ad8181034e00ac4c480fb00de1e1429c84eb0386356a0d3c7850e0a48bc435892f0f0a48bc06183c700021e141dc931321e2388a0c0c001245e26243c280c318721a44b9b818100f60634124418faf0a0c6a0c6c19d068251c465f41818002077c27a8989005649dc38280c304920d0473e8c2f045a060461a818f034e07644cd8dd682b700044c487852ce20924000859f0f0a59c4917875718521c0c111800b077243c401589890186063407d412d825a0c5c4be86910d9223c40ad424980020794917840f09ea0a6c34880f301aa092493b802b13820804a43806b1baa0c2467042498002079427a829b01aa03cc31c81950d72296420c802b243e5db43b487f922a6210406c89f729ad06d633d84a30055067e1df8016832b000453c417f80024caa0afc08301f50386652800100560f0c0708e81063e0cc47668e33026e0d9472389f081c300041e183cb00560384719833506423bec76687590eae0d9477a8cff04923a5a070c00107860f2c39981592ce219249bd40d18ea61e1203ac625041218dc38b8074816716f42e68788802f08ac0598a99002e0344b76842f155d034600b97d9002e02cc54c822b132a0bb4b76810901c22abc54781e7080e041450880fb01a214647f990351f5a386a070c01701662a6411596ed215e2abcb78810c80a30bcc0a0401784560fe40af8a1101662a640cf80e1132a0bb40678aa7032a2a842eb891d20b20f8c42e8869155a2fd48ab881b0f9610dc1108aaf002e600c90881770d661c8c02881b501f501460598a99045644bc9f78a8f0b7a171c2e6851b0f164b04b7c80510b3a05fc4e64221801a4b1c75e9485088d06d6433802a833f2a9c0ca8aa102be28440598a9903122abc82c886910362184416885d22ae08ac203857901662a6448f891b3006484435986b50d6e154c394908125ce03ec547845711aa1b6c28b849f0c7e19fc12e9230832b08ac5fa83e31e6a2ab20c4cfff0019057e11581891542057caa28a3682bf2a9c1158aaf033e50cc0598a990456176c2ec815e831307045538195154e416442f883510ba42ac2eb80b3153206245569437019e416c7ff8a8f01f65a3428b845711aa12fc26f418981662a640b1d2c7289a15c42de945682bf2a3c1548aac816713cc0af80b30456058c553815f02fa2a3c9478a3682c7057c2798163016726cc55781b50b6a02ca0b1c16304421acc115815f080a035c0848a8f29ae210c3f39587139a5f64598899482c74c1455082210d6608ac0af840501ae07042798109151e1304287850b132a03ecbec8595139a058c2bf95870fc21f8c8d2883f031213f423b84b52b9a2e445be92188443057c06b8109151e4c14550822101f611e4285885308ae15ec41e882d28f21272110c22b02be035c8f085bf0f3e5a743918a65122e1f848d4802b17e6474a0afc4f3045628440af89b3001a213c55384f31422057c4d98311151e14343598221155a186c9628eef0d920754ac297be82bf0b94553815f06222a3c28682fb0456247482582c117e90c4694782fb955a08861f1822a82bf08ac50882e505f62a9c55784070a8e2a3c0af82213005057e48e85db0bae2ab40af8aa0844322c48c2915704562a9c5578547151e088420f86068443) (q (ReplayFast.packedGroup 6 0x2360f2852300fe0794045c3e50c4603b203bc14317e21c2c31a407185f2070a01cc03d2b3236bc30e81ff044500b62fc887a804f0424b76802d004e00e4048806101be022c17c87b90222045c08e86b326361c8400b80710a0616f408c4071802e42bca57847d01f60afc0298a09142a283412480db12810186153811f028900e601c80fb01e6009c016810900ee051403097a100e101de2ca847d1ece1c52038c03901f603cc013802d02123654a6d87b900e21b1cc094071805a04240139305007203ec2ca847d09664ed432980f08073122c0798027005a04240228039028a5e840304045891603cc046402781661b0401396ed008a157c3784045808a03ec05986c10d7a4c1401380df041a00b4b768109018a15cc24284ff01964c84363860d26fe170404a80ef05f202440308071005656740f0807707ea0bcc17280ff092613ba07fc0170b0e19f43768a7081df03ec2018b0515c2002424d849508de343414a8cce812b032c9bf802704c6025417c40cb816600b435e8642818b02cc01396ed147901160599305005a042423e8595280a57345c880450f7102ce01380b301f63af4bbf90808167009c05980cb260a4d0c06f8a71002e5bb408481950e4a05cc6b586e728f20312065c7890d42220a059c0270166018498280df2dda16f42e085e70a024fbc2b980fb01964c6c11581db07ea05cc2c38a71032a0adc37640cb8b7a4fbc28280270166018404896ed03ce075447981571a9d0316a05845701b102ce05985bd0a0a491c05985bd27de03ec2f385d5295e4c1401380df2dda042498d801700a60afc5048a1506f6099412488570e4a2124a0588a50cf637cc46340b3804e00b4059888d129d02ce28085050abe183c08d81130f71009e982802d028a042401393e7008a11f412f40978d2a0812038c09104d203ea013c02d054e051404b80710166179c9bf87210abe1664090850103d21b1c0134097812e501407d802d028a0a9c084877d018a0e9413e814f0936165c7518448818b025ca0280fb005a0a9c0a2810905f202446c5802b00de03149a185bd2a5208c406586c70c9a1d64441821d084241541a540cb8d9201dc35e8519120e124c06183ed01b10316015877d01f6005c7519480812f501407d802d054e1e1403884ef01160be41348090811700b41034071a80a00b40a280a9054e042403880ff13be0be2038d6ed156203ec0848115152227ec20a402d821200b42f380c501f6022c038809100565de4037809709de2a4204bc109005a031407d80710122022c01597790b7a54a42f382092dda025c364813b0d7a124c06c8a8f15260a245484097812e00b42f180c501f6022c03880cb2ce2179c9758655012200ac03785bd2a5208243638693043a124c0db80c28197025c01685e701da0a7204bc0710122022c04b80e71b4a0612038c08b012e01c471b818480e300b401597d90b7a022c06280fb012e04242f193c70bce0be4065811b0a0a1b1c13780df016219540b984ef00e2042a065c2f90116031407d8097021200b42f193c702a6049c36390c104dd022e01685bd0196140c242808a81970154045c03d018a022cbec8088818b025c084802d0bc64f1c2de847d0b2a4d4c9f784b30d8e03ba04bc109005a178c9e385bd012e4d4cab09404812f5bb404b80f3295e0314089931b002e014c50a81150341031604b802d021216f4281855f018a053c17c40c5805a16f428285030ae6157c35e80ca812f00b408480430b7a0c9c06282a3012e141428186bd0abe15cc01685bd019754a42f385bf0b7608242fc86d30ca20b8c09d82df1cb900b6084818102b2056c065802c804f4d0c00b802b23e24784bd080270246520407d4159819605642c54119a95e42bcaac805301f6282450a8a130672283206dc84726d1032e0c0810904f2036c065827903020564190811902361bd4af6860f01f6157c137936f112d09e60ac818102120d5c19686c884df09e4137849509360a1c6aa432d8642430407443218d9a232c0c2400180025642019c001006500560008014863f0004229431b80020d3a18cc00108350c46000841c85230004148421180020842184c00107110bf600083ae85f7000493c42f380021f02172c00108cd0a6600082988407000410140ff800203fa16dc0012b890b5e000856c85970004ad542c180020b2a15fc00115c50aa60008adc84cb000461f4249800225a2116c0010c6508960008426842f00047bb421580025ada100c0012b9107fe00081fe83fb00041e241fb800207f20fbc00105f907ce00081fa83d300040fb41d9800229ca0e3c00114b1070e0008988834f00041e541a1800228120c7c00107910636000842a830300040c0818d0546071c090872113cd0636000802d0c1a157c28180b313cd00b6084818123c21f3c0ac934305f20a7404880fb005601bc00b867d0c1a16640468d2b1aa635740168cd083031b4c0acd34323c20564328869326aa19ac283415982b21b1c8f88181022603ba0c0c1590c1a16648f881090d8e00040fb80e329e254c40c2415982b247849a180a50ca254a43494159830205648f086512686061498291f10c1a1a4c2cc9529024602cc7518001012203ecb76810900560e1cbbc84ef152610bc5b1418182b204240adc0432a6905660ac86ce8197010c06541598236) (ReplayFast.packedGroup 6 0x35e0b9806b1246032603e81e314261004043c1f9002d01ae043806b155207cc113806700ef273c0b98a6715625bd4618406b810e299c064808700d601dc509406b82122a440138a9b0036005c0b9808714ce0ffc4e781eb00fa0af4035802a819305cc55880270212045454d81c91521021e0438227019205cc1f089cf129e05cc55883fd0d66600c459881b21b600aa064c08703e6089c0b9802107c20c0cb67408782e6009c0848a9b1522021c55881050ede0ff48ae80fa810f09d450981c103d203cc0f989cf02e6248c0dc917f01921f8c41f80270212008408a8a9b15222ac463680d701f6535c3598086819305ccb7a80f302e6248c01381090042045454d8a911562142c26080fb23c2021c1fd81b922fe035c2ea86b307b2152a03bc1c103e6273c0b98a67019207040f981e905c203cc0b981151562006c03b40c9a772005c00d922d156101de0b98017139e0eac0c78fe12dea05ca039c4c103825f642cc807d0a1e034cb6987e3107e5a8c42984f908ee03ec35991e100e616fc5b48215042e1e8a012c0171552032403e84010582299c012807715360f8406b89232da642ac2a2885d152241644808c55154501de554807701b603ec06796d321560f8442e8901111e2a42012c0c900fa005c558801f07c2009206dc1b907f6416c54885d913da50d401540c9802e0feca348815017b5b34015409f85fa2af2002c0bd013e1e1400287072d1602bc36740bd813e00143c2870701861c14010829f0546003c6c1954f030d027e3c28707012a05841978174812b00840fb408b8b3a03ea043d69d0da21ddc3bc857480af050c043800c80930efc834402185f200ac024808b0042015c06188f10286084c0644057813e022c04a804900ae02f406d891511f6100447340db812a027c04580212a8a02f4027802b0752521417087850c461b9437f83f5212e4aec391882e809f160c2be8a9e8043027c17c808b012a01241f580c3009e0b840108a6315562c8405e402185c248bc00b8bf308020084534404f80ae027c1fc8049031a0be4045804f012a00ac5078a0314122854b1f8229141608cc7c6409f80ae027c0d040bda45e005a04fc2f90116013c04a80490056015c0ec81e50522071c06c8417013e06340ca9499017a005c06b8cab025a0a6c53880fb2cee08cc22b8f86817b526473c8017215604b442e888f01f5027e02481c7082e0794045802b0ee21e1404f91d9002e2194b60409f819e035c14d86c32dd6141a04ac08b004e5f6402b8109009203cc943917901f6063c101809f01ee025204fd287004e042408a942b031a0fe494e9010812b2af408581a101b212ac14d404f809e06ac8a9404985f2036c04f82f9015200ac184964b1d4a012404a93d50179036e17c838301be0be202bc2f900ae048406d80df919e03a206dc05702420e0c17c40bd817a03ea02bc2f900ae05e404f82f880af0be437a805701b63a9449e8049029603ea06dc26b05f103460b0893d0305032e1a28806818b049466b807c817b19f400b40b396a220a204ac09503ee1bd46e6811f024212dc07d80b3017a125c77240bd812a07dc6e681211dd502ce04a81f71b9a047c0908cfa812b0a8c6e6409188fa03ea047c3a9005501f604880bd03860174917807d0386264c04789910bae266499d8016811f023c0ff807d038626641fe89930a7e17ac4b78585012a26342ec954722b2261c00b81770e6645448b4955d094e2e2204ac07d038614fc4b78713011e07fc4cc876f07fa22dc8c590d701f6174404a885d22ae4d5c93d8017135a261a04ac993116e4ca4288838d131d023e03e81c31332264c4bf9433184e569c2ec885d132226340eb82c7026603ea03ec07d0386023c0fd897f116e264c0fc80171e6610049478771130e5a744c686c302fa263a03ec07d0385023e0e1808f13225514455408f8386264c45b808f0bae02f494792c50c7226344c3801707261c9c1ef817104421e14704898e811b165407d407fa3c203ea02fc20b000e004402f879080ef1b0c9f7847d0b8e37ec160402f82a200ba033c00d00fe5ddc0ec807700fe071c1fa802b00ce030c0a181fd0602005c708827b07ce042c4018173210a55142988a7080cf0c4401581c703ca019c0858395010e063cb5083111f0a570c39c86d1011703b417c40878d222fc4397859b305a04d438582850c4e1e3203fc08700ba0f8447d82f912ee01fcb83408780ba0f8404382f92eee078c0b58e1125161674041806703ba393c1c283bf02a20d0c41889151216241c015801715a234142868280810f0be4043802b041e082c10682e904523d5a043c2f9011604d4043408ba292021e00b83930056063c4f9407f81a21b3a03bc07f2eee01dc48a82ad05ad01fe03b977703b101de352807f0536071c0f2808d00ee078c0858165011605cc08581c7002e07b415480868117005c94795450c46036453884a50185021e0b280170e4e107cb73946510ba29c4400911306c2025406c407f80fe4bbc03b83e3124501fe03f81e3002e107c0f6808b0416083447d88cd0e4e0fdc15c8086811701fc0f1801703da107c35282ad05520f8c0458a9b012a0e0454840958be2176428684c12c72325cad8408b883e005c1f18a9b14ce273c393816506c220248c290592c722a8c8898a9080ff5284291808b00fd)))) (q (q (ReplayFast.packedGroup 6 0x1f2089c11300f902d605a807c817702ec03e411d823a01f2096c1e300f90086010807c8253006c13f4077883201da02bcacb00ad049e36f82fe8003000416d412580360aba091c01b01d9022624580888243122c23940fb897603ea08fc4b301f5046e25a80fa8233117c07d411788c603ea08ac4ad01f5044625480fa820b129c07d40ff8d2203ea07bc68701f503c623280fa81df118407d40e98d1a03ea073c4b101f501ee03d80fa8103020407d40df8b1e03ea06bc48101f5034e23f80fa81a3166c07d40cf8036258a064c1bb05ea09549af40b78aca407a051c5cd099a1142041c77d05ad01de35c952080e71da43b5979b001901ae287963a80cf104c42640619b824c3470a405381ce0146094807c80773abc1918ebe806700fc02980330cae4f1c780853f060900ce029803f0f0a1d9c32993231e0211d4257803b236e14fc0ef8775069200cca71834a807714fc0ef91b700f64a1c01d806100a20802030c5210ade12e40b480a3028900ee041853f03be148403d82cb03f646e401d95330289014e01f919900a600d44a1801b0056019c030806b023a0a7c3c28705034e1862035c03500ce00843dc40678bd6014c01a831d25d2004c43c951b236e069c2054053807e3cd48cc404d92ae05548494035a7fe1e1200dc035012a006c4b34035806a0134a0c809502e900ee0e7803a806b02540ba8035009b02540c140358036013405b8034809b02540684049800a005a01dc1d103a6108a01ac8810f110096104820d001d007606c851b03b1006e01280210da6007400d40258bda0c9c0fb8174803f147428c8a8c803705842f6802108b5003600f802514ce006c50980351562003403393b700fa2aa401d89cf00922a4474e802a8093007c01a8ab10036284c00693b715520094033807d165a2a6c28a8eee8077007c01a8ab10036284c00693b715520094033807d14ce05cc49181f9002e160c1fb802b30320bc440c919d230a1b9482c95fd1546462c54840358036284c00f8173006a2aa40848105215e04348f389fb1dd100d63c7802500ee00d454d802514ce1cac0b989230b52151c46b900500fa2a4445880fb230a0134b62403582e61e3c00d8a13004a299c00f8923006a01f48e882ed002e30c44e7816b02fe01740b597bb009245b401d87d2806b1e3c00d8a13004a248c010860500ed006e0128035004a299c00f806b1552006c01393b7002e2a6c07d81cd00a601f2035c01f02e601cc035807c80e718040128a6702e6059c0e095e12bd60e140648016804b01cc50981b9003e05cc0678025004e042454d8a91276e31b407d40cf80e6007c09d83b326360326509801f02e6032403e802127ed03265548173166242acb67885d20b25d44b8f8aa315220b1c07d4073803e05cc491817700e62a6c0138aa9013a2ac406483d72a9a2a8c03e85d7267604c400b93750185032607d80731536007c0b9802715525bd4760802100fa1474777409d81ae0032039c01f00e6396c558407380e601f40b9876f07fa16a44268aa902122a42039c01f02e601ae01096f51d81007e0398ab1003e299c93f806b013a284c0f38aa902e601cc558801f14ce078c03e91d1002e16a454d90592ea25c7c5518a9107a603ea04ec01f00e600d6b798ab0803f01ac00f807d03e22aa401a80fb02e6027428b8a9107c2240204ec06b003e01f40f88aa900e62ac40b981e31ed2284a00fc073156205cc00f8a9b013a16a4554409d806a03ec00f8a9b0a2601ac0398ab102e6079c509840901a64c543e28087a8c600aa00fc027003e00d407d8073156201ac0b98aa90b025c7c28e885d10c221a48ab882d0f9600aca31806f019e1dbc1fe98030f261acc2a996cf093e251497389fa803f00d407d806b00e62ac40b98017003e01f40438a1303ce2aa428e89d8810f007c03e80731562005c3928087275a2a6a043c01f0382009c0fd401f802e01cc558817300d607c40f18aa91426154400f8409019100d60358073156205cc0438a13081200d400b809d00fa07c45548551003e032692f802a813b05cc0398087156203cc04e403582e601cc5588087006a027608281fa806b1ccc0438a1300d605bc0b9892303e22aa401a8aa3009a587c548817d153500d604e80c300d607c45548083006a1154b1e409d80d607c455480830772021c509859d00e62ac40b98923128a1f240498aa3229e1acc35c88df1535021e04e8733010e1acc03581e71552078c03e816f00e62ac40b984070b522a6cb0f84871545027603581e7013a2aa2043c06b03ce2aa4043809d802e01cc55881e300fa05cc16c8234810f01ac0f38aa903c601f40b78073156205cc3998087013a5f242d48a9a813b030c03581e71552078c03e8073156205cc29081311545021e03581e71552078c03e859d02de01cc558817312460c1c3e485a9153611f496087d3203d01ce0358923010e01ac0398a1303ce2aa40f1807d0192299c0b9809d01ae2a6c28a977310d2206c16840d78d860c3c875407380d605cc06b807303e20092039c1c103f601ac0b9802702122a6c0398a9081af248c0fc806a819301ac0b980c9155207c40f3801b00fa284caf58016819301ac0b9892301ae0bb406440d78c0201ac0b9892301ae03cc0fd809d03f2005c7038819230a4164ba88aa318aa2a4206dcf290055) (q (ReplayFast.packedGroup 6 0x456443482dd0329034e67c83cf079a3eba060d3fd0182003c45140c18bda077c06090d70b221dd425e81ab0cae003c32140c18212030c2f681df022a0304275848d25aa194c15a84c90842112c0ad804b0f720c9406680208183045400285ed289a030c00d80bf001e005c08b86cd01821af41ef80d2826f04d477740c1801e045c366801b018204542f6944d03be112c0ad984d0d89045e0ef864d201d033628980cc80ef2a5c03b8a62822b077c08a80e9201d04562f6801b0da62364007c01b001d0406099809481df022c2c9812081a70a6c6508194809319f4024409f8102027a007c29f0546003a05bc7d30a05027e03d8022808f04d4098403782da0562014c0370052387201bcea5008e0a7a014ce1f1d4a062c01b80290bf6141c05b855f0ae615c46fe909b08b100de0c586950a26143c04f8cdf17c237b45f18037267208ec1288105022a37d470692f12b09027e07380379bda00dc70c40298cf600a4269851b0a32135c07f8a97260a02349bf829b0056005c0068a9507521b9c6d840299d4a027c6f686472b7a21f485d8cdf1bfa00a416482cd04a237d470a957f1c19027e7528ab9059e027c01b80e71bde0b246fb409f8a3a2a5c0848a8880c3027c1128060819b147454b40ab81a603ea04ac095015502c6010803c815700f406680312636076401080cd015600c4777851b01fe02c406c40cd806203161f18005001902ce1148a62815700c498d80051dde00f402c8020806300c401e40598a3a0b5a018c059012a306c60c8eef0d8e00ac77b8ef900623a0405580371dd2039c08a8cff019a27c4b32825106263b5a01bc64709a600da055c0591dee3bbc04a80311d02191c3638ef90d2a00ac01085130a3a01bc62b8cff10fa2ae402290bb1d2e5bc47648239003e2a5c7198ed72f3a4b9a018cef700420a8c14e8d8706563ab4081803119fe3ba401f80550112039a02cc059015602c404ac095007902c677a8eef0d921b4c010802b016633fcacf8e97047a091c7408ed7054613ac07781170162088c19b8c10816709540818e810546361a055cef5056e005a02cc03d002e3bbc0108059005602ac00687210d9202cc546843901b21b0c1d48235152502ce77b87850a36143c26c84d3122a2a5c6c38ee90d8234540a0964281570084777807d0a36143c1f181d9010b009c14d407d87c6036202cc01b039600346c383ef0156036201ec02b001300f467f80091d2e0904760403d807a0024776403d807a00246984043828e05a40d7403d807a5d843c2803b801a3bdc008c77f1df500260048ab9001219b48668009018a0044141828c8023002433695992da10026008803b008660a4004803b19d60044021982900fa41dc01d8011008660a404283da8087090c11b8e7a801300ec675807d20ee021401d8179079a002201dc0b3008600ec03e810100b20a8483b83da80b3040403e80b3008600ec008818500b200f4104958b06d204dc0118267001256741e682c2826f3aa41b78369030a00241e68edf1db60c8c3bf80c3001a0d0c09c41018166010c01d801102020614a1180c482030a84677825b2e4d02ce021830d12921b32021c07d002202cc7548043026e090c0808e90826f3bc4080c77f0f0a003201dc01100fa0a940598ea90076010e74a82431de500ee03e8337002200ec4f286e5066e4324059803d00863bc46c28ee50efe13740069395020238bc74f8276820304dc69d4043848635ec7458e910efe1174294852b08761fa201dc07d066e004402182230c3a00ec08080b38166096c67641018c4218740cb40b39d1e090467d403b802201f401d835d0fd20cd4061403b833a43ba008c07d1d7205f462d8e85047a39c400894f5002206147548ebf1d761dfc19b955b001900467548ebf007a571c75d82931afe1dfc0068011066e328c8648e9f03363ad49ca81c480233afc75d877f001a46bc1048c0118063abc01d83cd1d6605fc3c5875b0ee21a84008805b020205dc059417f9d7e1dfc00685ed0bd64f1c75a84dd1516066c1a180c282fb01f40428eaf02fa0da41e68eb282fb0214ac595bf19d60314ae394f4810b01f41b282a52b1633aa01cd58b02de00e203ec0851d723ac412e8cf1048e01f47424085810a0964121821b00fa3a22042cecf04ae08fc67d8e8f00fb016411886730d990026a118eaf00fa0214763800900563b1412c90771d85021655c807d80563abc67980c5049a571c739400987ea0f6c09183cd005601f414e8e7304a63b0c004825519e500266038c0500b25664ac591070cee09c4004802125e206a4042407d80560f34757825900fa3b0a09cd1af027101f615483cd1d5e301c60283f507b60dc41b7802b2136096c1278cf31ce6016488381a9007a571cbbf808500f905e676c8e77049e3aca0b9c09128ad047e0488b328067047c01980fa8287131c0a141718dce147c393905d26ba378c4488069091e115448984770235059e02c808880ef2d5c03b4165966e15dc044811082ab03fc0aa402f8b2600ba0afc5930046149c0b4951482b7194c090415981ae15da0aac091023d054e068809101f5053e06f81190a79052e83983b11d6d050e048850281e70f8c006408981e60222042c0f3010903ae07980ea826b03cc0fd413381e6089a095c0f303ed01f6095807c8263057c03e40bf817e) (ReplayFast.packedGroup 6 0xac03880591fe501c61758046807b011c01582eb001e003401583e31fe604240ec803d008e051c0b585ff0a2a147414d80f7023e0244045814d02ae1bc41758c711fd20b140938576807b042402381350079014e084803b804a011a01cc0471d4a04ac025401b89d63a9426890491e96412c820801b052e025a012c1350129006e80e83291e95003e2f6801b001e0b5200dc04700360bac015401b8da6006c01d8109000a005c94780a90182260c2f68025008e033c01c805309ce06ac83d853f0b4604f49d785df0dca5d845e586690cda03dc1bf80cd00e2013ca64807900ee2aaa03cd71f10c221a442a87cb0e8e5a64087849913762982038c2fb03b229c414d9801032901367fc877f1ff9011e0918047004200ea025c00309d5011e09180be8087022c098811a8083023408d403b89d6000c3dc40359e963e5411e9046806318c436f86d7081a010429b818f243607f2017c317009a38fa011c6d70e2d00760cf80c2802b092c1698015196a07bc5cd4015a5e25992008c13b0e1a056a001d0c900864f1c008916f0062010c9e38011006a003400a801d053a0a8c32b804b08e2037c0018023026a0082011c15102d604b40d89761066e13bc8d380f501a63eb4056400380864f1c00880150cae012c23880df006a07fc00182091286068c0c881310222059401181510076082436486b30cde00ba01dc7012b2500be00682e326de0f8c14c40238e6a425c364401d80864f1c32b804b08e200742f1807e803b00740088043278e195c0258471006a00ec011867b01ce00bc0158017001a011c0ec81c70342160c3f54047808e283c53196c124763e92023c5832dce21844348855103647eca1a8a02804700f401d801d0022010c9e38657009611c406f81ff00060824023802f2cca00ac09a8b8b0196064c2e0813f048a035c01180b5014100ee02193c70022054432b804b08e2037c0ff8003041205ac01d83450e0214d403d81af0362027c096894302ca06f404986d08077007402193c7002205ac0a88657009611c406f81ff0006082490d85bd0da6039c082977b101e00bc0d88337137e00ecaa586cf0c5e02dc362403ba32a425c367401d80864f1c8b780118086004401580150076042c00e80a7006a00349e3870d0cae012c23880df03fe000c10480ab00e21ccc0bb807880e301c401540ab801a00ac10483b300e3071c4058057032900760388133003a3bba01dc043006a03ca00ac043267d0046021803b00224cfc0994011805600540218035001a012c76b8ef72ec20042049c69d0cde0b8a01dc043278e195c0258471006a07fc001803b0125029e0f980088127037c053930500560054006801703e60b5c20f83e30156065475b809281575b64430885510ba455c39293690e9e01c4359867b0da1029e01580151dad024e015966505223e1201dc043009600d4bb0803b00864f1c06585bf00965d8432b967321f2063c01581f32212055c0258043278e195c23880df03fe000c01086d301ce0414978836b1fd2353c1208f8c8087042401cc039063e010c058407bace20cfc98840798ec604142bb40538546051c0154043820200e6029804301ce01e4029804301ce04c401c8657009603bc0ff8003041213b49f184c90996027ca35816906160594171866f0d91010e01c86570096048490d86e501de05040a893730a7e0424029806903fe000c22a802b001a005c33e807b017e024c05390c30085029e33e858700d2069423b84a1105a428443088992dce1d241d481d88127161c39193e50e8e04b44488899113642ac850918509425b9c2aa81d92286283a03dc02b0cae012c0909373002e19f42c380ef0a7e07fc0018089166e1c8c3a3889b230a5c7c16b406187c60a6a029c1090412014c25e82a30d9e1b4c3d585d1009600e432b80ef03fe000c104869b01c21b84b2a877b28d6486c36e8121006e1f5425e4053809600e432b80ef03fe000c10480610d9e014c0c280bf0b4643a40ac813503a6034c19b957880a70a84a78805280c3012c01c865701de07fc104802105460a7496a807b2e661e7403081f502d61b2432b8003041252c440780a705c501ee01c804b05464b54010865701de07fc00182090d8e4f8c276869d099601ec090802f028204e40af802b019a113203dc20901f602ac2b880d705c6008c03d80928073195c02580ef08aa16f42df84e50bca17a42f6812102fe05f414e803901c61b1c07d97c102f2005a071c657009603bc0ff800304125ccc364879d020a03dc28082e300c205ac2bb80a78c621b7c14780d280c3565c030407baec21b8a01cc657009603bc0be8003007217a40908111053a0b8427285e50bda05fc006802b0baa17042de820905ae0f8c053807b01c60a6c28a816c81c7047c07181952866068203dc07b013e03aca359529263e1af43a640a7814e050c04f829b05f62f5c28a82911be105f627285e9207e05f20bfc65700960484098802102fb06146d2805282f3003416b83e3267a29c2050c1850142014a0b6c0c71fe60cfc14e95c08087195c02580ef0086195c02580ef0412008c0b68159013e04840a091fe82b306b4b3981b2828f04cc0044141aec259cc8c741398096195c077816d243605441a281b0822f0d9c96b408581b200742878084822b04540ec8aab05d2218a08acad10c0e))) (q (ReplayFast.packedGroup 6 0x2e00a805d004200d400a83e3001a00f40078021002600a44bb8035002a00b484b8ffb00360f8c31a80250002002c162809b127a5654a0d86cb1ff23cac4948d372afe2bbcaa14013802a0bb4000400b8002002c009802100520c0c00a802d0629002e007801900165652014c00f0002072c0ba4021807200a400b80150026008401583a905c20fe421b881710aa0b5caa28785258a013c372969914c500e60078039003600840098001025600ec00f843902e61b0c0c485cd1c1500ee0158029002e0054000977310d2206c1fc96cc8073009400980012ea221a440d814b0052005c00a800100560aa4b664035801e008400a80130002241c48a82ef11f6176406d401b802a00240098e5b001e00d41548021002a006caa28785289a013c37285d500722a3454b8a63153e17cc26096990a3e2244400930b04f600aa01cc0150002181c434881b017900d600a816301e500960148017004a004c01080010266396a014c0c500290096010800102661d040f6818f1dad0086a15801b801a0f8c00ac00f0026000406c81e500ae005c00a8027285609d4006829b038e006c5cf883b107a421442b8a71215e16342f181e72536042a00dc015004e0a6c2f9801304ea071ca15800d03ca015c00b808d260a5e8453881ed02e2042a00ac00f000202147778015038e004c0f28057002e0004139800f00260004099816b002a079402b80850bfa022c00d80910d8606240b9936f03aa03942e385cd0822545407480fb06360c440d18f7c8037003c00a81c70026079402b801703b2160c06c8001010a54ec393885d1072200417d829b2d92155418d831105520d8a00ac00f01b20004042801303ca015c00b81d90b0654ec42e8839084a05dc39d809d05f60a6ca6b88532d921acc23b980b2aee022c0994013801e0004009802705ee565c5ef942b001a1db41f180d903420c6414d85e102f5004e012800080235fbcc014009818a005a000c02b00420004004400781a20552000c123004200ec003801b0ca2082401088a30e7a00340008011001e01f2008c00309aa047401a802a800f003c000801b0042004c01c8007005203640f28041002a0b8c26a86cf02264c5c35986bd212e0acc14c81290022005a020c021007702bc01086ce8053000400d8021005600a401d8043023a0102021c02107be0f8c061800d043248bc3c280172ec20ea47f08f850482351a020c0212f1e03cc01ec78511461b3c0c2869f0bbd00ee01086eb07c60474092800c80530824155811d0dd5004e00780290036000400380210056004c01680d9006b00d401d8ff11ff2134c7f9403b8562090469795c7281900d67cc8f8f09a63e52016c62f0c6e18a41f183df001a0aec0614013801e00a400d8001000e18bc31b8629023a5e3c15d800d09aa01f2003c00f0042000c4a186eb0055000600d866d04620194003822f2b3243340158013004200b40008035007a00ec29080df02364bc400189ea807b003c00b802b00360084ae5804f0076010c0f981bf02ae045201dcd3d007325dc8d6813a806b003c000866d0462018c003822f000a03fc3458733294e003409083e301b20a6c1368a70805b003c00d866d0462018c0328007045e566401093052b96010401a87330b2e00b201ac66d1a7a1b3c32880ae8027006c0108035022602ec013866d041608c411780132ade33042de85cd014a1b0c3c4892102ae00344bb80a3002e0f8c00840358cda4334acc8050805318bc01086428023003c008401b80421b4a00ac0211145004606c81950b560762007c00f0052004402393e3009600e400a8053006a011400d802a806b014c00a800f005200e402593e30022011c04a802b00364e1c044816700aa00d200dc0c90496570cace836900bd005600780290072012c008801b011600ac04a803b006a567cace8065002900d600780290096004402380c9006a0b9c0d180f90e6100ee014800f00960514a78803980221b2201bc08b0201008e1348d5a801f00443698109008e0404014802b053e0a8c00780b90022011c364803b0046092cacf8035006e0b5c116813b0a3a0c1c04f40378022003c015800d006e0f8c1884037849601a47cb8f0f04a624d2011c0110d9200ac01180c9238e609c0694029801e03b2008c0110037011c08481008023004400d80238346025200dc011070a19ec007801b002e008c01486e50e92226c8c28109001a5b9c0414029808e00ac037808b01d203dc084803b0bfe006c007800d0022031c08180fd020e02548d38199231e01d402686c7007204ac14f814d188e00a420681d5171a18d408b80368047003c00684ef007a022c07480f71736042401d816b0bfe006c011811b01ae03a427581ab281e01642f4846b029e0ed404c814905150166008800f008e429438d871728d60d1431b87d502560582011c00f0232008c407403d801e356c084801b001a011c0668ecb1a7a1934277401b8056003c0068011008e1d6407f801b00de13ba00dc011033a1d041df8759003a5e3c0ae40118212003c023800d007a1b1c16b80110a3a14540a680608023003c006803d0212004400b82d70bb600ec363801b203a193c1f182110b6e25340ca4011807a00ac363800f001a011c07f806f00b2006c6ad80c7270e004202cc109001e0164023403d8212003c023803d01fe) (q (ReplayFast.packedGroup 5 0x5d2c42e800903b20a64b1c80050b06005a004c00f000603640058195000201ac41f88af00e655b2003c00f00060024005819501b2000401381d9000e223c2c0885d10be21848ab9085105a0044002800d2362071c9088553036a0f54372894102761c345384011801e000c01381d901b2176400580110329001e0078027000603640ec85d9001606540038011929a005a003c00f0006009c0ec80d90012000409b816b01224dbc003953b10ba455c045800b032a0014012800d2362071a003c0910006009c0ec85fb03ca160c2bc801714e2001c07880dc8013003c00080030202009c14d800b032a01cc03380d88007000400a8101001200ac00780150002000c00f8013151a0bb40378ff31ab61b1c4a18ab920961354ab097be8013017400780150002000c00f8023005600441d480088023003c0158317002a0004001801f0026004453183b12036012416b4011801e00ac00a80010006007c1aa833b0452562c00e8f7c8007003c009800b002a2aac2038a8d00020bb4008850f152e0244010801b14c6000c019800d27be00ac459838f2449000e00780150026006c531801900422a3400080110a1e2a5c048936f0bf62454176800b01fe03a407b801700562bec17195eb01661494507816b0aee087c00180810052030c0fe978f005d000e0078013002a245454680010022143c54b809126de03a407b82e3004214942fd80190036298c07f80172bd6283c0b585770dbe002c10f83e10236000c01894b5081900a601580170cf601a47b6826130b61fcc027889923f5006e0078019004200540098a8d000200442878a9701224dbc2fd891502de006c07480f70c62575c171401b801e00540098a8d000200442878a970042006a012c00f02de02442fd800501fe001c0a9873307721ea401f8b89256a0e8200cc0150026272c000800b15560bb4c0680188043004c005801515560004176808b01a2272cc068016802300540008037002a004c0088a9701224dbc48a802101d203dc01682e28043003c009801500222a5c00dc09100660b5a008c00f0026002c00a8aab080e2a3400086b9243a154c0084019802e001416b4015801e009c000800b002a2a4c54e850f01aa0064552801b00420234bd086151c36274446290b306da00aa010c00f1526177427b857b08ae01a4036812f0a5e1c644e8401b801e0004013800b002a2a7406a8a930a1e565c70d4019801e0004013800b002a2a7406a8a930a1e178c03f8b9f10861f2c043401581e6101c013800b00020054086923f05ee565c02d8e14802b3cd402e40138012023c0008235001e00040058a932ea221a440d82ed2311) (ReplayFast.packedGroup 0 0x140078003010a0002002c00f0016000c0ca80d90002001c14d82fb0d72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39369 : (runProg 6 (evenMask 217) (s39369,get4 s39369 0) p39369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h84 h87 h93 h104 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39369 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7695,(R u1 Z5 1)⟩,⟨(R Z829 u78 78),(R (R Z5060 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1578,(R Z6246 u16 16),Z1578,Z1578⟩,⟨Z2435,(R Z7112 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z182,Z3817,Z182,Z182⟩,⟨Z1102,(R (R Z5160 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u107 Z1819 107),Z6526,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z365,(R (R Z4152 u14 14) u78 78),Z365,Z365⟩,⟨(R u29 Z1255 29),(R Z5374 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2043 u104 104),Z6779,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2982,Z7400,Z2982,Z2982⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1411,Z5972,Z1411,Z1411⟩,⟨(R u43 Z2247 43),(R Z6922 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3179 u64 64),(R Z7527 u118 118),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7760,(R u65 Z32 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1605,Z6304,Z1605,Z1605⟩,⟨(R u113 Z2508 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R (R Z5180 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1861,(R (R Z6628 u64 64) u128 128),Z1861,Z1861⟩,⟨(R u113 Z2725 113),(R Z7325 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z393,(R (R Z4180 u14 14) u78 78),Z393,Z393⟩,⟨(R u30 Z1313 30),Z5437,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6802 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2998,Z7423,Z2998,Z2998⟩⟩,⟨⟨Z607,(R Z4791 u84 84),Z607,Z607⟩,⟨Z1427,Z6034,Z1427,Z1427⟩,⟨Z2294,(R Z6965 u104 104),Z2294,Z2294⟩,⟨(R Z3260 u128 128),Z7573,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z66 65)⟩,⟨Z995,(R (R Z5100 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1672 u94 94),Z6360,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z4004,Z292,Z292⟩,⟨(R u23 Z1157 23),(R Z5207 u84 84),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z1892 45),(R (R Z6708 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2819 120),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨Z1343,Z5667,Z1343,Z1343⟩,⟨Z2205,Z6843,Z2205,Z2205⟩,⟨Z3052,Z7463,Z3052,Z3052⟩⟩,⟨⟨Z724,(R (R Z4911 u14 14) u78 78),Z724,Z724⟩,⟨Z1458,(R Z6108 u16 16),Z1458,Z1458⟩,⟨(R u109 Z2317 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3378,(R (R Z7611 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1014,(R (R Z5132 u14 14) u78 78),Z1014,Z1014⟩,⟨Z1769,Z6450,Z1769,Z1769⟩,⟨(R u49 Z2579 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z4100,Z335,Z335⟩,⟨Z1201,Z5274,Z1201,Z1201⟩,⟨Z1965,(R Z6748 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2937 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,Z4632,Z512,Z512⟩,⟨Z1383,Z5763,Z1383,Z1383⟩,⟨(R u107 Z2229 107),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3101 u128 128),Z7501,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z776,(R Z4949 u84 84),Z776,Z776⟩,⟨(R u30 (R u29 Z1521 29) 30),(R (R Z6166 u64 64) u128 128),(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u45 Z2337 45),(R (R Z7062 u16 16) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,(R (R Z7651 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R (R Z7711 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5065 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,(R Z6254 u16 16),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),Z7132,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3843,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1106 30),(R (R Z5165 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1833,Z6550,Z1833,Z1833⟩,⟨Z2662,(R Z7310 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4160 u14 14) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1284,(R Z5380 u84 84),Z1284,Z1284⟩,⟨Z2048,Z6783,Z2048,Z2048⟩,⟨Z2986,Z7406,Z2986,Z2986⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4758 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,Z5990,Z1415,Z1415⟩,⟨(R u43 Z2251 43),Z6932,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3208 u94 94) u118 118) u128 128),Z7541,(R (R (R Z3208 u94 94) u118 118) u128 128),(R (R (R Z3208 u94 94) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R (R Z7768 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u23 Z941 23),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6318,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R Z7176 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R Z1144 u118 118),(R (R Z5185 u14 14) u78 78),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1867,(R (R Z6650 u64 64) u128 128),Z1867,Z1867⟩,⟨(R Z2756 u56 56),(R Z7329 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4186 u14 14) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u30 Z1318 30),Z5442,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2155,(R Z6812 u104 104),Z2155,Z2155⟩,⟨(R u43 Z3011 43),Z7429,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z611,Z4800,Z611,Z611⟩,⟨Z1431,Z6048,Z1431,Z1431⟩,⟨(R u45 Z2301 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,Z7583,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R (R (R (R Z7839 u64 64) u104 104) u118 118) u128 128),(R u65 Z70 65)⟩,⟨Z999,(R (R Z5118 u14 14) u78 78),Z999,Z999⟩,⟨(R Z1676 u128 128),(R Z6386 u118 118),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4032,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1161 23),Z5240,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1924 109),(R Z6715 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R u120 (R (R Z2887 u104 104) u118 118) 120) u128 128),(R Z7350 u16 16),(R (R u120 (R (R Z2887 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2887 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z489,Z4430,Z489,Z489⟩,⟨Z1353,Z5684,Z1353,Z1353⟩,⟨(R u43 Z2214 43),Z6856,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3074 u64 64),(R (R Z7475 u104 104) u118 118),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4915 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1464 u84 84),Z6126,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2323 109),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,(R Z7623 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5137 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1774,Z6476,Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z348,(R (R Z4124 u14 14) u78 78),Z348,Z348⟩,⟨(R u23 Z1206 23),Z5289,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z1991 u104 104),(R (R Z6763 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2959,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u107 Z542 107),Z4704,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1391,Z5776,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z6888,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3105,Z7507,Z3105,Z3105⟩⟩,⟨⟨Z811,Z4960,Z811,Z811⟩,⟨(R u30 (R u29 Z1528 29) 30),Z6186,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u109 Z2360 109),Z7069,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,(R (R Z7666 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R Z7742 u104 104),(R u65 Z24 65)⟩,⟨Z883,(R (R Z5070 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z6272 u16 16) u104 104),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R Z2484 u128 128),Z7149,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R u30 Z1110 30),(R (R Z5170 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1843,Z6562,Z1843,Z1843⟩,⟨(R u120 Z2671 120),(R (R Z7316 u16 16) u118 118),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z380,(R (R Z4168 u14 14) u78 78),Z380,Z380⟩,⟨Z1304,(R Z5387 u84 84),Z1304,Z1304⟩,⟨Z2054,(R Z6789 u118 118),Z2054,Z2054⟩,⟨Z2990,Z7411,Z2990,Z2990⟩⟩,⟨⟨Z596,(R (R Z4762 u14 14) u78 78),Z596,Z596⟩,⟨Z1419,Z6010,Z1419,Z1419⟩,⟨(R u107 Z2271 107),Z6936,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3232 u64 64),(R Z7552 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R (R Z7802 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5090 u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6332,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7186 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3885,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1149 23),(R (R Z5192 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1879,Z6678,Z1879,Z1879⟩,⟨(R Z2760 u56 56),(R Z7333 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1324 30),Z5610,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2178,Z6819,Z2178,Z2178⟩,⟨(R u107 Z3033 107),(R Z7440 u118 118),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z615,Z4868,Z615,Z615⟩,⟨Z1442,Z6074,Z1442,Z1442⟩,⟨(R u45 Z2309 45),Z6980,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3335,Z7589,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R (R (R Z7850 u64 64) u118 118) u128 128),(R u1 Z91 1)⟩,⟨Z1003,(R (R Z5122 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6400 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4056,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1165 23),Z5253,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1943,Z6726,Z1943,Z1943⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R Z7358 u16 16) u118 118),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨Z501,Z4492,Z501,Z501⟩,⟨(R Z1358 u94 94),Z5699,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2221 43),(R Z6863 u104 104),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3078 u64 64),(R (R (R Z7485 u64 64) u118 118) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z752,(R (R Z4920 u14 14) u78 78),Z752,Z752⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6140,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2327 109),(R (R (R Z7033 u64 64) u118 118) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3432,Z7635,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3794,Z161,Z161⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5151 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1780,(R (R Z6490 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z7295 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4130 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1218,Z5304,Z1218,Z1218⟩,⟨(R (R Z1995 u104 104) u118 118),(R Z6767 u16 16),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z2968,(R (R Z7388 u16 16) u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z551 107),Z4734,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1395,Z5802,Z1395,Z1395⟩,⟨(R u107 Z2238 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3134 109),Z7512,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z821,Z5000,Z821,Z821⟩,⟨(R u30 Z1537 30),Z6214,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7089 u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3506,(R (R Z7672 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z7753 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z926,(R (R (R Z5075 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨(R u23 Z1590 23),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2496 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R (R Z5175 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1853,Z6610,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7320 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z385,(R (R Z4172 u14 14) u78 78),Z385,Z385⟩,⟨(R u30 Z1308 30),(R Z5411 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2062,Z6796,Z2062,Z2062⟩,⟨Z2994,(R Z7417 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z603,(R (R Z4767 u14 14) u78 78),Z603,Z603⟩,⟨Z1423,Z6022,Z1423,Z1423⟩,⟨(R u107 Z2275 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3237,(R (R (R Z7563 u64 64) u118 118) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R (R (R Z7814 u64 64) u118 118) u128 128),(R u65 Z62 65)⟩,⟨Z991,(R (R Z5095 u14 14) u78 78),Z991,Z991⟩,⟨Z1656,Z6340,Z1656,Z1656⟩,⟨(R u113 Z2520 113),Z7191,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z283,(R (R Z3980 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1153 23),(R Z5201 u84 84),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1887,(R Z6694 u118 118),Z1887,Z1887⟩,⟨(R u23 Z2807 23),(R Z7338 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z455,(R Z4262 u84 84),Z455,Z455⟩,⟨Z1336,Z5616,Z1336,Z1336⟩,⟨Z2201,Z6831,Z2201,Z2201⟩,⟨(R u107 Z3042 107),Z7448,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1449,Z6090,Z1449,Z1449⟩,⟨(R u109 Z2313 109),Z6996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7596 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1007,(R (R Z5128 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1754,(R Z6436 u118 118),Z1754,Z1754⟩,⟨(R Z2574 u118 118),Z7246,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z328,Z4076,Z328,Z328⟩,⟨(R u23 Z1171 23),Z5268,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1959,Z6735,Z1959,Z1959⟩,⟨(R u113 Z2924 113),(R Z7372 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4584,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1365,Z5756,Z1365,Z1365⟩,⟨(R u43 Z2225 43),(R Z6869 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3093,Z7490,Z3093,Z3093⟩⟩,⟨⟨Z772,(R Z4939 u84 84),Z772,Z772⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z6156 u118 118),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u45 Z2331 45),(R Z7054 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,Z7645,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,⟨Z1098,(R (R Z5156 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u43 Z1789 43),(R Z6510 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7301 u16 16) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z357,(R (R Z4140 u14 14) u78 78),Z357,Z357⟩,⟨(R u120 Z1243 120),(R Z5353 u84 84),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2020,(R (R Z6773 u16 16) u104 104),Z2020,Z2020⟩,⟨Z2975,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z558 107),Z4748,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨(R u43 Z2243 43),(R Z6917 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R (R Z7521 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z825 u78 78),Z5028,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z6230 u64 64) u128 128),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7103 u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3542,(R (R (R Z7684 u64 64) u118 118) u128 128),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R (R Z7696 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5061 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R Z6248 u16 16),Z1579,Z1579⟩,⟨(R Z2456 u64 64),Z7115,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R u30 Z1103 30),(R (R Z5162 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z1827 107),(R (R Z6530 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z7307 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z366,(R (R Z4154 u14 14) u78 78),Z366,Z366⟩,⟨(R u29 Z1267 29),(R Z5376 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2044 u104 104),Z6780,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2983,Z7401,Z2983,Z2983⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4753 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨(R u43 Z2248 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7529,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7761,(R u65 Z34 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1608,Z6306,Z1608,Z1608⟩,⟨(R u113 Z2509 113),(R Z7173 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,(R (R Z5181 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1862,(R Z6638 u118 118),Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z396,(R (R Z4182 u14 14) u78 78),Z396,Z396⟩,⟨(R u30 Z1314 30),Z5438,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6804,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7424,Z2999,Z2999⟩⟩,⟨⟨Z608,(R Z4794 u84 84),Z608,Z608⟩,⟨Z1428,(R Z6040 u16 16),Z1428,Z1428⟩,⟨(R u45 Z2298 45),Z6966,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3261 u128 128),(R Z7574 u118 118),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R (R (R Z7829 u64 64) u118 118) u128 128),(R u65 Z67 65)⟩,⟨Z996,(R (R Z5101 u14 14) u78 78),Z996,Z996⟩,⟨(R (R Z1673 u94 94) u128 128),Z6364,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2527 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4012,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1158 23),Z5221,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z1898 45),(R (R Z6710 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2821 120),(R Z7343 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z480 u14 14),Z4340,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1347,Z5669,Z1347,Z1347⟩,⟨Z2206,(R Z6844 u118 118),Z2206,Z2206⟩,⟨Z3061,(R Z7464 u118 118),Z3061,Z3061⟩⟩,⟨⟨Z736,(R (R Z4912 u14 14) u78 78),Z736,Z736⟩,⟨(R Z1460 u84 84),Z6112,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2320 109),(R Z7018 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3380,(R (R Z7617 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z5133 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1770,Z6454,Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z7276,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z341,Z4104,Z341,Z341⟩,⟨(R u23 Z1202 23),Z5275,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1976,Z6749,Z1976,Z1976⟩,⟨Z2942,(R (R Z7377 u16 16) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,Z5766,Z1385,Z1385⟩,⟨(R u107 Z2230 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3102,Z7502,Z3102,Z3102⟩⟩,⟨⟨Z808,(R Z4950 u84 84),Z808,Z808⟩,⟨(R u30 (R u29 Z1523 29) 30),(R (R Z6168 u64 64) u128 128),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u109 Z2356 109),(R Z7065 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7660,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5066 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6256 u16 16),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7134,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3847,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1107,(R (R Z5166 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1837,Z6552,Z1837,Z1837⟩,⟨(R u120 Z2665 120),(R Z7313 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4162 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1290,(R Z5381 u84 84),Z1290,Z1290⟩,⟨Z2050,Z6785,Z2050,Z2050⟩,⟨Z2987,(R Z7407 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4759 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,Z5992,Z1416,Z1416⟩,⟨(R u43 Z2252 43),Z6933,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3209 u94 94) u118 118),Z7543,(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7797 u104 104),(R u1 Z39 1)⟩,⟨Z960,(R (R (R Z5086 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨(R Z1621 u93 93),Z6320,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2513 113),(R Z7177 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R Z5186 u14 14) u78 78),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1873,(R (R (R Z6669 u64 64) u104 104) u128 128),Z1873,Z1873⟩,⟨(R Z2757 u56 56),(R Z7330 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4188 u14 14) u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u30 Z1319 30),Z5494,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2175,Z6813,Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R (R Z7433 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z612,Z4848,Z612,Z612⟩,⟨Z1432,Z6054,Z1432,Z1432⟩,⟨(R u45 Z2306 45),Z6975,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,(R Z7584 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R (R (R Z7841 u64 64) u104 104) u128 128),(R u65 Z71 65)⟩,⟨Z1000,(R (R Z5119 u14 14) u78 78),Z1000,Z1000⟩,⟨(R (R Z1677 u94 94) u128 128),Z6392,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),Z7230,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4048,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1162 23),Z5242,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1925 109),Z6716,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R Z7351 u16 16),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z495,Z4432,Z495,Z495⟩,⟨(R Z1354 u94 94),Z5685,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2216 43),(R Z6857 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3075 u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4916 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1465 u84 84),Z6130,(R Z1465 u84 84),(R Z1465 u84 84)⟩,⟨(R u109 Z2324 109),(R Z7027 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R (R (R Z7629 u64 64) u118 118) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z158,Z158⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5148 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1775,(R Z6478 u118 118),Z1775,Z1775⟩,⟨(R u113 Z2604 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1207 23),Z5290,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R (R Z1992 u104 104) u118 118),(R Z6764 u16 16),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨Z2960,(R (R Z7383 u16 16) u104 104),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z545 107),Z4708,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z6889,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3108 45),Z7509,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z812,Z4961,Z812,Z812⟩,⟨(R u30 Z1530 30),Z6190,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2361 109),(R Z7078 u118 118),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,(R Z7667 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7743,(R u65 Z25 65)⟩,⟨Z894,(R (R Z5071 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z6276 u16 16),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7150,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,(R (R Z5171 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1847,(R (R Z6566 u64 64) u128 128),Z1847,Z1847⟩,⟨(R Z2678 u84 84),(R Z7317 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z381,(R (R Z4169 u14 14) u78 78),Z381,Z381⟩,⟨(R Z1305 u93 93),(R Z5388 u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2056,(R (R Z6792 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2991,Z7412,Z2991,Z2991⟩⟩,⟨⟨Z597,(R (R Z4763 u14 14) u78 78),Z597,Z597⟩,⟨Z1420,Z6012,Z1420,Z1420⟩,⟨(R u107 Z2272 107),Z6941,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3234 u64 64),(R Z7555 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7803 u104 104),(R u1 Z43 1)⟩,⟨(R Z986 u84 84),(R (R Z5092 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1625,(R Z6334 u118 118),Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3886,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1150 23),(R Z5196 u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1884 u104 104),Z6682,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2787,(R Z7335 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1325 30),Z5611,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2195,Z6822,Z2195,Z2195⟩,⟨(R u107 Z3035 107),Z7442,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z616,Z4873,Z616,Z616⟩,⟨Z1443,(R Z6078 u104 104),Z1443,Z1443⟩,⟨(R u45 Z2310 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3337,Z7592,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R (R (R Z7851 u64 64) u118 118) u128 128),(R u1 Z104 1)⟩,⟨Z1004,(R (R Z5124 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6412,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z7238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,(R Z4060 u84 84),Z309,Z309⟩,⟨(R u23 Z1166 23),Z5255,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1955,(R Z6727 u118 118),Z1955,Z1955⟩,⟨(R (R u120 (R (R Z2892 u104 104) u118 118) 120) u128 128),(R Z7359 u16 16),(R (R u120 (R (R Z2892 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2892 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z505,Z4568,Z505,Z505⟩,⟨(R Z1359 u94 94),Z5706,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2222 43),Z6864,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3080,(R (R Z7487 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z753,(R Z4921 u84 84),Z753,Z753⟩,⟨(R u30 (R u29 Z1472 29) 30),Z6142,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u109 Z2328 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,(R Z7639 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3797,Z164,Z164⟩,⟨Z1095,(R (R Z5152 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1781,(R (R Z6492 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z7296 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,(R (R Z4131 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1227 u56 56),Z5305,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1996,(R Z6768 u16 16),Z1996,Z1996⟩,⟨Z2971,(R Z7390 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z554 107),(R Z4735 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5826,Z1397,Z1397⟩,⟨(R u107 Z2239 107),Z6905,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3137 109),Z7514,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z822,Z5022,Z822,Z822⟩,⟨(R u30 (R Z1545 u14 14) 30),(R Z6218 u118 118),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7092,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3512,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7754 u104 104),(R u65 Z29 65)⟩,⟨Z927,(R (R (R Z5076 u14 14) u78 78) u84 84),Z927,Z927⟩,⟨Z1591,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1115 30),(R (R Z5176 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1856,Z6612,Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R Z7321 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z387,(R (R Z4177 u14 14) u78 78),Z387,Z387⟩,⟨Z1309,Z5434,Z1309,Z1309⟩,⟨Z2064,Z6798,Z2064,Z2064⟩,⟨Z2995,Z7418,Z2995,Z2995⟩⟩,⟨⟨Z604,Z4774,Z604,Z604⟩,⟨Z1424,(R (R Z6026 u64 64) u128 128),Z1424,Z1424⟩,⟨(R u107 Z2276 107),Z6959,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3252,Z7567,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R (R Z7816 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z992,(R (R Z5096 u14 14) u78 78),Z992,Z992⟩,⟨Z1657,(R (R Z6346 u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2521 113),Z7192,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3984,Z285,Z285⟩,⟨(R u23 Z1154 23),(R Z5203 u84 84),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1888 u104 104),(R (R (R Z6698 u64 64) u118 118) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2815 120),(R (R Z7339 u16 16) u118 118),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z459,(R Z4264 u84 84),Z459,Z459⟩,⟨Z1337,Z5630,Z1337,Z1337⟩,⟨Z2202,Z6834,Z2202,Z2202⟩,⟨(R u107 Z3044 107),(R Z7449 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4906 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1451,Z6094,Z1451,Z1451⟩,⟨(R u109 Z2314 109),(R Z6997 u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z7607,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,(R (R Z5129 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1755,Z6440,Z1755,Z1755⟩,⟨Z2575,(R (R Z7247 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z330,Z4084,Z330,Z330⟩,⟨(R u23 Z1172 23),Z5269,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1961,Z6736,Z1961,Z1961⟩,⟨(R u113 Z2928 113),(R (R Z7373 u16 16) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,Z4588,Z509,Z509⟩,⟨Z1371,Z5759,Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3094,Z7493,Z3094,Z3094⟩⟩,⟨⟨Z773,(R Z4940 u84 84),Z773,Z773⟩,⟨(R u29 Z1477 29),Z6160,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z7055 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3439,Z7647,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z176,Z3811,Z176,Z176⟩,⟨Z1099,(R (R Z5157 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1807,Z6514,Z1807,Z1807⟩,⟨Z2628,(R Z7302 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z359,(R (R Z4142 u14 14) u78 78),Z359,Z359⟩,⟨(R u120 Z1247 120),(R Z5358 u84 84),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2021,(R Z6774 u16 16),Z2021,Z2021⟩,⟨Z2976,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z559,Z4749,Z559,Z559⟩,⟨Z1408,(R Z5966 u16 16),Z1408,Z1408⟩,⟨(R u43 Z2244 43),(R Z6918 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3153 u93 93),Z7523,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z826 u78 78),Z5040,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u29 Z1575 29),(R Z6236 u16 16),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7104,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3548,(R (R Z7686 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7707,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5063 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1580 23),(R Z6250 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2457 u16 16),(R (R Z7117 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z188 u84 84),Z3830,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1104 30),(R (R Z5163 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z1828 107),Z6540,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2659 120),(R Z7308 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z369,(R (R Z4156 u14 14) u78 78),Z369,Z369⟩,⟨Z1278,(R Z5377 u84 84),Z1278,Z1278⟩,⟨(R Z2046 u104 104),Z6781,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2984,Z7403,Z2984,Z2984⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4755 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1413,Z5984,Z1413,Z1413⟩,⟨(R u43 Z2249 43),(R Z6927 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3206 u94 94) u118 118) u128 128),(R (R Z7530 u64 64) u128 128),(R (R (R Z3206 u94 94) u118 118) u128 128),(R (R (R Z3206 u94 94) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z7762 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z934,(R (R (R Z5082 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨Z1617,Z6310,Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R Z7174 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u94 94),(R (R Z5182 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1863,Z6642,Z1863,Z1863⟩,⟨(R Z2731 u118 118),(R Z7327 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z400,(R (R Z4183 u14 14) u78 78),Z400,Z400⟩,⟨Z1315,Z5440,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3005 43),Z7426,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z609,(R Z4796 u84 84),Z609,Z609⟩,⟨Z1429,Z6044,Z1429,Z1429⟩,⟨(R u45 Z2299 45),(R Z6967 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3262 u128 128),Z7576,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R (R Z7832 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z997,(R (R Z5115 u14 14) u78 78),Z997,Z997⟩,⟨(R (R Z1674 u94 94) u128 128),Z6372,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2528 49),Z7215,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4016,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1159 23),Z5235,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 Z1905 45),(R (R Z6712 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2839 u87 87),(R Z7345 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),Z4352,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1348,Z5671,Z1348,Z1348⟩,⟨(R u43 Z2212 43),Z6846,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,(R (R Z7467 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4913 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1461 u84 84),Z6116,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2321 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7619 u104 104) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5135 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1771,Z6456,Z1771,Z1771⟩,⟨(R u49 Z2591 49),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z344,Z4120,Z344,Z344⟩,⟨(R u23 Z1203 23),Z5276,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1987,Z6754,Z1987,Z1987⟩,⟨Z2946,(R Z7378 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4688,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1388,Z5767,Z1388,Z1388⟩,⟨(R u107 Z2232 107),(R Z6885 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3103 u128 128),Z7504,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z809,(R Z4951 u84 84),Z809,Z809⟩,⟨(R u30 (R u29 Z1524 29) 30),(R Z6170 u16 16),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u109 Z2357 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R Z7663 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R (R Z7729 u64 64) u118 118) u128 128),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5067 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1584 29),(R Z6264 u16 16),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3848,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1108,(R (R Z5167 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1838,(R Z6554 u118 118),Z1838,Z1838⟩,⟨(R u120 Z2666 120),(R (R Z7314 u16 16) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4164 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1301 u93 93),(R Z5382 u84 84),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2051,Z6786,Z2051,Z2051⟩,⟨Z2988,Z7409,Z2988,Z2988⟩⟩,⟨⟨Z592,(R (R Z4760 u14 14) u78 78),Z592,Z592⟩,⟨Z1417,Z5998,Z1417,Z1417⟩,⟨(R u107 Z2269 107),Z6934,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z3210 u94 94) u118 118) u128 128),(R (R Z7545 u64 64) u128 128),(R (R (R Z3210 u94 94) u118 118) u128 128),(R (R (R Z3210 u94 94) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z7798,(R u1 Z40 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5087 u14 14) u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6322,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R Z7178 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3883,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z5190 u14 14) u78 78),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1877,(R Z6674 u118 118),Z1877,Z1877⟩,⟨(R Z2758 u56 56),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z404 u104 104),Z4196,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u30 Z1320 30),Z5588,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2176,(R Z6814 u118 118),Z2176,Z2176⟩,⟨(R u107 Z3028 107),Z7434,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z613,Z4863,Z613,Z613⟩,⟨Z1433,Z6058,Z1433,Z1433⟩,⟨(R u45 Z2307 45),(R Z6976 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3326,Z7585,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3715,(R (R (R Z7842 u64 64) u104 104) u128 128),Z87⟩,⟨Z1001,(R (R Z5120 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6394,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7234 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4050 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1163 23),Z5244,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z1930 109),Z6719,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R (R Z2889 u104 104) u118 118) 120),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u120 (R (R Z2889 u104 104) u118 118) 120),(R u120 (R (R Z2889 u104 104) u118 118) 120)⟩⟩,⟨⟨Z499,Z4476,Z499,Z499⟩,⟨(R Z1355 u94 94),Z5690,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2217 43),Z6858,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3076,(R Z7479 u118 118),Z3076,Z3076⟩⟩,⟨⟨Z750,(R (R Z4918 u14 14) u78 78),Z750,Z750⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6132,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u109 Z2325 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R (R Z7631 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3767,Z159,Z159⟩,⟨(R Z1091 u87 87),(R (R Z5149 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1778,(R Z6480 u118 118),Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z7293 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1209 23),Z5295,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R (R Z1993 u104 104) u118 118),(R Z6765 u16 16),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨Z2962,(R (R (R Z7384 u16 16) u104 104) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z547 107),Z4732,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1393,Z5778,Z1393,Z1393⟩,⟨(R u107 Z2236 107),(R Z6895 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7510,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z813,Z4992,Z813,Z813⟩,⟨(R u30 Z1532 30),Z6194,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2363 109),(R (R Z7081 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,Z7668,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z7747 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z906,(R (R Z5072 u14 14) u78 78),Z906,Z906⟩,⟨(R u29 Z1588 29),(R (R Z6280 u16 16) u118 118),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1112 30),(R (R Z5172 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1849,(R (R Z6568 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z7318 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z382,(R (R Z4170 u14 14) u78 78),Z382,Z382⟩,⟨(R Z1306 u93 93),(R Z5395 u84 84),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2058,Z6794,Z2058,Z2058⟩,⟨Z2992,Z7413,Z2992,Z2992⟩⟩,⟨⟨Z599,(R (R Z4765 u14 14) u78 78),Z599,Z599⟩,⟨Z1421,(R Z6014 u118 118),Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R Z6942 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7556 u64 64) u104 104) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u1 Z44 1)⟩,⟨(R Z988 u87 87),(R (R Z5093 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u30 Z1636 30),(R Z6336 u118 118),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2518 113),Z7189,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3976,Z276,Z276⟩,⟨(R u23 Z1151 23),(R Z5198 u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1885 u104 104),(R (R Z6686 u64 64) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u23 Z2802 23),(R Z7336 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1326 30),Z5614,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2198,Z6824,Z2198,Z2198⟩,⟨(R u107 Z3037 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z617,Z4886,Z617,Z617⟩,⟨Z1445,(R Z6086 u118 118),Z1445,Z1445⟩,⟨(R u45 Z2311 45),(R Z6988 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3339,(R Z7593 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z5125 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1731,Z6420,Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z7240,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4064,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1167 23),Z5256,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1956,(R (R Z6730 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u49 Z2902 49),(R Z7360 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4570,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,Z5753,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z6865 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3082,(R (R Z7488 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z758,Z4928,Z758,Z758⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6150,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨Z2329,(R Z7037 u16 16),Z2329,Z2329⟩,⟨Z3434,Z7640,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z165,Z3799,Z165,Z165⟩,⟨Z1096,(R (R Z5154 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1782,Z6494,Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z7297 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,(R (R Z4132 u14 14) u78 78),Z354,Z354⟩,⟨Z1241,Z5306,Z1241,Z1241⟩,⟨Z2017,(R Z6769 u16 16),Z2017,Z2017⟩,⟨Z2972,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u107 Z556 107),Z4741,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1399,Z5958,Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R Z6913 u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3139 109),Z7517,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z823,Z5023,Z823,Z823⟩,⟨Z1572,Z6222,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7094 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3536,(R (R Z7681 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u23 Z1592 23),Z6296,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2506 113),(R (R (R Z7169 u64 64) u118 118) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,(R (R Z5177 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1858,Z6620,Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R Z7322 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z390,(R (R Z4178 u14 14) u78 78),Z390,Z390⟩,⟨Z1310,Z5435,Z1310,Z1310⟩,⟨Z2067,(R Z6800 u104 104),Z2067,Z2067⟩,⟨Z2996,(R Z7419 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z605,Z4781,Z605,Z605⟩,⟨Z1425,(R (R Z6028 u64 64) u128 128),Z1425,Z1425⟩,⟨(R u107 Z2277 107),Z6960,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3255,Z7568,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,(R (R Z7817 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z993,(R (R Z5097 u14 14) u78 78),Z993,Z993⟩,⟨Z1659,(R (R Z6348 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R Z7198 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,(R Z3988 u84 84),Z286,Z286⟩,⟨(R u23 Z1155 23),(R Z5205 u84 84),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1889 u104 104),(R (R (R Z6700 u64 64) u118 118) u128 128),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2816 120),(R Z7340 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z463,(R Z4266 u84 84),Z463,Z463⟩,⟨Z1341,Z5663,Z1341,Z1341⟩,⟨Z2203,(R (R Z6838 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u107 Z3045 107),Z7451,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4908 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1452,(R (R Z6098 u64 64) u128 128),Z1452,Z1452⟩,⟨(R u109 Z2315 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R Z7608 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z5130 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1756,(R (R Z6446 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z7255,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,⟨(R u23 Z1173 23),Z5270,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1962,(R Z6742 u104 104),Z1962,Z1962⟩,⟨(R u113 Z2930 113),(R Z7374 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4592,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1381,Z5760,Z1381,Z1381⟩,⟨(R u107 Z2227 107),(R Z6874 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3099 u128 128),Z7498,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z774,(R Z4942 u84 84),Z774,Z774⟩,⟨(R u29 Z1492 29),Z6162,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2334 45),(R Z7056 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7648 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z178,Z3813,Z178,Z178⟩,⟨(R u30 Z1100 30),(R (R Z5158 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u107 Z1815 107),(R Z6518 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R (R Z7303 u16 16) u118 118),Z2648,Z2648⟩⟩,⟨⟨Z360,(R (R Z4144 u14 14) u78 78),Z360,Z360⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5360 u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2022,(R (R Z6775 u16 16) u118 118),Z2022,Z2022⟩,⟨Z2978,Z7398,Z2978,Z2978⟩⟩,⟨⟨Z565,Z4750,Z565,Z565⟩,⟨Z1409,(R Z5968 u16 16),Z1409,Z1409⟩,⟨(R u43 Z2245 43),(R Z6919 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3158,(R Z7525 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z827 u78 78),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u29 Z1576 29),(R Z6240 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3553,(R (R Z7687 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7708 u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5064 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1581 23),(R Z6252 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7125,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3842,Z189,Z189⟩,⟨Z1105,(R (R Z5164 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u107 Z1830 107),Z6542,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2660 120),(R Z7309 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z372,(R (R Z4158 u14 14) u78 78),Z372,Z372⟩,⟨Z1283,(R Z5379 u84 84),Z1283,Z1283⟩,⟨(R Z2047 u104 104),Z6782,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2985,(R Z7405 u104 104),Z2985,Z2985⟩⟩,⟨⟨Z589,(R (R Z4756 u14 14) u78 78),Z589,Z589⟩,⟨Z1414,Z5986,Z1414,Z1414⟩,⟨(R u43 Z2250 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7539,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R (R (R Z7765 u64 64) u118 118) u128 128),(R u1 Z37 1)⟩,⟨Z936,(R (R (R Z5083 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨(R (R Z1619 u87 87) u93 93),Z6312,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2511 113),(R Z7175 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R (R Z1143 u94 94) u118 118),(R (R Z5184 u14 14) u78 78),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1866,Z6646,Z1866,Z1866⟩,⟨Z2754,(R (R Z7328 u16 16) u118 118),Z2754,Z2754⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4184 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1317,Z5441,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6811,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z7427,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z610,(R Z4797 u84 84),Z610,Z610⟩,⟨Z1430,Z6046,Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z6969,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,(R (R Z7577 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z69 65)⟩,⟨Z998,(R (R Z5117 u14 14) u78 78),Z998,Z998⟩,⟨(R (R Z1675 u94 94) u128 128),Z6384,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2529 49),(R Z7223 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z4020,Z296,Z296⟩,⟨(R u23 Z1160 23),Z5239,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1918 109),Z6713,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2873 120),(R Z7348 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z488,Z4422,Z488,Z488⟩,⟨Z1349,Z5679,Z1349,Z1349⟩,⟨(R u43 Z2213 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3073 u64 64),(R Z7474 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4914 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1463 u84 84),Z6120,(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z7023 u104 104) u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3394,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1078,(R (R Z5136 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1772,Z6466,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R (R (R Z7289 u64 64) u118 118) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4122 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1204 23),Z5284,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R (R Z1990 u104 104) u118 118),Z6762,(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨Z2958,(R (R Z7379 u16 16) u118 118),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z531 43),Z4692,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1390,Z5774,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6886,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3104 u128 128),(R Z7506 u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z810,Z4953,Z810,Z810⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6174,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u109 Z2358 109),Z7068,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,Z7664,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R (R Z7732 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5068 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1585 29),(R (R Z6270 u16 16) u104 104),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2483 u104 104),(R Z7146 u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R Z193 u84 84),Z3854,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u30 Z1109 30),(R (R Z5169 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1841,Z6558,Z1841,Z1841⟩,⟨Z2668,(R Z7315 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4166 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1302 u93 93),(R Z5385 u84 84),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2053,Z6788,Z2053,Z2053⟩,⟨Z2989,(R (R Z7410 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z594,(R (R Z4761 u14 14) u78 78),Z594,Z594⟩,⟨Z1418,Z6000,Z1418,Z1418⟩,⟨(R u107 Z2270 107),Z6935,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R (R Z7551 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7801,(R u1 Z41 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5089 u14 14) u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1623 u87 87),Z6330,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2515 113),(R Z7183 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R Z5191 u14 14) u78 78),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1878,(R Z6676 u118 118),Z1878,Z1878⟩,⟨Z2759,(R Z7332 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R Z405 u104 104),Z4216,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1321,Z5609,Z1321,Z1321⟩,⟨Z2177,(R (R Z6817 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u107 Z3031 107),Z7436,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z614,Z4866,Z614,Z614⟩,⟨Z1440,Z6062,Z1440,Z1440⟩,⟨(R u45 Z2308 45),(R Z6978 u118 118),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,(R (R Z7587 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u1 Z89 1)⟩,⟨Z1002,(R (R Z5121 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6398 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z7236,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,(R (R Z4052 u14 14) u78 78),Z300,Z300⟩,⟨(R u23 Z1164 23),Z5248,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z1931 109),Z6724,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 (R (R Z2890 u104 104) u118 118) 120) u128 128),(R Z7357 u16 16),(R (R u120 (R (R Z2890 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2890 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z500,Z4490,Z500,Z500⟩,⟨(R Z1356 u94 94),Z5697,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2218 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3077 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z751,(R (R Z4919 u14 14) u78 78),Z751,Z751⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6138,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2326 109),(R Z7032 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3418,(R (R Z7632 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z160,Z160⟩,⟨(R Z1093 u93 93),(R (R Z5150 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1779,Z6486,Z1779,Z1779⟩,⟨(R u113 Z2612 113),(R Z7294 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4129 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1215,Z5296,Z1215,Z1215⟩,⟨(R Z1994 u118 118),(R Z6766 u16 16),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2965,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4733 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1394,Z5786,Z1394,Z1394⟩,⟨(R u107 Z2237 107),(R Z6897 u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7511 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z820,Z4999,Z820,Z820⟩,⟨(R u30 Z1534 30),Z6206,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R Z2381 u78 78),Z7088,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3498,(R Z7669 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7749,(R u65 Z27 65)⟩,⟨Z908,(R (R (R Z5073 u14 14) u78 78) u84 84),Z908,Z908⟩,⟨(R u23 Z1589 23),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2491 49),(R Z7152 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1113 30),(R (R Z5173 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1850,(R Z6605 u104 104),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z384,(R (R Z4171 u14 14) u78 78),Z384,Z384⟩,⟨Z1307,(R Z5410 u84 84),Z1307,Z1307⟩,⟨Z2060,Z6795,Z2060,Z2060⟩,⟨Z2993,Z7415,Z2993,Z2993⟩⟩,⟨⟨Z602,(R (R Z4766 u14 14) u78 78),Z602,Z602⟩,⟨Z1422,Z6018,Z1422,Z1422⟩,⟨(R u107 Z2274 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3236 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z7811 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z990,(R (R Z5094 u14 14) u78 78),Z990,Z990⟩,⟨(R (R Z1650 u16 16) u64 64),Z6338,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7190,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,(R (R Z3978 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1152 23),(R Z5199 u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z1886 u104 104),(R (R Z6688 u64 64) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u23 Z2805 23),(R (R Z7337 u16 16) u104 104),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5615,Z1335,Z1335⟩,⟨Z2199,(R (R Z6828 u64 64) u128 128),Z2199,Z2199⟩,⟨(R u107 Z3041 107),Z7445,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,(R (R Z4904 u14 14) u78 78),Z618,Z618⟩,⟨Z1446,(R Z6088 u118 118),Z1446,Z1446⟩,⟨(R u45 Z2312 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7594,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R (R Z5126 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1742,Z6432,Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z7243,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4072,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1168 23),Z5257,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1957,(R Z6732 u16 16),Z1957,Z1957⟩,⟨(R u113 Z2921 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4572,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1362,Z5754,Z1362,Z1362⟩,⟨(R u43 Z2224 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3092,Z7489,Z3092,Z3092⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨(R u30 (R u29 Z1474 29) 30),Z6152,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u45 Z2330 45),(R Z7053 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3436,(R (R Z7642 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z172,Z3800,Z172,Z172⟩,⟨(R u30 Z1097 30),(R (R Z5155 u14 14) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1784,Z6506,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7299 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,(R (R Z4138 u14 14) u78 78),Z356,Z356⟩,⟨(R u120 Z1242 120),(R Z5342 u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2018,(R Z6772 u16 16),Z2018,Z2018⟩,⟨Z2973,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z557 107),Z4742,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,Z5960,Z1404,Z1404⟩,⟨(R u107 Z2241 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),Z7519,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z824 u78 78),Z5026,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u29 Z1573 29),Z6226,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7100,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3540,(R Z7683 u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7759 u118 118),(R u65 Z31 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1604,Z6300,Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R (R Z5178 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1859,(R (R Z6626 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z7324 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,(R (R Z4179 u14 14) u78 78),Z391,Z391⟩,⟨(R u30 Z1312 30),Z5436,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6801,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,(R (R Z7422 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z606,(R Z4790 u84 84),Z606,Z606⟩,⟨Z1426,Z6032,Z1426,Z1426⟩,⟨(R u107 Z2278 107),Z6963,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3258 u128 128),Z7570,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z7821 u104 104),(R u65 Z65 65)⟩,⟨Z994,(R (R Z5099 u14 14) u78 78),Z994,Z994⟩,⟨Z1668,Z6356,Z1668,Z1668⟩,⟨(R u49 Z2524 49),Z7200,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3992,Z289,Z289⟩,⟨(R u23 Z1156 23),(R Z5206 u84 84),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1890,Z6702,Z1890,Z1890⟩,⟨(R u120 Z2818 120),(R Z7341 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z474,(R Z4274 u84 84),Z474,Z474⟩,⟨Z1342,Z5666,Z1342,Z1342⟩,⟨Z2204,(R Z6842 u104 104),Z2204,Z2204⟩,⟨Z3047,(R (R Z7452 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4909 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1455,Z6102,Z1455,Z1455⟩,⟨(R u109 Z2316 109),(R Z7012 u118 118),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,Z7609,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1013,(R (R Z5131 u14 14) u78 78),Z1013,Z1013⟩,⟨Z1768,(R (R Z6448 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u49 Z2578 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,⟨(R u23 Z1174 23),Z5271,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1964,(R (R Z6747 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u113 Z2934 113),(R Z7375 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4600,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1382,Z5762,Z1382,Z1382⟩,⟨(R u107 Z2228 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3100 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z775,(R Z4944 u84 84),Z775,Z775⟩,⟨(R u30 (R u29 Z1520 29) 30),(R (R Z6165 u64 64) u128 128),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u45 Z2335 45),(R Z7060 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,Z7650,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z180,Z3816,Z180,Z180⟩,⟨Z1101,(R (R Z5159 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z6522,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u56 56),(R Z7305 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z363,(R (R Z4150 u14 14) u78 78),Z363,Z363⟩,⟨Z1254,(R Z5362 u84 84),Z1254,Z1254⟩,⟨Z2041,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2041,Z2041⟩,⟨Z2979,Z7399,Z2979,Z2979⟩⟩,⟨⟨Z579,(R (R Z4751 u14 14) u78 78),Z579,Z579⟩,⟨Z1410,Z5970,Z1410,Z1410⟩,⟨(R u43 Z2246 43),(R Z6920 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u30 Z3176 30),Z7526,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z828,(R (R Z5058 u14 14) u78 78),Z828,Z828⟩,⟨(R u23 Z1577 23),(R Z6244 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7110,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3557,Z7692,Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39369 ok39369)
