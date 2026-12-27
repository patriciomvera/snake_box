import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 88521357582479) (lf 1144019868133081104) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120453701) (lf 918839889314283574) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1153022669206519822) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 927847086555775000) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 950352988990685192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 1044942876427747396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9346855575561) (lf 12886237224) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607917) (lf 12483657768) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 936845485086998576) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564565) (lf 8781713125362212110384) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1144026468625399884) (lf 1237015) (lf 1237015)) (node (lf 1405154423445192728) (lf 112162669690956) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810645) (lf 8560117987306438590472) (lf 1810645) (lf 1810645)) (lf 3547567))) (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 6715326495137909162008) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455614601) (lf 112163072458828) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 8560081965106489327636) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 878285499884830736) (lf 2885804043) (lf 2885804043)) (node (lf 129205167038635) (lf 102265184911390) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532684431) (lf 116009215361044) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 140753461575790) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520417992845) (lf 13087801524) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213598867) (lf 102266795638824) (lf 133603213598867) (lf 133603213598867)) (node (lf 679959) (lf 1071972723750453328) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 1044942872669356094) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 6715326490739862650896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126002723126591642) (lf 927853684967718988) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140751985574048) (lf 1153049057083326472) (lf 140751985574048) (lf 140751985574048)) (lf 3473689))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 819749700382408728) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 954873085050912840) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 140748495519780) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 107214464548888) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907596) (lf 1144008873956327454) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843385361) (lf 116009483894820) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 8560226089090658467876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6493974569610265067656) (lf 1144021519950659638) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 828761849185206420) (lf 116561118134312) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 720657313366704136) (lf 1777753) (lf 1777753)) (node (lf 17114816699) (lf 8781713142954398154832) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715631349909) (lf 102266125287440) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 12886425780) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1098966279404814348) (lf 1892515) (lf 1892515)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 1080962876816883736) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124497688531386436) (lf 7822347338732888768584) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057627309) (lf 882802294725836848) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113809185431691) (lf 107214867251230) (lf 113809185431691) (lf 113809185431691)) (node (lf 130853696258190) (lf 1080966175754420254) (lf 130853696258190) (lf 130853696258190)) (node (lf 16174948557) (lf 1044951123167608870) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 9002812845468741419056) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677893651) (lf 112163072270412) (lf 1677893651) (lf 1677893651)) (node (lf 135802102669491) (lf 109963243782216) (lf 135802102669491) (lf 135802102669491)) (node (lf 679963) (lf 7674584199774221926408) (lf 679963) (lf 679963)) (lf 140754603163894)) (node (node (lf 12550660251) (lf 7379517363785671557136) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 1144024268595511368) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549)) (lf 3178801)))) (node (node (node (node (lf 90119) (lf 3424585) (lf 90119) (lf 90119)) (node (lf 87971601760398) (lf 8855337954478412857360) (lf 87971601760398) (lf 87971601760398)) (node (lf 57729796874309) (lf 1144019870683217974) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9002947934765865107470) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 7822320290746845429784) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 950373879711924232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734831) (lf 1062963872007028816) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898505) (lf 13087752364) (lf 44531361898505) (lf 44531361898505)) (node (lf 1378131176212152338) (lf 113261241024552) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 102762974708232082422267924) (lf 140751649767472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706416615604) (lf 936849882932035640) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 2080563219) (lf 2080563219)) (node (lf 106115288703129) (lf 139650460385406) (lf 106115288703129) (lf 106115288703129)) (node (lf 1040479) (lf 882780298319216648) (lf 1040479) (lf 1040479)) (lf 3195149))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 139650863153278) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582820) (lf 9003056024455457079316) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624254603) (lf 107213927612432) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 954849988058611742) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416623758) (lf 950356288330924052) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722695729) (lf 7674593222366639472676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015049) (lf 116561320247380) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061900174174208146) (lf 1080963973643681832) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038938879508502) (lf 1099005866588143720) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693418338862825560) (lf 1099009158747635774) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330428896601853558792) (lf 8855148803294062952464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197695665) (lf 954876382243618894) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 6789041407241773760524) (lf 876647) (lf 876647)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 918828892184739864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772262603) (lf 954875284074168396) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 936839992696242214) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835717) (lf 107215269855256) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879669903) (lf 1080962877219536926) (lf 11879669903) (lf 11879669903)) (node (lf 14027448525) (lf 116010826072120) (lf 14027448525) (lf 14027448525)) (node (lf 141303419347177) (lf 6789194543922755797030) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7674638256168252850312) (lf 13087801530) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1098977826827436180) (lf 954873077803057192) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729161) (lf 792721504474628104) (lf 729161) (lf 729161)) (node (lf 1007733) (lf 9003074085033454960744) (lf 1007733) (lf 1007733))) (node (node (lf 119309428072601) (lf 927836090902626320) (lf 119309428072601) (lf 119309428072601)) (node (lf 55530505183301) (lf 116560716267604) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990851) (lf 8707655913298387664908) (lf 1990851) (lf 1990851)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 7600878297068635340824) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531337228) (lf 7822347340931912024140) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8855504637150434525356) (lf 1071953479075741744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671497359) (lf 918841536971112478) (lf 10671497359) (lf 10671497359)) (node (lf 62125695639569) (lf 927847086958428190) (lf 62125695639569) (lf 62125695639569)) (node (lf 14027399313) (lf 950357389318963242) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 8560118009296671146032) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 116561118781524) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 131953476337776) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844098957338) (lf 6789149491433807593480) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 17249067249)) (node (node (lf 1812111373) (lf 9371765723749927010320) (lf 1812111373) (lf 1812111373)) (node (lf 8412634141899923931268) (lf 954876382780489806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1153055654421626892) (lf 15638241445) (lf 15638241445)) (lf 3162419)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 10805829785) (lf 7822347307946563190800) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527527676485877828) (lf 8855355989767643299894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 747685509006147604) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 163830118498314) (lf 7822347312344609701912) (lf 163830118498314) (lf 163830118498314)) (node (lf 100949364644900102929465414) (lf 116009215295500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 1062977066146562152) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398541) (lf 113262785298510) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 100067638165544) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002018649834406036) (lf 1071972721737187378) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8707800052675719594040) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 6715299469142098378768) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897432) (lf 116561118855252) (lf 105565532897432) (lf 105565532897432)) (node (lf 17248755921) (lf 7674728314962298044424) (lf 17248755921) (lf 17248755921)) (lf 3440913))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 94568200863768) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 954876383183142990) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033566408) (lf 765702107344224292) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476885643) (lf 107215269789712) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 819749700785061918) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434573) (lf 950367283447365652) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 7674638258362913259556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114908697043081) (lf 105565331415094) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 112162668904488) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777815) (lf 6789032397843495747592) (lf 1777815) (lf 1777815)) (node (lf 1693418338057388088) (lf 1153049061109858372) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988168) (lf 102264245387280) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140750441873584) (lf 1144030865128407124) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892581) (lf 792721504743063564) (lf 1892581) (lf 1892581)) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928731713944436742) (lf 1144008873553674264) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8634004080183119200394) (lf 1080977173152399438) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194667) (lf 1098969579281874982) (lf 7584194667) (lf 7584194667))) (node (node (lf 918828891447050372) (lf 954870333587488792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468623) (lf 7527091324072197799966) (lf 16040468623) (lf 16040468623)) (node (lf 132505178595529) (lf 134151156957267) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347121) (lf 7674674288259443916838) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3422740499) (lf 116560716128340) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796967) (lf 1144026463994478632) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 1044923083607834632) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1153055660998295662) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576596) (lf 102266662158352) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115943859833552900) (lf 112163072409676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 8707691942095406694412) (lf 1876069) (lf 1876069)) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 105565599760408) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 8855392031758801862734) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 882806692772347960) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 1144021518340046878) (lf 113810124955787) (lf 113810124955787)) (node (lf 167133284016144) (lf 7822320294045380313118) (lf 167133284016144) (lf 167133284016144)) (node (lf 1728595) (lf 950373881993625642) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1098975073886781488) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 139650862964862) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 900819992575541302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587)) (lf 141304291786944)) (node (node (lf 156132396138508) (lf 954865385248292880) (lf 156132396138508) (lf 156132396138508)) (node (lf 5302198343) (lf 1144046258828066928) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 828750301896310798) (lf 16443547845) (lf 16443547845)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 9372026932528314974224) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485861384) (lf 8855392018564662329398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584161865) (lf 1044923084413141012) (lf 7584161865) (lf 7584161865))) (node (node (lf 900803498022609028) (lf 3441023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12550774955) (lf 9372026936926361485336) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 950352989393338382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 1071986464424575084) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750796) (lf 139651064365182) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602810945683) (lf 113261777895464) (lf 133602810945683) (lf 133602810945683)) (node (lf 974937) (lf 1062965522885083192) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 1153049060304551992) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 9371630615761105649680) (lf 12282159251) (lf 12282159251)) (node (lf 102816283967642) (lf 927851485944463432) (lf 102816283967642) (lf 102816283967642)) (node (lf 140752254075088) (lf 8781587002582412951560) (lf 140752254075088) (lf 140752254075088)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 105563317141528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 1144030866067931220) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 936838893184614436) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167521805) (lf 1144021517400522768) (lf 5167521805) (lf 5167521805)) (node (lf 130303739076749) (lf 918828892587393054) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434513) (lf 1062965520469164052) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363565) (lf 7231952429390097743908) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97317584773257) (lf 927848737836482614) (lf 97317584773257) (lf 97317584773257)) (node (lf 101716973625493) (lf 139650460008488) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 720654014831771656) (lf 2023623) (lf 2023623)) (node (lf 8523833459) (lf 8707908152260916215888) (lf 8523833459) (lf 8523833459))) (node (node (lf 88520954929289) (lf 1080943082922639376) (lf 88520954929289) (lf 88520954929289)) (node (lf 1153027619828400288) (lf 927841590876684342) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876131) (lf 936836692819181580) (lf 1876131) (lf 1876131)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 900818891721736216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 1144046259633373296) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 936842191719497770) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794827) (lf 107213927727134) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040386703) (lf 105565599809566) (lf 16040386703) (lf 16040386703)) (node (lf 132505178595473) (lf 950352991003951142) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 6789194546121779052586) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 109964048269347) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1144046255204073512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564270233) (lf 140748226887688) (lf 14564270233) (lf 14564270233)) (lf 115457101795695841518534718)) (node (node (lf 1269787) (lf 1080962876280012816) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 139650863104126) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637)) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 1080966175351767064) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 116009886015530) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995278) (lf 1071957877122252856) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706439) (lf 107214597963816) (lf 13892706439) (lf 13892706439)) (node (lf 12953460881) (lf 9371900839435329765406) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 1098994318964588586) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 9002947953457562779696) (lf 16846315699) (lf 16846315699))) (node (node (lf 954846693886673028) (lf 1080973874818842696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772715033) (lf 1080963977670688822) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056395) (lf 1153018270757289992) (lf 2056395) (lf 2056395)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 918839886764146704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 954865387798429750) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 140748226936846) (lf 7449944167) (lf 7449944167)) (lf 3277113))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 720663361889681550) (lf 7527172381168909221904) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 57729259987013) (lf 927847088569040950) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 8560226076996030562318) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 954868684320047128) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 950357387037261832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058063) (lf 1062957274937262148) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854093) (lf 12885450792) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030833297) (lf 12886310952) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623812) (lf 950373882396278832) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 134706483601589) (lf 9003074054247129382960) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080579607) (lf 954876383787122766) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719541) (lf 113262181318734) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 8707691939896383438856) (lf 1810637) (lf 1810637)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 837756402310299672) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 113262584086606) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 9002839851673342902292) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 878288798419763216) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 105563719794718) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656582) (lf 950349691261059092) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913457) (lf 140753864228980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97316511015053) (lf 109964250480712) (lf 97316511015053) (lf 97316511015053)) (node (lf 6863008549520194945170) (lf 105565330522152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974919) (lf 1062977062656868435) (lf 974919) (lf 974919)) (node (lf 1144050111280365750) (lf 1044949469739221054) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1253401) (lf 837756401773428752) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 954875282731991116) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 1153051256106614792) (lf 843877) (lf 843877)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 102266125352984) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302231115) (lf 1080973874617516104) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 792724804620124198) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 878301993096364056) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 102266662273054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540187664) (lf 116009618112550) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419363537) (lf 8707908128071660404772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7674566190327676371080) (lf 12886425635) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098979476296319140) (lf 131954281152552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973385289) (lf 7674512142180183867400) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 1153051260938453072) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094446217) (lf 105564660170768) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 109963646500936) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 140748226920460) (lf 1990891) (lf 1990891)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 1144013271600185368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12248998395249496195084) (lf 8855365006862502707272) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307497500845) (lf 936845490254381104) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 105564056305694) (lf 87420906365063) (lf 87420906365063)) (node (lf 130853696225422) (lf 1144016570537721886) (lf 130853696225422) (lf 130853696225422)) (node (lf 14027432081) (lf 1062965521677123622) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 828759092620623920) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1677893637) (lf 112163273834572) (lf 1677893637) (lf 1677893637)) (node (lf 101717107859607) (lf 112162267037772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007691) (lf 8560027915313891016712) (lf 1007691) (lf 1007691)) (lf 140754603163886)) (node (node (lf 12550627475) (lf 7600878292670588829712) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311429) (lf 927853685504589900) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 9003074034455920082956) (lf 15906709733) (lf 15906709733)) (lf 3211569)))) (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 87421510402190) (lf 7600977371862391160848) (lf 87421510402190) (lf 87421510402190)) (node (lf 44535120437257) (lf 7822320307239519846454) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9003083042754686468110) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 9371846792941266337816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1062965519663857672) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1071971071261786192) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398543) (lf 12886311075) (lf 44533509398543) (lf 44533509398543)) (node (lf 1378164161762451490) (lf 116559775957032) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 134704470204565) (lf 950360688390766642) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416484532) (lf 1044936275599540280) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 2080563207) (lf 5829855753602429288464) (lf 2080563207) (lf 2080563207)) (node (lf 105565532897460) (lf 109964049088584) (lf 105565532897460) (lf 105565532897460)) (node (lf 778271) (lf 936823494652968968) (lf 778271) (lf 778271)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7600770210677578252312) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 954873084648259656) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 1153052356423565332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403045515) (lf 102265521307664) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577771) (lf 1080950779504033822) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071970524325265550) (lf 950357387842568212) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722499121) (lf 8560036937906308562980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114908697059465) (lf 102266796531766) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 1144014369366392872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 140753058463827) (lf 1777875) (lf 1777875)) (node (lf 1693418338862825528) (lf 9002947964452679057476) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573011789929414664) (lf 9371657637358869921808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197695649) (lf 1080977171810222158) (lf 141300197695649) (lf 141300197695649)) (node (lf 942183) (lf 1152999579327774732) (lf 942183) (lf 942183)) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 927836091439497240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 1080976073640771660) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 1044926383753330726) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 900827138058944536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468651) (lf 1144013272002838558) (lf 16040468651) (lf 16040468651)) (node (lf 132505178595533) (lf 114359947386960) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 7674638259462424887334) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252833928) (lf 109964250529864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098979476296204436) (lf 1144024264971190312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973286937) (lf 828750301493657608) (lf 5973286937) (lf 5973286937)) (node (lf 1007725) (lf 1153051262549065832) (lf 1007725) (lf 1007725))) (node (node (lf 119309428007049) (lf 954857688666898448) (lf 119309428007049) (lf 119309428007049)) (node (lf 42336097181701) (lf 131953879056496) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 1153018271025725452) (lf 1990819) (lf 1990819)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 8855365009061525962828) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218401956012) (lf 1098975076840013872) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113810124972175) (lf 927848736225869854) (lf 113810124972175) (lf 113810124972175)) (node (lf 167129056083984) (lf 954868684722700318) (lf 167129056083984) (lf 167129056083984)) (node (lf 132505178546321) (lf 950360687853895722) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986896947) (lf 8707691961886615994416) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108257235091) (lf 116561320345684) (lf 117108257235091) (lf 117108257235091)) (node (lf 828762948696850582) (lf 139650057732222) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810643) (lf 7674593206973476683784) (lf 1810643) (lf 1810643)) (lf 141304358904001)) (node (node (lf 221205) (lf 105565599694864) (lf 221205) (lf 221205)) (node (lf 8412670170696942895236) (lf 1144027567130394702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 738678309348737038) (lf 16443613413) (lf 16443613413)) (lf 3195187)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 106113677910161) (lf 8855364976076177129488) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135164195684672269221896) (lf 9371864823832450269238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 792721505279934484) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 163834346430498) (lf 9371873814539030609944) (lf 163834346430498) (lf 163834346430498)) (node (lf 100948774286038799349235726) (lf 950352989259120652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 1071984265401319528) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398537) (lf 131952939393136) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 12483723304) (lf 133602945179827) (lf 133602945179827)) (node (lf 9002984002601856041108) (lf 882806687604965432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040503) (lf 8781587028970692018232) (lf 1040503) (lf 1040503))) (node (node (lf 10268893319) (lf 837753103238496272) (lf 10268893319) (lf 10268893319)) (node (lf 105565532881048) (lf 131954281644144) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564335777) (lf 9002893888271801679880) (lf 14564335777) (lf 14564335777)) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 98966247374872) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 1080977172749746254) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 792723705108496420) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 900827137522073616) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 102266125402142) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 936830091924209684) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488242360368) (lf 8560081973902582349860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 97317584773261) (lf 105565330628662) (lf 97317584773261) (lf 97317584773261)) (node (lf 99517816152213) (lf 113262180548648) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 7674476113383164837896) (lf 1728711) (lf 1728711)) (node (lf 1693417238545760312) (lf 1153051260133146692) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560971784) (lf 105562780270608) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441873568) (lf 1144046258291196016) (lf 140750441873568) (lf 140750441873568)) (node (lf 1925349) (lf 828750301762093068) (lf 1925349) (lf 1925349)) (lf 3408159))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 10847144912192706764834) (lf 819754098428919832) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1679437) (lf 1144027567935701070) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 140748629737510) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891648401540) (lf 1080971123154092056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11476983951) (lf 7600878300367170224158) (lf 11476983951) (lf 11476983951)) (node (lf 114912858284177) (lf 950352990869733412) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057660081) (lf 8560118003799113007142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 116561320296532) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1144027563506122792) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 1062937482117349384) (lf 14564368537) (lf 14564368537)) (lf 14093884496544902529118)) (node (node (lf 7969822186296669536392) (lf 105565197041680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747322053) (lf 113262584037454) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 7674728317161321299980) (lf 7315726437) (lf 7315726437)) (lf 3457321))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 918836588766134296) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 9371900865823608832078) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 936849888300892216) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892706443) (lf 11544059944) (lf 13892706443) (lf 13892706443)) (node (lf 12953460909) (lf 7822338308443889827870) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 1044951123436044330) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 8560226095687728234544) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136316053) (lf 139651064529022) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986675685179542) (lf 918834391085056054) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1728715) (lf 6789194527430081380360) (lf 1728715) (lf 1728715)) (lf 3187075)) (node (node (lf 1302559) (lf 1080966174814896144) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 105565600006198) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 936836692953399310) (lf 16443547813) (lf 16443547813)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1138823) (lf 1138823)) (node (lf 10805780625) (lf 711652306692849688) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147973) (lf 9371900852629469298742) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161833) (lf 1062937482922655764) (lf 7584161833) (lf 7584161833))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 94568603516958) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 828740402332237838) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 1099008062188847212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605750792) (lf 12483723427) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816619585683) (lf 116560312827944) (lf 102816619585683) (lf 102816619585683)) (node (lf 729111) (lf 1071972722139840568) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 8781713129760258621496) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 711647908646338576) (lf 10671546503) (lf 10671546503)) (node (lf 137451504287914) (lf 954873083708735560) (lf 137451504287914) (lf 137451504287914)) (node (lf 120960776274080) (lf 9002947931467330224136) (lf 120960776274080) (lf 120960776274080)) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 954846689523728408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262138234951729288) (lf 1144046259230720112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 1044925284241702948) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797105876965343236) (lf 878288798956634136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 792728653582860428) (lf 927836091842150430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1071972719723921428) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 7674674287159932289060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114909770817673) (lf 954870335600754742) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702591025317) (lf 109964048269352) (lf 134702591025317) (lf 134702591025317)) (node (lf 1630359) (lf 6789041405042750504968) (lf 1630359) (lf 1630359)) (node (lf 8523833451) (lf 8781695128555888640080) (lf 8523833451) (lf 8523833451))) (node (node (lf 101715631349911) (lf 1143993478645350416) (lf 101715631349911) (lf 101715631349911)) (node (lf 565315) (lf 954863188640956470) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1044923083876270092) (lf 1925351) (lf 1925351)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 918833290231250968) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 7600977402648716738632) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 801737501433020464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789794823) (lf 107214464598046) (lf 43432789794823) (lf 43432789794823)) (node (lf 96768433111182) (lf 900822190659272734) (lf 96768433111182) (lf 96768433111182)) (node (lf 14027432137) (lf 950357389050527782) (lf 14027432137) (lf 14027432137)) (node (lf 141303419117745) (lf 9002803834970951778346) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013756563) (lf 109964049014856) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 100067639132214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007711) (lf 6125057697579801018376) (lf 1007711) (lf 1007711)) (lf 141304358985967)) (node (node (lf 253979) (lf 1144013271063314448) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 918844287226576968) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 8781587004781436207116) (lf 7315693605) (lf 7315693605)) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1144016570135068696) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 950340894362599432) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 1098979474886524984) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892837519) (lf 12483584040) (lf 13892837519) (lf 13892837519)) (node (lf 16174817457) (lf 9372026940224896368670) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 140751649718314) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 8707908134668730171440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 1144024269602144328) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655849) (lf 1144014372453990454) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 7674647250169005228040) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 927847086018904080) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 1080966177365033014) (lf 13893165191) (lf 13893165191)) (node (lf 7986815079) (lf 8560081961807954444302) (lf 7986815079) (lf 7986815079)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 155653) (lf 155653)) (node (lf 87971601793174) (lf 7600959357463881646096) (lf 87971601793174) (lf 87971601793174)) (node (lf 40136939708425) (lf 954868686333313078) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 8707800029585975410702) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061833) (lf 1080969473886650392) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132620) (lf 950360685572194312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 1098986071956291652) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898509) (lf 13087801384) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564863632) (lf 109962706092072) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544182333624451366932) (lf 1071972721602969648) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 134705544077493) (lf 1153055656837546032) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1677910023) (lf 1144027568137027662) (lf 1677910023) (lf 1677910023)) (node (lf 101717107974297) (lf 116560716202068) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 9002839845076273135624) (lf 14832804045) (lf 14832804045)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 864778000074522648) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 116561118969940) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 9002893894868871446548) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 107212047712272) (lf 10403029131) (lf 10403029131)) (node (lf 15772115115) (lf 900806791724859422) (lf 15772115115) (lf 15772115115)) (node (lf 936862535504150670) (lf 950350790772703252) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856716849) (lf 6494001601647080685604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114908697059469) (lf 112163273736268) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273753084066) (lf 927841584031383592) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 581655) (lf 1062977069569114216) (lf 581655) (lf 581655)) (node (lf 7986815033) (lf 140751447654462) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301641) (lf 864777999537651728) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823216672799) (lf 1080976072298594380) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 1153055654153191432) (lf 876645) (lf 876645)) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 105564660236312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214667) (lf 1144024269400817736) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 828753601639153702) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 102265521373208) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 105565197156382) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226405969936) (lf 116009886548010) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363505) (lf 1153049058962374692) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7674638247921714299016) (lf 12886425763) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098979476296319124) (lf 139650862661672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729173) (lf 738678308946083848) (lf 729173) (lf 729173)) (node (lf 16846250171) (lf 1153055658985029712) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007061) (lf 900814493138354192) (lf 119309428007061) (lf 119309428007061)) (node (lf 1613893) (lf 112162669756492) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 6789194529629104635916) (lf 1925315) (lf 1925315)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 837769596450029592) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386380) (lf 8855392028460266979400) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080994218402152652) (lf 1044931881311469616) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 107215269904414) (lf 9731956871) (lf 9731956871)) (node (lf 130853293572238) (lf 900825489194156062) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178579089) (lf 1071972720931880998) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818463007429755056) (lf 7231952435987167510576) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5704458261) (lf 113262583201827) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669479) (lf 113261778665550) (lf 135802102669479) (lf 135802102669479)) (node (lf 614427) (lf 1153011673687425032) (lf 614427) (lf 614427)) (lf 140754603131118)) (node (node (lf 12550627467) (lf 7822239221555506102288) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172896167502018) (lf 954875283268862028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1153051256375050252) (lf 16443580645) (lf 16443580645)) (lf 3244337)))) (node (node (node (node (lf 155659) (lf 3490121) (lf 155659) (lf 155659)) (node (lf 88521357598865) (lf 7822338300747308433424) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729259970569) (lf 8855337975369133785142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1153055654555844622) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 89464347826477860678582280) (lf 7822338305145354944536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028331806791) (lf 1071972718918615048) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718443) (lf 1098992669026058320) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 13087801516) (lf 26939175837705) (lf 26939175837705)) (node (lf 1378164161560985618) (lf 131952938975272) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406084) (lf 950373882530496562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 7674728341350577111096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3691241495) (lf 774702708455309328) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495992472) (lf 112163072344140) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832771233) (lf 1044909887320473608) (lf 14832771233) (lf 14832771233)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 7822131139562495524888) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 1080973874214862920) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 1153055654958497812) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 107214867136528) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 1144001175226744862) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 950360686377500692) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 1153012775078117412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520417976457) (lf 107214867447862) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740197) (lf 12886425640) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777863) (lf 140753326932051) (lf 1777863) (lf 1777863)) (node (lf 1693418338862694456) (lf 1153035866970128452) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988180) (lf 94567663992848) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 141300197630113) (lf 1144027566593523790) (lf 141300197630113) (lf 141300197630113)) (node (lf 942187) (lf 738678309214519308) (lf 942187) (lf 942187)) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3260771) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 954857689203769368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772278987) (lf 1144026468424073292) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 1062940782262845478) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 918841536568459288) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879637135) (lf 837769596852682782) (lf 11879637135) (lf 11879637135)) (node (lf 114912858316945) (lf 116012436684880) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856689) (lf 8560081975002093977638) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 112163273785420) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 954875276826345512) (lf 1499191) (lf 1499191)) (node (lf 729113) (lf 87970057535496) (lf 729113) (lf 729113)) (node (lf 958573) (lf 1153055660595642472) (lf 958573) (lf 958573))) (node (node (lf 6789122479188201341064) (lf 1080958478233501712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681079912863791333380) (lf 139650460450942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 828739301411323916) (lf 1597603) (lf 1597603)) (lf 3227943))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 8855256894083166552088) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 140749300826160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13892722831) (lf 954870333990141982) (lf 13892722831) (lf 13892722831)) (node (lf 167133284016168) (lf 1080969474289303582) (lf 167133284016168) (lf 167133284016168)) (node (lf 16174948497) (lf 116009885745194) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395719213236274) (lf 9002839867066505691184) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117110136283283) (lf 131954281570416) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986675685277862) (lf 102266796605494) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810635) (lf 8560036922513145774088) (lf 1810635) (lf 1810635)) (lf 17249067201)) (node (node (lf 221197) (lf 900822189719748624) (lf 221197) (lf 221197)) (node (lf 8412670172895966150788) (lf 1080980470881976404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 747685508603494414) (lf 15906676933) (lf 15906676933)) (lf 3227955)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 10805829777) (lf 8855391997673941401616) (lf 10805829777) (lf 10805829777)) (node (lf 99135754527523827993837576) (lf 7822347328837284118582) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 828750302298963988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130965958639626) (lf 8855392002071987912728) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929465358) (lf 950340894765252622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 1099005863165591656) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389073414974177288) (lf 131954482970736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816485367955) (lf 12886376488) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002017000365523092) (lf 936849883133509688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974903) (lf 9002947957855609290808) (lf 974903) (lf 974903))) (node (node (lf 12282175639) (lf 864774701002719248) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 139650863038590) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248755873) (lf 8560226073697495678984) (lf 17248755873) (lf 17248755873)) (lf 3490065))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 1315073083908046852) (lf 819738698689347608) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8560262142083443769540) (lf 1144027567533047886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 828752502127525924) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 918841536031588368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 105564660285470) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 950373880517230612) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 1153018272636338212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 114909770817677) (lf 107215270101046) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 116560715481128) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 8559919828922833928200) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 1153052359644790852) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 927820693310341136) (lf 88520954929301) (lf 88520954929301)) (node (lf 140750441808032) (lf 102266796671030) (lf 140750441808032) (lf 140750441808032)) (node (lf 1990885) (lf 87970325970956) (lf 1990885) (lf 1990885)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 102266662223896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162635) (lf 1080980471687282772) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 792727003643379754) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 7822239229252087496734) (lf 16040419495) (lf 16040419495)) (node (lf 16174948559) (lf 1044951123033391140) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 1098969576328642598) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 131954483085424) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1080980466318344232) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777865) (lf 1071944681372106760) (lf 1777865) (lf 1777865)) (lf 14093884496544902398014)) (node (node (lf 7969822190145161576584) (lf 900818891184865296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125907840344261) (lf 116561118920788) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1153029266142167052) (lf 7852597349) (lf 7852597349)) (lf 3162411))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 927843788020891672) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 9372026966613175435342) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856897103) (lf 1044936279357980728) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671480967) (lf 13087637544) (lf 10671480967) (lf 10671480967)) (node (lf 11879686289) (lf 7822347315643144585246) (lf 11879686289) (lf 11879686289)) (node (lf 942163) (lf 1062965521945559082) (lf 942163) (lf 942163)) (node (lf 16846348531) (lf 8707800048277673082928) (lf 16846348531) (lf 16846348531))) (node (node (lf 117110136283269) (lf 918844288233209928) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 927841590339813430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 7674638242969750470664) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 1144016569598197776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 900822192269885494) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1044923084010487822) (lf 15369543845) (lf 15369543845)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 12953329817) (lf 774706007527112728) (lf 12953329817) (lf 12953329817)) (node (lf 110514274869385) (lf 9372026953419035902006) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1098966279941685268) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 98966650028062) (lf 15772000427) (lf 15772000427)) (node (lf 113813078204559) (lf 950360685974847502) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 140753327358060) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389090457605734408) (lf 13087752372) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213631667) (lf 131953475846184) (lf 133603213631667) (lf 133603213631667)) (node (lf 680007) (lf 1044949469739245648) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 1153051259327840312) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 774706006990241808) (lf 12282224791) (lf 12282224791)) (node (lf 137451504287898) (lf 1080973873275338824) (lf 137451504287898) (lf 137451504287898)) (node (lf 140752254075040) (lf 1153035862943596552) (lf 140752254075040) (lf 140752254075040)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069256880132) (lf 1143997876691861528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443769480) (lf 918844288031883336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 1062939682751217700) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 94568939978776) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062946280693907620) (lf 954857689606422558) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388905489) (lf 1098994317488193556) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 8560118002699601379364) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114910844559497) (lf 1080963977066709046) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025301) (lf 112163071557672) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023575) (lf 7674485120582419595272) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 9003056057440805912656) (lf 17114816755) (lf 17114816755))) (node (node (lf 101715094462601) (lf 98967590404112) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 1080963978207559734) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1062937482385784844) (lf 1990887) (lf 1990887)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 927840489486008344) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 7822338331533634011208) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 828759099197292592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 819744752982736926) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853696258214) (lf 927843788423544862) (lf 130853696258214) (lf 130853696258214)) (node (lf 132505178579145) (lf 116009617309734) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107210014896) (lf 7674674290458467172394) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7748434236364146507923) (lf 109964048269379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 12483723436) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 6493992579054663139336) (lf 680011) (lf 680011)) (lf 141304358953199)) (node (node (lf 10671579283) (lf 837769595913158672) (lf 10671579283) (lf 10671579283)) (node (lf 125907571875973) (lf 954873084245606472) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 9002947933666353479692) (lf 7852564549) (lf 7852564549)) (lf 3309867))) (node (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 900825488791502872) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 950349690455752712) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090831) (lf 140749837697080) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600770206283894702214) (lf 13087752232) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 12081004584) (lf 16174686353) (lf 16174686353)) (node (lf 1728659) (lf 950357389721616432) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 8781695110963702595632) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 12886425772) (lf 3825655833) (lf 3825655833)) (node (lf 2056347) (lf 828737102388068360) (lf 2056347) (lf 2056347)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 954868683783176208) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 1144016572148334646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 1153018271159943182) (lf 7047274567) (lf 7047274567)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 548869) (lf 548869)) (node (lf 87971601793166) (lf 7822320286348798918672) (lf 87971601793166) (lf 87971601793166)) (node (lf 57729259986953) (lf 1080969475899916342) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 8781587005880947834894) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728186064937) (lf 1144019868669952024) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854107422429315212) (lf 116007604043784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 1044949473497514064) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175854089) (lf 139651063988264) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 112161729380392) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 140749300195376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 134706416615636) (lf 882806686598283320) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3691192343) (lf 1080980471888609364) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 131953878990960) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 1153022668803866632) (lf 778319) (lf 778319)) (lf 3178765))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 7379409281792660979736) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 131954281758832) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 9002947938064399990804) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 94568939913232) (lf 11476770955) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 918821190502776862) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071971074416656526) (lf 950352989795991572) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129722695761) (lf 6789149506826970382372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417992841) (lf 113262785364046) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 954863182198259752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 1071984268823871592) (lf 974871) (lf 974871)) (node (lf 7852597305) (lf 1062977062656868414) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 7822131135164449013776) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288670369) (lf 1144026467081896012) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 720654015100207116) (lf 942181) (lf 942181)) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 900814493675225112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893214411) (lf 927853686309896268) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 882796797167697958) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 107214867202072) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879669927) (lf 954862087652933662) (lf 11879669927) (lf 11879669927)) (node (lf 114912858317001) (lf 116010289201200) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 1153055656032239652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 12886425667) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 918844280247222312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 747685508200841224) (lf 5973385241) (lf 5973385241)) (node (lf 1144052310303654074) (lf 8781713156148537688168) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101715631349897) (lf 918828891647868944) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412161093) (lf 113262181384270) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 8560081960708442816524) (lf 1925283) (lf 1925283)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 864791194214252568) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124496039062568972) (lf 9371900862525073948744) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080994218402152620) (lf 1062946279820984368) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113809185431687) (lf 900827138461597726) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 918839887703670814) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 950356289807319082) (lf 16174948553) (lf 16174948553)) (node (lf 1990771) (lf 7674674293757002055728) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 113262785462350) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 116560313548884) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007643) (lf 6494001586253917896712) (lf 1007643) (lf 1007643)) (lf 140204511772910)) (node (node (lf 837756402512576650) (lf 8855256889685120040976) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 1144026467618766924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1153052355886694412) (lf 15638241477) (lf 15638241477)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 8855355968876922372112) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874249) (lf 7822338321638029361206) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 738678309751390228) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3473789) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 9371864807339775852568) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 87970326142988) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 140751448309840) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 112163273670732) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 139649520484392) (lf 102816619602099) (lf 102816619602099)) (node (lf 8117540287063797563540) (lf 1062965522482430002) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705476960436) (lf 8560226100085774745656) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10268893331) (lf 810731505474273296) (lf 10268893331) (lf 10268893331)) (node (lf 101717040857240) (lf 113262583971918) (lf 101717040857240) (lf 101717040857240)) (node (lf 17248788641) (lf 1098953083654225928) (lf 17248788641) (lf 17248788641)) (lf 3375377))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 8855148807692109463576) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 954875283671515212) (lf 119311039013001) (lf 119311039013001)) (node (lf 131957033582792) (lf 747687708834709540) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624270987) (lf 105564056190992) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 98967590518814) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 116008409350164) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992464) (lf 6789194542823244169252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97316510998665) (lf 105565330522147) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973740181) (lf 109963645616168) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023641) (lf 720652915320127496) (lf 2023641) (lf 2023641)) (node (lf 13872483031964266987576) (lf 8707908145663846449220) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 84628054252196339615170568) (lf 819734300642836496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115221553312) (lf 1080980470345105492) (lf 106115221553312) (lf 106115221553312)) (node (lf 106994141370981130044981282) (lf 747685508469276684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1080958478770372632) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 954876383585796174) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1071947981517602854) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 927848735823216664) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468647) (lf 864791194616905758) (lf 16040468647) (lf 16040468647)) (node (lf 14027448521) (lf 127557510103144) (lf 14027448521) (lf 14027448521)) (node (lf 141303419347153) (lf 1153018272770555942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422724115) (lf 113262785413198) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 1080976068271767592) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777877) (lf 936836692550746120) (lf 1777877) (lf 1777877)) (node (lf 208915397509228) (lf 1153055660864077932) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 7969714099905612644488) (lf 1144008873016803344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115941660810297348) (lf 109964049154120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 7674674273965792755724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 9371765728147973521432) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 9371900864724097204300) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994217999302828) (lf 936846589766008882) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 10671480971) (lf 10671480971)) (node (lf 1369155862660448272) (lf 1144019869072605214) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8855378520966094717072) (lf 950367284923760682) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577896691) (lf 1153022671488221232) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 131954483134576) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986675685277846) (lf 105565331488822) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056413) (lf 1153012773199069192) (lf 2056413) (lf 2056413)) (lf 17248952513)) (node (node (lf 172045) (lf 927843787484020752) (lf 172045) (lf 172045)) (node (lf 1630279) (lf 1144030865665278036) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 792721504877281294) (lf 15906676901) (lf 15906676901)) (lf 3277107)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 12953329823) (lf 9371900831738748370960) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485877768) (lf 8855364996966898057270) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 936836693356052500) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609030) (lf 3408255) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1342130965958639626) (lf 9371900836136794882072) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 116009215311886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 140753058922600) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 82209907429028706310520840) (lf 139649520787582) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133603213615283) (lf 109963242962984) (lf 133603213615283) (lf 133603213615283)) (node (lf 778329) (lf 950373882933149752) (lf 778329) (lf 778329)) (node (lf 8523800631) (lf 8707908139066776682552) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 7822104113566684741648) (lf 10671546515) (lf 10671546515)) (node (lf 138001260109995) (lf 918844286689706056) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248690337) (lf 8707800026287440527368) (lf 17248690337) (lf 17248690337)) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069458231330) (lf 102264782258200) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 7969930299079227113608) (lf 1080980471284629588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 882795697656070180) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 900814494077878302) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523123217) (lf 1044951121959649300) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 828752495550857252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114910844559501) (lf 900827140072210486) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 131953878499368) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728663) (lf 1152998479547695112) (lf 1728663) (lf 1728663)) (node (lf 1040507) (lf 1153055658179723332) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 954842291477217296) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027619828400288) (lf 105565331554358) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876163) (lf 882793497290637324) (lf 1876163) (lf 1876163)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 105565197107224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 1144030866470584404) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 828755800662409258) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 43432789811215) (lf 94568940027934) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 8855256897381701435422) (lf 16040419471) (lf 16040419471)) (node (lf 14027448465) (lf 140751649669156) (lf 14027448465) (lf 14027448465)) (node (lf 141303419314353) (lf 8560226090190170095654) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013707411) (lf 139651064479870) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1144030862041055272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777817) (lf 1098966279136378888) (lf 1777817) (lf 1777817)) (lf 14093884494345342271550)) (node (node (lf 7969822190145161560200) (lf 954862086713409552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 112713432342661) (lf 131954281709680) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 8560226075896518934540) (lf 7047258149) (lf 7047258149)) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 954865385785163800) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 9372026969911710318676) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 1062950677867495480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 100066497314856) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686381) (lf 8855392005370522796062) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 1071972721200316458) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 8781587024572645507120) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 954873085252239432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 954863188104085558) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 8560081958509419560968) (lf 1728667) (lf 1728667)) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 900825488254631952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 918836590779400246) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1098966279539032078) (lf 1892455) (lf 1892455)) (lf 3211577)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 810734804546076696) (lf 12953329809) (lf 12953329809)) (node (lf 128107132035271) (lf 109964049203272) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 140748226986004) (lf 7047028777) (lf 7047028777))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 819741997224230942) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 950373880114577422) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 1099009161700474990) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724190736521) (lf 12886376483) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945163411) (lf 139650057355304) (lf 133602945163411) (lf 133602945163411)) (node (lf 974931) (lf 1062965524495695952) (lf 974931) (lf 974931)) (node (lf 17114783927) (lf 936856480001851454) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 810734804009205776) (lf 12282159239) (lf 12282159239)) (node (lf 137451504222362) (lf 1144024268058640456) (lf 137451504222362) (lf 137451504222362)) (node (lf 140752254009504) (lf 8707908112678497615880) (lf 140752254009504) (lf 140752254009504)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 98967590469656) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443753096) (lf 927851487286640712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 1071946882005975076) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 107213927677976) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 1080958479173025822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418129) (lf 140751649538068) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 1153022670682914852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844690577) (lf 1080971125167358006) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702322458773) (lf 113262583201832) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004269683425430) (lf 1152999579059339272) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114816747) (lf 1153049061915164752) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520954912905) (lf 819749699845537808) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 1144014372990861366) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1071944681640542220) (lf 1892547) (lf 1892547)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 954862087250280472) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 8855355999663247949896) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 96767761170480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 878301993499017246) (lf 9731956875) (lf 9731956875)) (node (lf 1071953479747289230) (lf 954865386187816990) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724066449) (lf 950373881725190182) (lf 114912724066449) (lf 114912724066449)) (node (lf 8892402629997261095088) (lf 6789203556619568693296) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 109964250579016) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 12886376620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007699) (lf 6789140484234552836104) (lf 1007699) (lf 1007699)) (lf 1153061709118619886)) (node (node (lf 10671579275) (lf 864791193677381648) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 1080973873812209736) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1153035863212032012) (lf 7852564517) (lf 7852564517)) (lf 3326251))) (node (node (node (lf 79791760605869320014209028) (lf 3506553) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 918839887301017624) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 950350789967396872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194347) (lf 936856485370658884) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 12885229603) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 100067101294632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 950360688256548912) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 1153049059767681072) (lf 958549) (lf 958549))) (node (node (lf 954862087250813060) (lf 1080976073842098252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825541145) (lf 109963646435400) (lf 3825541145) (lf 3825541145)) (node (lf 1126020867216195738) (lf 7674674271766769500168) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3514795)) (node (node (lf 88521357615247) (lf 1080969473349779472) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 900825490804768822) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7674674275065304383502) (lf 7047274535) (lf 7047274535)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p36166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34cc32880cb0562365a7e2c22305213e661588fc48eef091c6b08223069a0d746b5826504a510a604f82471ac2088c14887bd048e35840198d8b044632243ec87770fda3e646b5823d046a169c2e885db0bbe175c2f0826504ce365c6cd8d951b2235d46bf86cd0c5e18a420d84290b7a1704303853f208a35ec1aa830aa08b0cc41af8159064d410e2f3838b07260d7c1b081c51f4614fc304862ca077154429f4f998f7a091c6b08033207636547cc903f1af541062f18628a07f182c11682471ac2088c11e85d10bb6177c2f08d971b36364437983bf207b173c32d86289f3340ec6ca860b045a1ef41238d610066088c11e85a70ba2176c2ef85e106160c346cb8d9b1b220d340a782631a8600447cc86610c5140ee3de82471ac200cc81cc2230bae08f281bc06b04c540d60268f98a0670b6469e50318d520bb2817c1e503c600aa816c053005540ae0048294a0531a3c2e750278c723662812d0191ad5408e08182eaa043078c1ce501f844a0d44185501d8f92220c3f082eaa0370eac6a75019844a0d4c12982510c0201646cc82d71a79402e3648d9c9feb0efc1f6c47b07d93f2e1dd85dd0a020f427e1c47708d615fa123cfcb048d217644187e88f4b06c43c0c7810f49091e123900a849315e4242424790ba350c7e18d7f048e366c11585ef0492092c157832d1ae235ec11386e9029e0c347fa90178fda21cc3ec48498b5e2154441884890bb3f0c6bf82471b3608ac19c885d04953f4e5ef861f16393f0e7e58fc29f9b2c2c33585850a293f0e1238d9b201617bc1158fcd04960abc6b882271fa60ccc6bd86e91fea1f643bb87ed1f860c2a80ac60b0c513f4e7e98fce80cf019c29f5013877e0fb2808c06b0a7d402e1238fc09fa7091c6cd80471f9a0ae47df48579f92215a7e6c2471b3608ac124885d8bde3efa3b9c637044e2172123c773048e0abc1568d331f9a0a646998d97201a3644241845f17891e263c48fc9910a1f8a123c5f30456091a7e1c34f1b151dce2f9822b0ee6091e1238249067e3f223b9cd71044e17cc7e18d7504563f4c6cb900b0c6e0b040238ff504961f543ec833f06760cd43b987771a8635fc6bd87e110aa1fb40a782f11fae0c3417680ff069a0d442d382871ad6195c6ca84530c16033400d82629fa70ae46998fd31f9b0cfc7e64fd3857234cc2f9822b1fa6092a42ec09f08be195c42a87730faa0a523bec77d10b9403e44187c8a01b08ac02785f50495402e6cb8d750d321aa47ad8d952013181431450078eee1f32802c7df200716bc3be8850a00307046a744a18782019c250860d07f93ffe31b82929ffb19947fdc63d0c7e15fa7fcc2ed1fef1f2444187e084c3173c01582610b9e00ac390819f06e53fd67f982931a6618dc15c8d969fe7027c1484fef8f963f6e44287d69faf053c18447798ef21fba7e3c22b1fdd3f0e7eb8fc31b3617cc7ed8fc71a853fc611582489fdf011c1244fed8da236727f5c2fb16053f9e1df804f0bea0fa27eec3bf009e17d41f54fc39fae3f0c6bf8fe71fb93fa611282529fcf3f5c7ed8d430bd23f1e1158fc704913f962dd86289fc7220c3ea4fe18c82199a7efc7cb110a1faa7edc04b1fae3f0c6bf822b1fb60cfc6cd82490bd23f763938d949fb7012c7eb8245845609127ecc1331a9d12262988372890712242b684828f1b21143c64fd7856634cc15a8d971fae07bc3a68d43067e366a400c87310013f5e1598d33056a365c7e9822b049617cc7eac74d1b353f4e0258fcc9fa31bcc1944fc39f963f0a7e7cd331f9b07bc6a14fcb80963f266a18fc7808e3f160f78d329f8708ac1228249067617bc7e0cd9b1f7f1d346cb4fbd8456013c2fa824890b321647ddc8730f8131ae2ed80370479212e3bb884b0b5d19be2c0854f0b3519ae33585b30cdd318e113805904a9316e44a87b0942717c41f24a0b8a521ed443d883a94131bcc19a870c940b28146358a0b097612bc5094a0598b6282c50484b11409316e62d8c5f0966318a62dc4bf0972316a7dcc37b06fe299a635c4c1097a12dc6354a0f8976186479c4a0b9416283c25a8a029b270eec01d83d1079a364c20485011a85364e6cd84091b253ede059857e9f6b1bcc2f287069f6716542c9875f0af2128a7d8c87d1f5f21ac4054fad8aaa13a42cd4fab803e00442f883ea8c631b54317c6310b6218ba7d4c4f70a9e14fa7d3c27104ca358a7d2c4c9088e12927d1c429083614fa7d0c53f0afe1bd42e7873f0e453e7e1d08f9d8e8a1d0c2e74f9b9eca082c21fc1df005510e621f852d08713e661df850b0be20fb27cbc6450c8615fa7cac55903a53e4e2ac81d49f23222c4164f8f83be02d27c6c5051f1707c44178f8990f61eaa7c3c44308c5209622784aa8eff1dfc4124f8587e6111c26384a49f070a641cf4f81899e3dfe1f984a89efb0fcc7bdc4cf09493de63a087629eef136c7bac5830b313dce223847e9ee31c7c3a08f6f8ece0b5c1cf4f6d9ace35cc13a8d769ed706c47b4c7b1112a1e6a7b3c75507371ee4423889c83af192c2bf41cd83ae14c40e64399873615f41cc46798bf218e433c4f65832e07741054f638bca189a7b0c1e104093d7e2a6837d0e59145e27985170a0d3d760c681f69eb736646cb869f1ae902a605280a90afd3d6611382929eaf055c1934f55844608e27a9c0450199) (ReplayFast.packedGroup 6 0xdc15b8d911a86365c2f3874d1b361bcc19b87089b273e643de88830faa0b3c8274c898c720a52401c0590446200c12a85a30b5208dc11d82949007088c3e487cb110622143de87d7046e169414a4777848e358413382231b160d4c7ea88830f7a1dda3e1c52d0a5e3eca334c157066e3f4214ac0a1052919460998d7f048e3584111823d046a175c1338d95207e35aa237c5810a210e562ed8033047a1ef444187c902cf091c6b082c71ad6362c133901882671944825813306ba35ac7df831d061e0d34328839508de35c41238d610446059c3de88830f920b2c8344167848e35846a180370446059a237c2471ac2350c01b82231faa220c3de8167847a1f0c2ef8d9502ce366a1cac13306ba35ac1a68651048e35841118669072a0aac15b8d711a663f544418428872b32243288fbf0cd2200c6c883951ae204cc1ae8d6b061e0d341238d6104463f5444187bd08de1f0c8218d9488df091c6b080331a6611ec23743958bda0e541cb86411f8619b2401c13306ba35ac1a682471ac2088c2f0803b100635c46c987bd11063f563e487d520c9364e123847d1ac11aee1238d6104461aea401c1330cd23efc187865105923fb41828fd920d6050a334c13306ba35ac7df831b06c20d7c187834d0462091c6b082231b2e200c3de88830f921f5433490651a6635c48008d931b22120c22f8b8c9b270d341df8fd50546364a7eacd970a163f52800c2471ac2088c099834d1b2e200c3de88830faa0d746b587c920ca35c414c8fbe9f9f16a412c4d93848e3584111804d0056014c7e782590bce17fc6ca4803848e35840998fbf06360c3c40180330cd234ca401c2471ac2176c23e4669808a40040bb446f808a11ba0b3c5e50e1104ce0b38d97026618f47ea423b9fc61ef20b3c2471ac204cc31e8d9b0bbe3efc32882230476059c0f283951ae219a411e87bd11061f5435dd04d20c20a42334c2471ac200b401d80331b2234cc23d82b701a118f611883310de60c9a11dc1331f7e194411882471ac2088c31e86f9072e0c9c6b8832f0662350c6cd80370bbe08f43de87c5110621143ea8803209a366435d823b056e34cc83682908477091c6b08d9b0bbe199c33585ed0bc6114c6c88d931b29059e644823b08a63f0c0b38d911a66091c6b0803b0bc20eec09982230cd208f427f87c507a241c64228802a0db027c04e8d71059234f2334c1ef1a86353c19781c102f508ee7df865104760aac1cf423ba0da190432882471ac2088c16382cb059235ac6cc8d3d0c0201647f686690ba217b42f18d911b2a00ec135823b04aa41be80787bca0db0e7c7df47c3848e40e46b0447d844608f2237cfd901a5059e237847d0afd04ce0ab8d43002a008432881670266365a3ccc5eb0e1104ce0f78d4f1a6604cc15b80ca82cf3f540ab8d431f7e0c8418a814d02ce068c1c74167848e35841118c6b0f86217c3cc803702ce13fc3855061814236641688d3c9f7f3efc8308bc0a0d707041c950618ca2412e1d48d9c9f9f091c6b0822319120fac7d18d950bfe09ac1294fbf848e35841988d9b0bbe0cbc6a180370ca208c4111823d0f7a220c3e487d520963f3c7df832b069a0d746b590651ae2029c830864720d30b246cc8d3d0c02419e02c8258a0cb0a4c14885a9001209627dfc021002a353c09980cb056e3efa7e7c32f1f9d418e30385cea0c30aa4153504b8ca20cc46cd8d9d20961b447df504b8ca20cbc6a183311b36170c2da904aa0bf0fdc015504b8e9a365c33381ef056e34ca328c231048e35841118c891aea1944132827d1ad636541ae860b04c60074034904b06460cac19783310b6a1bdc6a18d9b006e177c11e87c50c5a21141ff8fa31006364482ec3bb0a020f3a825cd75048e358432882651ad60d74118827d1b2a182c13180651a7a01a4035801f003a32248258327065e0cc46a18d9b006e177c8298d71054a173c2f18fbea0a7088c05082910fb221cc3e0823ca09716d437b83170a7e0e3c2ac862c8ca319448298d750ca20b546cc904b0d323d6c3518d9520b7178c80a505981423f1282bd01b1b39415600e832aa0a735c47cc90518f7a220c3ea9049014234f416c904f9b32413631c8f58a0973e643df8fc905d941261238fc51ac1194632888830f7a3e627e6c15702f93e661238d6104461dde3bb8d9b1f32365c2ed82369f33091c6b08223046a0fb62f582471ac200b401d8037006636446a18d33077e142c1f647778446177c11b46519ad635d43bb8651065e0cc41238d61044635d46a18037046a1efc44287e31b3635ac644874d208a365c6b886411f3217b46c882ed0a021a640f78d3305623f323bbc7d50f92091c6b08223069a1ddc12885a90c02002402c8d991a7a0a5416b8d708ca335ac6ba82310ca20c8c19385b50b861bcc6cd82471ac2177c11190451ae208dc3df88850fc60bb43a686991b2e411e14c8666a08b1f543e48293052216a400482549f330bb434c81ef0cce0ac469946518faa35d41188021002a055c6a18651208a0c942e186f31b36411c1538f991f7d411e1238d6104461f541498d70a08b091c6b08d43006e088c1498d71046a1efc44287e305d603fc0f78d330532032a328c2471ac2055c6a18037002a00843ea87c91ad635d411185a50b5209540048fc51ae208ec3df88850fc60bb417580ff03de)) (q (ReplayFast.packedGroup 6 0x91c6b082230d760c34002823d0bc2177c6c88d9b067a1b3235dc0d31af61b9c3748d9b067a1c22099c0071aea04cc1f68f9905d209446b580ff048e358411187ef10be216c3ed86bb0b4a08f40168003006641246998d71014e032c16a82b11b3218d46cb46bb84a235ac09980ff000e35d41238d6104460a4c6b882d31a7a040c6998045014e032c06682b108a6365c2ed865688530fb41288d6b0c16091c6b0822318d6365c805862887db09446b5860b045a04cc07f80d31af6091c6b082230f7a220c3ea87e907da10a46a1814f03de3f5c1868d33069a1b9c2d682630526004400d801f1ae2032c2d3c29d0b9d10a66ce83ed04a235ac0a88d7f0c1618a43648d970e9a366c19e901b0d750fb62f185e51f8105466c580071aea185c0698d7b048e3584111834f04f23e643de87bf110622143f487f706163f5c18483810dd61ba40a8854d0e5206ac1cac87f04a7211c3d14251800e35d41238d6104ca034c6bd8d8b06aa088c7cc87bd11061f243f4825100160c220b3c85d0f7904ce0038d751b16034c6bd82471ac2088c1298d3d026635ac16c82d31b3235c431c82930fae22143f182eb05e209f434c839482670d5413282eb0fca21cc0b3813284a7001c6ba8d8b01a635ec1238d610446094c6b5835504ca01641758ff704a1094e1f684291afe36742d3887304a51b362f8850b0e1d1aee2f283930e1e070433745a7800e35d41238d610fb21f9482c82eb05e235c413e869905aa0e566ca905b1eb5094e0038d7501a635ec1238d6104461f043f68f9904fa3654305839501a635ec1238d610bca18a43648d970bb6094c1a687768853001c6ba82471ac209e41758fb31f310e566cd85df0dd20e521f6c0071aea091c6b083ed0fca21cc3e08f9904f2415c6bf43ed800e35d41238d6105d60bc4132827d0d3235ac6ca860b0c5217442f185e71eb6364416a803b20a635c2155c5e50c510aa62f38fa30c59001e0698d7b000e366c37482471ac2177c11182ab1ae20aa46b582cd07da34f405082970fb221cc3e087ed072b10a418642a9855635c40698d7b000e366c37482471ac2362c111835506161fbc42f87cf0fb60e5469e82d11b3218e430082a8872b028402c8fcf052d0aae0698d7b000e366c37482471ac2362c11182c9058e0b2c69e8d6b1b320d5402c860106163f7c12c4007848e35843e680070ba2176c2eb8d971b2a1b341ca82ab1fc10e563e680071b16034c6bd82471ac235c41ca8d3d059a35ac35d83550fb221cc0b3c5a70446059a1cac7d1048e35843e680070bae36542ed8d9701aa0e5417247d18f9a001c2d18d8b01a635ec1238d6104460b2c16782d11ae235ac69e835500b2028412c8fef052d1f366c580d31af6091c6b082230b520fb46b583550f9a366416582d11ae234f402c82590f9622143eb86ba8f9b091c6b0822307da35ac2d480d31af6362c1aa86391ae20b2469e805904b21f2c44287eb0b5a0c2a1f6c2c7059e409c6b840079b16034c6bd82471ac2088c00385f707da0d341aa834f1ad635fc16382cf059a35c46cc8d3d0bf202846ca82970bca1f641ca862910e6365c17d87c104a50fb62fb83ed1b320b3c6b585ff1b2a1794360862887db16ac0698d7b048e358411186011ad60b1c1668d711a7a028414b87d910e6059e3f6830a800f362c0698d7b048e358411183ed1b2e001c42887fb0fa21f7c0b38d7105920b1c69e8d6b00b20d5412c400787da365c1238d61000e22143df87d70fd6059c6b880d31af6362c1638d6b06aa091c6b0877784460c24214c0050479059e1118ffe800f36743e580071b2a1b5c2f28d8b01a635ec1238d61044618a43058d6b06aa09640008428800f1f2c1f68d97048e358411181671afe10a4003803b006e16bc6c88d430dce17c419e850b0e19059e1238d610446059c1408d711ffe08ec11b41238246032a1f6c3ed0853034c6bd82471ac2362c111823d0f7a220c3e487d5052610a46b88d6b05920d548338d3c855340ac12c4253848e3584111838b067a31ac6a1413384461f043e6823900020942069cd8b0eee35ac06987bd11061f543e481331afe091c6b082a91aea09e411183532032094c1288d710b5240aa3bbc1331afe0aa46ba8777048e358413c823104463f0c6b882d305aa34f47df8d331fa2365c7ad85db05da3ecc11b4fbf826635fc1238d61055235d413c8fbe9fa3190405382b1054d3f0e82880d29f7f040c06982eb1f673f243df4777848e35841548d750eee35c406987bd11061f240998d7f1b1609e481287771ae20b541238d61055235d43bb8d7101a61efc44287e3026635fc13c82ed0d3236647ad86a30c8236542f190468eef04cc6bf82a91aea091c6b0827904461ddc06987bd11061f5482282911ad602848194777848e35841118d990c720a4c3ec88730f82034e0998d7f048e35841548d7504f23e62067c0cf0026034a214c2c70d7635c2154c777055204cc6bf842916de0dec581442988520aa41878b5e9b2708c437b836920aa098a214c4290eef353c1d68d9c88530aa45be43958d9a416a154c1331afe091c6b08223085235c415582a91b2e0e546994669846219a2328c5f10e1110a60998d7f08521ddc6b54429826635fc1238d610446364c1408d95059a34f405082910fb21f5443988830f8210a43288d330076) (ReplayFast.packedGroup 6 0x43a60b78f94a04b085481250d380ea434a6e3c46f13862e4c1748305099e13243178b8d019e02e46e350e786f6439638a8730a1c702dc23250e18ae2081286fd08d1009437607d8f7e8a0b13cc282420d8322083486dc0e9041143662ce859909da088286bc1650f8143562938730a157165c7794e21a1563882869cf6d02364346404887b0f21433e30d861f17394336522859d0b32088425684e909ae2e2c5c7807721970fc420b50a9938611bc57f8f7717260c145c680cf05d242a2864c6b5218f21e4862c87b10cd2076256858b15fe135427090c517162e3c5c6880501ae0fc422188951039431657f84d517163db45c750c384363eb2860c2e91dfd1dee00788450ef542fe2f185cea17b060c0d650bb84ca397285cc08d09d6052285bc071036142d64df80b916e53d762c583a51eb93f561f98fd4a1671564046814b0292028c0688049008a10dc858c53b039d42be7d787a0a15b03b47be50ab83de371a587c7310cee2c3c43e4833908e20ca854c0b91b951e5e3fe8796903b2074249508d912a20720d9c07100ea291a0d4c1b30a3606a2844c2110c253e6627b8f98a10f02e42598118a08f13dc1f64f6d8c3e152403a83f1096e105a587c6b310d321ac4344b0d8c361cc2366c30f0d990f8e1f18050960f151c5834b0b80820d2a581cecd05163db2580c4d11efd1b361c286cc95fb13dc82348f3a1122222237c46f11e62c3c581908b160128c634a8f8091eb07847b8909a91e72c048438b03043a28c42c4846f11e623d457e8383061e0e641b582a3054a097412d82c7213e0ec4585876f02ca41b45864f678b123d9a7c4c54d21191e7e0d580b90f3e3e240f850a78a9a13cc0b286ff0a0e4296835872ca1470c3c850c39905aa0daa83ec4f302ca41f284fd09d068a1c0c38285cea13b05d40b6802aa137067484cc1e10415425e30c8416a12b14ec29c836ea12702e40f85091888e15fa847c34b06ba0d22846c1ad072a1cb2843d0871601422e3b6823ca113222c43b5087960611bc84383af15fa0c3c1cc836d858e0dae1b5853d06d9421e581846f07062bf2836c7370e2613cc2a286ff20d940ce0b281830f813f2681987289ecf3d9c0fb47d78fae3f241755085832a420e2a981d0a10315bc2b8839ca0ff13cc83ec6ff0a0d41ee30c90798caa3a4283bc5711ae941d60468f92a0e71dbc812506d8a0e20b4419888b108e21dc44b88910e521d4c34d874ea0d73e4443b47f1912a1fc2834c8770e59419e3468b08a0cb028c01550619ae221d282dc3f120b3225441b852896131c6438e85ce960b159c69e4aff89ce2a6e2aa8598935b226c411c86b104511be57f8b051606085c54d81db031a087c4d6821d14620df4584846f0a9e412c5854b098eda3f5c587446f86fa06340ed858b0e2a11bc7eb887b161e1ed40fa80d716022c24827c6951ef1400603981b088df153443c879f0e5a06b437e86ff08de13dc5854b0595fe400454d818d160a155c2a78a31209e2c2a583c16503592c160ed8b031fae2c3c3b6859d160a160c4d68b0720af033c05c8dc29faf162c1d28fd6a0ab02e46de504986ee0eba582c59d0b42160c27684e9160e19ac586862f160a195430c8f4aa00341248005051830e413e1be904b82ca1bfc3e050498a623d84580502589da167a800d025161e2c047b7c74103c240047b78206a04b2bfc5818737209222544499025161a1dbc7f583b4a0932c043cd88750e2a3d8430981810a6e28c42a6837d1ebe06b437e846ea08f05cc28850458a92186439848839f3a220a821c30f068940fe27d857e91070e741cf831d110540de0398004a06b136425450338a46105a815c7371a79409e2c184e10b3111be0af816508de2c2a812c5890e2e1d4c33b8b011612406e0f0901981f6081a805d00b00b60822805cd75085207740154fd78e6e3f5c7ae50018a7a3d827f6c4f708dd1eee3fe87ba9fc3160c271859a8fe721ec3f94fdf90f61e7a7ecc6551e9d3f5e1cd8d3c9fab1a1c2514fcf840a15f43b04fc58e7e1cf42e74fc38bc618aa7e0c7410ecd3efe27b85850a213ece27b85109f330f4c2864f5b89ee14326cec6e70f39366e7b481ac9b331a243b2409983360fdc29f4097812e004404c4d978ce21aca6c8c68d0d22173a6c5c073082535fe344875e8d030c3c1cc467b8cf61a042e74d75833a08123e0c54709e61f023e4c7c9105935c644a88929ad740d47414d61861e0dba6a1c10103e134f62c48717074a1d52441c2a50b9d216e0ce8f6090a309741ba482f87e610f23fbc88b11111fbe05c80731a5d1fae33580b90caa36f23f4c4190fab20b43e8c88b100d1f3643d882e8f93222c44b47c18a0e06b43dcc82d11161e723bbc19503a11bae42387b88dcf222c3d446cd832a1aee38f836e8c2706447b045d187e2104a214c1df040908e601d823887db16141e9850e8527113c7be42518c26184429f423d8e82054638f8760800f08b43099036800b001c6ba80d31af6091c6b0822304a235ac0028d9504fa3e643de87bf110622143ea87e90fc608f4186800d1f8a054211ec0071aea091c6b080051b2a09f47cc87bf110a1f8c3de88830faa09446b582230b5a0a4c0a8cd7105aa3664099c6a305d900161238d6104460fb400285d10bce08f401d8d90800b0fb40a88d7f0852350c09980d31af6))) (q (q (ReplayFast.packedGroup 6 0x1f4440943ed8e821d821a3c7d508210c16237858d148a0c141a3854f17210d1e1a3855517150d1e1bf80770c3e20b2182c58d148a1534237837f068e2e4c30d87a10f522e4427b85811016144455a821513860c141748071121a0fb47cc815f0dfa06a41ca87328a231ea45c8858109ee15342c581db0306222437e85111f32057c5c681ad0f361e8c44a88470f6220fc43f81f50e6203543a4851f0ad211042218f7d171d22263d48b9109ee1534399887710fe222c423881311121e8c0d6815f07da143c5c683c50caa1d3c2b181ef08cd202e2c08b9308de19bc7d684db13860c14174890c8f53153437f883720d61cca3d0c46f068e2e4c30d858d148a0dfc5c58077105a2e442c0850d89ee01dc2a6837f2212149c29181b10f421e8c4358847101621fc20a8733078a1bf42864347868e1da43d48a30905b15340b2883701c620b4293888b0f3a06ba518c3470ed211bc2c68a4506fe2dbc0c38a3115fe16048258b9094632dbc38a858d07220d1c3b4846f148a0dfc5c580770c3e038c5c885810b3213b427089c3012e033c5c680b91a61038e2a686ff106e41ac39740dd81ba038c0154893861e420241bc54d20f920762a6837f00ee187c86a458d8aae2df42c68b9308de207410d89c3060a0ba441b8b9109ee1604449890d07da3e641e981bf09b6284e21c84370bca1824314490d93862e4c5c6866b019e195405c8dc8912711bc5c982e90c362e2c31784c121563bfa41bc81d04222ad40ed858b0436270c237858d1726186c1a384f30a8a2d7c3668b6f0e2a439c0c68875112a1ec441b81f50a52035406b83ef171e1a546e384a8903b11bc2c68b930c3620742c0866f1126270c18282e91cca18bc26d8b8d0cd61954733489388de2e4c30d8fe121862e34335862f20f120761a38613156a076c2c5846f0b1a2e4c30d8b9109e6151437f8b5f0d9a2dbc38a90e7031a21d443b889511161ec441b882d03ea14a428180d507de0f1440e89c3060a0ba406b8e65171e28c4317481d97221bfc5c98fe1171a19ac32a881d09d2023421b481d971a2e442378b930c3624345c5862f078e3d245098f2e8b1b2df423783470ed220742c08b910dfe160c5c6856d047a2dbc1bd8893043616344e180cf01722d7c5ca8fd5171e12cc6ee8dcf066242025cacb8d172224345c5861f078e12f46eb8dd30bce0f92449cb8d172211bc2d084ed09ce270c0678b8b00ea02e41e38d2f1b8236dc0218fab01251ea611e8b7c88ab0dec38a872c868f11bc5ca8713068e29141bf90a71722153c5ca83470f5211545be47a9972a1c4c1a38a4508de0dfc8538b910b02153439b85890ee22e4c2ce85990c361cc443a887d112a21ac449880b0ea6433433b82151b8e2e3a22ac713148a11bc1bf90a71722160427b854d1bd2441c4e1822100e207848848b8b08aa1cb437e850d0a223e641e2815f171a06a405c879d11161ea440981f10aca1d34233445589ee1cdc2c4887510ee21e443f8895111621ec423883f11121e443d181b103520604290815f041614441f680d50dfa2e343a780b903d6045422a8568a21313dc2a6837f0c3e440c398852510fa21fc435884710161e8c20a81a9078a057c287510788de1c4c1bf90a7172237a42c084f70a9a2d7c39b858909da085455a81db03063f5c5b7830f05fa440c5c591070dfa14342888f9907b2057c0d6879b0f46225442387b1112621fc0fa87530e620354338861705c21b7c152866ca20f1cdc389818309ee15342c48f890e5a057c43a88770a1e22544458fbd0f62224c44481f50ea61d3c06a86710c9e0b8c1a086df06c60d947d151038a9a0dfc03b861f21ff06c4854c3950e6137a66f4866f09da138427386d513862e340678b8b0172187c6dd43478aae2e54854834716f943f610881d0a1532e5423787711726186c87e8b910b02167410d89c3060a42a4174862f1dfd43f638987370b1213cc2a286ff0e5221d443b88951116224c41688890ea6140c3a78677078a193c32a8b8f171a43e62238f6d8b06242e264847e868f11bc87c837706f62d7c5b7830f068e13dc2c0817321f90d1e23790f906f62dbc87d8ab503b606545af830f06ee1cdc485890d172213cc2a286ff21fe086c4e19103103a165c7b68b8b06de42541b586110e360d1c31286bd0d92173c7ce9105854a0e8c2bd864c868f10f421a81bf1f7a0d1c2f887069edb1c4c2c4861f0e5221d443e889510d620fc449880b0ad21d4c7b684410ce242542518b8ea207270c2b6858f0b1a160c5c680cf0172377c25984bd171e2e2c880c3f30d16128a87fc54509e61c4c0e8815f0a0e20b444588770e52187c8408b8b09ce166a87dc21110b543e687c90fb172143f62878fbd068143ee2c084f716be05cc2878fbd21122ad40ed8fd716de0e141878340903b16742cc821104362ad440e89c2a1f31c4c39b858909e6151437f872d10ea21dc44a888b107e20b444485070a061d3c0f583c50c9e15a42208457171a160c270847ea1ef21dc3944de9921a16742d085810b0613b42738b91171a033c4e18b8b0dfe0f1c05c8dd5142637a2842c38502e6421287ac2c7073107de2c5818303ed43ce5278165175d43c60af8fb28ffb21ec40447af8ffa1eba86ad0d5036143be34590dca1db1cc443a88950b12224c3aa50eb8d121d8a3f6c8730fd9) (ReplayFast.packedGroup 6 0x470630c85490e26162422183f10cee124441088232356226c2af87529ebb076c7ae51bfa2f6035410451bd88223ec439451bb87fa14fa83ccf8720f2140a8dcc7a1113946de281906ba0d61ca28d5c8430ffa14a4398841703020ddc8d54839907221fa8c0d18103e946d61fd80f91f4946ce843869f08c946c60fa85270ea53d8e2f28f630b7a1c228d7c7bb110146b63788708a35701bc0ea51a9832a07528d3c3f3094546962b18464a347210c3fe8ddca2b719548ad8460a343110c41e519f8a5e14f40e7519d80920f9a8cdc53d03a146662bd8484a32f17c41f5519587e231aa8c9c3eb0bda12128c8c20b231f03bc07a802aa31b187c873518b8996111c862486187e221827b9c4cb1ee546263459034a30f0c7437d51858a5a14ec0e947558e2e1d52885c7fd1086442a8c1c5f520253ed61a08fb5069546062928492a2ff1a54251517d8aca07d28bdcd71211a45e639b86770ea6148c24b5177878a1bf47ad51758a7212aa89ec0b922791fae06787eaa2e7061c1be8b06a2e30f1423147e9878e1fa4282516fa14a141a8b6c04907d145ae37c8b908e931d243a751698b12061c38b8839113a1d4a8b3c491135a1d4a8b2c18301ae06ac8b1cfdf2235458629e8204a2bf0fc406b915f22351ee63dc8506a2bf1ff420b515d88ca456e2b1874e8d77067435d51158a961bf428a83c50832445420951598c9e1b728abc71f0ecd455641588351ae21ebc3a9856703e1454e02d8090a2a31cdc8a0c7132281218606b8860a29f033c8a4c65522914536048914b803a05da8a4c0b91bc9451e41187b6a28b1cdc3a951438a4e1cb28a0c6770ea544fe021803d09052c2e01f8b0aa27b1b9c40981f10aca118a89dc71b06261bea89cc2a3073d44de62d8d71160b2c147ae48718a9e21c289ac5cf089a19f4251513390461252898c737225f1c4c3a9477589e610f421c83ef078a1dd47c88502a25b44441ca90e4a25700fc0485129804205da893c03d090144962f28f63224716f438351218d2a129a88fc419223b1f542814fd583323f5288dc7b51042218288cd111072a370288bc3ef1f49194e329874ea20f0e948838d3ca22b149439381b0a1e31bf4878449f9f2e127c22850e586fa4392889c44b090144460c3837d0361443e02183e6a21b21ec048510b8dfe3f2630c8fc89f4f17ac333486b98b63e9a0cfc19f10d544260708292a20f227437581faa15742ac41550ef81da129a86ac1651f1620da869c0ed029143360c181db03e9431634584a6a157316c0fa507d878e14142309079902e20c21a3c3c7068e1412839c4910d5e1dfe3bf886c8a2310442888460a0d30fc484b500b832e00aa7ffc7130eab1cdc3aa46b18caa1ac27f9c0b500553f56188815c9fa317c41f44fcba0d6140a387c44709451c2e38785b50e151f062a386ff0a0e1f047c8852720d13eae38a854709e61bfc6e0887510ee41647c884050a053e9e06a81f49f33175c7aa4f8d832e057241fc7d508251dee3bd883e9eef101c82c4f5f8bce0fa27abc54d02ca20dc3dcc7b9035537766ee87289e5f191c1534de9809e17d41264ddd8a461042635c44309212d7e187836a912b01341f4488b8cee1242442c09510f700fc021850e90f3067c439c0610a7d21c62c0859890d7066401548618b0e2d7a42fc4b721a5214e0ce900a909f13cc7c642398bc208e214ac225052921361378fa6908f089c7f94845844e3ffa185c22318d507e62c581f8845308a4185430d84520c32184c22906110956112825484b3089412c4291844e0a4214bc227052d0f361dd83cc879f0eec1e743d187760f42284c4f30a1108de11182368927161c249450789e6141a281c4f30a051d562c4875483fb162c0fe41f58b1607d20fdc58b03f51d4e2c487528eb316243ac44998b0e126224bc587092d12462c38490892b161c24a4235844608d241cc84710711e564238794901b211c406400f90e6003a3c1c8730f051efe44287be902f21ac40b479390d61e4a3e9c86b0fa514a643d8528908721ec43c483b911620ea409c88b10251bb644a86ec907b225441e47fb8ff62182420c7fb10a520a642288288f0b21143c247f990be1fe2376c8710dd916be42685ae907f213c2d74569908615a241ec83f0ad120ee42085688a5320ec2944839907a14a23bac8390a51003e3ba800e9baf17fc12bc22504ad374e19886f302b20d7c1934dc98aa216147cc4dc7832208123abc5890ead370638a8f5e9b6f13448774d93843e41ca6bdc6111b25322601c8fca972b089c6444a098be62822126c22b0499092e115824a87cb0efc1f243eb877e0faa37dc4fb0df5057627e815c84c708b4131451589ee1452287c4f70a1d144e27b851288a30f0c22843e7877e0f9a5c9c0a51ea50fa61df83e887fb0f041fe42a7845e0a9a069c0d31af50ca61188328865708c4195432784620c9a191c23106450c961188324972308c47ab480b8aaa202a5c7c22f1fa12e362aa8f76971706741054b7d8caa39da5b7c3f50a7d2d7e0fa856509252ad632a8e9c948b111c2424a31807a023a4e1c13b012d24362f28707111316f4314450d8c3e1432419c6070c5920b61f9853e9033061c3e0480b8b06136c2cd480985d21aca3e8c1db1fad1ec686288088f4722443d0c84710311d2641988908b1b0fc47c384130a23)) (q (ReplayFast.packedGroup 6 0x4ac613b8ea4a55f099423752ad815249ac06552ab8b02153c2ce52a98c0e1c8a953c7630eca1c747e252a5819e370a951c0492543028c066529f814e033294ec04b0a294a6e025804f0a1d4a6634486e2a1e3210c7ef90f0a08f15446e490470dfa057c8a752978caa2d8a94ac55d09214a4e118822f0732246a857c7b710461ed42c592928363153430c8073036242bc20c529381ae0fc429492918aba124a8f4c54d23d143c62a690f11b814a3e2b18490a51b08242bd853b095543c687881aca5171cdc32a854f0b0219bc256844322a2225c40987f708c245dc3a751b9888619dc23291b90ea54a162a7858125061bcc5c89284a29f1c548a752898de61e62943c54f0b024a067ad92811f654a1638485f10a1d4a0e7d98f5b02ae4a060268176a4ff15bc2b8839ea4fb0a6415e51ef874a47bc7ae527b8e6e418639690610ea549e634487650ec614bc38e856f0a1e3ecc2f88fc4a4ef004406652759eca49d41058f9b0af60fec25252758a76066c2529273889e00aa938c4a9094e14ec2bd820aa4df1544823526d8c7e1142935c0450092143a06ec19701b945ae1cf916b0731037606e843f832e0824103819b087d49a65848764a4cf037c072802aa453011c914520f897e483a932cfc520cf1d848338762a4c71d3423243258b6a0c92930c62110821f1a86dc21321b5497e2bc847ea4bb0784103525b8a6214ec21d40e787f6039c252506fa0de095292cc015064d065e0ee819704093e360ee8f8ca4af065c7b0525585320b02929c03d019949462218494a49f1bf47c4524d85320e62925c5790ec5492637c8326a017066c805488b8976110c1f8888aa48f03a410352358b0648d28b0c5450a922a227e7c76d22c2167429785311f9d20e641c8730a48b1554274843ca2c315c42b791610ec1416e2c3905aa14b1bfc85252438d121b72836c58320d9038e38a80e2a483155427485a0a47f1bfc751523d97e218645f0523b8c323a5a91cc18721ad07de0ed81f6a46f210c398523589c6167a919c55509ce1682918c54d00e64442917c713214d42968528502a2cb1db47514d9b88a215fa28bc3f122c91426298859c880f054c0d0424d809617cc126440389e6100c41588351f2241643c08877035e101c39744058306366c0fb440389e6145c2848405035e1e6c3c090591102100a202c405081a416443a872ea2cb01cc8b2522d8c12181c29f522b89761fa2914c5ef05720932913c7130e2a27a2912c713238d488e1e38504a4431c4c38a8c1aa41b0f1c83c520189aa167a8fdc2990575476e15085cea38f151437f916ea29f061c7c4506d89c2167a7edc5550b392c367ed87e290c31c5485341b39b4e34e40868dee81630c1405881b3175e21845bb876f161a47c2700d2010869218610b8abd03b61dbc7eb8bb123ea2e120d9c0b1060a087c10b91c7149e28743b7898d1c0229044308a3f20da291c521830f23c642041d8859908de025c36c81b30c3e3682836c76f15fe224c5214e0183b61dbc7008fd714a138068fa8a4282ff0dfc03881a882f705fc00a817a97530df4558490b8dfe1cb23e0c1650f8102c618280b1149a085c55e8183043e272c4858bb10e261534237837f216e186c854490b949a085c55e821f13961db44858b7721162e12586c38316cd242e0c1837d0e2a242c5c287410ec60ec434a82d11752035c700490b8a9a2c341ca91da90c30e0c51f40b1860a21842798217043e483450e858b03b6488452887370a8a41b438986ff02be28fc058914f0b062e3452386190e5221d443b8d71107a3e443fb91510882140c3a78a4b078a193c48540b1843e263445f88bd075a290c1c18699061e47ec1b58399068a0d0405881e30be61c1c2de825b005611bc31480470c360ba47105221a116290a906c30510c2085c10f8165241a487e2c4906ca43b16240b2906ca42f060c0ed854702ca1ee4283882b106a316c3d78d4303e94836182920d1582422c559520d860a42ac4e7908b138141f62a1907c90c3085c10f920d148228740ed898d1fae29443b6914f171a291c260858b031a13cc2a286ff0e2a1864394887518b6423482c81f510c20fbc06a8fa51495453e4c686990cd6453c524520d82ca085c10f92172156483290dd1731ed33da47ae520da41a2ac2855c18303b6435441b8f57020242aa90bd2170f8145268a48ab8a43302b4015521786fa26fa586c3771619485607d84aaa4270e0c908d09b061e0dac1698398a41f195423251c782ca471c3e0520d86fa1f02369c6d30b31482e26a868b0dc5482638f8d98a40f1dbc8f852058ada166285bc37f216d476e1bb91db0361132e26584a6a407017c51852018086404a8ffc3c30afd47f6151802aa3f70e0c187839d068a0d043a191f98be61c1a201c4030e5d47de3b591f58d123de28f9c075023547c617d83b0a3df0e6c3ab51ed8d2a1d928f5c53d041547a603986192259479e12d802aa3cb18142f285ce961b2c3423751e38a6214bc6b047f58fea1fcc3758b0591322c128f0c7130e59477e2f591dd8c76173a8edc07108dd476618791d78e820e728eac07123a20dfc43f82530361474e39b87130e9e1ca434d8752a3a30dfc30d8732a2fb035c8be8494a39f0a941cf51cd81ae04528e5c0d703e947261278358a38f0dfc23751c58022098a8e1c27b1ddd) (q (ReplayFast.packedGroup 6 0x23cc39653dd81da051a9edc29f073d4f662f9824aa7af115c44b51c9a3920b72301c5eb0e0d01fe1ab835b061a180c03f4b058f6a2c12877c29905c1136626c868b21dd4f5614c82dca7a7187c1e38fca904b209425493d181f200aa9e7c57b09494f368818b56a2b3185c8ac538f89a24e3a33dc67b1b312eee37f8bbaa79708fc16253c98cb6173a244c52f0911479e17191e705c148263b59208a78f0bec1da510189a244029e2c7131839453e1be914ea78714bc1f6511d80be024a22bc7f71f22151437f850308ae44729e0c5f30e114efe1cc835d05b93ede3a08fb7073d115e22b874ea77b185c21e53bb888212929dcc87b039d4ede2aa84cf105d4ed622180d703ea451c24950c9a1921cc29d9ceef1cb93be67828e6b0b2e3be278ecf1d1ced4ec61948374a75f1c841fc8fa89ddf3b9c2cb8eee9e3b3c742cb8f10a1ff153487f53ad8d6a1e8443653ab8e5223ce479874ea7531c543898c08a74f1bfc5ea53a5878213e429f53a3817a030c0154fcb8a8a3f2a9d0c2cf0ecd4e7e18a939aa73b16cc2dd862ca737063c0ae519b8a5e466a9ccc25f04c54d86118822d06e142c629690b09ab702346ad9360a72f10f421b92fb8bce404a88ec4f310752c3e3898b0e8b5f15241e386ff223a104203fc7790b5d01f603e800100fd1cae0ca92fa8a331cac28c8732a72b26b49284fcb9f961cca3a4c5450e914e4e1a583410de60caa412c0f31049237646e88df00554e460c98085039d142610382090ae214229c7c68b1efd4e3638f8719064d4e2e32a86190976110c1f89072a7131554267859aa70f195455f5385878e42929c1c209040e14c49c0c5710b354dfe0ce8208a6fb135c9bc937b8a5a166a9bcc0ed0d2a12a2975cfb3269a1bf41e287331f621042960c4d70b3614b429884a50af6080a930c27d24c11cbe1bd872e9fef09c47fb527b8e2649ea85bc54d216d48ae2a1922aa233153488c51d18a9a4742896c54d2259441e0c691068fd3150c3f443478a860d1a12fc22d04bd4aee01f92baa2230a0497550e58a9a4392376c54d222113d627a86eca56f181496052b38b064aca8f1c191256d101e02e8406a2c315348b042398706478a111c22304714dd60c89374a69b153c9a64fcf842e3f3a126c33f04994b6e1c3819525b549ce25484a707f649ca9bbc21d25554dd61078f608cf71c7438c8fc50cf61d8a81dc4f72075127e2bf80af093d358638f8d6080c3018420e83fca6e70be41d753718dfe24a26adc5bf0b6e18b46ad8628a6df243c32a8914a6db225c9b5c7f70e9d46e625891b89edb0efc1e18f6ca6d3153c2c08f5aa6cf0f0c1e084d701da12929b2c3bf0786160c271847ea6c70efc1e085bf0b6e1554274862908694d6648889190cee24529abc3bf0b9216dc2a9850f1eb605cc38447498dfe1d2279dcf391de61a7c79d4d5b89d64d62426cd5b26ae2134755827b1ad94d861df83c10ab210ea9afd25b1f254d7617983b0a6b70bfc1dc53558e3e4d529acc3bf078202342ac8436a6af356c6bb8eb304d23b329aac1950a7d4d4e4b183c712d51ec625a90cb0f621ad23a4c7490a0d1ac625f86b0a6a319c430b86dca69f0a6415e833507314d362c0850ea69702e455c53498532090415d53478a9a1c540c390e506fa21d49a2c7f106b14d0e1a585eb06821bcc3834ff5809217b47fa467f8d0a19fc2e753418dfe2d02901c231045e0e820b3c167061904be0979202a67f017c04752b9808e4ae299ec5e91f8d4cee374830ca67309f423753378bca18b299ac5e9266701047f85311853a0a6c12f931104c54cc63059328a65f0a6c015532d8c1e098a995c47f01994ca63649040a64f10c40495017a02e0c2212fc5bf04be00aa992c60b04c54c8e13182dea643017c02d82dea3cf0a6c8f3530f97e64c3c61447738bb21dca98fc60b263b017c131531b8c6e0a5a87fc18321fd4c660b48fd4a62f18d432b4679891e19e2586cb0d05e14c5619f8fd4a6270e6c3ac5311803e173a987c3a515b14be602b92f8a61b0d3c114530b86a63fa2984c7bf0fc60bba050c0a1052d4c1e2078620a60b18e414b52618bae1a8c2fc9261046d4c0e35185f90c414c0607f80cca5ff016412a52fda00e095297dc38503a94be63008254a5ef18e496f52f58cba173a979c0590bfe0952978c05b01f94b7e96f82eaa5df00cc11a52ed8aae1672975c27d050635ca203c1b7080d4ba61a1850b06814b9e0178f5480d701ac03284a4a5cb216432b52e380663d52970c4271fcd4b7e58682969fef01647fb478985de1e2405d4ff78bfe0bbc7fb8254a5bb155c10d8fe0a5b7155c10e81d0a48f084c92352d985f208641d752d78de60c9a950c03d023e4a8296ac63b0cc94b1602e81b725891a0e34183f909454b4e21585e700860faa8e6c4b323994b460aa80ab00551cbe38a861f0e5d468e2a4861923454b3e2a9808702e2073a80fc6e9203d4b3602185e708560fa2965ce991cd21aa474950618e264182964c32b06914ac64c3893f2472234a6b3c3ff0c4d2c5e58e8619162d356e6b3827d04e20a246ad4d67a5620a0c1358d66a5634ac46ae52c7802a0332867d0cf08dd4b1601f8094a5870d2c0ab832aa5831adc82052bf938202e45c052bd83ce15fa95dc1bf011d4ae62f78ff0a56f083c10252b581720472959c4c90b31) (ReplayFast.packedGroup 6 0x19bc27485810a9e307c2868b2caa334f0c0c195192a373154825837f168554669e1866f0a9e16042748c430a1a2d0aa8bc64f2a0a120aa8ac64f08fd544e39b871327555436037882b10d6050aa81c54d06fa1c5441c54ff8a6214bc1b7830f16294f7e37f84f3214a4f7c39683c50c9e21d423f844110794f0e0ed950d030613b433794ff27865444a81904aaa23315c7eb8c04a7871da49e194a8aa1b13b433794ff2a1a0dfca87d509162954360c1904b2a1754245ea54ff89da060ca8594ff2095542e3378c24aa130c3ca83d24d060954160638304aa070dfca80c37d164553fe1bf8b2ca2e3110c8b854fd8e262f62a7dc6190c3e2d0aa7cc8430e5153de33891309ed7060c7b581f4a9eb137c1e98480a9e71c0c89d54f187060ebaa77c05b0055242e2a2890aa9db1bfca53542f8a9250baa75c549270953a62758436a31b15248c654e78a8a1bfc22a54e58ce24deaa71c0b9078e213a9cfc1e3273d5386305862ca327464c24054df88e64672a6ec4e30cdd536e2b68f7ca27344e401554d98b6e00aaa6bc74b1075535638283df0a29534e38186faa9a319545d954cf8b0613842cd545d82d205bc9cb853b20be075414f945ca99b0f147e5517f8ada45faa65c65516f11dde1c28776a993178423e51259d1a4494743537d8b064df2850c71f061e42847e05459878e51648ca54c7a4d60332a31c46128c61d3aa62c3db10f649ac94d80508f871f0c34384d50ada15bc25185390ebd46562579194a98736448ab47d58dfe0fc42a494c30a320ddc0e881d502be01bca0b87d5082d530e2a4887710fa3e447d794172196057c03781ce98bf0f4c2a8905f010610da5a7d4c318be187c5a754c38c3618645a354c1818e052aa5fc619096a51129bdc58309924dec38754bd8992166aa5dc4e90cdd52e62ab859aa96f0f7c9b454b58e9a3a4232cc5cf0cb252ce22482a50c9952c638585790ade46b41ef85eb08fd1dfe359877f092d52be3b4906ca287146c8a14fd38d2a455a328c50f0ca23eca58bcb171fa552b67368d5904f63902a55c4a10a7d1cce30c854910861ccc2919044a95313b43b485a0a94f12eca4c54a5811a0bd49d1814aa9470a6493f50b985fa42e2a50c83d088630fa864c6552191348e6918838a83b1864a0e548b8c36186459d5459a8b2522aa4fc3c7291552765ff837b1675526e603837b16854f4e62193d3168552661e386191bb930b6597861b1859522e2a285029a2f522c2bf4c9d9a2e33fc0858c9c9bfb372c6bc81011bf92dbe3908b6e901b035c221880ca92f1c7c7e054958bda0f926eec5491bb9524e85884a2a923135443851b78a8a46da9ddc0d52775451e2aa84cf0b31438e15e82bb0c9e438a406c1fb228e2032a47c71f28d9377628188311f223ebc43b8ddca91b186c28c548b8e823edca44c39f290f192c2284f8789663e1aa42c3f10a21224643286b4901b12cc24947a187e2110c25d88871122223c84687a1101a21a4249846521961ad406a80b700de0b9c0a054838ed247d2a40c54f1fd951fe2aa83f3099e10daa3ec241057951ee07e82daa0bf0f0482f515d90261fdc8ae547986fa2edaa3bc78f023551d63c781189b1712f46c554738a9e49ac7e84e01899e0fcc2aa8e01276d51c630c8bcea46f31046278619088648da8bbc87925751cce42187fd0e6645dc208546f9d125034743482587e62092a36c7691b3151ae34586de8f871da434384d524021f0c2cc53b58b164ed2a34c51d1075519e43b881308c14ed622180d709664ed40fa851d10761eca699cd331a6e165c69740e789ae039a81dc19f0e3e40eaa32c76915fd518e1e286fd26d1518626b866ea8bf4aac33784ed0ee1517619783a0a8b70c3c92652378d5e41cc4338523246d51664118830a18f146486386aea8af16e42e58708a8ab011c9ec54538b6e1724384545184a2098aa27c5b70b7e18a2a05c5b1281551362df85c90e464e92a25c5b70b7e189aa24c387075d511e37f8beea88b18bc74354438b721704314516f8a8a45baa20c4ab0d861292a1fca3b00ea265aa1ec61b21fd460e0279182a877025c6ac4fe58b663f92a1cc339286f012c12543578fea0e941ab543580e243faa19c4310c5d4b0e9618342a86316cc2da8746a85f12ec864441f883e18baa16c5b10e4550ae7af8f6326d13f462a78fed1fa24d32a14c42710f60fa281dc3f72075509e115822f057550963b693c30b395016a02837f06fa2c9aa11c76d07655086038861b2259507e30d86b4a8131db4a04541d8c362d2258bc6990c362c5a7afc4251ebd506e0ab832f064d50660ab839ca82f151483f4f1b9dd63c6c3528f108c7f17b431f8664a823186430d9410a82b17bc12554138d2a3f02a08c03b0bc20f3c111d0710f8a088aa07c6410cc950362f18627281716ec332540985fe0ed2a03c76f06020ee2a02ca3b06f629aaa01c1831f1150062d985c30e114ffe9f28798a7fb27d41d289dca7f7016c0474fff8e6e3ffa9fcc76d02a14fde38a871316554fd62d985c30e0d4f1638a93c49f8f17cc1598fc6a7e709e477d53f186d60dcc0cc8328a7df096c1b953eda7ca180a9f5c18323950986118826106554db638f87649fff4db47ff53e9856e19aa9f3c6f327814f962da85c30cc94f8e17983aea7af4f5c81553e18e2a0df40c68f88a7bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1056835907e81c31bfc2ab808d0eea30043958bd081031e84343808101c2105437f8545120a2014a538c070e2a526c9c249058dfe155c7d684e9011a15bc2b88775126242c49de8904926324c45f98bb728ba0c12482d0b1039a10dc1bb94cc8eeb0234274854509e6155c2c5818d0e2a1dd485c86172a31201620a80810f42310c32a8c430dfe18bc59d861b1d2a4fb4748441581c202043d08c0518aa10546208b410976186432a8715031a0dec8c6942f10ea21f417387f110d2309418286af053219c49268307239110563d08bd50d0e13a43d08557011a25a44b5880502de05a49cb83f70829201604681cf2722063c20ad4a50609038604086870aae065407083ff0a92201437f94a7078e2d0c9e985030c3e0ddc41881d51f5e01bc20a480581c21a1c2ab80810f42315425d8bd5100a1dc462b85a12382135c62748058d9a3092070c6870aae02043d080e1100a1dc492085a11886311459d84ad0caa1c4c30d91d8900b151437f8557032a20147d684e9011a41d42b785710e56073c1bb815f20fe3e4443b85190c2e10e4026817d02ae2414613861b1659241638f8fc106ea0b541d14805a9322f3a070c6870aae1e84620808d0e562f52040c6870aae1e8427694a901024ea407086ff120a20141e391b70c3e076c5a292eb164524162a286ff2752155c2c5808d03b642e443b84570e6e241285cc08d0e5a1ca41bb861720ea14ec92249058a8a1bfc27993a90b162d14604845506f6063443a950d214920166228bff03b64baa070cc57180a076c81583a5031a226444e88430dd607f407094bf1881038606a90b881031a1c2ab84ed0b3615b4a5487a1032a201404080e1179e2f541e38bd90e2646dc30f8b1481c3023483a81cf06ee057c5ea94fd238d0206395877700de021c040808d02be05a48628549275641fc1e388311f5e4f5c86380e1082a187c4828901005510562a491b70a4610529ebc3f1095e104a863cc53218e2cfa9d5c54912d625a462b8b4100561c4c30f80e10e52313c43e84af1f5e432a863c61f0e2646da862c58b1882257c4ad8c4503b613cc2a2907f00561cdc41580e129412016343855709da166c2b694a90f42162c37f93a712d625a462b8b410e561ddc0ed873700de021c040808d02d2310401585490c3e03846278443095e432c4028ccb1079038607090c48d0f1e842308a830dfe1a1c5428655294e29f47d6856d14ae431c5338715215a2a0425891d90c3628e28ecc5450dfe1ca49d5887710263e448d281ef20fd431e3d0846115061a1c37f8a85294e29f492087711f5a15c48ec8a708ebf10dc2f386288d0f1bfc23081db09da431c53392eb150e1da4a5492330b3e14bc53e856f0ebe19c4343945915014bae2c5873727ad431e2308a71060a516c52b47a188c21e8453f8bd10cde13a461e84d7188e0fc42a484ed1896186425685810a9e42140b98b3d18020dec97547a18cde135c27684e9095a1184a4295070f4215246218655218e2f3c33784e909ae30fc22184ed188612b40b98b3b293a4d3430d8519078a519a863d085179d3fb633890c68f431184a2f95070cde12b427484ed09ae52143d0951d179e2f5c32a86191fda05c4a15951a9fdb153c7f68f632a35547633784d709da13a425685810a9e05cc9a68fd1078a21ec0e683772a3a547c8d18815111a456aa8fc5810a9e31445a183f10c3e4baaa8ecc4317fe30fc59d86550886519c22a47a18cde135c27684e9095a153c27b834d210a065438f8fa9179e2f5c32a86190f423f04338860d218e0ff41bb887903a91e8633784e9179e186426b87a0aa373a549ff8e90aa0f19bc25684e909da135ca8d83c514ae4da49a68a71066e541aa42c54f0dfa3fb49b483c52a3605cc5e78bd7290a2f4aa8dca8514fa2a04a42c6550a9218642219484aa3346dc43a950d878a41641f78436a97f46345a054998d9a307aa3cc2e12787019413152378bda17ac7ad51d1808a05e2413c8270f7607d2850c06f219511860c181db08c23f84271854f21420dfc5a090d51eae20dc05b950ca143060c9e184611fc2153c91a87712a3614b4271880b209642849bc8c4ea14352fc620446183b6060ca8c8461209643547ab86ff106e0dfc05b806f1056316c0fa80d5028612b42748b3d29322cea230c46106fe2d041bf837d06ee5464337945f095a13a426b91d1246e0c14a8e8b3d0c320df41bb854d214251e45e9871f08860fc47e0867120e54286a8f90a11805547e2c0854f08860fc428883c526d2143c19b924caa3b2f3c8508bfea46f195459e51d18cde135ca2f837d2a32153461091d10c321e8661186550cde12b422183f10f4241cc2888671078a4da437e874f17e61cd48ab51d18cde13a460f4461aa324f0ca8e84611892195418291d129463eb28e8cc490a9a310430c84bb28de135c62792370ce219dc62b8741249a0a6417a9157060e0b74602824f268d1186a8c866f0a9e1604a2f84e9060a11845e7850d1629118633784d709d212b42c0854f03b615340c1951f08c2186439987b510ce07d435786b501aa19c41738fc10e221cc487f887f00de094c0a081ad02be51ca230c54d187a30fc22191d102be42f43ce881308c20f14926833726d1474622185810a9e4d347d983c50dfa118440a884323a22ceaa8fc655187a143459e551d984a) (ReplayFast.packedGroup 6 0xabc99a4dad9b5a384c70782651c2136b6ab481ef1b5955a60f78db104ca36baab3c1051b61559600d8013011d4c5e34e9316aac71bbc37b8348885b10b4317556180260a6c7f8555f84ce3d52aaed2a3254210daaadc57d0415556634a80fb24e107ee0c681faaaaf179c316555589d22a6aaa8c21b25d940062a59000a8eb156482f802b010a10daa1dc0ff00e650ea9e9c4ed0ede1682445c0d7258251d228fc655088619dc39b858907e2222c8b3881f0a3e204c41d81ed08c94e4610e92eca6bf423462d81db27a503ae26b80eaa22702342ac858507a649bc26f906b086e05ac82f80bf2225496e0e694290cdd0d5e38b8356a38f09a413d8ece9f9b0cdc5c84d5ba38210ea5dfc01326bd009e013924d177d009e5df92d91ab60e1c1c480272aa2086404685591f9a471c0e7818f064e16d42de925b201a3fb28e3c2192aa2009c96c83891ab63f345df815702fa012c7f64fcd81863f349c84bbfa5b20864aa880272aaa356c9c8815f24820e1c1c483770eda2efc8e38bc8a72302342ac9391039e063c9d15555811a086417f84e90295554e0aa81e6a9d3502c820535f815a546a7c9caab0caa2a9a230c61b1669009eaa88219011a0bfc23085590b72170400b802720263e4c1c4925b02fa073a92dc08d0ab214eca74925a9f2702342ac8f9326be14eca74d4e90c51554610c94baaa9f502c820843aaa5708547d65529aa5254aa5dfc7130e2a2efa968c1d503a2016c01f92d0a9b308aca6c824aaa9b0104aa5c5e90495552616683aeaa8f06441078208a773154c0b893b8aa8b064486d5543935a125aaa0c0c5029550de19f9436aa7f071c04751eba13a520268bc1e10e82345a24fc49f23d554f628d8525082d54ee2a58525034a105a57ec55315f953162a894c4aa730874058530b84da4c2a6b0c15f1ac154de1c183b2aa6b1db49555533a2464cdaa98c33b27b14b8e13e92e2aa5f017c04a552d9d5e3af41388ea6aa5738cc71a82871c7554a6a94827d04f239d2a94ce65050239728ddc25123750d6e38b835aa343423462d8ed6a30f161c8d0507582aa05da075c0eb230e08542b68571094a14ec10147598bc618b22b3c38720e907e60fd81f90a4a149c2b28567093226b43ac51b3888612cc06b80b903b607d424a87b30f6e204c3c991b2aa4f06441088208aa4b005400883270b7a098a8fcd1f90689548e8b3855d235554860679054a9873f14a61551f985219dc61352c1a11a316c8be5187842a4b02397c5490e5d18fe38d918688d711ac31f52238a86488a9c8c559272146ae2a491aaa62308b498850f186fa43c2201c54b08054ab627b92ac836313040d851d58a9a4752885c54322153eae0c38faaa08f0df482350af896e42ba88fc543223d1ee62a387b88b1b12bc2c65175a2ea1d927b3c0970009209e0c68f66892b035c4138494aa3b1b543648482a21b00141fd910caa370b04a0a82baaa3326dc0398b48aa2f0a6417a82c0aa1b13f427d8326aa0f1a542665505854602d2a7fc76b21d53d9e38b8f66a20f035c88347d589a61f52992d32505c553f629c84a8a9831894a6054cd8a620dd2a60c6230b9d52fe39a874ea3ff13e48ff54af8cc212128fcd1f90681529612d8b5ea94302147ca44cd81da1334a4cc447094d52166e08a56a303137436f44cb888e132a2b1d08d18b6159c2b1918087c30f842875101888e4402a33c0970c5e2132a2fd26f1b9251760af924ea85f0f148ad53d181e64f428bec0d722f93f260398fc8a2fb45f429284969bf70ba430d8dfaa8571bfc39453ed8d2a131a9efc075082d131e22384c7234d40fe2e78f9d207d4f4e2218ed781ae4602760c3f3080136566ca8ec104d23b5a93ec2f524f94ef61fc853ea75748b4314539f8a764e5c0268436a27340bc89c53858c36439a9bec18f02d2073a9bcd10316814bae0b28506a15315341bf861b21522c1a922c37d21e22c128fdc37f1675476625d888b0cee110c1f8882122ce157c29451c99f6614542a88fe6a38317b480951af94ae0dfc58a4e419c8209947295189809605f2892d1af208943b606a867121dd431e38990eca18b05a49cf40af815e050285cc2f520ff0a6416d506b8ab205c4a624fed85ea47ea6eec2d122ad358637e948092631a947394905847e0aea402c26f25f11f561f993788eeb08c4117839888c3137ca60440181da4622070cfb12089020604092dd08c2038453387d514ad03862308775150a02044058a7d0c32138c07085450dfe13fc279858b031a1c5439491b710ea416420091248fab11843ba8a850102202c53e8619246a1dc47f085310a5e138c07086ff26fa2a0425a8ddd078a545c5388d610e820ddc7f687668f4307bc6e1477581c2151437f808108c2162c27281db0b063f8440594af14fa2a1c39b871327be29c41bb877510ee225c394902b0c3e53fc53347758a8a1bfc2798f911076140c22083c52a0a1202070c08125ba0382343c66106060b12070c08108c25374541408188c2162c3d0808114fe312427986ff0a8a038461e8687189618643ba8c01031a1c5439488751ae2416481583ef07e2313462384d726f11dd662586190aae06543ba85a10ee22f443668c208eeb155c25684d70faa311a343c0e1187a155ca548c4d0e26076c5e886871fae3002343c5450dfe1ddc59e815f0c3e)) (q (ReplayFast.packedGroup 6 0x3c425689e7106e30643378c07042e213c56b4105820a317c53689e70a9a2fec60c921715ae301c7e7893e97f7317c536854d01e212b40828871180e1db449fd3c50f5a1cb2078c0f1180d24f60ba959681e303c45fd479f8d2a104e925917481e31e7c0788ad7181a24fc4f38c5f14da041490b8c19127a1ed43db87fd1fbe1e4c2094c0d98be1534536441398be29b40c181ab02be07bc9a6926f022a0f1460680d501ae104c88b8c16927b279c62f8a6d020a485c60c85810a9e076c0c191cb03ea305c06a84c91f0a44347d2479f93ce317c536810501e22b5c90b8c1903b6060c60880b9127a30342a580730f3e16042a7815f0b5a51cc699493d81e22b5c49e89e71822317c5368105242e30642c0854f127e362c60b84cf1f021664338876d183a15343d6927a9b1702e49af878f23992ef62c0854f099e4e241d58598927f317c536911513cd24f64f38c110172317c53681db030603540fa87b70f26445408a40f1820a317c53689e7042e07847b08207030203540788c1902ca151c86b85070f720ddc41880730f2630344058c110172362c08c40f1842e3d84298819b03c2081c92b893d127e16045de8f7b01e2463c895c175298903c64f38c11017219bc2c08c5f14da24f449f8c0d09de01cc078909d0b5a51cc6974f7b8b02317c536880b165330342868b289b170b9c1d7484f830642dc59447ad86fe2ca23d3c03d0122174600d80cc820b279c62f8a6d1b1601cc606806f020a54ec56b86fd0ba230446e495888ba3076c62f8a6d0172174460c81650a8e213cacc83c50f4e51fc9af8c168ba302e40ed8c5f14da060c9b49481078a057c89e90930f661eb42e881f5102e305c06a846308823df26c5c1052a762b5c0ed8c5f14da060c37e89e72b1e30648958c1101724da4a4083c502be44f484987b3100e1e743d685d103ea06ac40b8c1701aa152c2318d8b181a11047bd512b93ce54ec56b958f1832317c53681830dfa3724606854b225606ac0af9480a257279ca9d8ad7020a563c60c86fd1b92076c62f8a6d03061e6c62d91cb03ea305c06a8fa5099252041fd912b0009563e0ed8c5f14da060c0b2854703561e6c3ce8c5b0dce3e448e595992126141460b80b718220f14223858309921202082d53b15ae076c62f8a6d03061bf44f3958f2b3a30640b2854703561e6c3ce8c5b0dce07d40829598ab3b279c37e953b15ae563c0ed8c5f14da060ca40815f0a9a06ac3cd879d18b61b9c0fa959b820a07c2ac7c1db18be29b40c18073021e042460681f50f661b9cacc8c191b923044ac79480ab3305940f8553bab1254ec37e893d127e4da4a40804d177a565e0b6918eaa772fec0f089cb180d362e62f8a6d07de0fcc606854b1b1517463d688170f561ff462f8a6d1f0e30446e48c0d0a9601cc25b85d09f0f02e47c3511580e22ca20d4d11502be06a40d587272a75317e6038c5f180e08749f18b78ab2b08742ab838902e616b40e6520d8a921bfc9065593800e1292ac8c399073e078c96b558f82be424aac6c2990b5143860c8821121c1562e06a86952931562637f8c18ab0f4d7c3d354f5843a0e24a1151138d2a1d8a62fc3891779137e074925c82ab0be41da40c5818a15ec2b884df24de53d4889815520ea02fc62f909c818b15ec2b884df07ae0314240543788e64a8a968c19125a14eae2f493aa9d5317cca1b4c63846208b41b545a983c21d041cf4295a01e3f8c63185a905293656ac38ea904ee3652ac3c23305063652ac2c1db01ae3daaac1c5e30cc955ee2c283d308fd55e607d87670af215f4255853b0415550e15d8304aa330c3c5af95790731202630d8808961f12e458740a5814a0332a1ac4fb06514f6e6d881011a914d4e9a9895ea0ff1bfc11e4a17845a08bc16f4a158dfe2b1a508c61b06fe50d2506c6071f4618ba4fec085011627c6015902f27b5279625e83c7223d275e25c92c0839307240dd853e9397085c10349b78cee550c8a849a78cee12e439b86b110c6265e8468d7118d61fce291875286db0ea41b6435b8caa2eba11ec9d703fb27f40fe823d076a0bcc4e5423d86b6265c4f889fd03fa085c4d387f3142e08f41f68f7913ca1c44338837d136e47d434a8a151422186c87f90e5140e21f45c68869141a195425886ae8fe727f410b89a72a321f444f2435b93fa07f41c4821d076507f6abe89e513fa27c4abd9375134e1db450b902b113a1bac44c87f3074a06340ed81fd01aa272c4db837b06b6093c179907ea97b160ca5e557b932e560c4fe876f2af62852ac1c9fd0eda285c39b876f142a55f44f2837d0a9a1c544f88731218e21d41d28d71134e45440f0821720322842ac0c1ef1b6155fe16483aeaafb54644eb557b8c3626daabcc2c7075d5466a8c89f0aaef1dbc919557586fa4112836c76f20d95466a2d89caa1c34384976549989925262968c2110aae549c9688204835b061c1be81aca87f14dc27e8573041611fc2428049231d16b62c085a590f63f420b3c0c1019200aa006c2911eb2000c00685a50b5a059c23e4a07a87e546403b8071140d50fea1f8a88aae7179c1f540a18c6e02826e9c5570b411c3631785e51ba60cc43798629245a154438655718a620d8c034556f8c1601a2ab6c661090501a6003826300d214fa42cc85908f955ae2159556aad3006c00980929c1f) (q (ReplayFast.packedGroup 6 0x27343b68ab483ab202c0e680cf2aee19ac2c481d5138e2734489865526ea36f44ce81db1fae1e7485a89c925b6133c0af866f243e08f20eac80b039a033c0ea880b16c24dd4abb866b138a02e46de8655170d27164058b8083ab1d4440581cd2aee155c0ed8b97070e065496d81d508de057c0378b99157a133c9c4866f0ad615b439b882d234e1c443388753112e1b9c0f89093257e2e9444989c497332e645d28b9d8966362a5ccc0d70cee0ba425c9174957b19ac5d08abd17552e5e40590f496f303ec4e449c596d6487c5b3479d8e6e1c4c258844322a219dc3ce9166922b2044232491393820736a5d880b0aae13a492090b3011a0ea40ea939f03991fae07482028f3b51a444b451d860a0db42ab851d173a1dbc6e984ed20ad14761b6851d156e4dd45bf451d8d320db428e8b9f0eda54d49768b9b0b061bfc5cb866b0caa3d3ca7a870a8a3b0db42ab879d1732147425684b10b36160c5cb479d83b61a641b6879d138a3f5c5b892db02be487c5cd866f09922ddc5cb479d86da1cdc96e84d7172e19bc32a8b9b0e921bfc0af8fff25b60e945b8451d8e6e076c2c5836d22a219dc44b889b113a208c375917d138a4b745cb845725162e6a0fcc67717f6035c0fc436d860a1fac5238b79149e202c5d2836d1f9e2ecc389851d099e03ac9c4866f139a15b45d790f30172469c41b867122a914765d589150a3a1e74489491583c22e1a489d247040a27340c090b708dd14760cb880b174a110c7e78bb316d21cdc2c489151226204c7c88837175e52ec06789cd01723e1c64783c510764d340ec89cb02ea463a082c4430e261cdc2c4913122ce225c44d851d1076208c0ec810524a12de65bc880b148e19ac1b68fcf0caa2ea452887370e262ec4067898d017212fc8dc8dd9099e292a5d8c65509d203ac52584b11d112ea6405866b1f9e2ea432a880b019e41544e789bd243a07f42c0928b271227225d4d5a52a552de61b6880b14923f3c4058ba716f245448988ba10ce2133c86e4b798aaa202c44b88991f2220dc5d185811702216c7b090f116e5291e3b7929c934f454422186772372269c44d810322650db6405836d1492287452380cf131a02e46e1876f149e2dde3358abd8caa3d7a523c80b149249047d694bb0ede1db45268a4f14a21bfc32a8fff147e290c1d2889314810db6405836d148e2b045b0876d16ed291e40581db148e2ddc3b7876d0cd62e9ca6889cf09d252ec7448bb102ca435437f8e1b08b635ac74d4a479016291c3b7876d0cd62e9ca688f5e948f202c07f80cf2556370c05c90ab17450db65238abd06da2dde405929d248219ac4e68ab5138d0db65bb89bd06da27025bbd4bb05f22ddc5c2836d16cd2dde82487c0957b291c5bb899d29762af45d487c096ef076c7eb89bf248252ec3b78b77243a2de2523c80b16c2291c87ac1db01fe033c7eb8b73216a370c3b7866b29963d7a5b0c0ff019e4d2c55c8dc30ede19ac9c38dbc948f291c4058b6101722d8a5b0c0ff019e370c3b7866b16d22d8c94b8f5e948f060c52390ab16c12e0e1c1951896c30e0ca8c8b84948f202c95585810ede4e241b68b83170246cc5c3436d87060c3c1cc836d075d1fae52395a1138a1fac55b81db21562e6ca9a8b9f1fae2dc45bf8b61061e0e0c5af90f52b3d1faead08fcf173e1fac5cd81652b46415c90f8b9ca0af2714a67876f20ae2e5a3f5cfcf173e56844e292ab0cde1dbc5ce95a722a22e6426487eb172d569e2a7858111322dfc42d8f6116e243c60c090f0ab43568455b8fcf01d62e7c5cc95a70ede2e748a888971f2220dc5cd928b29ba2e5aad3d5a1156e568c2ce95a58ae2491aad1c5311ec22dfaad0c1832b4216045cd904b06fa2d845b8889316fd5686ad08b9f284a2dfaad0c1db05f22d84acfc3af07063f5c5b8483f830646ca282c54b107e14122b0d0af0a5215848e5559d83b6561eac39092a2c74164415949ea003035c25b83f10306458c800559781724832ac7c54b22bf01cc8af4ba9975228728ddcabf0c322ada808d01123753d7e07f9520874721c4a4093690bce01347af842509c218aa0ebc1d707453f363798fccab13392c1408e2eaa7b0a941d1514d807e453291cc0a31ea536761be9238960f3674583553b803e00a40d093a4aa673b4c13e8ec8a8ef1284105537f878e163299dce2f04fa392a960c27b1c5d4a769198aff0b0202c2925c0250052079c8ff44d189a2469a8e6c5e52a6545e62de862c93cb01d44f2479f81aa1e7a8bad2c128ed44f610b885aa22f086c6e9440583b61012406c18d1019445629f836528a101e60d18078a21b154c7ad505d807241727bdc05d037a023a0a7c14f2675048e05181229407116c0878a029a673a8c74b87271cf9317e10d8080983b08545364c19aa7a400260bd18f1f35304610a885a981b05cca404c07830e43c25fdc7bb113e1edc41180d722f12ca62aa84cf240a469a1dbc387043a0eda427c84f2445013e027929c95af35d42be915694db03a49bf49e7a01614fa3d6c3f1096e125a282c1650a09081e10984de81e303c4603821f0f5a081c60c8c5f14da1bfc7e78ad7206624fe1bb94228f5b081c60c8c5f14da4f143d690a6909f20ac8469194840f16042a780f118be29b4603821f29762ca2082c0d5040d03c6082887718be29b443f82531f22) (ReplayFast.packedGroup 6 0x17242db87070fde2284468928f119a232c25695968fdf25ac31ec6ff02ca38b224bc5c90b6e1c1c46785c50b7e1a5c3b8897312de00640148179077e19dc474896a820b1fbc46788a32086239447581810a6207842c38f51138e3f3c4e580d50c7a04144058497278a03c4922898711a625e41be81650805125e4a088d5119619dc24b4941a1ae250445c91e912f5435e33b8497243a25da082c10501e249144c388d306fa435a082d0db11aa228408288cca1b7436c4a0921d1275465637f927aa1b70df438a90a7131225f411e81058cee12cc082463d877e4da431e88f0938f3d443f788a32086239447588c9126a22c44b7871506fa429c8f4896b12be160495589c70ee13d46451904311ca23ac26f47ef9146410c47288eb0a621fbca5484ed0b421dbc464893527520df486d47ef9146410c472853111d6533c7a687ef1e6b1dbc9e347ef8032007c0488025019a23244b188b10fde257a474cf5111d23cd28b2d34d067a4da2475c181042e0efc46489350e2a0df4825896b269a51749b448e5914645943a08f61213223ac2c788e51ef145964519043289a15542a78f61042a085c45888c9126a25ac4af8073030e3d5a840c4b529a212dc840449787e244c444d8823092e46543d684b5210322d406588b6a087228c84488a32086252282cc82111322ea2821c1910aae4e942e485bf1f9e478c4ab8723215615c496d89532722057c90f8e2b8ede25526f3c715030e41626f1cf5b067e143a6edc6ff12f936fe92694a31f9a143a31ec3bf005218f42878337067a55fc1cc463da4fe4204164863d075d23c61df8019005205dca29851291df410c49a48ed870a2d7a474c5011c55239e37f897691cb0b5c2d448db861e0e0c8fc48a391ca228c47683bf26d24d342e485b70e120cf490383bf114623b49b4934d0b9216dc3848337067a238446785c50b7e23bc46e88f10d2e19dc46d8dbf11d24e2c47348dd8eda45641cc82cb0761236e85588bb0a9a0efc9b486fd0b020f0c389873722a2225c44c87f710861d3c394864f0c3211fc26d88e69147238446788a31b3a23bc46e88db0cee23c26cec5831b26032a46ec4ff0b9216dc38386ff11c217142df88ef11b623c434b921d1176087474f48db89fe17242db87070dfe00640148025003e422c8b288dd1b3a22ea451c4ff11c2233c00c85c50b9200942db88e911b6376c473936511de4d8c45180cd01721994a3487070dfe378a6edc6ff28b136fe4748019004a4d9447793630962228c06680b91bce376c2cb8dbea6cb15541df80190782007c9b248db877e00641e0801f0ce24564478867711b623bc473855526cb55dc2738437043e087404751598eda3de246dc4af07e219c4221867711de1dbc17d915902ca22ec46d838923e1456683e9159068d4afe9b292bf2859540e193908092eb53444a784b712e9534625984af116507e625c81f8a6270e9438b93131eb9532e25c8bfa9abb0a1c1408d5ca9330bdc87754698caa23a2a32c6770e2e1d4a865c61d219550b61df83c309c6160c240542b8ede13b46e953d783c2272a9e4c21f25554ed6a27843486d70674104954906d5459610e9164a73f11fc24092bf818e199a94bc38927c53cae1df8f2aa51f0efc46688cb11a23cae25786ff078e3caa928c23d12ee01cc5ce524f8dfe3a52923c52f28d9491637f8986a3ff2c5c74a51a98ede4bb28bed363116d43c62c094649e9b0efc00c83c1003e155427390f09e7b3d3479e85971d2945d60c39502a267035c70640cb877e00641e18025019544be27280c72ad943d62c29356a1e713e41e0855326a943c60478436a1bf1374330957aa1bb0ba442f50db842a13b433790a712d542d637f896aa10f13b410a866e930b4d3412693688197160c270847f09021984065498384c60b6a4b3c1832769253e4b1821f116924e60398d3e924f160492548cf919e259a488c5530a1d23ae0f091fe919f249c4a788cf12720c3c9268910919f23ac4679087077e1c541be81871306493c9b4498391d6233c0c3837d2096260a475c94f26ea23ac0ed90ab216624e449394f51fae2612859c21d003200a496d8b8302f942ae2c093569227154c4894a6d842e1672109c21314d9421e1df815f02ca4d344c14c758aea14fa483c90706fe235257dca1915f6035c63a4de1817237823c7c0d70f1e421a841c1832b1d415e09a80cea093197c9e450038bd6173a3fdc7fb0fbd3ffe0b9926e9e5f150c30c942a9c3702dc1604dbd820634ba6c5c6ef285a1c1a249c3f1078e110c9eb90df092535ae40b8462991f0e2460cc17321050c96112860120050a9e192824a83bf084c07484df248e436c17c8c190aee077c298853d00d216ec30782a705c1306610980e909be491c17c82db05c6077c7974bb18cee265a5d7c21509bd2eae33880d529310f5e21e843907ae417a43cc87910f6023a5d4c3f1096a19dc947912e974303ec8c54b9980e61864260904510fa21fc7d7825318312e5e16b84a296c3099c7744abd86fe361a55ac50d08dd271e27b90471a2d1f0e3b487c2938b1c6c18e836e922705cc289451d870e46a21b6c183248907561b6851d060a202c0e680cf2aee19ac0ea8913138a2e9c3b68fcf1fb6374c55c856f099e2af406b8df90ec60b441da49c58172370c6de876d29a1244e33589c7139e)))) (q (q (ReplayFast.packedGroup 6 0x4baa477c5dd20b9239e020952e91cb4d9c00f48dd808254c2469c2b9257102ce05994868a4b3db400f407f8a4a01fa468c5491f91233e50b91e6919b16248ec44158a8a1052465c54521490d5e0c68356919307947db4687818e1a1a428c72110a122e62c0947287a300ec1e848b78ea626b43d648b59cfa39b414288b3263e3562459ce6d1cfa09b472948b184ba0dca452c191259e037231fc7430c7d1ffe31b809f0ffe3f8c14b424580960ce412247d78c721f5c7ac43e18b0a0f82450c8a1114a2c0c14382851ad922964508d691d920a2476948a19142229413782711b0122964508d7304ee3ba2450c26d04ea09cc6bb428185022284a96826d04ea3aca140c8a52a6609e41408ecc914b3a9c75282871d552286132826b16c1227e2ed92e691134b2c3f3c7e70d3e1a8c74847e79cce1a6c73247bb8fce0bc21b5cea11d1e1a7474e41fd8dfe2baa0f9c5b51111041634a95788197086c2ab94a8803f04140fe801f06d60efc46480cb269a4da40af86fd03e64f8449a41f383fa2484a84836a8197232449080190b9200a42db870702f225ac37f903306ee0df4477401f919e04140fe81f30b9200942db801f21561c1c62f80fd12d622c437f80d71bee38342cb8e09097212cc4b780cb12c51c261c480190b9216dc449830f26ae1c1c1a1945b1fe10cde37e86ff122608f2007c161001d07f61df85c90b6e07f419b821f05f2249a19bc5c90b6e07f438483bf0e0e4d3419b815f067a0dac855854f0dfa04140f988cf0b8a0f0401285bf003e03f490388dd0d2e1eec44f80d711424ed445a48a18972381c6ff8677120d227e45088b711721cdc2a6867720c20dfc45247bb820a076c46784ad0f76136c44f88b3116e22e42a4861920b21c4ca7c489f913e216c45ac8d30a2e25e244fc97b11aa145e2a4851690b7035c4db8bfb0a4a472a3ddc4ad020a076c46784ef10b6060c45a91cb2b3a1eec4728981113e44c245ac58722fa22d43ce88b890b7076c4509587119907f6467810506d607f442d801f03e600949b2936301fa16dc37f88cb0eda45645c692d5226622dc7ec88b49197232c467810506d607f442d86ff003e07cc012936526c603f42aa85c50b9216fc2db87230d2e54ec10e880b1bee3a7c472866501ae3a6c32a88b69197233c082836b03fa216c37f801f03e600949b2936301fa0efc9b485c50b7e422c8598697119622e490b88d491971bfc46588a1243a22da465c0d7242e382c33b88d290b74d949b183bf26d2076c4c3823d0972216c49d908b216626244688bfb27d5216e9b29363047a261c0ed818d1fae46cc4c4897d0eda2e320fec3bf26d204140ed836b119e172401481fd043a42cc42d893b1fae2624a1294f52a05216e082836b119e07f41df93692166216c10e86ff1d0a0f1c46589251b3a512c8ff48cb843a53d41c488cb1b3a501c48748cb8b8a16fc34b8e9f27c64d6242dc1db126e248ca7a8fd712f507f61df9369003200a40bc81fd1196239c4bb8165242e387410f88b283fb0efc9b4892910b607f46ce8dda83fb4dc48b092450c3212d437f897d11a2060c49c915f03f924e62e285b7257d216e1df83c30b8a16dc42d89410b06367449c84ad273e42024a0c019077e4da40148179119a059490b894f1c3924e600c83bf26d200a40bc944b1272234c0c181651eae38942068e289273186479e485b877e4da44be8d9d130e512c30c885a92530fc41df936922c2161c2578939128223449288929043e2e0c6688e8d127613b438a837d1bce4ac443a9574928312bc00c83bf26d200a40bc83c720f23a1471280b9043e059445049398dfe12bc22985c50b6e2344928821f12721994922944b20f524e610f876f09da3a3a493c7070e124d34475c33d075d23a62a284f30b0e0fc48b148e592fe19dc4c04517896e145a451c7070685216e25a8f3c8fdf155c110449786fa40ca1b5c10506d6125c3f781f30b8a17243a3858f24951fbe467810506d6252424b87ef125a216c17d94f11239216e2e484970b8a1d1c4ab810503e6233c2df89550d2e19dc49385c90b6e254c38386ff1d3d1fbe4ab876f12aa1cdc33b9312892f0dac3b6894886d725241b588cf0b9216dc9b2894b092e087c9e4923509da254c4a687071e55125e1b59365020a07cc46785c9004a16dc00f80fd092e4ddc10e89530e0e48fa24bc94b115a035c00c801f118e024449c436b820a07cc4678025003e255424b815f10b6252ca258549096a18643f780fd115a035c28b836b1be91fbe10f87ee90b7125c0af8105119e076c5c69363129a22b425995868fdf25544a5944b2475125e1df934d12a617242db87070dfe38b4751816506d708744634105820a228c821849712ae231c00c85c9005216dc1b589530e0e05e437f8165243a38b4715894886d7041446788a32086125c4ab88c7123a15341df854f26d2160437e836b0fde29b44a4436b877e04149a69369066e459482188c711460df44a4892d042e0daa3f7d27b129219dc71544979f9e2522082c8a320860efc082913d10b6426c10a87ef092e153c9a6936911e20cdc19e839905a62d7a3f7c19d10b61d0438f81510b2a4e9224bc8cf092e032c7a68019003e024401481790b9216dc38387ef0b2e4a3c472957d12fa25dc259903691cb1bfc0b289751c4d1fbe00c802902f2) (ReplayFast.packedGroup 6 0x33ac0e3809700f614cc295812900862d8421a409b805a33ac00481c70276326401b807b19e6026c1198ce7057609f401e812d046a1ef480792f3267e336209dc07b0012026c0168ceb0466016c09d8cc5038e095c53682ba84af00b4675809b0aea14d41d382d105ee1d9c3b88cfa827700b46758009027633e402d803709ee010c8cb83ff124201ec67985d719ce09f411a87c7057e210466c9303138d04ee00482570276049c66243e58086470209dc257006e01ec67985d708fa1f14838800907ca126467788ef081233c409d8cc48933002404d85770ae613e427e8043057e3364116805f27463fca1f2cb0304af00dc03d8cf30bae11f43de900f07ca33bc12b849919b10afe03d8cf30bfe09ac00480430f8e21043de900f013608cc27b8ce725fe326415f83eb07fe109c26286ad19e10afe2dc85ed12f60afa24cc07b19e617fc135849925fe326224cc0090086126212bc009008600b4675805f04ae023a262c5d704d617fc31043e5806e01ec67985d708fa1f1483880090a02322447783ff08a613dc1f2823c80f7061403d8ca687cb55a405c925319250616004803f0b4501ee0c28009005a33ac03d8cf10862095c04b407b830a01ec00484f725a633bc04d823309f60f9467382bb098a3264085823d0a021c1c67c44c5801200f40c28499805a33ac12b93fa87cb12b404d800909ee4b4c677803b0bc211f43e3877d0f8a41c40c283e50932130e0f78c92893315cc2b5803d056e028c99543e5895a33bc2b985330ad612940f78c93056e33d423f8459079a4c5c1ff8cf70d8225e20c2c185198a08cc04d800902720aea0c2c9b7001101f61ff809680f7178c2f2898080ab178c3659014801301546408ce70da6002202bc5e30d9618aa004c02f04f608d43e388410f8a20a43c2878d0f7a403c63c857309e213dc2b5852b19e21664089807d19e6015c1ff840b19de179cab983e50092114c2428c930d923f0c05d85f70c16002412a8cd880af044c017827b046a1efc3f187c50f0a272c03d8c9900ae336430582d9265233dc67a869d05dd01f6089827b005e175c356840f13961884261807b00fa13142fc85fd0bf6153422181850a52208424c405599021b1402a46d396ce33ea362c02f0d321b4c67a85db0ebe33cc14182350f8e210467d86c50db633dc67885f9260d1d7e2b5852b0dae1b642cc4055960633ec5b38c81005e1d7c11a8cf10ae614cc3de87c5201e1e145df8c99094a015408489b5137212d403d4bbf85a20b3467b92f919b1280e3028a0296cf165c6624b0385ea026a3afcc810a6614ac141826919e63364317860b0ebd285e2f3843692fb13dc50b412f8a02117c5d1412989f213f4116805f005615dc2b9812f011e04a405a492192423312369c56b0a561b44369409b813600b46758cfb07520c1212bc1c71989026e04d8ce6846f1bfc5b3409b81364ce4679409b81364abc66c409b805a33ac2bb857508de09ec640931f073e0c141c18b5c805b00b466c897d19ce09e404d82370f7e1f8c12b82ea940713ec27c85e323b925de15d80b084af331467389771932095c67d497781fe040c083810b19263204678803d00be4c9a12bc60b19ce08b427d84f905da095c2f185cf0c7633dc352859719e1095e67382ed19ea1a7c4e3423792fa339c13c8235046e095c2ed8cf4813725f4673827919e6175c11b87bf0fc6026c8188cf48137095c04d8cc484af13dc01d803319de3fd4649409b805a33645018c8100be25f4673827919e6175c11b87c50f1a08b427c84f709fa25dc0218257084e47047fa802b19e2114c649809b022202ea4bbca03190225f46738cf3046633bc4bb82bb267125de01e8977194e2c0c2048cf116c3165c67d4b0392fa339c13c85d7046e1f14838802d19b208b427d84f924c223bc67b8cf90c1e477a501ccf312fa339c13c823309ee11bc50182bb081a3fd4677497d960625f46624b03805a33642bb8575073e14dc166820b193214cc2b982cf095633dc29a93a118462b64a8f80d705fa27aa536c03d0a6614ac04a808f026210d250bc3ff081a103c67794df19e1280e0178279046a1f143c2802d19b249844e58cf705b232624e5c055020e01ea12bc04309ee095a4e3c2d919ed1f2e3e58cf2936f04b466249ad82f226260df8cc4930f0aec237485d8ae613dc2b5885c930333e44bfc74d19e921768c983e68f971c9c67c42578e4e465c67c402d84ce13dc12b87cb0f7e00b42f085db19de33d47fa92ef192500b612b87cb0f7e557c016802f006e320465385a392ee331212bcced06a6099c27b897f10ba1ef44c08dd704ae33cc2d1955f007600bc67792d31901260613384f70002015caaf8f991902178467992d319dd25fe67683530a6a0ddc29b824f06e6099c2bb857509f613f41cf832b19d23fa42d5822892fb0eb467d497b807a13e427e80a329dd25e62778a0519e125de27b84fd037e05e24bacfe71d523d6a4abc241058525562b684a2929325246ea8f2d08ba3cca4a7c40b14052536299849d0afd252e2b984a2929325247a1845b1bc9252622c845f1bbd25064218fdf103924ee31c92f91fde0a5a49bc71b20c524d60f091d692531bfca4f49278a7a55c2492c74120cd248e0518bbe835b15340d645ad8a9e16b2490c1392a7d0f462f083d0921f0494a1b49078a8e)) (q (ReplayFast.packedGroup 6 0x40048647045e0b9c1a582d500ae13ec27c91e4800300b4000800b0d8601e60f78cbe80af0a04237400b80ae002c118802d03de01e419a8cbd044e280c3938cb6844f32f4094c74d197101e602b8377005a027c14782e7016e328c1a582bb00f61ef47f18079263632e203cc63b1f4d015e005805703de328c1968cac80af002c01981ef195a0cc465e85df08fa1ef4029cfe3108d00c60198031194500060058231005a027c05b857309f613e42b581ef196a0444029863b140632dc356805708a612042f685cf0bee183c652827105de1e243f2800125f9015e0058231005a07bc0298a03196a0a3c05b84f70a6614ac02b845b19624704a4a80430879015e65a8231140632dc35682e709ee14cc295805705760cb48c18cad196210d41438409168d015e5d286b9197d014e65a80b70ad6027c14782e70ae60b0465c84850c6e11743558cbf174a1af465b85d30cae04a442a400b801607bc655402d805a0a3c17382dc805b07bc016828f0aee15d41cf402d813e32ec9828fe30fc21f647dd800b19560a3c27d84f709fa0cac1ae8cad00f601e46518cb7066a32f402b805325a632c2005c4fb09ee0c1c8fc80b7051e07bc17384fb09f213dc0058ca5045a3284016860f04520e240588227057508a627d84f9060a550c113c24123ba0b02016c1ef005a3254081809f001632941488fe30fc2089c65d402d83de027c0058ca5052232847f187e100ca0b6465d828f05ce02dc27b822701fe043463d802d038e25da113c2f10d461a7c65b8cb9266232fa005c1ef013e0a443ec87ed200e002c1aa8cae80170c24114800b0b5609620d3c4fb09f2477a0a7c6011fd104ee1388cd4825f053c3bc87db052101ee0198279046901e6143813280af14dc29581d300ae01660f78c7a80af04341428a370fae069c65d405380a60f1405b85e90ae613dc2b582e700ae121c02c8c8b08be386c7f88ba30096140463d4059816e0b9c16080b70ad60f142b9848709ee3fc4237804b050a32b40978d1880af08ac501800900a6177401a83bb013e17a411384fb09f213dc27e81ef00ae32146568d1b021a012c1998639260a3fc468587d90dd21fb43c1884b061a17dc00590490c560ffc03c817880af014c004822b140607bc04f805700b2043403d833325ee32ea03dc0530456280c00481ef00ae0164086809f0aee15d41d085e9045613ec27c85350a6e4bdc68892df0c66173c305837119ca0d4459040598012027c6468c7b260a0ccc3ec8c830fda1ba49868c8680af08ac2f484fb09f20a141368c7b18fe012c305903d1fe1014e0f7822b00f6280c99a82b50bba0eec004809f044e04ec22d80531a0a32a46818639066610c467e80570dd217dc802829680a708cc02080530666061465a40538012027c29a853700b24c143ec90070fbe18e4113824d0b561ba46858cdb1a1a09b421892df04aa03fc0298092849b212c19285f719be10c402b42338456280c69081858d9650ca09dc22b00f6280c99a82b50082177401a83c50012027c05b85730ad60614199813b090210c402b860b04661e2c3c387ed1fc64c1468d8d11203e3392119c0bb01fe025c04981bf00b6331c0818c96830b00d404f8cbb195218e414b87d90fba20043c683cd01760ffc07f81030126016c64a413b8aee15d419983a109ee1bfc617407b83de1d3405b856b078a15cc24385770aea13dc29a85371972346419983a100f6343c1b88ce306a22fe45fb83c708b62fd42188d1e82533f8c98d407b8a6a14dc02cc36f263d00b6020953e80130024669807b005a016419f812880b30024669807b02760cd467c802d00120164669413b827601ec27d84f723f104ee016807b0012334c19d812999f20166469897e805b0024669802d008213dc27e89ad027500b66498c81005a339c086818500f60024669824d05820164675813b067e33e4094802d19ce0a140048cd3048200b4673800919a608ac95b823319ee336480e880480b3324c0048cd300f60ce402c423389f613e4119424d805a339c0048cd308de0a24137828519e6336467585e90c160e0c8e28ff0830b01ec0048cd3030a08fc182418589ee13f40c281790275091609393fa830b324c0c280588467182c81e418593120024669807b005a339c19c8ceb0aea15dc19983a11902026e1428b2c80f715d42bb839f030a01ec640800919a6011c0168ce72a9633cc04d828912fa2cba0c2c4fd0012334c27b918902770164649409b89ee14cc295843b087a11cc8c1407b8012334c91480472a9a01ec675800919a64f643e5407b99ea002466988dd013500b60048cd3005a0ad467a809b0012334c01682b319263aa402cc1ef194d00b60048cd3005a09346538fc7098500b667c802d0012334c0258cf9048a3fc467585e9025100b60048cd3194e00b4679933d098500b6653800919a63ef46778501005a320427b85330a56185c206843b173500b602c8ceb0012334c03d8ea919f200b499a81298e4e33ca016c00919a601ec754802c80f700246698ca700f60acc261409b8e9a33e203dc05919d600246699333266a17cc3e540598012334c020953119f2016499985ef12fd01660048cd3008254c4016ccf9056a25fa004c009030a329a004ccc50276326401b807b19e6026c0048cd904d617fc02c906f046900260048139005a) (q (ReplayFast.packedGroup 6 0x1474761813d27e51ec65f5923d17ce2f845f88b1f0caa152478b8ec304f209fc3d847bf875e2134493901106ca1efa42ac84b16962d4c9fb8b2b155a152430c83f10b0e0634691484b8c363bec6cf827b1d85212643d8852908316042a78f63040a130a414d1670aba45a23fcc6770e6e195422189971022221ca3147ed8a9601dc86547e3a53625d49ec91c88fbf16e4a2b84c28fbb153c9ff923709851f6e2ab82110322073a1e8c5832121088e11183d08faf011caa547cf829200f40a347cb9e0a3b1c13d8da48f8f154c0e185a48f7f1bbc391478da65a0b6a3c5c5b522f11e26008801b01a11e1e296852f0c291e1636282dc8f071e0c75f8eb5050a35923c1c7831b0e09e46bc478384fe470a3bec3c10786128c00f4779862a40823afc6c50dc11ba611786c48da71b8430286e48d8b1a2c00f867e8d87076c0c18b072b311b0613d8efe8caf172c38d865700551a4618f83748caf0c7c37d46418b7a1c849d8463d9c8239b231cc01d002205f221fd18f087d18de07d801e8c4348b4316460d809255ca300c5b1224517fe12690751b3517f6348871d1f8117ee43488088bf317e4ac48e448bf317e473a82671c7517e613582751c6917de0e8818f272517ce2c194b88bbf008496345d3873249241cf45ab96a219545ac45a3887613ba0c9c1932941159e2b3827f050a3aca2b3cee904f63af229bc7710b3d02ae2bb9553015202ac0a04535a262060c0ed889d0dd607d228bc21f29b913c634e86a51ccd127e29a849e898b427493744c3a6d22254a404499866a4f6222ec5d9006a0f32212c4250216044c69c44259a9204246f743bb9cc6353c0868db8870319bc1d5887086ab540451c4353893613ba1a8c09f04d224ea1a7c3190df50c962f48628861b007c9328696861308f48f48af085df1c147d942eba6d252dc1ec84ee857f1cf439f8d9124d10a4650b862e851f08b411782dc84c33f7c0d64259a15e472a12bc0112295095633080c7090909360099128846b09441ba42338e822f043a0873d0ade1db47e78225158629540c18235279208cc4e887ab1fbe42dc589423594aa05ec385863d179108ce0ed854f02524f24438815f13a2424c5e284db25662f0c28b8bc6844f48dc10286dc844b1db49c842058bce17947ad41a7802a024a0c2c219032a159a0a7c21125d904ce2e7825d27e104a62a78650817718341fe409d8aa6194203cc1910422081202cc04b2a95015e27e943480634e1c55c402d8bb6216432b400b8bb64b941854009870a074a000c001001200b402b800b00b201e41a685b109f613f405d834900620caa03cc46f04ba0a64590405980ae027400580010012190411784fb09f2173c2f5908f025100c614c846e801701e401680570062016411a87bf0fc6002c29985350c2a053c672813319c1053e03c802d00ae00c402c82350f7a403c0058185029e3fa42ff8d26830b0d34094c001001202dc016805705ce04a42374079801600040048057013a01e436485e30c8215d429a958301760d2c31787670ee20eac40540bb89f613dc383409d805a015c17380b7058a11ba03dc427221d01661268057805a0004004846f055e08cc02b833b03de1d3465e4057805a11bc11f82410002002427d84f723f213ec27c84fd05360a7414c8260805b002c00080090a6614d4016822704de01ec02b809d055e185499a805880af0004004807b044e015c132826f18fa13dc9698641016e15cc2b580bb030a120205dd5830d92335a03dc22704ca0934113826d034e089c138800b065a0cec03d80b701760894119c1ef197108a62188630844b08940f78cbb196232ac65e86010c6a0eec2ec813b0dd22122113c02d044d04ee34f863508be195a094c4fb09fa0a64964822f09f613e414e9003058902ee2b984f70ad6460c7ee84250909027611784fb09f219042f785ce80f734a43a68d24805b07bc0008009045e13e427e807b005a16c43058cb7051231ec020805f265e3fc2016c001001201ec11784fb09f200b463d8285051232b465b833b0bd232f42e78641025100b611780b70ae613e427e856b0082017c01582a3053655847de85ef005a121c5c0407b845e13ec27c84f70062328c13e827b196e31ec169860b25a63254658809d0206178423e87c50f1a02ec0168641217d002e0008009001607bc651807b04ca04ea03dc00b006207bc651807b192a08d43df87e3204504ee16a8ca480f7000416b800880af099409d400b80160cb40008009045e191c03d85350a6e0b5c16a8375044e15d42bb839d045207bc02b8cab055e0d545b6400b8016069e0f78cac80f713ec27c86050bd2173a005c00100120b5400580010012191c11784fb09f201ec2e782410bd2069c237407b80f618140d3846f00020a640044057992a32dc02b8cb880f7000400482d70c0a17dc005837709f613f429a853706e60cac1a286fd034e0004004846f047e08cc237822f09f213f403d829b205908ce27d84fd0a6a0ddc29b83730656336c66e834f1641069e136828719c101ee29b8577041613dc12a87cf201e1fe43f0822906a60bac5938381242e2a7a005c3770002002411782e7016e002c1a582c5034e17dc307823300f609360f78ca284671ef48078227261608a60f78cae844f07bc652405782061aa47fb402d9972117c658400b86ee) (ReplayFast.packedGroup 6 0x155c10e8225299e166c4058c39186e12b42648c2b0b121cdc3898c310c3223ba129c58314ee094c270906d0ede364c7ba8217171a08f42a08adf185601cc3f584cd17f11fae1be86ed2b0a30e43e18c30899b094c836821715be29dc0c1876f171a30ac9048c390e26440c59a4253986e25f453b825317f21fac5e44253901630ac30c871521ca21d443f8d7104a648c411e92350eda30e426691448fd70e0c3f5497d979229dc10b8adf03b6087c11e897d17f23f5c61c876d171a47a4615497d842e2b7c10f823d14ee25f461c897f8e26284459a497d87061db4482497b852210f2306c6e508fe1834242430992ea0c2456a49798cee22da4bbc71f23d925d610b8a2c92774d7405883b2924f065c8c78208924315bc2bc8480920b4d745c244cd8ce219dc2668c30841f083c5e49297170902fe05f844b03ca037ca8248ebab1a0c12452c0c927952256897900d0d0d224e255801e90b33f7434348558d261a3c429c5cf0cc651f241cc0c91209208632e829d05811fae9f18b848fc72e0c0b1d45b0161003e0b1800e8fbf03ec61847b1818e545a284c0c726924bd4a8b43b78956061629d909881bb037457983b7030a14243b68c488a1306146248c6f0ede31b406e8af3185e4f5c0f084df2032035411e8c69097245ec33b886310122d3224fc741093d061662480dd15e6085c0c285a10a623d846174185830a037457982170a1203a407d84ef1fb615bc2b88ba31f0630ba0c2c0dd15e6061411e82150abb409427685710b4214c43f5418581ba2bcc0c283b7842e31220c2d23318ba0614a1d8a8c830b0374579814f0ae2312406e91e315e5037662487b1151a087406e876f25da076c2b782fb29fe31bc7eb83b7181d03765d180dd047a1ec454681851892087463682f31cda0ba45a64185974631243b68c6f0f622a3410e81db1fae303c179944881bb31243d88a8d043a155c9e98c490f622a3410e85570b16037463782250eda15bc2d0924127f212b426b8c0f18d206340c28821174631741f8871518da18642a482ff0aba20e41bb935a8abb15746958d070922503434f8d2c830b317463686190a92210c8738b4c81bb31b462487b1151a08742ab87df181e06145a68c5d169e2f9406e8c6909ae166c4498c2e8fbf1cdc69e889910862e8c0138c5d231a2d323d8cb4d18921ec411e821f0fbe490462e807706fe187c73e912d17ca0e0c60747df969a31243d8823d0eda1dbc6378c6d0e2615341bf861b0e6230bc43a8d7105f244c48a8867118d203b48778ba28f632f945a687b118da312403887df0fc64d745d147e380e21ec46368c490eda31bc389837f28791f7e1bb8383181e1c54a1e47b18fbe31a43e18c6f0f621f7c6348c490ede1a2c59447df8306035c86687b51fbe42dc5a646ed9ed21bb23dfc55f11291ec662e81830e26440c5a6449f83c20fb424f8f788e6708442ab851d10a600fc96d451798ee319c8f48c1b18722e0c5f741a198ee17fc63784d70a2e4e240d08c668a2f135c2ff8c770ada145c8568c668bff4dec2ff868b18ed17fe2c184c90b3614b47d280d51016319c22386190bfe03ac57c90cd01021ed442190e518722fbc11c8c1a8bff068c11e80730982353c743915325a6449a28bc3ff18de1a640d0c61909761954a3740e1896a0dfc07087ec81bb12d41f885870e261cdc33b905922ce4e2c3fe855d0fda46ac5464061843e52ec2a785810a2e0184055c84b0fc5018617c821f297616046c9862f0e6619bc26b84ad2a6a145c2a784f700c202ac008801510f649ac0a085ff01ba02bc3d887df0f7e0e0c12880e9034102be16280af05751ec6317846f219e159c6bb8d8104f2358a2ffc5810a9e02ac43d821f24d652ec6c9862f0a2e213406ec98708de0b14057d237281d02ae10f94bb0a2e3f4403087330b0219bc26b84f7015602bca0087b0815f087ca5d85171fa223ac03040ab843e19bc26b95350b02364c2d980610e0a17ac2da94bb0a2e3f4439984ad0bfd01862c0821f2a6a239433784d70a2e153ca5d84f729023d6c261804d0b6616e4030885510b22e0ca1880dd015615fc22880a9015d2166a40885502da153c10f866f09ae54d42c08d930a2e52ec26185b10b661a5c2dc85b51eb6013447284f70e4601a493382e290ab153c2c08517043e52ec26192370b6a16cc7ad9481009a364c399866f09ae12b4a9a85ff89ee17fc3a3927d0fbd018610f866f09ae54d42c085172976130c2d885b30a9e16e42da8f5b2902013439988e5258a02540308fa900360074391845110a64a0427b8b8328624af2425cfe71bc51f7e5b18b6916d61fe45b247c7a022094439147b1a35a17fa399c21f0a9e4aac33785811b2654d447294bb0a2e56543ef88a510821f7426b87e30f620ddc1d483870f8e1ccc5f38bf10caa2152399c8410b021f7442c854f0b021f8c33784ad10964a2c8a88bdb0e662262425cb1917c619544254859963a2b245ef80f10c3e1cdc2a483a5218d1ec610f94bb0a9e160428b95950fc6364c42087b1163a0be4a9447b1843e52ec28b95350b02364c33784d72b2a1f74420854f0fc61ec42c484ad10b22d3c5ed8be30e261cdc477d0590cee0fc4a9148958aba459a42cc21f2976145ca9a85811b2619bc26b95950fba21042a787e30f622c5c9458b190caa3c5c1bd8bb90caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f405c82fb03d20c0414c91f107320b8416d8a07012e0d749968d37061300442e8430185f6033c6d58dcb0216041c6ef89c31a6d081e068876f043e4f1a068c163040e03440f4821704c2085c7b0853b0a62065c89e93d703c240647c1829927c60bcc2b783990ba6166c19684ef05760af448792a12a9d098611e80dd0cd6033c1ad9054840f07a410380d082ab02e4221935f122903460f480d1145a098411e816301ba07a452f80b902aa1f8c1844261843e0be40d08a970e6e2a545168a4d05324f8c93f83771f5a28ec30d9161218e297c1d28b8314d506863b683b481a3034418681a115ee08f40b180dd017207a40aa83cb18ed05560b1876d02aa17fa0d0c1e902c60374068823d061a06841808155053249fc1308ac715522e0ca108ad484c3060c13091b327121f7c639430d83d203440b1830d15ee02c40aa8c770fa203c4a2d8bec861b07a4068823d061a2b1c3f1885a861b07a411e80b1061a0f243898a111635145e349902887931f440f487e30e261faa186c16302aa08f45f787e3244214d2130c6ed28b62f720aac29907320bcc3ba87410eda422c1f68f790bfa0554827935d1f060e3c29785390d1a0cb418682bb057a17b405285e3007a10ea0d0c0d1047a0ffc0d0816304c21db428b81e907920f2c57b43c987fe08f403980970c5e18646a841a1834207a41e48af718ee1f4407887e317d90f26068823d00e6058c06e84bd07fe3d9c2cb83ff012e18bc30c8da083430ffc068823d02c6037405c81e90eda17fc0aac76d07da14bc7bc87411f061a542b884ef0b3103460f483c902aa058c06e80d115ee2bc457c8655043e3eb42b684e901ba42b4a51855d0fbd03460b181e90792055410f82f903420f2c3b087df09ae03b486987cf028e1e740688789221202523cec2f9043e0a6416d927f00be3eb404a476181ba076c2c5879c834303746338c77034219542748fad18e6528c2aec4b10cd63a220aac76d02a90f260aa876d07fe087c0f4816301ba0be43b0855d0fbe135c07690d3028e443c1e48af709761864a2243c987920f2e3e887a68793037425d8df31cfe0f2c1e486551d1219ac15882b91cb2414c71c47df95ea1f4460a8b8317d115762ae851f15ed15762a581db030615747eb87a797da2e0c078476195f2060c5f78b8324424f3228fc4b10a3d055610f81548c1b1e4c08e455d8e262332230c4bd000907a623081e9042e55dc3b781630aba29dc1308c2a8abb085c3b7855c84c3037411e80b900e6370c3d38d5883d329dc23087610c1a24ec39b858902c603740758c3717f230c4389865528ca1e748dc889903d209823b0c461042e35d40ec819d0412058c06e860d0b1230dc3ce87de8c1b3f3c61c446194ee23bc230860d15be3f5c5fc460d979218341c1876f1209118623087610f8630e23b0c16301ba1d8411e80b911de2b7c61884430966259c9af874b12291d86230876f02c6037410f84ed24823a3c61c87c3185612bc61844618ec230e43b68461127708f461b8bf928422cd2230c21f248218bc74b8461186d23be0ed8ade8ec318343b0816301ba08f405c876f11de0e0c9ae80cf0162370a477c17d18711d866c9856f27f230e2306c60d0ec208f456f897f186d1d865e48383043e4dca306cc390eda05f41c1893a8bff037433580cf06b63792180c23d02c60374335835b01625482129c29921320b8416d85310a7a1a1403442398af215ec1ce417d846605420b1c58304a6058ca12880b20da05f411c92dd0aae4dd411e859b15ee2be457884c1099218642c487130e6e23bc57a423982fa058c836880b04a6160ca12823906023d849eb8531030203547f0859b047a13242ff92210e6e18345448c65181650845a4460d8c1a2a548818b548c1b25e454891e9182917fe63b8761152d0c06910880b145a2bdc57c8af115aa55d443a88431ae2416489894e515e908e60be816304a644f45c18ac682fb058c836880b04a6160ca12823925ba155c2cd84c9047a05f437681db060215060ed87d101e2133460a43018a92488460d8c73031a09620bec55725b6147401f8b8302fa0074049423982c6094c2c1942504720c2411c816304a6160ca1292210306202c376910320da0c0411e80730c1a1d8463b4301a442060c40586ed2206162c83684e30a8231dc2ff8c1b18e60c0430c83f1199645d22a0c7d1164d0c0663b85ff096a31ca11cc16304a608e45c18a5e8473076c0b1906d1016094c2c1942504723f842cd823d09920c046328c67099a3182180cb83060108e611c8bdd04720c060c1854117dd058e1298583043a058c270876f171a0c040584309861229aa376cc670fa2302a306c6ed164d0c0633083010c1a25d62bc857b1f051d8660d91e918cd0c263e88a9682c7058c10b825306121d8443fcaf718ee1f44078476182c6087c11e8217043a1d844ba885b95aa5084554476184a6058c18481db2442087c11e821d0ec23f5c53587eb94222c9a3b0d221043e08f410e8a970a6b28445ab4309843e085c10e87410eda1d845c6852f1eea4acc29a830915ed14d68b0823d280a270c503862f1b42507454a958518e1058e129821702c62b1c5f6821d21162fbc10f8a5f047a076c266818317d215045ee8f85098e035433885348a831c4c8818b1a82c708740b144cd8972216a129c58304a6) (ReplayFast.packedGroup 6 0x7842c0854f09ee0c3c0ce877503ae282e3a194f2940f09443c24a0385ae0be24e5c5390e3644d211ac2f727a9075e0eb87210469271e0818d3e8013065400449c3815212024c2cde9130926e638c8d7e936f1c141ec9368927b1a2493c893d0ba124168058904936b1c14a5b49ad84121dc24d3c769093d0f860ba83e093373654002498981660e7a4c3c0fb0d161354938412385ee048a4c0c2ef0b9d19f626e897d2af5081e33e82a1040d25fe39093bc92fb112c93783d309ba05aca3a47e38b6e17243f1489387820f0c44942bf857e419a4b4c3d30905259e631896683af3e740eb85ce92cf18fc5af94a504ba40bc18643d1a36a40bc1e8495384365182186c30f16be08b4186425589ca09524a8c0071099193614c864c927705c41f049158a823f0243cc4f710f1061607d81850949243e338828e920b0784901919083171b5c0c548ef89ee48dc7fe48eb894a007a466c22d045e0b6a43fc4ed222d080e101859a8927150c257849290b344bc405885890b7035425445098b061422411c38525a11fb634587a68fd7039493393a3047e3fb23d8c6610f611f8e36283c3242a007a3bdc299047e0af20c5c6bd264906260c581890ef51f7e38b91ee8fab0dbc1b9831104b6305a3e7c60505bd06ae0d5810f2b311eb6a6d91468f4f132438747a58fa2266a3cec0c10192402c8c844878b060b0c243848509b63f7208ec1ef02391e260f08f828ecb1c5c2c48f5d031a282a3b0c769204d1cce01d802c8833187420c46ed8a86538a36ec66325e91936a3c93d4868f0fc425783468bff160c2648a44841304140cb801f087d041608280fb0a7a08222e8c7650ec614f4aad41558966055213bce431cca09dc6a44593857a1f5c1604591857a515416045418d2a007c6c842038ae2080a0a8c1510afa35d2284c4e1295d0f262c3854d246212dc1f8879b211a4a446f3435ba12a128a17cc6df0b2e1b72129d3952261083e068811b05f2083c1ad835303c225ac4b48bd5060a0a6417b924d073e0c542ba8253231e08fc15d82bd008a0e449a1420f81a22bac0ed820e85f3520c612411b8236034462a42618b060be42cd411b81a2098408d8aeb0422184c612411b81a2076c08d820f8792544208dc0d104c230940688541180a046c1bd8b408237034462f823d0a8230140c68715041e037408d8bd4841f1d040ed91b3189e1a541828fc1053214e41cf857b0956128c06a84cf03ea4494620411b831a16442fe874103b625ac4b485830b26174462084db27da313c25c80d723961edc3c9811b02320c1403780b7053249341cf83170af6083c28445d1831a1c5430c84c1208a21d443e8c5b10d2472c0fa86b31756313a2c9c2e9168116460ed8f790ce21a5462791b301ae472c06e87b7171a208c3d68c408a831b345ea453583fe15fa284c55509b614d2130c0d115060d6c1308c570ee20344602871506fa3154284823d173231045c680dd017207a461285ff189e528c8a345098fa22bac5d78c2484c303441a988eb01a22a0c575835b06a6301438a818706fa3154284823d04422e64620880b01ba09848d994a32712313a284c5fd15062f546028715030e0df462a896b12d20c1492683170a12037432a937918821f542748c4f09620e445a08f1d0c3653a4787450985ea142229ac43d087214e41ea8d911f8111362c3871506fa186425a904507e221d48ba908d25290f265ea950918490d6e1a980d12a150d4e0688c2486031534039906885f3067438f84db05f235d456b82090aee15f425081510b2214fa17cc19d0e3e136c2cb859302a24db42be947718e908663f680770f4a203a107d3290909081e226864c839b0864a1541638e360dba068c1cd01a208743b791a91ba615bc2b884ed047a058c06e80b9040e3e0c95241cd81a2083c180821d06b60344103937510fe058c06e80d10712073411e80b905f20ea417985fe85f3081c0b180dd01a24dd40e6823d0caa0d4c2ab853505320e6493f950d0b364e2417c4353897e19541a98af903d22bd21a9c1550a8231ca17cc29901ba1954385862f283a0f24a0593e50e4601a49ea835305b50736068820702c607345f6862f0e16037432a941d0aae4dd417c83c927ca19ac14c839924fe0c9c5c8859b002a063c0e781312a350f267a48f27288e28541d28bba86b7034410e83c902c60d6c06e455da53e0af229ac0dd047a19ac7af43c9a5b20342180c0d1043a1db410394251ef20ed4165927e841f083c0b180dd01a20e1c180835b847a4f8c335835b1ebd0c367ce953d0b9d083e10e80d0840f0344107820701a2058c06e8adf043a1dbc6e984ed09aa08f461880b901ae370c1868df8840f30dc0b180dd0caa254c4a8820701a23f3c3998c3917f21cdc38b83c9047a02e48dc8c31079703eca9343c9aa8a0342103c20701a22b7c3e88bf9170a0bcc1c3821d075d0c061c39372840f034410e816301ba30dc56f8c390caa08943b6856f1ba61d8c88984ad0ce230c40aa938b047a30ac0e6c027039907a638984bf0caa1cdc4d340d183d2085c06841e983d2034679a80d083d303443b782070d162ca40f482fb09aa1b8490585e3016253849ea420783d2081c2b785711f0602c2103c0d10ede2bfc0b180dd040e08f405c8a07012e34dc180830d814649dc07e430181a21dbc57f816301ba)) (q (ReplayFast.packedGroup 6 0x213e7ff893c868f213c9a88346927b156426e858507a6372449e84812962437c5834ca5a91653ec6214c17a74a324c60b820b0aee02622aec55d0589328e31785592755328602094d891471a6c77b47a18f42387a2e5c2310b7208ac2e588a29933285c6d945d38a5e1c64328429f853e174a64bc0711aad32561c8834482c70c4c0b14c8b8d7251f43624c7d8e0a322a5d8c4b1176116962a985a4900b09bc402493d878624f203dd42900f50bee1919274844f0bec1134c0b8eda31f214ac26905292f6e2c08c0a840f1d141034bc581a22baa546c11f17890ef623d8bda80ff0ef403f47d5a6c21f5210cc54b04311f762c087dc8bef1ddc2fb497d89f22a32467c893119d24f649d897c8fc71f8c49e4859a9ba2162180c4c10601195e2e48656825316040944c9381f6007c8c74c8d8e8a473a645c17506950ea61d48e64990315646404c898cc2031c2728c1494ef1bfc53b45018a0239823e9c22f24323e6a146c37b231a187c03a887d0fa60a32643c6ff1dd923460b988d08ed70a1c1368e4a844f1a24147876b0d1253fc6cc82bf0ade089a468c58529a91ff606a85d08353130403988430ffa3f7c0d488d0990751c45eb44138d2a03ec209497b8a7214bc4bd4c81870a06540b7808b03a531fe1e384af1cfd31f6a7f856f15fd31ee43880d08acb20c42b28d6a8f471e8c23245438a864dfa5cfc54300ea4dfa4e3c9c71a6d2dc60b28a568b4b06fc2d2456187e215242c5818d0e2a158488d4725973e1f445b8439587e212dc2c3854d0306035c8008a5f22361c942b041af830e068c2a681af072a521263cd1871055080e07d8202861b282c1864c7793ee2bd44fd4c7398020de459e48cd831a472a3c6c8cd0f1a00aa638c549212d21262a7858110912e6e2ab858102e60bbc5cd4c6f81ae2b3a393ce6b0e4e3992634cc69150931b639b841698d30df40784c6783463ee2632c08115450f8e06483e298c3076c56c4c5da9963d72624cd491cca0a0c7194c399cbe36d40868d4c986f352c6d981011be110fe1748e6a832f065c21f4c3189c65502617c5fd0c9930ae6e781131b89030622580c10a11306e0888d7297c33524730840d1cc928367468e6b0226355a4aac6fd2902511a475c50d13ed21762cd853b12a9215e25484a70a5a15b42cd447587fe18b209bc475026d18ae1b18be0844f14bc11345d98082092a191c3c1078623aa176c0150645010e21580430c5621749628a0c8277176434f81030276215c178400385da1f943f08fbb1fc6000a3fdc05f037a0e1c0e594508cf31fec33c489f825a494a14ac2950f7a227a439c05d10e5109e2139568849315bc1244c158ae24662607c60b0649302e2a780aa97f716141024bf98bd240225fbd00b04152fbe1ba8bed8e361b121cbc3970df20caa5f5c33b27810dc60cf837097d31e9c29692b280cf03f4031806697cf1bfc068406380c603f2402cff91009108602f803d026210825f2c3ff09dd0fa61ff83e897bf4c845ef4be380be2f7a09bc137056e033a001d30500063d525f0c3650a7d10867bd8093084210bc88a4bdf807a04c49934bdd8bde0ad49994bdb8bda45b25e4c24b0579174634485d0978b00f49fd4bc389b203b434590350ada14b486c4bbf932a29f403a8a3897774fe41c18232977319545734bab88862e925d4cb5514e12e46551837b159d124622186770962124240fc55717211fce37f8c248923162441d881f112e1fcc2484ba58b1620ec3d9881f1dad2e8e0ed84cc97374d342a7858124b52e460c890fc970b05dc83a941896cf09bc75648b18e4222c25b2cbd1078e2f3a5b1cc43078e312a33ec93b0cf91e3614d878d05c102762a9809d1f65209e1d28826942f13dc50b4b618ede409a5abca6718be277a5aacb53136601dc4fb4b5380e601c459d4adf9f3a2b7a3d6c4cf07e61eb4aae8dde849b16b41268d36969f1dbc57f4af5896a20a62a5871710511fe625887f8905319dc1f8882892f3301c44c44178c321524260871312f241641f88af50ffa041c20b4b4d85d22c3a3dfc7130cee2d341f887be969b1c4c2c4861920b20fc48d54b49842e0ed2493c19120ee4ee44934b478f32164259ad01901f64a32593c0b916792c6e37e86ff15fa046a58cc1e123212c5e3309180960f033c2c292ac93030814314473f8e7e15bc879855302e62602581cfbf1fcd2bd630c8af495f33cb48ce8dde8c6f549c31b92d0945b28b4a674af78422155c57b4a1585ea285257bc583299e1dc40a749278322249a57ac6770d66218c8468d7117512bce2bd91a695e345c49a64adfa3b60e7a2d6d14d0b5909362a7858124d6033412688b895af06544934ad589665672563c77d24e52aa63a294b28cf31a8433c4a9789664d7a3f1c3c10fc5117e10e91a888bb117c22e4a95866a4f9a548c5d725c524ee2a9893a80ff148c03f41a98a9206a24fec77513f92a362b5943e9513516c6df4a6d8eea44e2468c4c111a120963be8824842715346f341df8426077a071c37d01c529ae257920c94bf12dc84141b383664f6c0838dbc949b16042a782c5057a291605394c694774a4c10449cb8e42272a516c2f70cc20be204ec6f301390c3618794a510a20c343ba902e942f02a4a63467f8a9a210c7ef91e11ac205fa32ccf9d0cfe196250ad24d05320c543f582e083af) (q (ReplayFast.packedGroup 6 0x6c617682a6808b0a3c022806316420e0c5894045851e018c1bb88fb11fa011459c8381030e2c4c82580d10fa22a8410b82f325561dbc1d1404580c60a3c3b68fcf1542076c4d88381034606341a68377071e412c06891652a6a0f141d381b1008a2cda0d8c5810a9e06340d88c07165e1ed48a393eb16650e0651b838916250a3e179828f00c60e041c189d1070e0e0c1bb8515169229540388bcd15861c4c2a690ff1422561430b8bcb24162f1a28ac38707060ddc3b783ab14aa24745e6891b179601c4389922f05d228440688d4910922b0a1d1c3a9032d0e061d18063051e0e041c483770a2a2d2431c86970c7248bc1cb80d10a9e1604286867f15fe1ed456d8f5d17e91a5e038837717fa2b8c2a6818d0e2a5614825943d186a03446628c3a8a2b0e8c031828f07020e243b783ab0a2a0e5c34b8377245e03448b2867f07520efc44c8197121e44c234bc063051e0e041c483a30ede0e5c1d588c5118e29e40cb82e90c360ea453b8e6b121a39921d4c23f0026153c2c083a8872f145439b8639072e076c413836101e118e66558a228a2b2ff453d942118750e8e031828f07020e241d143a987c22bf21d1c9dd132627d42a683a316921f444d143a393ea1cdc4ee871706ee1dbc1d589f30c364e14863887527fa35c44d19145228219c459a89ee87030e3c10e83b5043a0ddc3b7891d179a246c5e58bb51586551c0c891e3032e03ec2b893b9178e034433b843e851f1db428a83b5043a0e040228fcf00c60e5c3b68515076a08741c0804500c60ddc31c83a301e224ac496828f0c360ba415f80d10752179c8b243a380c61db41da821d0702011431c83a306ee01c40ed87150a9a50f4ac28f6b0f3e30ca1d1c76d076a087453c88c5118e186c17482bf075216c415583a314ee3c1231cc76d070214541bb899313ba22ac45681830e2a412c15f910301a227b41ec91648a2b0e0c0be449b8046005c115822f284e033433082bc81c726a44d0898b0c36038a1cbca2313462b34a108ae0851f1f04532404587060ed43e18c0b29fe1a24a36801f0e7a0a3c953852f0e3a4124120902705f20b1415e855d266e011400a839706910e060be838e86c31c4c508427b8af615c424082b908fd0796624827b1a8a0a2471d41cf81da007c3f541a186724722073ccbd1976471c5b340638eea25d414c82f324fe0e64073837700c61d8c0d081cf0a2a0344179829907320cb415e864f19a20e0c66941cf80c61d8c14c839905e60ddc1c7913d06c1068614c839924fe0bcc4ba8775039e039e10f8d93034223940f28315065a1fac50a82bb057a42e49d1863b0c1e039c34b41e585e6087c14c927f1b2623941cc877503ca4efc18d835d05b6248c0728cb124ce4e8ca8b8fed25aa328461841e5853249fc6c9821f00c20e64179838f2a1a155c96e87fb0b360494a8b951b27ca4962031d37500c5073e3b182f305321dd40e7913d16924dd40f0821727ae0e3c3b78c8d24ae4064649877b1072502c34b864c839f1d8c14c839905e60ddc0318381039e0eac031876305320e641798775071e0c5c19682bb057a0794546851505e60a641cc832d01a20cc43e541e585c2079432f86c4839f018c3b1829907320bcc1bb81cf07030e0c1b0d3bf06c20d7433882db12460e0424d850f8f82034224dc0d114c610fe2a29194870313dc2a783810936019a0e7c2f3076a1dbc031876305320e641c7832d05760af40e781e5151a1454068829907320cc41bb86ff192e332a0f2c2e105b6183c31d8007265a1a5c7d28308839f0e3c28a80d105320e6419882f319721bfc4cc843f1531018e14c839924fe0bcc1c4821d070e155c22f81e52a1a166c28787fb00c652f424d864d27aa16c4a0595251791018e07e806325e218e40e747fb870e0e2417082db0c1e1fec99680690c72467a3b1c29924fe0bcc3ba8fcf0e821db42fe9113211608941f6876313e20e3c00f87190d1a15044298cb52691334e9fb90a699a323cc51e4ccba44e429a662c4d5070132fe068907f206532f665d8d6504ca35ba65dcd79238e3ad23e5c6ff0f950a7e06b856082ff05940bf41e583ca008414f4327803a0c9a65cc2f305320ddc28a832d01a20af432788f38e261cdc4794b858f66225c8d848f38dfe23cc485403f807e2e124f8c02513e132de1388d4693e3006c009802113e109ee624827d04f6354265ac309265a51ea658c0e524ce4e8c1218fec87530ea41d583a71dfd1456179851487530ea474b4afda98e02ba287c553053249fc1cc8afd1f9a1bcc96b93c10b22143c0f182bb08f623ba57ed27f0aa644347d9900d009a45ac15d8cb10579244e05288ee8aa343140b9855315fa244c1a583450ade0efc11f8513032627c228ac299249a528c198832f065a3ecc28a82bd057615441de4cb188f60292657cd570e9a354a581ce871c9209c473149f18eea27c2289c3331606144a656c74d1e212ed65e687d1176930b630f8c2c995729ec3e88a648b4f0b1416082410b4d069e00e81a68e131dd486283890e11215642a84c699531c547974ca785d247ca46dd049048208fc36285cf119e0a743c282c104b641920d5c1650f661ed43738fdf03551c26340819502c6236c384816f294a47f249ec37b12151c0641b8a428ca71c04329466380ea432a1f1c663227e0f8a20cc0750831) (ReplayFast.packedGroup 6 0x2c94179806b12ea0a6492683a90b2e0c549e8828c872f0bb4022821701c60de40fb8027030e0bcc1d78aab155a4fdc1be921d23d22a740688aa50a9e16041d4945f07623e4c1cb8aa6875f009c176804503ee085c071837905e6061c3e88b59163e4fdc1be91e919a62d2c068855528be01ac2c083a916a216ac1cbc597017212fc78e89131b9d0de628a89ae851b564c16d41f7808a0bb410e8217146a286c07187d1147903ce26e896880d7009c9ae404583ee03cc146806b05da009c02280e326ba16542c785970ede0bcc0388217043a009c4708ae315c20dfc2a68ac305d2487430d8b0f075a03447748add10f6260434980aa808b01ac013935d0ede0bb42c7859505e607dc14680f301c608741b080448157318c055816d072e233a1b0c18303b601c41bf854d06c242dc38990ff2b0a3dac3cd8c2d186603546b894f71f0101160388c3b05d20dfc508861b075a3ba4022876281e70a341768217043a288c176821d051a009c9ae876f14f20bb410e81f7051a0bcc071806b004e4d743b78a550c36076c53d84cd0e26162c39b8c630b2e163c2ca88c714ea0de41d483af29020bbc381851701574d34631843f01e603e43e5819f005622c4188898125d242549db87a7015510fe46784a70af63f521d7c61b05d21c4c0af816d072e233c33886930ea6260444b8dfb1de61b9cacd439781e603e484e437981a229dc2798545236e1ca41e2887510ee20f43fb845708821d3ca8a8a72851b0a34035835705da085c10e802706f20bcc9ae8299249a516c2ca858f063a2d1c94180d1072e4874564439786f207dc14681db05e601c41bf854d0a1e43b47b5437983ee0a34038806b06ae422c1768217004e0bcc9ae945b0b2a2b2c5f8818305d228441bf91d50e2233fc1d6917712a90d5e0138754851b0bb410e806b21160a340138c6303ee085c179935d12ea0a64926945b0b2a165c3b7831b14c20ba430d8357143e2e8c52e4357918229841ab8ef3098212fc52c8a5b1efa20bc8da816701e6328415d43578c5e164c95b91a6851b516c53141f785da085c0fb89a3004e0bb410e81f701c6264c9ae876f03b627d439b818313e60dfc2a687130c361cc4881887513da316c6b881f50ea6454406a86711f0227ba0fbc06b05da085c0fb945b133d07de179802707621dbc17685970b1e165403581f70306422c10e924d28b60c744ed89d906fe1c4c881943d197e275403786512506142c50941f785da0874a2d898e80d707dc071806b05e60bb401383b1042e08743b7839683ef01ac4ee828d01c601ac17982ed042e009c34b81f727fa268a146c0e300d60bb410b821d0c71038e01383ae80d701ac1bf802726ba1dbc07180f105da085c4ba82f30fce01ac14682e900e2493414c8775043a4ecc6b984b9097e025c30d83571dd2237c5698ad103e61d8c42a928486af060c07882e90c3647541b08ee90dfa304c6e48762851b0dfc4f489a10a9a489ca1e861b0e6e076c0c1873100ee21d44f08c5b1ae207d48a080d51efa278a071c06b004e4d743b7924d060e0bcc3f380e3051a0ba40388379030e4f1485b912d0f3609c49a2428d80d6038c0388379004e4d743b782ed0b2a0a6493f82f30fce49344ba8217043a35cc04b9565051a50843e091191592034437e904715fa0ccc7d9428d80e20de418381db06ae50842a68f6b01aa3df457d40e380d6009c9ae876f249a0c1c17987e705da085c071843f1352186c146912c887f0de41ab8a190e2a186ca1e828d84de4d1a071c06b06f2009c9ae876f05da16549268307053249fc17987e7042e0874771843f074a26a4071828c887f0de4179802714321f04146c61b01a24d1c7748205049e40249ea406b804e4d743b782ed0b2e0bcc3f389750eea085c10e87e9051a28844618a6f01e2076c2668a6914a610fc003806b265a128a21fd24d062a0c5c9ea868f0d26173c3d2879e851b0bb410e8217004e0bcc3f387e926ba1dbc926830706f60a341748a2f06ae2a62146c02726ba49341768217043a0bcc3f3837b0ede1fa414c8775276610fc3f5824f0fa20a3450f88bb145e289c18b84b9097e28ac42a8a28887f0bcc9ea8671004e0bb410e82170fce1fa49ae876f249a1dd49d987eb0fa210fc50f8a2f01a2186c3d290091dd11fae14c88d51532298c26084b9097e0c5c5458a9310aa2a3a3f4c98b13321f444c847e78eda0ec23e5c097048a4aeca6247a584821c1463e9467050237242f1855c8f3f09041408fb50bc64744162477b90d621d23b1c0d1121a321a3aac76f26b9143e898850f0cfe22621d6cd73075a361a34bc76f076114563d289ba83ef15340fb8875270a27ca0fbcc5b1ae207dc3aa89aa876b21ec9fd43af8eda4d721d1c027075d0e062608ca685db009c9f142a78c5e37d2147c2751c85073603b87e880c71dbc95540458e2221e2013c28f008a0184068821f05fe018c1bb8027146e0ed43b6922f1671009e01381cd25ba2cbc59b94ed16610a3e022806101a20a3c1c18389043e0bfc031837705da0a9c10f83810c5e0e8c53d8a79087e23cc32787e68703087c405838107472184078921d17f90e0653d8a7914e6195447942ed843e5022153c76f07690a3e022806101a2018c1bb828f071e2eec0308a5501a248bc5e6428f843e01840318027039a18bc3858c2d249d)))) (q (q (ReplayFast.packedGroup 6 0xc405880e316d600fc27f870b03aa26f401f87d116b613fc06786ff060a3a8c3b78b69243a4dcc1c38a3e83ab00fc3e88b5b09fe033c37f8305242e28fc75192db0ede057c90f8b6881c700c411283050eda033c38582371d4502c6018830501622abc89e8b5c81630c145ae8aaf26ea038a018c0b1060a00fc27f80cf01c60e242e5821d07661c542ab803f09fe033c0ea854509e60c143b6876f00622ecc5c494ed19524dd45d38875158252f40c6905b175900c638a8557007e13fc06781d50dfe151418287370fa2089c394841510ea21dc0af8d710fee095c40f874f297a00c212bc01f25a22afc8a88aba844f0ffc30c91bb26ea2e1a10ec557060a0e2401f84ff019e0754a7a8b7b0e260ecc3b780f129da3cbc5b98843297a41645ba40e3860a08745208b6d01c61c443898b7b0eda0fb2071c03f106e3e4443b84ff019e075418290a71e5e0ddc1bf80e301e1087601f84ff019e075437f8545060a1c5410e8dc108aa32a43968a4f06ee038e3b780e2843b087438a803f09fe033c0ea854509e621d443b8d711f2240ac89889290e0220dc50e867114923d849bd818120b6292a10ec03f09fe033c0ea8305043a21dc7c889290e0220dc5248a510b06509210ec715007e1bfc2a28dc10e5a24fc52840b18162087411383050706508c01f84ff0b962acca9b876f171224245c392d1243a290a10ec21d044f033c112c4ff007d08760ed80b1060a0e0ca1181d5007e2e24389822525b6155c10e815f0dda487c5c08b61170d089637f84f30a92162c5218701030605943dc882b1eee105210ec305070627049b9830481630c14340838316be0c3c16a87751706529415282a304ba0b4c449909f0e1202c2082cecf04e635e2071cfeb0771033ea9c830480c755640828597082501861518904807f11ac067803f042e0c1201fc03f00c20c1201fc305007e26f401f81d5072e273433784ad00c626344e08fcf139e1cdc90993d7137e20a45bc40cf88d600fc1828061019e2672031c061007e54d44e78063139a19bc25681d507fe153c3df9595297a2722067c9c1007e01844de88a9114e033c4e787d104ae26fa067c03f00c226f445488a70a9e16043b687410b32089c88982ff124900fe07180cf007e153c2c08305044a117c10e8ac1157e075439b83ff082e2abc26e8aba81c7033c1088191060a4dd46478b5c819f0c1407181d5007e153c2c08217143a2adc5a78abf06c2165c1d38ab90caa033a1d3caaf11ae23648238ab304ae2ac2067cabf01fe19ac55c80cf269612fc6ec4361957e16645c6866b20ae4522071c03f0a9e160407183051f9e2ad450e40e3807e038c1b08a1d149e0c141cbc21700c5038e01f8361143a038c18280fb27ae290a1b0c54f0b022ad2071ca5118da292a01fc30501fe153c2c0803f01c61db49fc817d177616649b683b118c61cf436389770a820bfe38282ea81c700fc18280ff0a9e1604071845f25b608741c3851d02e605c40ea898507fe11bc317911d0bf1038e182803f01c62dac48b891904ae2e22071c03f060a038c45e88bf148628fc12bc54f0b020e0c187868105fe52941a082a32139038e38983050306038c237910306c2291c5bf40e38a9a060c0ed8713007e0c1407f846f06fe42dc03891030cfe3dac3c081d50f5622048f086fd26d252040af804d03e2040c1cb808f04ae0e0ca52403f807e0e9c07144dda97a56521d3c305043a07542a4858108be153c0ed83a7031a1f4438a8bb304b22eb4a5e8b77174d0e9e10e81d507fe160422f854f16f603c439b841716ea52f4aca8b5a81c700fc0718a4116f61c4c1d380f1142211ba1d3c3050a9e16043b7929d156a1c92071c1db007e0c142a785810fa2294460387b527d62eb40718bb30ede13542cc40e38b02153c60387b5219a035401f87d103b64fac5d6886706fa0c1407f91e90e4a3e147c084cf177a2e9c0678671074e1ac201fc3050b02089401f80e314862db45c3942108dd038e3e1801f044d00fe2c083050eda08941f68f7923ee153c07f8741160e16042cc87190eea1d0407f904f0a820bac38295910ba60b2c16b803f01c511ae068830487530b9c1d483aa887f0af418243af897212dc62143ad875a3bcc77d869d1df90eb61d686a70d423c021d6c8a31de90eae79d86a50d563d1a1d4c6a30d5a3d021d3c3a70206042c6e743a79bfe04446d443a38b7625fc2284397875a0eac1d38d7886f339741448d4a86af0cd428942ff9f7a378a179c53906e50bb616582c911250ae62588bb10cee218c357428d86fa429a10fc73d29e5009e013821f05fe0e8a0fbc071157906a615583250695055e94d926b058904ce631813281c737f44e38107021a36aa009c5810a9e038c0098afc81c716045268913015d02ae7ee847f0572464a035cf9d205e00ac1ce832115bd01161a581570685009e1ab82ed042e0874035804501c607dc5508027008a0bb410e806b01c60bcc0fb8a3703b626c49ae85970b1e16546318b3711fa2ce4266921d16662c4c06883a9015619c434991311302226444e81a90dd62cbc86693b707e60354ab28879086a12947d294c70e3611ac2d341f785e6516c14c924d163e0c7418d8b4714662c74943921d01a101ae1ab82ed008a085c071837903ee0e5c54f88f711f203c459581db243a13345888b2101a2) (ReplayFast.packedGroup 6 0x28c032802a8f1314bca6640438bce010a3bec6f90e8d1db61ff809486470c8c3b3473984f235da141c5670e720a0c757476392fe13f4320475584fa0a1c75c475389fa00aa39dc6050c160b7239cc2890acd1c2616c8bee8207398c6dc81031be51c062af8a07081117165748ec115c916de1b08fc08a53525c38042558882095220bc417179d0d1e221907d0c9e0d1a1d6c15d00550eae18d802a804f009c294877087530eb41d486a9075514a62e980c70606075414d80e909ca0c0c2948709045616da294c0470082051222ac5e90dbd0cfe19f8a951f19109e19f8a091f190bae115838706ae3e320fbc339065a3e320d2c2c11509055e1608bd712da069422a815715da1dc46138581029e2a1443880ff05d603c40fb86fd223201c45a141f78b02053c54280ff10e20784a409369009a05b423782bd07860cbc21381f716850bae2c0854f033a075c84d870505d60bbc34080f726d201340b685c482af31640ed8528825304a418d928302ee1e6454a926b019d00c60ab803080d701ac018427b84f600c2055c0ab0061126e24d803087c70f8c018416782ce00c2396c8a5006117362e6803084ab0954018455d8aba00c2392c9f1006117262e480308aa315440184719991600c2384cc8900611c0661780308b7f16fc01840c1818200c2103c20700611b9e58b80308dbb5264018464d8c9a00c211ac23500611b1e52680308a2f145c01846b1945a00c2243c4870061144e28980308a1f143c01846af8f1200c2353c85900611a8e3d88030839f073c01845098a1200c22c9c593006116462c880308d435634018469d904200c234bc89500611a3e41c80308d0f255c018467f951200c233ed2550061102620480308cf7437c018466da25e00c2335d0e300610f061e080308ccf248c0184661a7aa00c232fc687006119767f680308cb7528c0184659919e00c21cbc397006119469a780308c734d240184627a62200c22fcc65d00610ad615a8030847f08fc01842ad855a00c2159c2b300610ade15b803085630ac401840c9819200c2157c2af00610a7614e803085430a84018429b853600c22eac65b00610c0e181803085ef0bdc01845d38cc200c2162c2c50061157e32f80308487090c0184241848200c215dc2bb006102f605e80308187030c0184455858231542af82c118b22bb401280310ee21c4c8708a85214e115463445a7a4c6241a2afc2c118b2076c012852980623f5c22a80f08a0b205423440af815e00c222ad45b184d031e0638030880b169c01841a585821dc44ff8c59034a101410d8a84880b06940408a8521c22bb20d2c713080a490491a808108aa1bfc57680eb18962d8c6218c51214e23a41f881a5095e141222ad2ab023510163898215080a046c2c0955515da310c0c191031685101638980250346429c6348c27074b516c01841618ed2115203fc1db03061534389858906fa0e944139137160a1fd4202855f0e761ce443a81610a521cb439885d500fd004e009903a80c3004c0304133802604ca035c01300d5169e00985a68b9f004c9e841678026059a2e6c01310a5172e00994c28b93004c46d45c580261f4a0cbc013032d16fe009878c86e3004c1b845b780262fda2d5c0130cf9161600989268a6b004c4b345258026272a28ec01315ad145e0098a1483af004c0eb430d80260c3228ac0130cb10f4600983d08a27004c36e450f80261e7227cc0130fa913760098822898b004c262446f80264642235c01316311156009867a857f004c15f4413802624da204c0132091031600980c48787004c80543c1802627f21dfc01314d90ee600994748767004c8f543b1802653021d3c013207d0e5e00993a2833f004c0cf4389802640ba1c3c01321390e0e009888286c3004c584432380263f12182c0131f390bfe0098fa085eb004c7cd42ed80263e7a0efc0130b9d00ae009802a801f003c3f24027804e077a14cc29900610b0e009853f13ce08047c742bda49a00c212bc71f045a08c40ce8374846f1994067421da84e00c2071c2bd006100a6a09869529f900961608bd6803f15bc92f4019802608bc90c401391ca004c1608019003e0f0c1e090ab00521354337944101f60882009c0e30582007c2e285bf0b6e199400993630c4e257c4b1896f0976186432a84d71e71004e00c90ab0b6e038c2e2866500320efc012854f269a4da44788f53067e00c410e801281c700642c290f50582007c1e184f90782153c3d38fa504ae4acca5e89390ee208843ad853480530064a48801e803300645f390b50033007c07182c3046e006416089628033239400f80190b8a00a42e683c10b6e160c29284c91f4a199c0138c930ee214dc3f792b2846f08dc16185c90b6e1c1c2e289630cca009c3b6936f1e9d0b0e22982c305ea0b0417642f58b6e007ca278e0085db25ac4af94ed12dd0b0e00f87c309aa1df433882c305da1dbc4b5897312be44c43e4892885db0b0c00f84d508a617242db8707077e171479b8f4508b23d3c336802726a50b0e00f84d50efa0c8c22983bf0b6e51fc70092a10d6e1af44a442c1804e00c2152ce810b2e3cc212bc01f01c713540714237803e17242e683c10b6e15043d3422785ea00c2112c4091b19087617680ce83ab0b0401840e38d161df2067c2c3006102c62248ffb08fd00fe34987a68063)) (q (ReplayFast.packedGroup 6 0x126c21f84b70a92096445b81810a4219c45d286df0882142423f80c90bce55cc27b8c0d245a2f045db863f0a29062e37e8dc9274e1fcc6028385061e23b4640853507320d0c16390a308a901ae04287d1084a035c39b81db0b1603fc2c184e10ba60bdc24d81eb087e202c11085ab00d619c48988b85113222747c888430dd607d40c0851b0a42450c41d8377088211fc1e283d50a061b1460289c5184901ae17b849b0ba6202c11085ab01821f4438984e10b06122437386170c4a188c03583c5236e30146128515063a0af2035c6230c4a0bdc24d85d32a3a11fc064857b0772007407e806b03164c645e041eb8e26035c25b83f10a92096445b85210ce22e9436f84410c2e11fc1e281ea887f307c5ff83a5179d021607f83930b0618b42ab845f15d22bbc4718ac50e260214575884f11a230340b98ae50dfa1c0c9a684b707e21b141e281eb0c2e1ac20f5c549237902161c985830c5a117c577871315d2161c56288e30aae138427984ff0dfe174c06082f70e5a2b6486283a505320214567843f15462e44055893d244a23cc220887703d6535a316c0ff0a6618b4320c2c1144918b63e0837f05822a8a299c4e1041e05ec110866e884b10941608c0317a60e94611442587261f441efc2c118a5021601583b920be02141e2843d0c2e46da1c9d2470ec10a063368fdd0cbd009e013865e82f71dbc63d41778c82174c2e282c102ee0a041e9870b02f6083c9d384248503190432f809702ee13841608393235e1494316854f0cde0f7c1108b15190a03240609293078618846c08d5f05ee44420bbc533019205dc17b85d309c20b041c9864101c61b7c16a8281162905de2e984e10b0611fc2b986410cbe1a440bb817b02a6153c5fd86208d230b041c9934d0c5914ce2e984e10b0611fc2b986410cbe15545c684c70dae14cc07146418b06138480685d30d2e120c23f87d728aa15cc9b486410aaa131a320c2c1072618b68d7870b012e4e9c2928d848757318c9f783ab0731171617b82c48b3f067c428452596aa2efa265c3910d020e4a263c439086a28c429c887286ab3ee41aa4425872646bc5b88e22821707aca0b401980b60062081c1030216369c0888dee8217042cab34107884a398c6f981071a9d069e7bf81a7158d12262cc87ef0b3d118622c873286e7398c73384591cc1015e34584d500ae215c1b9938f08c203ac108809688c3135434580570f321dbc230829915b1118634580570996135425388570f321dbc1b984a907f614b49c784610d16015c26a87990ede1f0c14c8c2888c3076c2c584410ada1cdc3898299165a11842798c250b4a2212230cc1f0c3e152441e856910ea25043948a710b4a1fca1b9c68b00ae135442b87990ede0dcc10d8461053229c2230c7c30d16015c26584d5095214b4253856d10ae1e643b78373042a086c17e8145271e0fec227848909160dfc23085c515de1434917820e88c302dc11786c3041e22e414c838717810dce26a868b00ae1e643b784a70af612a429d84cb271e1f0c105846106e6122614c8b2c88c30a6460f437386e6313457387d118022f44610830f04710dce194829913d50ca603a8460813b0704a40833101390bce0028d3b021635ca084c109020e4eca0f3cb3b097a2cf20adc70318190256056822f0032067c348405785320a741608095059203ec16980ed01f202b4345822f098e056c5c78057044213542af85250582079c20482f306260e4c244885d06e50bce3c4885d06e9079e26a83f90d0618542b686c92401015e26a855f0a4a0b0407d87c30aae06541ba83730efa0e143b18057081220b429f831f0f16079c905894d0b1e2cb43cd884c82b70b0405684d50f861b8436f82c50c5a155c320858f05e6056c29c87a7254200245e0415b832a0dd41b9877d070a015c41681c90f1625340ad832885e7065491c81c105e61c3a316c2c104420b1451884d50dbe0b04337937b254651fc8e6862d17521bbe6a38d4904ca3512316c9b126822832263c2990582025416480fb01da02b434584d50a6618b436f82c5098e0e442ae866f26f648e47da455d85820882263c4d50dc20b1436f85570c82163c2ae870f098e3dcc1fc95568abb0b14a6392a10aba3d4c951801528fe1e2c8e692c88c8313542ab94cf0b364a847a9856d292518b629982990582025416480fb05a61a2c26a855f171e1904364887116521e2c419862d239a0fe434192c30ada15cc1c881c92401190616087c3261e135434c86410dde2cb442681c70f37070c6d646ef85820a04596464185820e4414083551d6e37347858ee31e122a4408893088a670a64099c2c11781025616480fb05a603b407c868b09aa1f0c34c845505320abc37086df0ede0ab42ff8533094615b42b9857b02664c3c04a954b201a5534025934d0e164e9c6c78ed51e5220147784095855a02b4117823f00320254298818f0442166a04ac0950a5e4aa437786f71066166c1d9815d25764e5a04ac53f1f5216542aa8557230602541c8879b18720d54633899482670a7426a82c90d1602b414c82af0dc21dbc36f845505a603e41178525026608fc00c819f06220dd2099d54b201a553400a947f0f1618b40998641032a0e4a3cdcdcd1afa1e6c78445338a5a14ec29983f30c411e6e4a78f0688ab17bc22a47998952129c29692048f1b) (q (ReplayFast.packedGroup 6 0x96612c82570582020456284df1781096612b82fd0582086c10a8ac514ae247c5e0948305322f6403f8bb7057a0c6c8d7922f041e4a1c944859084af0b044e9425585ee1b7411a825b0cce03f2059c0b324da038a124c3ef0951091614c83aa848715cc1d14061845e0182118c4c10831086625a8662842f12dc14f420784860f8a060c257018107ae1608c5e83bb048491c41af807653220c5c22d0f1906062ea820682f71dd41c1417984621bcc0ef41778b022f120a6c37d035d048e2598baa81e7087c39f40c5896a0862060c2110a3902fe0ce84f8804f135407d80268163102417b8404813715c46e340958a9e160400f84ed0d9e139c36d884b0d8d01ae38c82e0804f1a2c3cc401f80d6025401381a3003e138404d853302f602c42bc86af13d502c600f809509c2160c013806b013608f40bd854f0cf627dc28689b2813748bc1bf8099858226ca04ac09900d6160c6c980950fa21a8c5f940958132160c03580270346025410784f30e6e162441b81db0f9a09542b440958b06364c04a86a3178102560358099004e060c38985831b26153c1f089b50136240404a8b2c81370f841bf850d28be256c04a8c1e813301ac38985831b26009c0d184e10132083c27b854f210e238c56289b515460dfc2868ae528be411c1e98dc9018a060456780b10e062dbc0ef40998b06364c035802701322ebc917837f154502662c18d93013254ac56c409989fe0a0204ac30f141602fc2cf851480d7009c0d1801f0726160c1608a010d4e19b410a8aef03062d141bf904b041e153c1e9850d1889009e160801f0726009c03592dd134a28044e987d1010b277c1d289ea80d7007c4ca86a314e1009e00f83930b062bdc4ca80272049007e0358ba109c2007c1c9806b010a2bdca678531101603fc7b080970129007e17b809900d60e4c0428af709c2007c04d8ba10532025604a8005183e12dc611409b872601ac0428af7013203fc04b401f81fe01ac24d80c10136026400f8393010a2bdc27080f2821304246ff40f387860bd416d825b01fe0e440558355012e0bca04dc06b0726021457b85d30e5a05da04cc55500d60e4c0428af701fe13842e9817705ee126c04c867b1b9203cc2248703076102661c9806b010a2bdc0bb85d305ee1cb406080ff09360f0c5c68555003e026435e90991eca0b8c60b81790cb235ec6c58c9481330e4c035808515ee05dc2e982f70e5a030407f849b0786007c2708099182a082a04cc5d305ee0be4342839300d6021457b81770e5a030407f849b0786155400f858309c205341c88123098e0f54362809b01320bd204dc5391b161bdc04d834503ba47420a6cb8b0aee07742638c1707aa2fb2079c4f701e60f4c263412387220d5464e409b886a11b417f409594e201cc60f401f85ee0e4c035808515ee05dc2e981ff01fe160c270849b003e16645c686e10da61b942958f9705ae1e2c2e6401f81fe01ac24d84e10726021457b85d303d6062c0648177018207fc1008595003e02ac5d080f5192625f4002809b012a26d41d982eb0c421c0c07186e905f1026e0358085013612dc59d409b810a2cfa04ac06b0726021457b8095096e026c107409580d60e4c0428af7041e025453e409b950202561bf87c0803f165407f806b093613841c9808515ee174c0f5818b019207fc100801f013603fc03581ff0726021457b817709c2174c0f5849b0246062c06480c10b0603d4649897d098a15fc224846d086e10e429c83b1069e0c6437e833f1f1a038c0af82d3012a083c5f9881914e1026e1c9806b010a2bdc0bb858309c20ddc1aa897d09f215fc29c846d086d007e07f806b03fe0e4c0428af709c2174c0f5849b0316143c2e984e10af255ec00f80ff00d607fc1c9808515ee05dc0f5849b024650c42ba85950402160c0a682170b76170c324864327ea038c37381f708363e8c3c282ff06d20d3404d81131b0a1d346c14113965a0dfc538409b8226026c3f98edb1e06091477041138492044c6568f1484933b6476f8eeb048b405c42242178ba6138400f80ff00d607fc1c9808515ee05dc0f5849b024650c42ba82010e8e1df437a8fa305f20b64384839111422cb2091c5d309c2048c3a1801f0e8a0ec41ea86c505f1048e060839f073a1de4150812283d744fc122418b85ee062a091c3170245062e0f585d309c2120c1e9839300d6021457b8177031608fc1158509089209240ea82d719261b9c21381f7076244ec1aa82171856043c0868eee842f091c60d8d3083d70e4c035808515ee05dc0c582410a1215cc2e984e1090608047ee854f0c420bdc50181d48317174c2e2412389c215541d883d6815703fc2924085842e41b2035c06b01fe015c88082c10ba6048c0c580e3010a160c22385090192138405584f70ba63dcc2fa85570fda1a2c29d86210d61062e27080ff0b061222091c4470b0613848c5868b17d21b447b984850092048a042c76f0d1608849bd406b8582021421280ff072601ac0c581eb0a66485c54341eb87262f640f58c5704b20e94614425983b630249d4818d23961ed4421893d168907ae1c98bd912e2035c07f884f188a12dc2b08c09032a24ec4688385061a30a20c5c3930dfa1bfc5ec8c57181a14ca035c085084a035c0ed80ff0b06138439b87130fa201ac37e86ff0a66155c0c585d305ee) (ReplayFast.packedGroup 6 0x240c47f8b41167e00e45514189858217f43a0814f0c5e05f46528f0e82fb0ebc62884c1187d053e29c852f0ef2053a0b8c2c10eea145c3a086af04423de42cb80f705320e7c2bd8fc10a72128ca4187110a7a14bc15e865b03b20c1c39283a5125e24cc1a48c03159e03c425c81710072046c0b9809d03a64bc46ff4171874a03c416085390a5e1d043bc85fd16460ba442f949d029f0f044bd8629087900e606b84b90dfe45bc48588cb007221d443b8c5b13ae46842b187f7239619cc33a844509ea194c0c4414d85821de4822890b15ca2f141e08173013a3e5207bd48313fe1d0435789a51f821c4414c839f0af6068c3ba82bd062e196c1d285fd16ae03dc58d851313660e4c23f861b11a20f148db823c81ef2c6c4f580851f8214e44ff874113f2195407b88111056221c3a78299073e15ec25189fb0962456c8d283c503de0b8ca0b823c81ef27ac38a80f5134a06340ed8c5b0fe207d406a8299057a0b9418389b3049e0dec1ac408593a60214500814d01eb27ac07a823d01ee28044e99089067e053c91789df06ee484207bc0f5047a27ac37f9089067e20dc7c888771b8223d44ef40f581ea28040be833f211227aa07ac0f513d6274c87d833f0a9e16040eb870526d226cc1ec88ea81eb277c3a889d301ea05c44ff833f01ee1dc4955417d82fa277c47a89ea82fb16044f58f6f02fa27fc00f89a682fb068c4f58935069a4a1407bc0f70a9e0f840be8a0113d61d042d4877900c105f62a780f70d321d4439b877125662e3463b40f593a605f4108833f01ea27aa0bec223255503d61a6875113a6153c2c084f7115e301c44c91310ce208d44c382bd05320bdc18a831705c2080407a80ef19261f1c1c394c4829f0df491740f7869a084445784f70b0205f450089eb093e345c49a8597250a23240a783b3002203dc17d417d93f205f43fc89fa82fb08442a78581067e25e438b89eb01f6451433883b70af21aba0b8ca0113d605c40be89de84470254337417da11205320b8c9eb074a274a0b5c2110b09053e38a814f047a27ac844828d067d053e38a86990dfa27e433785810a9e084419f8655030e0df44f58f8913a616a449a81e103de291419888ef1ba105363e889a4809716040c08025029a2f4c02590c320d6274c25c814f17a2030456282110ff228ec5ec414f8b0241ac27b92931016136c93783d31b9205ac0df84390772179422591ad1385030605c8ad5152e057c4088af08097053c0a68bd3179e0fc40c08025096a030410d94dd17a2110c32a8c831082152428883c5009503065e7814d17a616044e98171127603045db817d042e2b120bec21103024a4c4d6417193a62f4c0c0802517a213bc32a94b902aa0932060c9d3029a2f4c49d80c10466105a060c9d3029a2f4c0c08025179e12d42a784f7018208442cb8ac503b6035c2668bd926aa320c8ab84a10c5e380a060c9d3029a2f4c2a784f70302320c3b880c126aa2b148ab80d709420a9a0a7cbcf029a2f4c2a785810302053c2cc9551158a274c2778217176e05f420b414d830205342a792b312764a4c27b877104660f445e0414d92a6274c2a78581030200945e884bf017219540a684cf07e641ac0b88dd9019a5574149417189ee48dc7fe92d515e505364a989d3030200945e88655097e053464187dd10823ce42cb8f4a829b153c2c09389297a06040128bd10caa320c3ee88411d21012e229934d02be4aac337854f26d216040c080250ee24ffc0a68655009605c41a28bd282e328ec562808115aa274a0a6d2ab03021dc49b4814d054a2f420a6d34d02be4da437e854f030252f44058fe1179e320c4e9817114ae09640398261029a2eda0b8c54f297a2f4c9a6866f09fe05c411142a5830213fc01284530caa4ffc152434589ae4e241a289d319063782152ce911c7a5044741422383020094949845325ba202c4e98bcf1906082456280d7054a38ec86e8222882f2f6439b8181004a1dc45c68416884b155c00444198b9e2b1a1a0c34103010f8e10b8b3e87af311c06b8ae687ab30f42598c3e87571a2c07d84a8874714bc29c843710650e4e55485b683cf079c4d94383812e1494002434998de300a1a2c233142d0d0e323863b01c50cfe16089948633016c015430d873e0caa17fc7ff08b9082e105822081a3034454142fd808a060217ac35d26390bce1a4818085d7239c16f42e382e62442163c28b1ab90a861a5818081f30fec07c84a4853f1d3473d4259979e2b1452b89d314be2f4a12ac0d117a90606160818084a71b6436582c4849b084456241818302007c5e8418197820a7c126876917b20964949818103c2261c0ce8d7521362f4c2ca80d509660bdc357829904a615d43a186710e02164c17c4181853e4a4c17b8299057a0c7412a84d50d16060411a825d03be102422a80e284ab09343b48ac5053e2f6412c80ff17a6095425980d70ce2094a14fc24d0ed22f645db8bc1053e1f44562429f849a1da45ec908914ae46bc91782bd250a2f52126c259003e2f4405c824d09aa1a2c4388b2917aa2f3c5b284bd15f109365e9824d003e2f4412c8aff0ade16045ea84f305022b143578bc08503076c0aa874b024509365e9801f17a22f3c1268281158a42245e0428184b22e7403a8b14849b2f3c5e98259003e2f4405c80ff14ae01cc2a1824d17a9))))) (q (q (q (ReplayFast.packedGroup 6 0x13b459d8b3f0a3e2d0a1a3c2c106070854551813f8582004c09ac7d1075d02ae1d28b2c80270b045a28375167a004c59d83031686329431784bb01560ee42c0854f0caa04d43378a0f165a086c91b92d5292e0d541c88f0e826b0b041ba830301562d140098b4307722f6c09a858109ee165c26b834718c904d62a7858110e24aac09a813f015d0ee61608b3b07722cf2055c2c106062d0c0098b3b06ea2cf405583b9a9da2d02055c2c106ea053405582c10b020c0c5a1801316760dd459e8b150caa12ec1718b1b078a468c28240ab8582153c2c089b306ea05345a28013060618bc65280ab012e34d450b874116590c0e160801316760dd459e8b450f862cfc181814d136629ac5a084f70b02030455183479a2e0d12181c2c1168a004c59d8375167a1f0c59f84af0ed2032c2768a3910e22d040b28303068d004e1608b1505820dd459e8b45077216048788b430caa004c17190c3078a05344d984bf165a11a4844881115462a5c59f80392711004e1a282c1168a1d041dc8581225613dc2aa8375120223243bc83bf00260d541c880392976053464c43b985822d041dc8a390f822cb41d2835487730b045a084f307722cb41608375167a184c5518c6513660a0459f865b27110ee616083b916890dd61608b4506ea202c1db82c1077300e459643b785822c521bac2c1168a2c541a282c11676007c5a183b7136613043178ca50e8200e435783a515462c8c743821706e90ede160801f0c5e329459d8b4325ba541c2718a39167e161c25a83f1058234748ba83af854e0e4ea878b2c86eb132459f41518ed205421a4c58125560254a5c434585822cb219bce6b0a02384a193c03d00820b1218cc0650402514217dc2c107210ae60bc82ec85530d74193826280d313ec2de8069109900fe1fc803e854f0b0459141cd8c3a0732152c1e1073d0a565a287df16450a4e5a2820f1472241c0b291548523105408d428d85ee038a141c42b0c5d098639e89b884b30b0404287690582021416091f513d5088e3448222849b17940bc41358b3204d42ce424791ea16a449a81e10e8213dc94288c90afe1de432580bb00c60f842284171850605c211ec2f7248508d601e80a30631089633c8b9481432c34050422385ee1b82094c54f0b020a6415e9285063a04a2103c1bb245907b60f682471e3e103479141ed83da36242078f2083db102c11241d79cd6073e3a68e66836b460c4058fdc83131d74a55417d83b623320b8cd812222357a0a7c2c1071500960c08024829b2c9c4d940f783c21de4030839e818312cc06040d389e607b424840c98e6e195415c40bb878611ba052c19f06e9027605c86ed24460f1c2b2406d845608bc0714067a91215fa01cc7750e821de41d2865b05320af41cf83170aee03dc2a082410072089c0e7865d026a0a6416d80670a5e1d742cc40678bfa0fb42ca806880730af418b877501ee150434a86890cb61d042fe806d07da0b0435782210aae1c9414c839f0aee019c15e83a500d20b6c173839f0aee0b04110855700d2165c18b87250eea1de401c949b014a02741bd89b309722cfa052c37704821c9416087750ef2032429f80a5078243a482f40a58c5e02ec43980a4819314ec0dc8291087a02964cd89b304462c8a01cc577058208842ab80690b2e019c120857b060e00e429d81b9037606d414882ef06964d0c21e85f108fe28140698ed11d7637fc76e82951e3900e616082210aae15ec2bb853f007203244ff8c5102fa12cc82f80a518950326160814d13f612d425889f713f2417c28988d10192121a0a6c2c102fa12e425f905f188e02960b78206813b277c60184b901e100e616082210aae15dc29f806900ce09043388307013a071c01c80a513361c5459140a58c2e0aa482080cf016e0624359886d10ce1e54421814d02321c541a4409d9da23aec6ff8edd100609ac1348f0f01a6108c31740398582088412086710af60764183809d0382071c01c80a5019e4adc4cd89b303ae2d0a052c3ef016e0c24052804903120ff421c86170d66218c4368867211a1e54421814d02320f5c6358234829b26cc19b948c8073034c1608513090e081c23f80b720be55cc0c48039133626ca036c2c10e821abc1108557057a0c5c3ba80f70a82090434686950d1219c432d8299073e15ec3bc85fd0a7a14e4388875d0912053c1bb809d0382071c0b882e705a20b3c0368389029a13bc2898167090d05361608489095a08842ab8241171a0f7421d80510c2e02dc0c48235029a08f44fc854521910536445814c846b313c2a290c9188d06264ff8c5111162bb20b8c2bb01c6173495b8ff50b450536160814d154617ec43e414f8e821abc160865b0eba122429c853d057a0c5c3ba854104821a3434a86890ce20a641d285fd029e13bc28985cd05ce033c05b862f02e2329478c4171895a05c44d9837b13bd05c65c8888b0446300a0a7c557073e1de45c683c11f2a05bc0b98b93019e4adc6ad40f78e820a641cf857b0d5e0e9416087750bfa3de47e085170a720884a418597094603dc0b88189029e088e1bd8b9107c652720c4c2c10eea145c3a086af04423de42cb80f705320e7c2bd8fc10a72128ca418711057a196c0ec83070bfa062404e81c7029e05f40698039168601d4621403983ae01d44ac8ae5187e257401c8c4083af) (ReplayFast.packedGroup 6 0xd043418178832702445ee920a81230e0c02086b90abe03ac26a801f0326069c700809122a60fec25441a7803e16042a781a7109616b20d3c54f0b020ed4580419387060104368821d0d72135400f81a70cde16040e381b9037e1694a40819309a22a542bd844f0759069e1c180410da2087435c855f01d6135400f8e010126016c0d340eb872603ac36886b909aa0abc76093dd01da086c175439381d60e0e368838180ae0aea075c2c101d621fc5e14375856e482a1adc31707310d5e0cf8162811b0234069434d84e60a1476543478872034a1a2c2c118450c6640580d280f301e410c430385822bdc03cc80b00f10c0603c821501d213a49c142a78b2e368214ac44309620fc430e907285270ba40094239952e1e3a10cc2c1003e160c29b420d858212d42578c4a81030b0404042038a9246347d8821883e303cc11940ab832a1c7c7e9912118ea035400983ef015643441c041eba1ba004a0c4c54f0b020546286801281c34e743c5860b0bd2077a065c61f002503161bf80e10a4e031203cc2c101a6032c35089eb00f229c40c48c2702a2079e180880f1f5e1e0443e881d002506261608a710f861da4611948f17e61ff41e440798582034c1088079003e1f0c3b48c2118464aac05c8a6b184901e61608c2700f205460318c2280f30b040698619098206442ab8211128a1524870820900f2549c2b885770afa06249dc87670fe630943888729082a21f40af8faf21421f6a0a6c0750025032e5d780ca826f08fc16240cb8582034c10680cb183a2fca065c2c10e2a032c61380eb184629c40708b2c81970b040758c230b0e085484380cb02a2083c3f98a7117e605940c3871506fa100a09ac1d5057617bc332410b9f22042c22b40d383ce0b0409b8ae501a6422460f40d3858204dc57280d3029a27da069c2c1183e0b0400f8c3d026e2b944c380d308860f5453e82f7057a0a6493f8bcf074a2ffc16081351882153c1ab8c07102a19aa0f3c2c103ce27dc621813715ca307c8448a7d179e0e945ff94211675079e160813715ca05365d78c1e826f0b0421f82c103b604dc7eb8c44826f0b041a681e7183e0b0409b814d179e0b0415e8583163600e4a4e8ca50c5e39d41988e9483cf0b0409b814d188607ac4fb818d069a155c61e8655017246cc60f8bcf01a6196c01c85fd209e1a542cd8631194a19346dd93e91d2105361609483183d04d616087c1183e0df409a4137858229f40ed8c1f179e053462085810a9e04dc0f38c450dfa0e94a408bff02be0df460387b50f5643340f88039057a035405b8081065e27dc04b8c3683cf0b0453e8c1f179e04dc62283a517fe446401c80810a4904de1608136829b1bfc16091fb206504fe85b8012826f1f4409ac3a517fd034e1608c3e8157187426093de80270b0405581351682034c09b8b3f09aa004c3a88b150606007c0a681a326821c4c9178293165a0ddc1aa8671061e08e41ad41358582034c09b8b3f09aa0c0c05581a30cde08846db813505820c0c05581a301a604dc59f84d50cde08846db8382826f0b0458a830301a6007c0a68b3d136602ac0d184b3026e2cec5a980970a9616342a183c516820e0c8b280951b0e0d541d28112826f0b04069801f167a0c0c4d984b308862c540a680ab034624042aa84e7026e2d042c0866f2256088417b834503c203dc6468743076204fc36f89b70d8904fe1608b3d0c9e11941d28815180e2c8a09bc2c101a6139c2aa801f167a0c0c4d984b30886004c58a814d0e6e02ac2798281154604dc4cb8b2d0ce20a6435782f7074a49fc17085750cc20c642cd4137902220ac2d340d38582004c3a88771058204dc2aa801316860c0c4d98b8d167a053425f80d30f5a2cfa09bc2c1162a2d0c18189b30156068c5a98097026a079c59f800509922cf40a68655040604fc69b8da3068a2a8c184940b056204dc1d280fb1305080e1608303026a02ac0d1809713662d4c00281e7167e004c101859716461f441a2901b1545080e160839283cf0b040558b3b00262c545a1873715ea0a9a04ec165013904d61608b3b136613040f3801f168502ae1608013015604d455140ab858228e41088203167602ac5a1801f167a004c4808b1506922d0438994eb06ee18da101c2c101562d0c51c84e7162a080ca5c8571052a371c551429585820dd400942038582004c58a83af147102ae1608a39068e0edc05583b9101502ae16083bf076e155c0558b3f052a2a8c108819104050a561608b2d0582076c18189b3076e2cf40558b3f07e612fc0a683bf00261d442ab8901218a0f045918295226e209c3388811234a3dfc20c864f2aba08fc14c80ce87834314640868111da0b5441240ab8582004c3a880aa877f0b041db80130ea2133c59f80ab8cee0efc55180ab05290efe160821103223d8459643478582004c3a88699060626cc59d84c1068e18bc65287711e7d0ee61608013075f084455183758fa20a9e05582a6868f0b0451c82c1060626cc59d8013068e2cf42648c6d167d0d1e16086991676152465280130caa53b458a95131682160458d43038582004c3a88347003e160c27183030a6d0d1e1608013167a0dd41a382c1168231945969089182228e41aa922e86eb0dd41a3866e81a70b0432a8737088612c45d887f910222d04069846486eb0b0400984e909ae)) (q (ReplayFast.packedGroup 6 0x7aa206c8631012004a1fec4cf01a5086e10d80848787059c2ff4371a842004a1a1c26108110c2614e805680431c6c020801d00420c7c1b888dd0bb250e432b857d1fa90b1e1bf801282e3156406941258482157c07140578686015c170408185f605c202bc2bb058e03a40768121024a171c2e180e30b76144c20485b300ae19bc3838081072e2f1419e86ff09623a32163c2bb07fa0c2407185bb058e0d0c20683c32645103615d83fd0612038c2ea85bb058e004c131904110990ff62fc80e287e716ec82042c786860aec07182c705c20f0e2fc92a0858f170c2dd85b30b8e172c071840902ae074c00990410c3636843608ec482e3004c0b882c70ace1ce46b143b78c121814254438b9d123a2c34f8e6287073e2c28343818dfe046a1acc43b01a5068619d81a08367009417483b681eb3aa416285eb01e9040e0a38103010905060a081b301090cfe17d92c2860f1af45fc42e585f6053c00381c12ac6072216dc1a50caa0bb212cc3c30325095e27580d2836b19bc0da424f881a034a07ac2c5281e0aea04cc3f301a5021612b8085074a0ff2042c38b010a0cfc1be80f50aba09641e3809905f6186c73a862f10160e0ca748b7c810b095c042838b0e2a03d41c0818d03b609641e3855707fa026430d837b053200e415e865b060e166c58d84ad291a21d443e8c5b0fe221a40fa835901aa093c16d82e505ce365a198c3312335105630d8012881f074c9554247a112153c2c082468817155406943d19536034a1e3c05707a10c060b9800880af055c02b83010325015e048802502ae00e4040402780ae009a146c20f051a01a637f871300d105be3ed937d02de00aa146c2b9012e0eba034d1b7082a0f1c0b282ec804f01a4013828c88070844a5c42c185823182200c2c129350ff616089ea81eb0b0407a408585820212025c2c100950fee16084ca86ab0b041aa43f9858231ca1f6c2c116e10f8e160930e87af0b045c843d5858246ba1e8c2c113fd0f2616087f287870b045dc41fd858207f21e0c2c116ad0efe16093a6877b0b049d443b9858225921dac2c112d90e36160838c87630b0460443af858231321d6c2c1188d0eae1608bd0872f0b045734393858230021c8c2c118950e3e160896087170b044ef4383858227e21c0c2c113490dd61608c4e869f0b045e9434b858231421a0c2c115010cf61608ae886530b0460143218582315a186c2c118090bb61608a7e85d70b0453342b985822a1a150c2c1128d090e160894284430b045f9420b85823082100c2c114e107fe160894483db0b045db41dd8582295a0e9c2c10ee1069e160897083270b04576417985822b3a089c2c115b103ae1608aee81c30b0456240cd85822f6204ec2c1185102461608c2680d30bdc03484d5004e51aa034c02709aa007c17b868b00ae07540348b0107e61554760955c80d3015c34582f7045601a407082de80d3007c01382f700ae075434584d50456011c20c802101da0332013c4d5004e15b434180690d921adc5948758804f0b0426a80690d921664296802708021222034c0690121025e25e809c81230bdc905406981221b4403486b901d615e42bd80970bde0abc089817909aa0fe49db80d3003e3f9c3e1825d05820eac1cf930f03d905e616083f909aa087430a87210026228400a838b047e1062089c09709aa024436880690bde0abc075844f0af615e410e86b90812044c26a80131142005420c823f030100561609439002a092ca98832d1faa4e6c64a411382f208fc089801d04c64c5489d417985822f04176831d06425494089c02b00ca2b1a075c2c10da201a410e86b90122135434184a3094e14ec2af8409022615f437c830517820e0411f801301d60ce40ae84188227135434186d100d2087435c84a70812128c29c853b0122025c009818101d60cb419d86fa81d722840b193c2812f1b441c0806985821ae426a8069094615cc2b680910da2234c08980eb01460ac400f8097081205e42cd812103ba177ca63860305420bcc0d38221039218440c941a78af615e41008243061905e604886d111a6044c04b84090d7203ac051801f0a9e180c0bc80ed1ea505e616085570f0e06041a5908f0721025e35c84d500d2128c2bd85730ada024436888d3022603ac158855f012e16540f28012812f0b04051801f0b3604840ee85df298e025c29f8201044207240ca834126864b5c1504097858216f4ab186f705da2f02034c2c101221b44469811301d6157c26a801f0a5a0fe420480690ae2166c09081dd03fe088404b818080d312741fc85390a5a0b049db80d309aa007c009806909b205ec12c83291841044e116819281d7234c26a8091276e1ae436884a9094e215c1fd83f90ada15e42bd844f01d608b4901884d11f503ae16084090a7214ec46982b10abe17541de86d1003e03ac06183970436044c0bc84c322ca0ae45e0417982f20d3c32b838e82f31c2c19e817902b9044e16082fd00260ae4089817081d70b04204853b0a5a234c00f94c71ea603ac1054193909a004a075c2c10a7614b436881d3012e1c2c5e0863f0715025e2968539084a01a4009409189aa007c048803d012e1b4435c80eb2542177c24d8ac681d7047c0968856812f0dd4048c4d5003e03ac2ea855f012221c47008193012e13542ab8dd30b32071c0df856d0542) (q (ReplayFast.packedGroup 6 0x80403d809d0b06100c08980d702320d1422380870a92155c0554119840207ac04340d78402160c201811302d60884043807b013a048c1a280d7097205f43d987b71f221e4c1008583010e04cc08c9417093e0d4a08cc1ef052604620b5c201010e160c201811300f60274091834501ae155c7ba81ff032a12e434c801305d2186c0b58e03193e48b499482ab1c0a1d34704416b8e3e065425c816b26aa31d46ee8d0282d712e41f783f507ee1dfc07e86710896028c8ab84850e7a144a091c0990d2a1e9a03dc201010e1d4403d82210e2e048c0b5801f0b06109c014840302260f8c0fc834501321e9c7d2867101aa1d5c1cd81fa82d7080403d82210416048c153816b087e00a41fe83450602044c108819103fe155c214819706970044045816f02650c061008087031a46ca153c201010e12fc2598029004e0d120b5c07b0ea205ac1f182a703a63c92153c201022601ec1108087004e1cdc883834482d7080404dc2110136100a091c20102460d141f8807b04421d44043816b0052007c10582a702260f8c40642a78402021c00f820b01720844099834900262e7c1a9416b840208842ab808718ba044c108845e8247048c03d82210fa2044a091c0fb2a4e080203dc07b003e009c39b820b068a05ac1a984f30602080404381130582048a0b5c20103fe021c060816b022501ee03d8132827b01d426082a7000901ee100834b04220b0408980290026186c03d813d070d01ee01482010026186c1a582110582044c0df807b070f08041a9854500521d442ab808703a60f242669513068a1954959820a80f700a43a882010aae021c2c082e305de074c2668599068a132403d434b840200a42ab8133210a1ddc1a9815f243d0c0610081ff09ba04ca123c099090e12a20e6c48909220d143fc820a81bf037c0728386836f089c0438201042a03a40a08149018e12b422481cd041504f62a98300810f004c10d8557010e07fc09e8449036e0bdc0428149014604cc06180e526fa00aa0dbc66f0aae00a430d81330e56088438a837b06a60f241488fcb02be0f148588436827b086c0da820b010e06dc152813c836f086c0da820b010e19bc09e82f7004e02141a280b714d60d4a0dac21b092217ca09ec0290976155ca7681330e5608848c6887710261fdc08d8173269a0e04a1740878266086c0468557048e021c29d81bd036e17dc09e94b90cde06d42b6858306a612941058c7f068904f604381bd011a004c30f82a509121244014834504162e6c1c84087848e0234009861f0aae021c1a582a509121244098813d00520d1410583910b0230640d080ae872301bc1a9922b03de150a1a5d4b90cde374c2b6858306a6082c1f38c7f068a009c89081d2848f023403780d5025603b4a5c866f068a160c1a98493041506b617b8028834b026425441938892166a0abc0fb1715024606992fb086d00a6014809081e30fd41dd4029805203c484d81e11ee2055a078c15701e200a484481a5076a091c828811a81ff02642524029878e00a432d809080530e440c980ff01e206340ab81db012200a43da88431fbe06b401281a5007252e2014c1570326472c0fa834b01aa00a21c8c19301fe03c40c6815703b602443a08391239607d41a580d50d2a504c29c84ab0af60a641cf439181fe03c420087b510863f7c0d68391004a06941a58b1b07fa1cbc0094401878e10042c180ff01e21c5424a87b510863f7c48581ad023606940258013231a127e1e982e2892b064c0ed80ff01e206340ab91cb03ea562c1a5440181fe10021c8c193078e0e4414080c109e6046a07fc1570e3e024407f9413069503fe0ab8091292e19c40c983c701fe06940c18395093e0e4422184b303b6125224fc40b078e03fc2c184270296166a07fc15701221b34012409381fe024a24ec0ff17c9023e07f808e81fb03fc07e407d81fe01f20a5c0ff0ab902160a580848287050c0424147828e02120a4c1490109121e243808481130224042425784ae0212041c083010902360468084818f031c0424227844e021224dc4e50109124627180848913135c04241218242021209cc13901090a962768084825704ac042413d827a0212098c131010903b6076808481d303a40424215842a021208fc11f010903960728084817b02f404240c381860212096c12d0109021e043808481bf037c0424127824e0212030c06105490ffe2f4943881270ffc04943eb87fe0faa1f3c3ff07cd10f61ff862e81a710f40694435886a034a21bc43701a50f6e1ed80d287a70f4c069448789a6034a044c08901a5107620e80d28837106c06944838c46034a1ecc3d901a50f761ee80d288ff189406944238846034a219c43301a510ae21580d2886310c4069442f885e034a041c08301a5022e04580d287ef0fdc06943f587ea034a236c2f70b9106ae2a381aa88cb0bdc38c440580da101222fc4b50f7d0e8614c83a088af52b436a81e488ab15e42bd8988888b0e94070443b888a0eaa1c0c43b0701114607582b906fe40ca224c0d309d20212222c6cd041510fe27380d2835b10e46e08d61035910ee2c08b1b009510e60d19173041d103e207811a884f136c0694145828a02121ddc71d0a7d043e6a483bb021e36c2212c4b9097e0eb2127c439049d0926338824888330b1c5cc4417830642a400941eb81ae) (ReplayFast.packedGroup 6 0x7541b48367017a0456122800e822722240798e93022600a207fc0410c1e22240798e93005203fc089c12b0262126c6fa8dbb25c204ec74040ff8c1e03cc2de85b100be333c0478093085e09440ca818f2732189c0ea80a305c103ee73b82871d2103ce1d480f281eb1b2c31440f38dbe00a2078c399001d036e16282530bc6359a06cc36506ba0d8c63a862b0aee0e7400740c98052187421e807d1aa1027621f83d08137109c1e8407b8816109c2cd4063888e03fa007c0d90192018c04e8713001e026c03d80db01e20d1404c80f301ea044c20a90fe81eb055c07d93ce81e70b1c03d40f18026018c00786990192102c06d80bf013a1c4c03d854d01360dfc30d90ff02262d3410a40db80c60274064844907fa0d14007842703d2082a06cc221001e026c03d84152259032606c80c900c60274007807b0d32074c438921d06a50326007861900c602742488489041603241a240d9801e018c04e8713083201ea055c4230a7d026e04d80ab0225026e031809d0e26003c04d8353082e01ea055c06f015601ec04d835302ca003c0db8012817f074c2d040af8816064a04dc00f0d32018c03d809b0416029424881d310e102ae052807a8137003c34c8063013a01ec3fc81d3068a21c40e6807307f9003e03d800f0136029603880128137029404d802900c60274099809505ee003c0138345003e082c06081130172153c2c084b30e6e01ec002887b01560f147c38811102a206c4cb8c070f2e19c4110811501aa3d9432c40ab8136153c2c08029004e0d1400f820b001e12cc0528133012a001443d82f70182044c0ff807b1eb645946f186fd0e061c1488c83090442077c39080be814b00a404d8871087e062403d400f801e026e03d835302ca018c04e82c72449003e0148063013a007c10582a505ee009c1a284430e6e1624150824300f616042a7866f042a044c1608fd702660884009850d06fe014404387b5113215a4866913101aa036406d8671091e1964680816d05e2003c65940878a9a210c7ef91e11ac242f2031c063010e026c0148769054a21c204dc0870a9e160403d80a5013605441e9409b814a07fc043809b0a9e16047ad8133136a1c0c2a040a58136021c05288710eba1d6c0ff8695068a1a3433880ab0d32018c03d820b271619542588227015e19942a081330e06534c10f948104420cbc1be8f10815f153c2c0820507b20d1c9a68f5b025a03d2052c09b0d2a0d143388063089212449c5820a813702ac0528597010e160434c809b0a9e018c07980af0416195407884b1068a03b412340f183fe01ec0d18f41246e4f94a0585cb04420bec1be8f12815f03cc05580a50b2e018c10a808703fe03c409940a5810e026c031807b10e24db42248489044211341a2409b80c6021c2a7858100f6029404d8870814b018c055821500f61a64043854f0b0207fc2cb813301e603c41058655044e04641d482051fca0d8419182270752081434c8fe506c2014427b81a30c160fd41dd801306fe3c6c0d082fb06be02bc05e80a482331a640ff807b034648dc9f2940b0b96088417d837d0026260430d8ee90d4a3c3a078c54f0b0213dc1e989b5269a3d6c06f8703044e031c34e8921028a077c8ab840701e103ce03d8189010d02ae043854f0b02018c03d866f01370544224408780c6026c10a80870052007c0138769054a082c1a28e8f0b4212bc205408780c6026c10a807b0346083c0438079041653b4205859b0dfe02ac83b837d044102ae03d81a3041e021c031809b042a01e410594ed0caa102c2cd90770442370405588770ab64daa04dc07b0346083c08986ff013502ae37f84f30e2a370488c88cb10ea01bc7d583c504260fbc21b409b80f60b1c819408780c6112424894ed0415018e03d81a300c6083c41b88350f0205fc0094063810e018c1a2807b0b02153c04d8769005204cc05581e7078a13dc031834503fe01ec1e983d904163e1c40a8c070442067438f821f0b960fd429f40ab810e01ec099854f0b024d347ad916502be19a437e86bb229e0882028d26b02ea21ec94d83db00a1026e2a7858103fe021c03182bf10e2081491b823d026626d4382849d07b24da2043c07b0346044c0a5809b2556044c043809b80f6068c10783c9242d021e3b4802900f6068c0a581130b02153c337815100f60ff42138345107e082a03dc201013600a4013834500f602743b481ff010e523c34482f721c208841308113042e10fc11186e30906102204dc201010e02ac10581190caa03cc1a2809b02aa044a079c2010156082c03d809d023219541538699010e10540798221024602e41c0915d00c61ecc08982c1031a07ac0fa809910b503ce03d809d082a02ac1058fd30e3e08040ca82a703fe155c2ba823318ea0fbc04c85af12fe03cc1a94119840202ac105807b013a07fc08c834507fa1054a76835302d607ac1108195275e07c48ab41eb8caa08042a482a70d32021c38a80b90702457487b416b82320d14091c07b0d2a027208cc201010e046408980ab041619540aa4119840202ac03d809d03fe155c0c8821102320824214834a8233080434c808700c61272055c2010156109c26483450232044c06bc211060502ae100807b013a160c34c84030226035c2a4861902320d1422380ab04421c540c682c107021ca43bd91208157)))) (q (q (ReplayFast.packedGroup 6 0x5472182791c5d005613682671c6500060228001004200546618cc704da3322010c001000e0ab40208433087a006436a810300b6155c3b64019808a22ca00ac007008217a40108047002a06540294015800e0ab4020954d000217a40108047002a006408194330daa22d2023c0070eda017402940218002001caa682ad0082383c2f4822f008a10ac218810300b6006400a808f008e054c91693ab0d320154010835480ab397473b8e711b66117483887ba808f001caa6800100820ab4218810300320054707822f00aa06640234055800e553400a85e9008a48b4023802180421012023c3551c2a07bc6d9401582d2063c0e84001800e553402082ad0bd20ffc02380010226015421184310206016c00c80ad03ee0bec00a808d0af62e5c07e4055808201540de805d0ed901562f48053a45a11d2000ccc700023242023c041000e54c4707804728661b5474e804f8e9a3a8a023c0072a9a0e1419683ff00820ab4081805b00321db40cc815d08664e02022c0070c1601142f48047263e010402f954d009e03fc1c280f1181e11d404782ad05a6095c0a3404f800e01140238053009e03c2029d54d0c16010498f822d055a383c14d83570809013eaa6860b263e17a41168313062211b43144047808e01140298141055a03fc0784047808a014c0a082ad01e20114029814111a6011c0278499195e0a1414f8e7680a7003c00380450bd2182c11682d3278603c4340831d0b26077c20483f2809f001c022860b00aa013c0a0805311a6399c003874d1cda39ac36a82aa809f001c02285e90c1608b403282d3278603c4007927f02f60c74187838900b240349e0804f066e095202ac045000e4c7c091954c808b001c1168045198e38cc02a8e5d04fe352498f805f0142038c15d80570bc600f420980d9022a02f404984330155036601e8195033e023c05e40a1808a001c71980551cba09fc6a480d91cc64c7c16982d51cd2040c15880a109e200a206cc60b17c6036202ac0fb000e182c07185e301e20bd41ae93c301ea014a022c0070c16011407185e3045a015406d805300ae077c15d803d00be4c7c078831f062600ac0d980bc81b7001c02280e30bc60aec305822d278603c402b835d06ce077c0b1831f0366030c0c54055800e011402a80e2808b001c30582d3008a050408180d981b610c2022c00705a6182c0228107263a0362083c04505a6028406cc45700a5028612d822d053a0b5405382d3007a19640cf80a0808b00a417480448143001c305822d01b21794126841308ea02841b740d985fa0d7417981c30eda0286219842301b1011606182d505320ac400382d3005202842f281070cb201145f1838b0d561a9474c4045800e0b4c029812f008a04ca097c42d083e0362083c00705a6182c98e8053087a1122050d015000d014e0838148800f0284003802581f6038a003c007014204bc99d81e500a603ec15d802504fa38c466084211c721ab401485d3254237ac1128e3f0c1e0bd40784025814207940298007025e4cec15d8ccf08423a1c11680f105ea183c00782e11d2608d43528315004904be13882651c750286050812f055e03c2097c0a1025e0ab4078412f81f6075208cc1ef1b5d02860038053065a03fc08c88dd008204bca0a80a0825f39441388e948143014c196800701420754097835d053206c2097d4b504e21d3472640a180a60cb40038047049616c4050812f023304641448cb6825f16d42d882a88233392c1378d508143001c02982f5036600940988b030d561ab4748400780a6399400382771c8609ac71988dd008239ac050832d282a073a050c0531cca001c13b8e4304d638cc46e8e6b01420abc029800704ee3994721826b1c6623740eb40a19cb639540e788d30bde36c4a1c809f025e384a003c053000e028407fc35d065a053a079c74d067639aa003c0071cca014c0f280f31c2638cc01b805f198e4c7499685bd1cd2028407f832b02b20944089c1cb05f503fe71982991caa40e411d904c800f014c00381e503860bec0798052800f001c079c35d01430af40074007a87216c419c900d000e4c741c68be1038a0d62029d5290226014c7328e5d0516352402080ff01e6234ca0a8db1055e07bc08c8e1280a70284a948053050e0a146a88041282a234c6dd82af03de386408cc33301e1014ea9480a111a6044c73a8db306f203fc15780530c360bc2029ce5700a61f82089c1130ed639d41388e44822739941478e5c81ff54a402f8041011e024c07d80ff01420ba401480410ba650540b880f109320ccc69981d10eee1b3c29d818f263a10d42de83e50aa20caa07fd529008203ec72e80f109321c9a07dc299001d03cea9480a11cca39741458d49008209d4721805f01f622240508e651cba0a2c6a482751c86017ca94804101f603cc014861f04ad03ee08c932c814354a407d80ff050e09c435483791c8a044c09d82d905aa37c40508e56827700a40798e79025604c424d8df11b664b8409d8e70822754a407f828706f201041388e4500be3324036808f012605c408985b10b7a09440ca818f0c4e075411a85be822703ec07f82872a520de41388e4500be0104047809302e2098c0ca81d11d520a7a07fc0fb2a5239d4142826d1aa2392c02f80ff04c6044c174802502470e9400741138082044c08cc2d501e2) (ReplayFast.packedGroup 6 0x34a019c123003e0bdc0118033007608fc040403b803e0bdc0118033007a010c80980410075010e2d885b50161010600f82f700460afc01a403d803e0bdc0118033260203bc14d85d1024a404c01a803b887e0d1a01ac01f01960a32011c023002e4c0410e40338c2e083c00f8123006600d4146948321d60afc39e8241067d00d630b809d0ade0d5435787a9040100ce2f287070de21abc007402f805210f409e402d8592033a010c013044e000200cc00f074a0baa00ac01f075900360a5840b230a034a001c00d000639ca006c0210f7a3f8c009800101f6005471c8e5904ce39241678e8b059a2e546f9400380421f148388013000600a400a8e39003239fc2f0803b0c363a1c21e83cf001a1bfc746400d802a38e401080030f7a3f8c07d8e59199a1c340068e6e8043005471c8019035e39fa001c0151c72006473f85e101f6396434c82f70002398c0718e8f0d72000c7454019802a03ec016802f004200f400c402181c611ec15d4019802a00b471c80330fb23eec00c82b71d120c2c3a68e171d1a142c4864019805a005471c8db903de004c70b80431a9e00640108df2806700bc07d8e59006611ec4238db8806700d4744402f805a005471c92cd1a9e00bc0198e890bb611f43de8fe3006b03ec4228e58806700b49668d4f01f6005471c8e59000e0adc6dc80191be60b34724835105a23a2a016c007002a38e474385d701f6396417b802d019e36e42f6809f006600d423e87bd1fc60a5c3198664806b00b400a80fb019e3a1c17b80290c3211dc03d402d9d0e0bdc0148619005a11e403d402d856e3a2401680490cde404a016c5f10059005600380fb1cb20acc15a8db91d1200d400a8e8700821a641418e7f087a0bfa020c0151d0e001c014803d8dae3a3a00ac00700260ad474482b31b7203ec72c80151cfe0bfc30e8772802b001c00982b51d12010473982751c920b3c00a8e8a806b001c1598db91a9e00646f980351ce6001c1668e4904e6004a01ac007056636e4020803507fe00f2020c007056636e42fa9439007b07bc70b40359d0e353c1278e7e805b1d34746402184d20b34724401981aa04040a140158d3606b2005c1dd20660382003c0130003001c00a800b00320004010802d0b2603cc733402d80420054003800b00320ffc70988d32b0100860038015001600641ff804504de38440108e4d11a60462010c045000e005400580190002193c2c9833b0e9a394200cc015008a006413782851c89006600a80451c8609cc72e4015800200540718021003200a4003802d060e50cc1c584f11cd21aac74c402d800200540718021003200a40038bf928660daa00ac019000e10f401680190052005417480bd004200f402280070106510c3a9802905d204c42f192b70c5201040234015805a234c00a8021007a001c2f18019198e3974a198e63006a10cc3148607245a010443981bd011d010604680830866170491680d905f500d601680070bc6008400c8029000201142608d67023e1f3a016c00700420064016843d000239546d8809f000e0aec21584311cc2398c22d8035260a4adc7344035806a1f6440083cd0bba07bc7358ea91c2500b6003802d256e011400c802905d20104023c04704da393c3528e48808f24c473c404180420004022812b05bd00b6003802100020aecaa6832d01e100860228007004235246a3826d1a960ffc6a0802d11a607bc697402d9a92011400c8029000e00842f48d530d3e40246aa4019808a001c0168019004235246a3804104da234c3eb8d4b1aa60cec3a68d568033006400380010d7a011416e4019808a18f402388d3000e00641ff87a0808f3a7400c88dd009d00b600080070d7e1b2c36a81d517be3562000c045000e000401082ad028200b46a482af1aa6010416b8d550d3e00a436a8d58808334bc6a480850222353a016c001000e011401082ad028200b47218daf021a0abc0428e4d05ae393c34f80290daa394a016c27304de39740008007008a0084156802d095a0abc7338e6d0daa07cc3a68beb1df100b6087808480431bbc005c00b04d209bc719400b808a4b047214001808a001c0008015004214b4219800b1c8a072c21e807d0c7a011400382290d921af472482c51c9a393c54680c71bda12a4966848f1c8e11641d6400b800e0084219852d0002014c0e5843d00fa002c132804104521b2435e82c51c7a029c54680c700ae12a4059400b800e10f4022800b0c79008600080070042011c029822900aa38cc731800b087a10ac730803b0bc206bc3e29071079a0dcc22d82b11b61002e0038e3304521a6436486bd058a399c73486350016114c96683728017001c016800b0076384c73081c3259a10ac03e80c680ab001c0238001004208a41328e3900aa00a436480590589015e71f8e39259a4a8471b8deb094e116402b40598d7a38fc3648e3d1c721da43378219004e4b4c71b92a108b237ac02bc48f0759015635286ab1c7e4adc71e4053802a42ec71a404780020106022863c806f029c98040218002011431e8045000e00841148e488043001c0228e4300421b2495b80290d4a393a010c007000200540228e451c5e330c721822f058a0c9c72680a70d5600a435e8e4f0c6a008417d819f245a55ac2308e468043330c0e181bd1c2248b401b956b005a11647234015808a)) (q (ReplayFast.packedGroup 6 0xa402280370e6e0bdc00e84430b02102c0208775102a2234233874f016e1bf40a280df1f65011601b803100521cdc00b802505ee006400e840b0b020144015848b0042049c0968083043a004c1bf800f08aa0e24020888d0e9e1bf4a8283b28083005c01280190b02102c6038087006500f6019800e806f009400b83d90c9e005c012803100521c4c39b80190a9a0bdc2c084f7005600740108011006e19c417c86170906004c1bf873110ea21dc4218c5b1026003c009837f00da110c2c3848b043619f418280b7024202f4033846303b2123c2b490cd1936111417d4037802e009400c8581081644c444c8c07001e00cc1638086806700441d281788063005c2248699004a21c40218020804b008410d820f0056004437f8025072e0bb424b801a804b00cc010821b041e00740088019106e20d43c0800f08720e941d8817903b6009200cc0330042086c00886410572076c7eb8018804b13cc41b873718f1005e0098021002e00c401286c9005e0a94438802b0042086c008803c804b00c41528227002600ac00e80210436004401b85950b1e1da401e861f0a1a0bb42578025001d00de010821b054a00ac00888710dc61a2401e4031802600ac00e8021043600a4106861d087a048c1aa82fb1e1e165c78c402585320e941fd83551e1d005e11380130056007424580210436009401b8029018a005a012c2270082004c0158021043600442ca858f005e00c401e870507d2378c0124043805e074a018c0210b2e163c2ca82270056004c00e821b002200c200bc01705d90106061813680630fc42c385490c3e00f4018850d26d2190417683c507d2076c22184af082214441028d1d29ae201a01ec61f041e01a437f8450806f089c15286e50da600941208474805700cc00e803707e2007c01484b5018e160c248800f044e0a6431c868f0026187401583eb007a21c2015c0c70532075432782bb0d1e1a7410e8921090209ec020844108960e8483983150ce200ac12f80e505bd00f600f81d2806f160c04d800f003e008401c81d2803b008410d801d068200dc068803d057213cc0768489002219042a2800f074a0f043b282490fbd00f6013802901da12248908695088e091ca7682ec806f008401780210436007401e8340803b00cc00e8037007b1224438802703a500de0198011067a0ee41ef807f006e003a00ec0330022007419e837507be003c90d8037874a0ca200ec0110912009c0768029002600741138145016e031c061803500ee001425d8037072e03741d283f90d85007607680270912008409c812d003a102c0448063034a0264349803d086a460c8e082c4807b410419282c4803b008409c812d043a03b4244821b007a1db400e80f9158e15e42bd86450d26003c020c21d0c720e8418b81de807b08fc01dc0fb057500de25d820a806b102c04c809080670084017c039001d006e0918392802f004c01486550682147c14a82b90ce214a410040118022005c10a925d001d005e0748011802e00ec01a83af0e6e003c00d840b002e00bc01d80dd0b02014400882ed006a0ebc0918393071e00cc0f086af05320af42bc8315002600dc64980bb05d201c421283ad016a519405b860d113500ee0198035005e006c205801700221a6409184bf0172195400781e10076160402888ef007a1abc3a182bd28360d5478e403d8b0213dc05c934d29020f140e986fd08d2379440b9301111e52fc054403b8caa0c3419086af0e2e1cdc2bc91b9006e0dd2017c011002e00bc176812320a20e4a017c00f006600bc0b286af0e6a19543a4402f8172006c00b801100661a6409182eb005e0ae438b800f0d5e0b6c39a857923720d0401bc3fd030900be00886a10401006e00880330d32004c03e861d00ea00bc0644017802e004401d820f09ee153c1f080370dfa52040b6800f03c203dc3ba80bb08de15e400d82a30a7614f40b382c2806f004401d820f00661a6401b800f0a9e0f8407b874103a63dd414c867f057a11c42398a95019d00ee27f86ff006e003c3ba81e10c021abc14c82bd0e860c1418a86030a1e1a1a01bc033006e18642608699087a3cf201bc583013600cc34c81d3006b1a8400740178b0601ec0088033024601e42648017068247a419440178066005c09180110b0601ec260869903a6103c1de86192556167437f8f2f0a620a4443a8165237e0ae200bcf6f001d004606b8191042210a40198699002216e400b822b045e171c98082368023064410884290aae00d40cb8011011605ba01ac21100661a646e3857108060f2c24e4033806642240074033805200cc01a948126d205b40ba801f0b02153c17b8023006e0fa421f800f00c211ac182853b0336120c04780d2806f48dc2fa80e3006e0b1201ac01f004e1bf417b8023006a0bb41a084b30172110c01e87e3007500f60138341003e0bb422182f70dfa1da401dc03d057100d617b86fd003e009c091803506520e4c25980b9088600ec3b483b1007b003c39b803d0c9e194201ec7a30e9d00ee2c0854f02a2027201ac0a5223100ce007803305ee0a6432d812500820272019c2f7001e00cc14c81248067003c019801f05ee008c09182f70d5e0a643a1846526420bec3838b0b011d00ce00f82f70046009c0198769001e078414c845524fe323409283a7006a0fd439d840b087e) (q (ReplayFast.packedGroup 6 0x861bb80030032005c1c28013004210fc0128769000206ec0e3858f005600b40d091651f52106c4a8402d877a009c00b8011005a00d43e88321075e00c41ef4035861a0e4c194803189e60a02016c027178a0e5c19e80eb1216161c39b810b10ed00ae29c8385081607040e3843701a64aa40ad91832ac5009600c801700060e14010843f0026008c20588710b42071c012847f02c2005c00c8003070a00842058013087e21c42d081c7004a11fc241809d0ade008c015823f23060cb4a9883a30df610243af402b8032102c00183850026005c010843f10e216840e38025013a15ac07382e5255255ba012c34701a6460c4a8402180260ddc014838105d2186c28c800f10fa21a401081d31e0a3bfc68481f3121a4aa415592ab07ea0722010c01305d2008421286950a51008635986710a51000e016802500060f140108017002200ac05c8031178a0cf40fe8545096641e2016c01f0032160c04d804300f5009600c8039000600848c1801901320ff4013840b004a00d4069804907ba01340169009034900b6013801700220b4416484a3019e15b42b9859b029618a41039342804b460c1f28025254200b2012c09907fa102c25281a50ada113c165859b113e033a001c0190816000c01282f7006e0ff404c8437086a00e4176838f011600f425283b70ada52e40df803a807b0b442e784a309fa063c0b4856d245a52e401dc1c7035100e604c83fd00c60b443d34037804a00ac2c18019013601ec17b804280570bdc01480210006005c00880dd05da0e5c1d681db099a004c1d7802b10ea539c21d83928057005c008839718b605f400d402585ce004401282f7002600ac19e8443002e00a425f80b908a6004412c920f10262194a0f402b804a0bdc173801908160ff404c8437086a01bc30b8017005212fc05c84530022096435a886510da204c3ca920f2776045a012c2e7004a00642058017005600c401383fd013200a421b8435097e01bc0dc92b50f2e21bc01380170c2e00a425f809907fa114c17386b50d66193c33881a509464a8416485731946033a018c2e7002e08e405c8021006100ae1738017047202e40108019005600c61ba82f70052004c25f861b0dfe19548ae8890804b006400180170022052c320823900560d02010c0190006005c008858100420b8c0a586410cde0c6417b82db07fa0bb40aa834080430064001801700220f4c010814b0c820bb433780c107fa0d02010c01907b20f4c1e282e7002e056c0b98c0d05ee00a4009861b0042003c0088397071e0e941c987d1075e0af448a80390661008605c84bf0caa4eb42344019802e00842c0854f0022004c00c800102960b8c0b982ef004a0fa411f926b0075006600b801300420044018817302960062018c2f70026008430f8549269a0f14a4086fd002e00a4260823123463ebc44c8867111a21f4404918d23a61ca4338800f0e220e947e083b0804b004c30f801f005210f426082e91de611cc7104021802e00440108bc5004a009c00f833d072e02e40a68542804b004c014801705d2187403a84c1002200845e294ed22161bfc1cb8867223e1ad41e2864f001e43e401982030679008600b801300ea0084014811b004a1304174910b0f220472010c0130c3e005c03a801f005e1bfc4f28021042e006a017c01f004e03745ce8374804b046c37f80290c3213040ed9417052220ac41888350a4e148c62d8faf0f5e07d46a18c70803b1c4c394800f10ea0e9489b8392803301d406482f7000100568da83c28007005c00881a30296005400e8097097a000c039802f0032009c0128374805f114c00b801109162e7424e8bc5004b0254955401d802a007421f80290816005c012883f007a1c541be8443002e20fc05c8011214e483c5e28177180e2052012c0170022068c0a580150056009419e401d802e00440d1814b005602e4001801d0966076c19e402b804e0ff401484bf0005009600b8015017200440d1814b03b6007421f83fd0052048c1b88328803b068c33790d5041d005600b80110346052c00e840b06320e5c00a8025075a0ff404c859b22fe02fa012c0170022068c0a5801d06320e5c0c181db23961ed47ef813e802b060c0ed8319004e10fc00a866f0006472c0d580dc803b005c008801d23d200a400f8021072a0e5a00ec017007a0e5400e80290043009c00a401d802e01cc0d1801102961a6400cc0c90025005e01580190042086c1768011072e005c01285810816006c1b6802f075d006600b8449004a21c401880290ed200740d38581081600647d980df05ee003c14c835b00d500660128017089200c401482f710e21da400e81a7006e0f6400c80210dfa1c0c3628041066a0114364848303be003c3a29104808b069c17b844908160be420482af07ea034c037812722320b7c12e83b08083009438186fd002e1124018802905ee21c43b4801d034e00dc1ec801908160c240ef83f50906034c037911902460ec201bc58108164da46f187030e0a0c240ef83f5090610d200ec02500321c4c00e83c526d24d3437e815f00260dfc00794031f12061c019401d802e1124012803100521c4c39b80190a9a0bdc2c0840b003a161c01b93691bc645949a686fd02be003c009837f1dca3c34689906128061d542469175006500de00c82c7001e005c22480250062) (ReplayFast.packedGroup 5 0x1e0af4001801f005200049498005036a001c84480cd01c2076c7eb84cd03da0d3c18e831b0011001e000800504660a641cf81e3271a3f0433894130002000c00f9089036a00a4070834f13ae12e42064005800a000c00f8001000e08cc1df811b0d5e0f540054009807e144c00a40078006007c0148001000a09540ee921d019900160008133009604a2001c0030002012c0018001025204ca001c001000600a412a83ab0caa00140668001077e151420a9512800b000400183ab02660a6412a84f3005208cc2d483bf01c20af493f839f0a8a529c0ed81e3271a3f04a09868d069e0a0411380af026a086c05b83ed0705000e0c08001803200042c1807b003e010c04d400180060064012843f000a000400383af0ed24a62003c01100020e5c3e8801a8003000c0128019087e001400b8023004e001c0088001067a00242c082e302b63034438870506920f1436286fd0ed23e1c17c80eb102e193c39b888f0e9d002601280010056004a000c025003210fc00b80210026002401780190006008400380250026005c0008027087e0014011840b002213dc2c082e302b605cc60688710e0a1b14006876905f206e420e83df081214fc3e8872106510026060828109e600b2002c0250032120c30b80030042004c21f801700460014004802d0a8a1bfc017801d075e1da41a18222805f005c01280270032008421f8013005a13cc140800f29060e941ef87d1006900b6013837501ba00bc259828104720a1468a4009804a006423f84830006001c21f80170046102c27b858100a20b8c0ad817310e24b3420481df080a1b140048769053a4c0405187232ade0b7a002c0250032120c0018021000e10fc01380170046102c0088397067a12cc0168bc502ee0144171815b02e64b3420484050012001498080a307ae0422016c025002613fc015c00f290600cc1d2837b005900960148021002e000c00c801300020ba401285970c3600ac77f801308620c943c1402b8052000c0098001004a165c256801705d2008400c802b0862182c0828eee8057004c01480030002009430d85972182005a012c0190056026400380030026000401281b9037e00842058031035218144a5922c8063005c014800300260ba4000861b00863bfa015c0070006004c0008025037206fc014801705d2008400c840b084a340c30d8ef3245a06a2012c029002e004c17480210006009421280051dce0a2c1a6827f1de6182c1928eb0804b0064205809901a610dc2f386290032102c04c80d30026000c0008605094615b40218598800f000c00b8011000d0086001801700220084003c14b000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36166 : (runProg 6 (evenMask 217) (s36166,get4 s36166 0) p36166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h112 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z755,(R Z4867 u32 32),Z755,Z755⟩,⟨Z1838,(R Z5664 u32 32),Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z7136 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z172,Z3864,Z172,Z172⟩,⟨Z1004,(R Z5014 u32 32),Z1004,Z1004⟩,⟨Z1991,Z5978,Z1991,Z1991⟩,⟨Z2818,(R Z7378 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z354,(R (R Z4274 u32 32) u84 84),Z354,Z354⟩,⟨Z1242,(R (R (R Z5316 u22 22) u29 29) u84 84),Z1242,Z1242⟩,⟨Z2175,Z6469,Z2175,Z2175⟩,⟨(R u62 Z2963 62),Z7682,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R (R Z1434 u26 26) u32 32),(R (R Z5456 u22 22) u29 29),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6843,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z824 u78 78),Z4925,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1870,(R (R Z5709 u29 29) u32 32),Z1870,Z1870⟩,⟨Z2651,Z7233,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1077,(R (R Z5197 u29 29) u84 84),Z1077,Z1077⟩,⟨Z2041,(R Z6170 u16 16),Z2041,Z2041⟩,⟨Z2846,(R (R Z7396 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨Z381,(R (R Z4432 u26 26) u32 32),Z381,Z381⟩,⟨Z1299,(R (R Z5352 u29 29) u84 84),Z1299,Z1299⟩,⟨(R u43 Z2218 43),Z6662,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),(R Z7798 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,Z4772,Z559,Z559⟩,⟨(R Z1517 u94 94),(R Z5481 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R Z2486 u111 111) 112),(R Z6877 u64 64),(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R Z4954 u22 22),Z927,Z927⟩,⟨Z1890,(R Z5755 u32 32),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,(R Z4072 u26 26),Z283,Z283⟩,⟨(R Z1145 u94 94),(R Z5221 u22 22),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2068,(R Z6234 u16 16),Z2068,Z2068⟩,⟨Z2873,Z7474,Z2873,Z2873⟩⟩,⟨⟨Z400,Z4512,Z400,Z400⟩,⟨(R Z1354 u94 94),(R (R Z5376 u32 32) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2242,(R Z6748 u16 16),Z2242,Z2242⟩,⟨(R u109 Z3147 109),Z7837,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z603,(R (R Z4802 u22 22) u29 29),Z603,Z603⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5598 u26 26) u29 29) u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6930 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,(R Z4987 u26 26),Z982,Z982⟩,⟨(R Z1964 u46 46),Z5796,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2776,(R Z7336 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z330,(R Z4212 u29 29),Z330,Z330⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5264 u29 29),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u112 Z2089 112),Z6382,(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2890,Z7641,Z2890,Z2890⟩⟩,⟨⟨(R u14 Z460 14),(R Z4558 u32 32),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1390,(R (R Z5434 u22 22) u26 26),Z1390,Z1390⟩,⟨(R u45 Z2308 45),Z6787,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3260 u95 95) u111 111)⟩,⟨⟨(R u109 Z660 109),Z4840,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R Z5624 u26 26),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z7027,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z775 u95 95) u111 111),Z4872,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1849,(R Z5671 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7161,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3874,Z180,Z180⟩,⟨Z1008,Z5023,Z1008,Z1008⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨(R u87 Z2822 87),(R Z7384 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z360,(R (R Z4328 u22 22) u29 29),Z360,Z360⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5320 u22 22) u84 84),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2179,(R Z6490 u64 64),Z2179,Z2179⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7742 u95 95),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4692,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1451,(R (R Z5463 u22 22) u29 29),Z1451,Z1451⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6856 u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4929,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R (R Z5716 u29 29) u32 32),Z1877,Z1877⟩,⟨(R (R Z2676 u84 84) u124 124),Z7285,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3992 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,(R Z5202 u84 84),Z1124,Z1124⟩,⟨(R Z2047 u111 111),Z6186,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2853,Z7405,Z2853,Z2853⟩⟩,⟨⟨Z385,(R Z4448 u26 26),Z385,Z385⟩,⟨Z1305,(R Z5359 u84 84),Z1305,Z1305⟩,⟨(R u43 Z2225 43),Z6682,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7815 u95 95),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4780,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1669,(R Z5488 u22 22),Z1669,Z1669⟩,⟨(R u49 Z2495 49),Z6891,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),(R Z4958 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1924 109),(R Z5762 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),(R Z7314 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z292,(R Z4084 u32 32),Z292,Z292⟩,⟨(R u87 Z1177 87),(R Z5243 u26 26),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u112 Z2077 112),(R Z6254 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2877,Z7502,Z2877,Z2877⟩⟩,⟨⟨Z404,(R (R Z4516 u29 29) u32 32),Z404,Z404⟩,⟨(R Z1358 u94 94),(R Z5384 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6767 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u62 (R u30 Z3165 30) 62),Z7844,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨Z610,(R Z4806 u22 22),Z610,Z610⟩,⟨Z1743,(R (R Z5602 u26 26) u29 29),Z1743,Z1743⟩,⟨(R u113 Z2518 113),Z6978,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z4995,Z992,Z992⟩,⟨(R Z1969 u46 46),Z5817,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2783,(R Z7340 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z334 87),Z4224,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1220,(R Z5270 u32 32),Z1220,Z1220⟩,⟨(R u112 Z2093 112),Z6406,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u49 Z2902 49),Z7647,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,(R Z4566 u32 32),Z488,Z488⟩,⟨Z1401,(R (R Z5439 u22 22) u26 26),Z1401,Z1401⟩,⟨(R (R u45 Z2312 45) u46 46),Z6796,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u14 Z676 14),Z4848,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1780,(R Z5632 u26 26),Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z7036 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 Z810 112),Z4883,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1858,Z5683,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7174 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,Z3878,Z189,Z189⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5036,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2017,(R Z6038 u16 16),Z2017,Z2017⟩,⟨(R u87 Z2831 87),(R Z7388 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z369,(R Z4344 u22 22),Z369,Z369⟩,⟨Z1283,(R (R Z5340 u26 26) u84 84),Z1283,Z1283⟩,⟨Z2204,Z6522,Z2204,Z2204⟩,⟨Z2999,Z7755,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),Z4739,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5467 u22 22) u32 32),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u112 Z2478 112),Z6863,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4937 u22 22) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,(R Z5732 u29 29),Z1882,Z1882⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7294 u16 16),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4012 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,(R Z5210 u22 22),Z1131,Z1131⟩,⟨Z2052,Z6206,Z2052,Z2052⟩,⟨(R Z2864 u64 64),Z7428,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z392,(R Z4474 u32 32),Z392,Z392⟩,⟨Z1337,(R (R Z5365 u29 29) u84 84),Z1337,Z1337⟩,⟨(R u107 Z2230 107),Z6721,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7826 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4788 u29 29) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5498 u22 22),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2506 113),(R Z6920 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R Z957 u23 23),(R Z4965 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1939,(R Z5770 u32 32),Z1939,Z1939⟩,⟨(R u62 Z2736 62),(R Z7318 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4100,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1184 87),Z5250,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2081,(R Z6285 u16 16),Z2081,Z2081⟩,⟨Z2881,Z7525,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z420 1),(R Z4530 u29 29),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1362,(R Z5396 u84 84),Z1362,Z1362⟩,⟨(R u107 Z2270 107),(R Z6774 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R Z7852 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z614,(R (R Z4827 u26 26) u29 29),Z614,Z614⟩,⟨Z1756,(R (R Z5609 u26 26) u32 32),Z1756,Z1756⟩,⟨Z2522,Z6997,Z2522,Z2522⟩,Z3506⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,⟨Z996,(R (R Z5002 u29 29) u32 32),Z996,Z996⟩,⟨Z1981,Z5839,Z1981,Z1981⟩,⟨Z2787,(R Z7355 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z341,Z4252,Z341,Z341⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),Z5279,(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨Z2102,Z6426,Z2102,Z2102⟩,⟨(R u113 Z2924 113),(R Z7665 u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z500,(R Z4586 u32 32),Z500,Z500⟩,⟨Z1410,(R Z5445 u22 22),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z4853 u29 29),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u43 Z1789 43),(R Z5649 u26 26),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z7058 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,Z4900,Z820,Z820⟩,⟨Z1863,Z5694,Z1863,Z1863⟩,⟨(R u60 Z2645 60),(R Z7183 u16 16),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z193 u84 84),Z3883,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1070 87),Z5053,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2022,Z6118,Z2022,Z2022⟩,⟨Z2840,(R Z7392 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z377 u16 16),(R Z4368 u22 22),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1290,(R (R Z5345 u26 26) u84 84),Z1290,Z1290⟩,⟨(R u43 Z2213 43),Z6554,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7762 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4750,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5474 u22 22),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u112 (R Z2482 u111 111) 112),Z6871,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u22 22),(R (R Z4942 u32 32) u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1886,(R Z5742 u29 29),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z7301 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4048,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1140,(R Z5214 u22 22),Z1140,Z1140⟩,⟨Z2059,Z6218,Z2059,Z2059⟩,⟨Z2868,Z7446,Z2868,Z2868⟩⟩,⟨⟨Z396,Z4488,Z396,Z396⟩,⟨Z1347,(R (R Z5372 u29 29) u84 84),Z1347,Z1347⟩,⟨(R u107 Z2238 107),(R Z6732 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3117 45),Z7833,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z596,(R Z4795 u84 84),Z596,Z596⟩,⟨(R Z1677 u94 94),(R Z5591 u26 26),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2510 113),(R Z6926 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z962 u23 23),(R Z4982 u26 26),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1955,(R Z5785 u32 32),Z1955,Z1955⟩,⟨Z2763,(R Z7326 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z315,(R Z4196 u22 22),Z315,Z315⟩,⟨(R u87 Z1193 87),(R (R Z5258 u29 29) u32 32),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2085,Z6350,Z2085,Z2085⟩,⟨Z2885,Z7568,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z446 65),(R Z4553 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z5414 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2277 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3237⟩,⟨⟨Z618,(R Z4834 u26 26),Z618,Z618⟩,⟨Z1771,(R (R Z5616 u26 26) u32 32),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7023,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨Z1000,(R Z5008 u29 29),Z1000,Z1000⟩,⟨Z1987,Z5903,Z1987,Z1987⟩,⟨(R Z2810 u23 23),(R Z7359 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4268 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1235 87),Z5302,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z7676,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4608,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1421,(R Z5450 u22 22),Z1421,Z1421⟩,⟨(R u109 Z2325 109),(R Z6828 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3324⟩,⟨⟨(R Z748 u16 16),(R Z4860 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5657 u29 29),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z772 u111 111),Z4868,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1840,(R Z5665 u32 32),Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z7158,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,⟨Z1005,(R Z5015 u32 32),Z1005,Z1005⟩,⟨Z1992,Z5986,Z1992,Z1992⟩,⟨Z2819,(R Z7379 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z356,(R (R Z4275 u32 32) u84 84),Z356,Z356⟩,⟨Z1243,(R (R (R Z5317 u22 22) u32 32) u84 84),Z1243,Z1243⟩,⟨(R Z2176 u46 46),Z6470,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2982,Z7683,Z2982,Z2982⟩⟩,⟨⟨(R u43 Z519 43),Z4652,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1440,(R (R Z5457 u22 22) u29 29),Z1440,Z1440⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6844,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4926 u29 29),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R (R Z5710 u29 29) u32 32),Z1873,Z1873⟩,⟨Z2660,Z7255,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3984,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1082 87),(R (R Z5198 u32 32) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2043 u111 111),Z6174,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2847,(R (R Z7397 u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z382,(R Z4436 u26 26),Z382,Z382⟩,⟨Z1301,(R (R Z5353 u32 32) u84 84),Z1301,Z1301⟩,⟨(R u43 Z2222 43),Z6673,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3047 u124 124),(R Z7803 u95 95),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z565,(R Z4773 u29 29),Z565,Z565⟩,⟨(R Z1518 u95 95),(R Z5482 u22 22),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2490 49),(R Z6880 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,(R (R Z4955 u22 22) u29 29),Z928,Z928⟩,⟨(R u45 Z1892 45),(R Z5757 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z7308 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z4076,Z285,Z285⟩,⟨(R Z1146 u94 94),(R (R Z5236 u26 26) u29 29),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2074 u48 48),(R Z6238 u16 16),(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2874,Z7479,Z2874,Z2874⟩⟩,⟨⟨Z401,(R (R Z4513 u29 29) u32 32),Z401,Z401⟩,⟨(R Z1355 u94 94),(R (R Z5378 u32 32) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2244 43),Z6758,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z7839 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z605,(R (R Z4803 u22 22) u32 32),Z605,Z605⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5599 u26 26) u29 29),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z986 u84 84),(R Z4990 u26 26),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1965 u46 46),Z5798,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2779,(R Z7337 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z331,(R Z4214 u32 32),Z331,Z331⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5267 u29 29),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u112 Z2090 112),Z6386,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2891,(R Z7644 u95 95),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z470 14),(R Z4560 u32 32),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1394,(R (R Z5435 u22 22) u26 26),Z1394,Z1394⟩,⟨(R u45 Z2309 45),Z6788,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3261 u95 95) u111 111)⟩,⟨⟨(R u109 Z663 109),Z4842,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1776,(R Z5625 u26 26),Z1776,Z1776⟩,⟨(R u113 Z2549 113),Z7032,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z4876,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1850,Z5674,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7170,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1009,Z5028,Z1009,Z1009⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨(R u87 Z2823 87),(R Z7385 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z363,(R (R Z4330 u22 22) u32 32),Z363,Z363⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5321 u22 22) u84 84),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2201,Z6494,Z2201,Z2201⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7743 u95 95),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4734,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5464 u22 22) u32 32),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6857 u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4930,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R Z5719 u29 29),Z1879,Z1879⟩,⟨(R Z2677 u84 84),(R Z7291 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4006 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1125,(R Z5204 u84 84),Z1125,Z1125⟩,⟨(R Z2048 u111 111),Z6190,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2856,Z7406,Z2856,Z2856⟩⟩,⟨⟨Z386,(R Z4470 u29 29),Z386,Z386⟩,⟨Z1306,(R Z5362 u84 84),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6685 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7821,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4783,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1670,(R Z5490 u22 22),Z1670,Z1670⟩,⟨(R u49 Z2496 49),(R Z6900 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),(R Z4959 u22 22),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1925 109),(R Z5764 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z7315 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4088,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1178 87),(R Z5246 u26 26),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2078,(R Z6269 u16 16),Z2078,Z2078⟩,⟨Z2878,Z7506,Z2878,Z2878⟩⟩,⟨⟨Z405,(R Z4520 u29 29),Z405,Z405⟩,⟨(R Z1359 u94 94),(R Z5389 u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6769 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R Z7845 u64 64),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨Z611,(R Z4807 u22 22),Z611,Z611⟩,⟨Z1744,(R (R Z5604 u26 26) u29 29),Z1744,Z1744⟩,⟨(R u113 Z2519 113),(R Z6981 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,Z4996,Z993,Z993⟩,⟨Z1975,Z5819,Z1975,Z1975⟩,⟨(R Z2784 u126 126),(R Z7341 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z335,Z4228,Z335,Z335⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z5271 u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2094,Z6410,Z2094,Z2094⟩,⟨(R u49 Z2908 49),Z7648,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z489,(R Z4568 u32 32),Z489,Z489⟩,⟨(R Z1407 u95 95),(R (R Z5442 u22 22) u26 26),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2314 109),Z6800,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3299⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R (R Z4849 u29 29) u32 32),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1781,(R Z5637 u26 26),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z7053 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,Z4885,Z811,Z811⟩,⟨Z1859,Z5686,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z7176 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5041,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2018,Z6050,Z2018,Z2018⟩,⟨(R u87 Z2832 87),(R Z7389 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z372,(R Z4354 u22 22),Z372,Z372⟩,⟨Z1284,(R (R (R Z5341 u26 26) u29 29) u84 84),Z1284,Z1284⟩,⟨Z2205,Z6541,Z2205,Z2205⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7756,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4740 u29 29),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5469 u22 22) u32 32),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u112 Z2479 112),Z6867,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4939 u26 26) u84 84),Z883,Z883⟩,⟨Z1883,(R Z5734 u29 29),Z1883,Z1883⟩,⟨Z2681,(R Z7295 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,(R (R Z5211 u22 22) u29 29),Z1133,Z1133⟩,⟨Z2053,Z6209,Z2053,Z2053⟩,⟨(R Z2865 u64 64),Z7429,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z393,(R Z4475 u32 32),Z393,Z393⟩,⟨Z1341,(R (R Z5366 u29 29) u84 84),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6725,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7829 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4789 u32 32) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z5505 u22 22),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2507 113),(R Z6922 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3462⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R Z958 u23 23),(R Z4979 u26 26),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1943,(R Z5773 u32 32),Z1943,Z1943⟩,⟨(R u62 Z2745 62),(R (R Z7319 u16 16) u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z299 u78 78),Z4108,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1186 87),Z5251,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2082,Z6298,Z2082,Z2082⟩,⟨Z2882,Z7526,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z434 65),(R Z4532 u29 29),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,(R Z5402 u84 84),Z1365,Z1365⟩,⟨(R u107 Z2272 107),(R Z6775 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z615,(R (R Z4828 u26 26) u32 32),Z615,Z615⟩,⟨Z1768,(R (R Z5610 u26 26) u32 32),Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z7016,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3512⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z997,(R Z5004 u29 29),Z997,Z997⟩,⟨Z1982,Z5842,Z1982,Z1982⟩,⟨Z2790,(R Z7356 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4254 u22 22) u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1229 87),Z5286,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z7673,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z501,(R Z4588 u32 32),Z501,Z501⟩,⟨(R Z1411 u95 95),(R Z5446 u22 22),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2322 109),Z6819,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩,⟨⟨Z724,(R Z4855 u29 29),Z724,Z724⟩,⟨(R u107 Z1815 107),(R (R Z5653 u29 29) u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z7062 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 Z821 112),(R Z4921 u84 84),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1866,Z5697,Z1866,Z1866⟩,⟨(R u60 Z2646 60),(R Z7184 u16 16),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u87 Z1071 87),(R (R Z5193 u22 22) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2032,Z6129,Z2032,Z2032⟩,⟨Z2841,(R Z7393 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4426 u26 26) u29 29),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1292,(R (R Z5346 u26 26) u84 84),Z1292,Z1292⟩,⟨(R u43 Z2214 43),Z6558,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),Z7763,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4768 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5475 u22 22),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u112 (R Z2483 u111 111) 112),Z6872,(R u112 (R Z2483 u111 111) 112),(R u112 (R Z2483 u111 111) 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u26 26),(R Z4946 u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1887,(R Z5749 u29 29),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z7302 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4056,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1142 u94 94),(R Z5215 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2061,Z6222,Z2061,Z2061⟩,⟨Z2870,Z7447,Z2870,Z2870⟩⟩,⟨⟨Z397,Z4492,Z397,Z397⟩,⟨Z1348,(R (R Z5373 u32 32) u84 84),Z1348,Z1348⟩,⟨(R u107 Z2239 107),Z6738,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3119 45),Z7834,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z597,(R Z4798 u84 84),Z597,Z597⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5592 u26 26),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6927 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z979 87),(R Z4983 u26 26),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,Z5789,Z1956,Z1956⟩,⟨Z2764,(R Z7332 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z318,(R Z4204 u26 26),Z318,Z318⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z5259 u29 29),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u112 Z2086 112),Z6358,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2886,Z7576,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),(R Z4554 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,(R (R Z5431 u22 22) u26 26),Z1385,Z1385⟩,⟨(R u45 Z2304 45),Z6779,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3239⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4837 u26 26),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1772,(R Z5617 u26 26),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7024,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3522⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1001,(R Z5011 u29 29),Z1001,Z1001⟩,⟨Z1988,Z5962,Z1988,Z1988⟩,⟨Z2815,(R Z7360 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4270 u29 29) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1236 87),Z5309,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6446 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z7678,Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),Z4620,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1422 60),(R Z5453 u22 22),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),Z6833,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R Z4861 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5659 u29 29),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2577 49),Z7113,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z773 u95 95) u111 111),Z4869,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1841,(R Z5666 u32 32),Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z7159,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,⟨Z1006,(R Z5017 u32 32),Z1006,Z1006⟩,⟨Z1993,Z5990,Z1993,Z1993⟩,⟨(R u87 Z2820 87),(R Z7381 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z357,(R (R Z4276 u32 32) u84 84),Z357,Z357⟩,⟨(R Z1253 u84 84),(R (R Z5318 u22 22) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2177 u46 46),Z6482,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2992,(R Z7687 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z521 43),Z4672,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1442,(R (R Z5458 u22 22) u29 29),Z1442,Z1442⟩,⟨(R u109 Z2360 109),Z6846,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4927 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R (R Z5711 u29 29) u32 32),Z1875,Z1875⟩,⟨Z2666,Z7276,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),(R Z3988 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1083 87),(R Z5199 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2044 u111 111),Z6178,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2850,Z7399,Z2850,Z2850⟩⟩,⟨⟨Z383,(R Z4440 u26 26),Z383,Z383⟩,⟨Z1302,(R Z5356 u84 84),Z1302,Z1302⟩,⟨(R u43 Z2223 43),Z6674,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3061 60),(R (R Z7807 u64 64) u95 95),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z573,(R Z4774 u32 32),Z573,Z573⟩,⟨Z1591,(R Z5484 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z6883 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),(R (R Z4956 u22 22) u32 32),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z1905 45),(R Z5760 u32 32),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2719 113),(R Z7310 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,(R Z4078 u29 29),Z286,Z286⟩,⟨(R Z1147 u94 94),(R (R Z5237 u26 26) u32 32),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2075 u48 48),(R Z6242 u16 16),(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨Z2875,(R Z7482 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z402,(R (R Z4514 u29 29) u32 32),Z402,Z402⟩,⟨(R Z1356 u94 94),(R (R Z5381 u32 32) u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6764 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3151 109),(R Z7842 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z607,(R Z4804 u22 22),Z607,Z607⟩,⟨Z1731,(R (R Z5600 u26 26) u29 29),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6972,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,(R Z4991 u29 29),Z990,Z990⟩,⟨(R Z1967 u46 46),Z5803,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R Z2781 u126 126),(R Z7338 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4216 u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5268 u32 32),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2091,Z6390,Z2091,Z2091⟩,⟨Z2892,Z7645,Z2892,Z2892⟩⟩,⟨⟨(R u14 Z472 14),(R Z4561 u32 32),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1395,(R (R Z5436 u22 22) u26 26),Z1395,Z1395⟩,⟨(R u45 Z2310 45),(R Z6792 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3262 u95 95) u111 111)⟩,⟨⟨(R u109 Z664 109),Z4843,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1778,(R Z5626 u26 26),Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z7033 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,Z4877,Z808,Z808⟩,⟨Z1853,Z5676,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z7172 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z3876,Z185,Z185⟩,⟨Z1014,Z5030,Z1014,Z1014⟩,⟨Z2002,Z6018,Z2002,Z2002⟩,⟨(R u87 Z2828 87),(R Z7386 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,(R (R Z4332 u22 22) u32 32),Z365,Z365⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5323 u22 22) u84 84),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2202,Z6510,Z2202,Z2202⟩,⟨(R Z2996 u124 124),Z7748,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4736 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1462 u124 124),(R (R Z5465 u22 22) u32 32),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u112 Z2476 112),(R Z6858 u95 95),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,(R Z5721 u29 29),Z1880,Z1880⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7292 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4008 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R Z5207 u84 84),Z1127,Z1127⟩,⟨Z2049,Z6194,Z2049,Z2049⟩,⟨Z2859,(R Z7410 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z390,(R Z4472 u29 29),Z390,Z390⟩,⟨Z1335,(R (R (R Z5363 u29 29) u32 32) u84 84),Z1335,Z1335⟩,⟨(R u107 Z2228 107),(R Z6697 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7822 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4784 u22 22) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1671,(R Z5493 u22 22),Z1671,Z1671⟩,⟨(R u49 Z2499 49),(R Z6917 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R Z4960 u22 22),Z934,Z934⟩,⟨(R u109 Z1930 109),(R Z5767 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R Z7316 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),Z4092,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1180 87),(R Z5247 u29 29),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2079,(R Z6270 u16 16),Z2079,Z2079⟩,⟨Z2879,Z7507,Z2879,Z2879⟩⟩,⟨⟨Z406,(R Z4524 u29 29),Z406,Z406⟩,⟨Z1360,(R Z5391 u84 84),Z1360,Z1360⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6771 u16 16) u95 95),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7848 u64 64),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z612,(R Z4809 u22 22),Z612,Z612⟩,⟨Z1754,(R (R Z5607 u26 26) u29 29),Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R Z6993 u95 95),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3501⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨Z994,Z4998,Z994,Z994⟩,⟨Z1976,Z5824,Z1976,Z1976⟩,⟨(R Z2785 u126 126),(R (R Z7342 u16 16) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4232,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z5273 u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R u112 Z2095 112),(R Z6418 u95 95),(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨Z2916,Z7650,Z2916,Z2916⟩⟩,⟨⟨Z495,(R Z4574 u32 32),Z495,Z495⟩,⟨(R Z1408 u95 95),(R (R Z5443 u22 22) u29 29),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2315 109),Z6801,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u112 Z3300 112)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R Z4850 u29 29),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1782,(R Z5639 u26 26),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z7054 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z812 112),Z4890,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1861,Z5687,Z1861,Z1861⟩,⟨Z2626,(R Z7178 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5043,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2020,Z6102,Z2020,Z2020⟩,⟨(R u87 Z2833 87),(R Z7390 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4356 u22 22),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1286,(R (R (R Z5342 u26 26) u32 32) u84 84),Z1286,Z1286⟩,⟨Z2206,Z6545,Z2206,Z2206⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7757,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4741 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1509,(R (R Z5472 u22 22) u32 32),Z1509,Z1509⟩,⟨(R u112 Z2480 112),Z6869,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z904 u22 22) u26 26),(R Z4940 u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1884,(R Z5737 u29 29),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z7297 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4020,Z244,Z244⟩,⟨Z1134,(R (R Z5212 u22 22) u32 32),Z1134,Z1134⟩,⟨Z2055,Z6210,Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R Z7433 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z394,(R Z4476 u32 32),Z394,Z394⟩,⟨Z1342,(R (R Z5367 u29 29) u84 84),Z1342,Z1342⟩,⟨(R u107 Z2233 107),Z6726,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R Z7831 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z592,(R Z4792 u84 84),Z592,Z592⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5587 u26 26) u29 29),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2508 113),(R (R Z6924 u16 16) u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u23 23),(R (R Z4980 u26 26) u29 29),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1946,(R Z5775 u32 32),Z1946,Z1946⟩,⟨(R u62 Z2748 62),(R Z7320 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨(R u87 Z1187 87),Z5252,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u112 Z2083 112),Z6330,(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2883,(R Z7544 u95 95),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),(R Z4540 u29 29),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z5404 u84 84),Z1371,Z1371⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6776 u16 16),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R Z3234 u64 64)⟩,⟨⟨Z616,(R Z4829 u26 26),Z616,Z616⟩,⟨Z1769,(R (R Z5611 u26 26) u32 32),Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z7021 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨Z998,(R Z5005 u29 29),Z998,Z998⟩,⟨Z1985,Z5849,Z1985,Z1985⟩,⟨Z2793,(R Z7357 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4256 u22 22) u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1230 87),Z5292,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6434,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2930 113),Z7674,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z505,Z4592,Z505,Z505⟩,⟨(R Z1412 u95 95),(R Z5447 u22 22),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2323 109),Z6823,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R Z746 u16 16),(R Z4858 u29 29),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5654 u29 29),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7063 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z822 112),(R Z4922 u22 22),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1867,Z5704,Z1867,Z1867⟩,⟨Z2647,(R Z7186 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),(R (R Z5195 u26 26) u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2035,Z6130,Z2035,Z2035⟩,⟨Z2843,(R (R Z7394 u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4428 u26 26) u29 29),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1293,(R (R Z5348 u26 26) u84 84),Z1293,Z1293⟩,⟨(R u43 Z2216 43),Z6653,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z7765 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4769 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5477 u22 22),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u112 (R Z2484 u111 111) 112),(R Z6873 u64 64),(R u112 (R Z2484 u111 111) 112),(R u112 (R Z2484 u111 111) 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4951 u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1888,(R Z5753 u32 32),Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R Z7303 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,(R Z4062 u22 22),Z276,Z276⟩,⟨(R Z1143 u94 94),(R Z5216 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2062,Z6226,Z2062,Z2062⟩,⟨Z2871,Z7448,Z2871,Z2871⟩⟩,⟨⟨Z398,Z4498,Z398,Z398⟩,⟨Z1349,(R (R Z5374 u32 32) u84 84),Z1349,Z1349⟩,⟨(R u107 Z2240 107),Z6742,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),Z7835,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z599,(R (R Z4800 u22 22) u26 26),Z599,Z599⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5594 u26 26),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6928 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z980 87),(R Z4984 u26 26),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1959,Z5790,Z1959,Z1959⟩,⟨Z2770,(R Z7333 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z5261 u29 29),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2087,(R Z6370 u95 95),Z2087,Z2087⟩,⟨Z2888,Z7591,Z2888,Z2888⟩⟩,⟨⟨Z455,(R Z4555 u32 32),Z455,Z455⟩,⟨Z1388,(R (R (R Z5432 u22 22) u26 26) u29 29),Z1388,Z1388⟩,⟨(R u45 Z2306 45),Z6781,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3242⟩,⟨⟨(R u109 Z657 109),(R Z4838 u29 29),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1773,(R Z5619 u26 26),Z1773,Z1773⟩,⟨(R u49 Z2530 49),Z7025,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3524⟩⟩,⟨⟨⟨Z166,Z3862,Z166,Z166⟩,⟨Z1002,(R Z5012 u32 32),Z1002,Z1002⟩,⟨Z1989,Z5970,Z1989,Z1989⟩,⟨Z2816,(R (R Z7361 u16 16) u64 64),Z2816,Z2816⟩⟩,⟨⟨Z348,(R (R Z4272 u29 29) u84 84),Z348,Z348⟩,⟨(R u87 Z1237 87),(R (R (R Z5314 u22 22) u26 26) u84 84),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6450,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z7679,Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4628,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1423 60),(R (R (R Z5454 u22 22) u29 29) u32 32),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2327 109),(R Z6840 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328⟩,⟨⟨Z750,(R Z4862 u32 32),Z750,Z750⟩,⟨Z1833,(R Z5662 u29 29),Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R Z7117 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z774 u95 95) u111 111),Z4870,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1847,(R Z5668 u32 32),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z7160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z3873,Z178,Z178⟩,⟨Z1007,(R Z5020 u32 32),Z1007,Z1007⟩,⟨Z1994,(R Z5998 u95 95),Z1994,Z1994⟩,⟨Z2821,(R Z7383 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z359,(R Z4312 u84 84),Z359,Z359⟩,⟨Z1254,(R (R Z5319 u22 22) u84 84),Z1254,Z1254⟩,⟨(R Z2178 u46 46),(R Z6489 u64 64),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7741 u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4680,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1445,(R (R Z5460 u22 22) u29 29),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6847 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4928,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R (R Z5713 u29 29) u32 32),Z1876,Z1876⟩,⟨(R Z2675 u124 124),Z7281,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3990 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R Z5200 u84 84),Z1093,Z1093⟩,⟨(R Z2046 u111 111),Z6182,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2852,Z7401,Z2852,Z2852⟩⟩,⟨⟨Z384,(R Z4444 u26 26),Z384,Z384⟩,⟨Z1304,(R Z5357 u84 84),Z1304,Z1304⟩,⟨(R u43 Z2224 43),Z6678,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z3067 60),(R Z7808 u95 95),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,Z4778,Z579,Z579⟩,⟨Z1668,(R Z5487 u22 22),Z1668,Z1668⟩,⟨(R u49 Z2492 49),(R Z6885 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R Z4957 u22 22),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1918 109),(R Z5761 u32 32),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R Z7313 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,(R Z4080 u29 29),Z289,Z289⟩,⟨(R u87 Z1175 87),(R Z5241 u26 26),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2076,(R Z6246 u16 16),Z2076,Z2076⟩,⟨Z2876,(R Z7488 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z403,(R (R Z4515 u29 29) u32 32),Z403,Z403⟩,⟨Z1357,(R Z5382 u84 84),Z1357,Z1357⟩,⟨(R u43 Z2246 43),(R Z6765 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3153 u126 126),Z7843,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z608,(R Z4805 u22 22),Z608,Z608⟩,⟨Z1742,(R (R Z5601 u26 26) u29 29),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6977,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,(R Z4992 u32 32),Z991,Z991⟩,⟨(R Z1968 u46 46),Z5806,(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R Z2782 u126 126),(R Z7339 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z333,Z4220,Z333,Z333⟩,⟨Z1201,(R Z5269 u32 32),Z1201,Z1201⟩,⟨(R u112 Z2092 112),Z6402,(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2893,Z7646,Z2893,Z2893⟩⟩,⟨⟨(R Z483 u26 26),(R Z4564 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R (R Z5437 u22 22) u26 26),Z1400,Z1400⟩,⟨(R u45 Z2311 45),Z6794,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R Z665 u78 78),Z4845,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R Z5631 u26 26),Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z7035 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,Z4879,Z809,Z809⟩,⟨Z1856,Z5681,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z7173 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3877,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,Z5035,Z1042,Z1042⟩,⟨Z2006,(R Z6037 u16 16),Z2006,Z2006⟩,⟨(R u87 Z2829 87),(R (R Z7387 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z366,(R Z4340 u22 22),Z366,Z366⟩,⟨Z1281,(R (R Z5326 u22 22) u84 84),Z1281,Z1281⟩,⟨Z2203,Z6518,Z2203,Z2203⟩,⟨(R (R Z2998 u124 124) u126 126),Z7754,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4738 u26 26),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5466 u22 22) u32 32),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u112 Z2477 112),(R Z6861 u95 95),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4933,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1881,(R Z5726 u29 29),Z1881,Z1881⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7293 u16 16),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4010 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R (R Z5209 u22 22) u26 26),Z1128,Z1128⟩,⟨Z2050,(R Z6202 u95 95),Z2050,Z2050⟩,⟨(R Z2861 u64 64),Z7424,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z391,(R Z4473 u32 32),Z391,Z391⟩,⟨Z1336,(R (R Z5364 u29 29) u84 84),Z1336,Z1336⟩,⟨(R u107 Z2229 107),(R Z6715 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3076 60),Z7823,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z589,(R Z4787 u84 84),Z589,Z589⟩,⟨(R (R Z1672 u94 94) u95 95),(R Z5495 u22 22),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u49 Z2505 49),(R Z6918 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R Z4962 u22 22),Z936,Z936⟩,⟨(R u109 Z1931 109),(R Z5768 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z7317 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),Z4096,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1181 87),(R Z5248 u32 32),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u112 Z2080 112),(R Z6274 u16 16),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2880,(R Z7511 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z414 1),(R Z4528 u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R Z5393 u84 84),Z1361,Z1361⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6773 u16 16),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R Z7851 u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨Z613,(R Z4812 u22 22),Z613,Z613⟩,⟨Z1755,(R (R Z5608 u26 26) u32 32),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6995,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨Z995,Z5001,Z995,Z995⟩,⟨Z1979,Z5827,Z1979,Z1979⟩,⟨(R Z2786 u126 126),(R Z7347 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4240,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5276 u32 32),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2098,Z6422,Z2098,Z2098⟩,⟨(R u113 Z2921 113),(R Z7651 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R Z4576 u32 32),Z499,Z499⟩,⟨(R Z1409 u95 95),(R (R Z5444 u22 22) u32 32),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2316 109),(R Z6805 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u112 Z3310 112)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4852 u29 29),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1784,(R Z5642 u26 26),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z7056 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z813 112),Z4893,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1862,Z5689,Z1862,Z1862⟩,⟨Z2628,(R Z7182 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5046,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2021,(R Z6106 u16 16),Z2021,Z2021⟩,⟨Z2834,(R (R Z7391 u16 16) u64 64),Z2834,Z2834⟩⟩,⟨⟨Z376,(R Z4366 u22 22),Z376,Z376⟩,⟨Z1287,(R (R Z5343 u26 26) u84 84),Z1287,Z1287⟩,⟨(R u43 Z2211 43),Z6546,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3018 43),Z7759,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4745,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1510,(R Z5473 u22 22),Z1510,Z1510⟩,⟨(R u112 Z2481 112),Z6870,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R (R Z4941 u29 29) u84 84),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1885,(R Z5739 u29 29),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z7300 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,⟨Z1137,(R Z5213 u22 22),Z1137,Z1137⟩,⟨Z2056,Z6214,Z2056,Z2056⟩,⟨Z2867,(R Z7445 u95 95),Z2867,Z2867⟩⟩,⟨⟨Z395,Z4480,Z395,Z395⟩,⟨Z1343,(R (R Z5369 u29 29) u84 84),Z1343,Z1343⟩,⟨(R u107 Z2234 107),(R Z6730 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7832 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z593,(R Z4793 u84 84),Z593,Z593⟩,⟨(R Z1676 u95 95),(R (R Z5588 u26 26) u32 32),(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2509 113),(R Z6925 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R (R Z4981 u26 26) u32 32),Z960,Z960⟩,⟨Z1949,(R Z5778 u32 32),Z1949,Z1949⟩,⟨(R Z2757 u22 22),(R Z7322 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z309,(R Z4194 u22 22),Z309,Z309⟩,⟨(R u87 Z1190 87),Z5254,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u112 Z2084 112),(R Z6346 u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2884,Z7552,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),(R Z4552 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5407 u84 84),Z1383,Z1383⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6777 u16 16),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R Z3236 u64 64)⟩,⟨⟨Z617,(R Z4832 u26 26),Z617,Z617⟩,⟨Z1770,(R (R Z5613 u26 26) u32 32),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z7022,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3519⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z999,(R Z5006 u29 29),Z999,Z999⟩,⟨Z1986,Z5859,Z1986,Z1986⟩,⟨Z2795,(R Z7358 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z344,(R Z4266 u84 84),Z344,Z344⟩,⟨(R u87 Z1231 87),Z5299,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6438,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z7675,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4600,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1413,(R Z5448 u22 22),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6824,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3322⟩,⟨⟨(R Z747 u16 16),(R Z4859 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5655 u29 29),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R Z7066 u16 16),Z2575,Z2575⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 Z823 112),(R Z4924 u26 26),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1869,(R (R Z5708 u29 29) u32 32),Z1869,Z1869⟩,⟨(R u60 Z2648 60),(R (R Z7187 u16 16) u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,(R Z5196 u84 84),Z1076,Z1076⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨Z2844,(R Z7395 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z380,(R (R Z4429 u26 26) u32 32),Z380,Z380⟩,⟨Z1296,(R (R Z5351 u26 26) u84 84),Z1296,Z1296⟩,⟨(R u43 Z2217 43),Z6658,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3044 107),(R Z7797 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4771 u26 26),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5480 u22 22),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u112 (R Z2485 u111 111) 112),Z6874,(R u112 (R Z2485 u111 111) 112),(R u112 (R Z2485 u111 111) 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R Z4953 u22 22) u26 26),Z926,Z926⟩,⟨Z1889,(R Z5754 u32 32),Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7304 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,(R Z4064 u22 22),Z277,Z277⟩,⟨Z1144,(R Z5218 u22 22),Z1144,Z1144⟩,⟨Z2065,(R Z6230 u64 64),Z2065,Z2065⟩,⟨Z2872,(R Z7452 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z399,Z4500,Z399,Z399⟩,⟨Z1353,(R (R Z5375 u32 32) u84 84),Z1353,Z1353⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6747 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u109 Z3145 109),(R Z7836 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z602,(R Z4801 u22 22),Z602,Z602⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5597 u26 26),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6929 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z981 87),(R Z4985 u26 26),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1962,Z5792,Z1962,Z1962⟩,⟨Z2773,(R (R Z7335 u16 16) u95 95),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z329 87),Z4208,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1197 87),(R Z5262 u29 29),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2088,Z6378,Z2088,Z2088⟩,⟨Z2889,Z7633,Z2889,Z2889⟩⟩,⟨⟨Z459,(R Z4556 u32 32),Z459,Z459⟩,⟨Z1389,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1389,Z1389⟩,⟨(R u45 Z2307 45),Z6783,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u109 Z659 109),(R Z4839 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R Z5621 u26 26),Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R Z7026 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3525⟩⟩,⟨⟨⟨Z167,Z3863,Z167,Z167⟩,⟨Z1003,(R Z5013 u32 32),Z1003,Z1003⟩,⟨Z1990,Z5974,Z1990,Z1990⟩,⟨(R u87 Z2817 87),(R Z7377 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z353,(R (R Z4273 u32 32) u84 84),Z353,Z353⟩,⟨Z1241,(R (R Z5315 u22 22) u84 84),Z1241,Z1241⟩,⟨Z2155,Z6454,Z2155,Z2155⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7681 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z511 u78 78),Z4636,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1433 60),(R (R Z5455 u22 22) u29 29),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6842,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3337⟩,⟨⟨Z752,(R Z4864 u32 32),Z752,Z752⟩,⟨Z1837,(R Z5663 u32 32),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7131,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36166 ok36166)
