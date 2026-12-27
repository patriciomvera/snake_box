import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7231970450385677025328) (lf 90117)) (node (lf 128105521225897) (lf 1008916277358231624) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 828752501322055700) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370117) (lf 3383707) (lf 8781532987974186729532) (lf 110511187370117)) (node (lf 34637770711055) (lf 7379454321087469649950) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 950349691261059092) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 103365904662576) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10182981044251920580612) (lf 139648916504622) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 900812289551695912) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 140751649865788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 9002758795676143108132) (lf 16846332147) (lf 16846332147))) (node (node (lf 86441664369572064459407374) (lf 17046986878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565801365676) (lf 116556286296110) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810587) (lf 8560226073697495678984) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 828759099599880230) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597587) (lf 3293521) (lf 8781695110963702595632) (lf 1597587)) (node (lf 837764100167843978) (lf 15033565280) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893181639) (lf 123158724870216) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 1062950677062189076) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 10939990040) (lf 9003056047545201262654) (lf 11476787339)) (node (lf 106114751766697) (lf 1144001175226794014) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858267791) (lf 1507411) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 12617973820) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 1008913531397734458) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 100067101294636) (lf 106115288604825) (lf 106115288604825)) (node (lf 974871) (lf 12349145096) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 7010555471708161441828) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 900806796556959774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 8855301946572114755638) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 134149948997646) (lf 1810645) (lf 1810645)) (node (lf 3195157) (lf 9003083055948826001446) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 8560145031993947045938) (lf 13221666949)) (node (lf 11068316686594672508964) (lf 10200924184) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99135754527527676485877828) (lf 116562057658446) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 107763145932836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365063) (lf 107213658374184) (lf 1153051260938453072) (lf 87420906365063)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 1004399484933111844) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 107764890763326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 13423108168) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665770) (lf 927841584031383598) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 8781388844198808289288) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 1044936279626416164) (lf 8523833459) (lf 8523833459))) (node (node (lf 819747502366670982) (lf 927836090902626348) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 864796144299327646) (lf 12214796342) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013431976714764496) (lf 828759097989267470) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 7674692304856976687146) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 1098992670636671056) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 113259898847256) (lf 15906349229) (lf 15906349229)) (node (lf 128107668971721) (lf 131956428636256) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 134151559610406) (lf 16846266603) (lf 16846266603))) (node (node (lf 11879456905) (lf 13087637548) (lf 11879456905) (lf 11879456905)) (node (lf 4093943829) (lf 92367030173736) (lf 4093943829) (lf 4093943829)) (node (lf 132505178546321) (lf 122607895969840) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 130857453863016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579275) (lf 1080980471888609364) (lf 10671579275) (lf 10671579275)) (node (lf 138001260109995) (lf 954873077803057198) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 8560081958509419560968) (lf 14564270233) (lf 14564270233)) (node (lf 141304358985919) (lf 1153025969217847332) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 97318121824421) (lf 864793392700719162) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691389105) (lf 954865383637680186) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925315) (lf 91269397528596) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 8781713122063677227050) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 8781496952580097933360) (lf 1138821)) (node (lf 8560118009301034123428) (lf 113259361976396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943860034904130) (lf 139650862661696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3506559) (lf 8781587031169715273788) (lf 110512261243017)) (node (lf 26941189365801) (lf 9371702681051725103134) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249124504285802504266) (lf 1098959680724262932) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574767) (lf 127555160834096) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876933) (lf 107214598144054) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 1080956277062467624) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 140753327874156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 828755800930730020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 819738704729260056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 123153356161070) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 1153049057083326472) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1153018272770555942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 1153051258790969392) (lf 4630585349)) (node (lf 1053944578863022218) (lf 1179768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 139651399532616) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 8560145015501272629268) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 1144021517937393688) (lf 1153055657777070142) (lf 1187979)) (node (lf 132504104607917) (lf 9371765731446508404766) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717199) (lf 14966816828) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788341966) (lf 15839199340) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12282224791) (lf 105564055633984) (lf 12282224791) (lf 12282224791)) (node (lf 101717040758936) (lf 11543347244) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777863) (lf 127552476479496) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 8707655926492527198244) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412490009117514285188) (lf 10604380190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216672799) (lf 109963377180726) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 6493992582353198022670) (lf 778271) (lf 778271)) (node (lf 3473689) (lf 7674638261661448142890) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 855787295641944124) (lf 4764803079)) (node (lf 103915460059301) (lf 9371765728147973521432) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485861384) (lf 131955220676686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 130852890460196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955783) (lf 900812295390167080) (lf 1153052362329145452) (lf 113810124955783)) (node (lf 133602945163411) (lf 116558836432926) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 1004406082002976804) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 134153170223166) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 972861642219094152) (lf 116559171977292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559979) (lf 1144014369366392878) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 828753600028393480) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 140749837729828) (lf 17114816699) (lf 17114816699))) (node (node (lf 1035927981061849222) (lf 105562780467246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1144019871287656606) (lf 105565599039546) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 140749837549582) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 9002857878166480322602) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 1099005864776204392) (lf 9740205143286557491204)) (node (lf 26941189349391) (lf 116558433779736) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 16107110512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 12349423658) (lf 16040943819) (lf 16040943819))) (node (node (lf 936845489248256136) (lf 107214866432046) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1387172460931465236) (lf 100066832859176) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1080987069898670224) (lf 1062965522348212272) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 134156257230956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269909) (lf 123158389522528) (lf 1269909) (lf 1269909)) (node (lf 9224227824150619963546) (lf 13422362670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 1062950676256882696) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 8707800041680603316260) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318121824393) (lf 12483428410) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728441) (lf 1080966173204283450) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 12349243412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 6936777509209513541680) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 8707718983484380266544) (lf 1138823)) (node (lf 8560118009301034107016) (lf 1179724) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 13422395464) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 8560081965106489327636) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793297612932) (lf 123158389719136) (lf 1153049060572987452) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 837756396002197534) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 14161330214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 17181311024) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954846693886673028) (lf 1080963977066709046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 1008898683561574440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 828740405888663560) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 8560054952304818077732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 352291) (lf 1008889889079164952) (lf 352291) (lf 352291)) (node (lf 69823350956087) (lf 983086) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 91268994875406) (lf 2056347) (lf 2056347)) (node (lf 3211529) (lf 7231970444888118886438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122437) (lf 3490135) (lf 855785096216035378) (lf 1122437)) (node (lf 59926672416811) (lf 7084261376612771282968) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259987013) (lf 13825065036) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 1153055654958497812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1417349) (lf 107212987531294) (lf 8781695121958818873412) (lf 1417349)) (node (lf 132503030800529) (lf 7822257243650597011486) (lf 132503030800529) (lf 132503030800529)) (node (lf 8781650092566125265038) (lf 15839518828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 104466221613116) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261021641035644936) (lf 105564055994432) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638710399027) (lf 123156845821996) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (node (lf 66528440393833) (lf 828760198977306660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88858040197222780681601030) (lf 900812294115098664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117051) (lf 8855392018564662329398) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826975) (lf 7674584203072756809742) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 1153018273038991402) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 1098981675520393276) (lf 10134560903)) (node (lf 15906218155) (lf 864774696439644184) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 8855446078252865290324) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 96768163708966) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927828394321764490) (lf 1080971124227833896) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089973376418857106) (lf 10604183582) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573321) (lf 1071972720797663268) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 134153572876356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 13087211596) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 1144016568389681198) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 1153012773199069192) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 8560136017098110894116) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 9664659502) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 8855337977568157040698) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1153024868229808142) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 1153025969620500522) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 140753327554668) (lf 92918464454791)) (node (lf 61027123601455) (lf 9372026936926361485336) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 1004392885984198664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 114360618450986) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 113260637044782) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 837761897721184296) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 1062965522482430002) (lf 1745107) (lf 1745107)) (node (lf 141303419117745) (lf 17181868148) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1810621) (lf 15033983072) (lf 1810621) (lf 1810621)) (node (lf 4362575931) (lf 622638) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 7231970428395444469768) (lf 1007691) (lf 1007691)) (node (lf 9445881518900173848766) (lf 1153049058962374692) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104447402121) (lf 1008911879311720512) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 8855337980866691924032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 114359142055956) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 846777896827060272) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 8560226095687728234544) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1080980468466057300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 6936777493816350752788) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171595) (lf 139651064135806) (lf 1153052359107919932) (lf 1171595)) (node (lf 62126769446957) (lf 927828389891784734) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644899552838074382) (lf 14161412144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 114361155321906) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691241495) (lf 1144021519950659638) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 1144006672785539112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 90169080578056) (lf 679959) (lf 679959)) (node (lf 134706416615636) (lf 1153014974101405732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1400995) (lf 86871082647582) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 7822257256844736544822) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 103363622961166) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 8560145025396877279270) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3318163) (lf 140749837844530) (lf 1220741)) (node (lf 33538393350181) (lf 94568200896536) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874309) (lf 16107044940) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 97867541135396) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43433863667727) (lf 10940039198) (lf 8707908152260916215888) (lf 43433863667727)) (node (lf 1080961228892078224) (lf 105563719991326) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53331750412365) (lf 2097363) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 129754989428796) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261056275853246472) (lf 109964249628744) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 67624059232307) (lf 1144008871808794668) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023623) (lf 6936714436824497684488) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164312) (lf 1153019372147982372) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811120685952352403462) (lf 92368641392680) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911309471) (lf 1008906380142968886) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348696) (lf 828755799454334990) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 1044936280029069354) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 1098982775032021054) (lf 11208351879)) (node (lf 130304812916909) (lf 8855337958876459368472) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 9372026969911710318676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 104464745218086) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879456911) (lf 1144021519011135528) (lf 11879456911) (lf 11879456911)) (node (lf 7852236851) (lf 837761893560336424) (lf 7852236851) (lf 7852236851)) (node (lf 123709085573265) (lf 140752454975524) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363537) (lf 130855843250256) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269907) (lf 139651063988300) (lf 1269907) (lf 1269907)) (node (lf 138001528610995) (lf 12885426222) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 7674611221371986198536) (lf 14564368585) (lf 14564368585)) (node (lf 14093884494345342271550) (lf 1153024869706203172) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786647049) (lf 1008906381753581622) (lf 26940786647049) (lf 26940786647049)) (node (lf 175926223011888) (lf 12482871354) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 8707908115977032499214) (lf 1990887) (lf 1990887)) (node (lf 3522869) (lf 8707800044979138199594) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 9002866895261339729980) (lf 110512261111943)) (node (lf 61026049810471) (lf 756691601904173086) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772278987) (lf 950349690858405902) (lf 15772278987) (lf 15772278987)) (node (lf 131957302051044) (lf 134151828045866) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1220629) (lf 10939727918) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8855301938875533361192) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 127558315606120) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 6936723459416915230756) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960965571011592206) (lf 1144046259834699888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115557187757) (lf 1080977167783411758) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827037) (lf 8781496930589865377800) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 1153055656032239652) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 101716168319113) (lf 1144019868133081152) (lf 101716168319113) (lf 101716168319113)) (node (lf 1597507) (lf 113262583201856) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 17181081620) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 1062950678941237296) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 7674692308155511570480) (lf 90119)) (node (lf 128104984289417) (lf 1080973871396290632) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 6936714443421567451156) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3408255) (lf 1153029269363392572) (lf 92919001391241)) (node (lf 61026049777679) (lf 8855193846986918133790) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1004392886789505044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302001836) (lf 104465416306736) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10268876947) (lf 139651063988270) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 7822320299542938452008) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 140752455172156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 1153012775078117412) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014032031887) (lf 17047249022) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 14227767342) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 8707800026287440527368) (lf 1827019) (lf 1827019)) (node (lf 1157564758318907584) (lf 6936768496512700645414) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 1053944578930204834) (lf 131951059992688) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503794375) (lf 131954818023496) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1098979474081218580) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 10201096216) (lf 9003074061943710777406) (lf 13624270987)) (node (lf 97318390276241) (lf 6863008537417445982238) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967695) (lf 1728696) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374758) (lf 12752191550) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671546515) (lf 12483584058) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 102266124582956) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038938879508502) (lf 103363220307976) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 7231916400593078714404) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 927828394321231902) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 105565330604086) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 17181032462) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 6567833617236861780010) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 8707718984583891894322) (lf 13221798021)) (node (lf 97318390292645) (lf 819738700165857304) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 9371900865823608832078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 114360215797796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431687) (lf 819747502097350696) (lf 8781713156148537688168) (lf 113809185431687)) (node (lf 3959873587) (lf 9371846796239801221150) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 950357388916310052) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 114361960628286) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119309428007061) (lf 13423370312) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550665754) (lf 1008906378532012078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 9002749773083725561864) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 1062950678135930916) (lf 8523833403) (lf 8523833403))) (node (node (lf 1035927981128999074) (lf 94567664648236) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1144019871287689398) (lf 1144014369366933558) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1153045214564942040) (lf 6936768483318561112078) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 8560136020396645777450) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3457393) (lf 140751448506448) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8265096191712208519192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 15033368672) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 17181229094) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940553) (lf 100066497314862) (lf 14026940553) (lf 14026940553)) (node (lf 7852236837) (lf 11274666024) (lf 7852236837) (lf 7852236837)) (node (lf 132506252353681) (lf 1004406082808283184) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 134155988795496) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550660251) (lf 116561319755860) (lf 12550660251) (lf 12550660251)) (node (lf 7010609527555859234970) (lf 1008916274136809518) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008925627771322520) (lf 8707655911099364409352) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304358953199) (lf 7674728330355460833316) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101716168335525) (lf 900822189719748666) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744825) (lf 116560715481146) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 93468420816916) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 9003074050948594499626) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 9002857881465015205936) (lf 1204357)) (node (lf 8560081976655523119240) (lf 123154966773836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 927851479636213832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 6494019607249497178132) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 107212988088350) (lf 1153035866433257532) (lf 6198790635083801870468)) (node (lf 35737416622125) (lf 8855211861385427648542) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504260) (lf 140752454844436) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856700463) (lf 129754184122416) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441557) (lf 954863187500105782) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669479) (lf 11274911784) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 6051171642093026263048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 6936741473815424745508) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552427150) (lf 837753103238774808) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956091) (lf 15033172014) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 9003074032256896827400) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 846777896155971622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 9003083061446384140336) (lf 2483200005)) (node (lf 1417261) (lf 139647641436280) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1008919572671742028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 8560172037099036901396) (lf 15503777959) (lf 15503777959))) (node (node (lf 1417355) (lf 878294296917508126) (lf 8560226106682844512324) (lf 1417355)) (node (lf 132503030833297) (lf 7084387480700872769566) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297862) (lf 14966833214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 15973417070) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159239) (lf 954868685058244672) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 113261241024556) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023641) (lf 129751499767816) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 8781442902787499622436) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026913085091496068) (lf 1144001176435408926) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 12214435894) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843423) (lf 828752500919402510) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 8560081977201117233194) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 1044938479991849020) (lf 2617368583)) (node (lf 11611234469) (lf 8855274908481676066840) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 13825409102) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789159081) (lf 134151425392676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 711647915559436422) (lf 900827139132686376) (lf 1153055660864077932) (lf 711647915559436422)) (node (lf 837769598262853778) (lf 123155906297886) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12396716465226540220488) (lf 950373881590972452) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107241) (lf 17181425726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667668) (lf 116561319460940) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001528627387) (lf 864793387331960878) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288969) (lf 6936723444023752441864) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 7010609514903689986084) (lf 16846315707) (lf 16846315707))) (node (node (lf 1384489) (lf 109960827043886) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298398) (lf 9371810782835944980538) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 106994141370981130044981282) (lf 7231970431693979353102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 1153024870108856362) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 140753059119208) (lf 9740205152082650513412)) (node (lf 61026184060971) (lf 1008889887468552216) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 1144046255204139120) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 103365502009386) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 109962102112302) (lf 1204243) (lf 1204243)) (node (lf 1387172460260261908) (lf 9371765736944066543656) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 8855446076609906933904) (lf 1062972119417978928) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 17181802604) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1548443) (lf 15033172003) (lf 1548443) (lf 1548443)) (node (lf 9224218816401005428890) (lf 1144024264971190318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 1098979473275912200) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 8781587017975575740452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104984289447) (lf 1144016569598197818) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728433) (lf 131953878499386) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 103364025614356) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8707664940288851722288) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 8781505959779352690736) (lf 1204359)) (node (lf 32438747504683) (lf 1008919575893114958) (lf 32438747504683) (lf 32438747504683)) (node (lf 954873085387358340) (lf 8265069196502723313736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 8707655917696434176020) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 131954482741360) (lf 8781713131959281877052) (lf 7379454317793767399558)) (node (lf 62126769446959) (lf 864777994169073694) (lf 62126769446959) (lf 62126769446959)) (node (lf 100948774286038799349235726) (lf 14966636582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 12349489202) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 1080971125167358006) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 6936615357632695353352) (lf 974937) (lf 974937)) (node (lf 16443654372) (lf 8707628904894762926116) (lf 16443654372) (lf 16443654372))) (node (node (lf 417827) (lf 1080947483117223960) (lf 417827) (lf 417827)) (node (lf 35738356146207) (lf 139646433427502) (lf 35738356146207) (lf 35738356146207)) (node (lf 9224371956932425629850) (lf 93468018163726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 7674692302657953431590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 1062950679075455026) (lf 10000343173)) (node (lf 33538124898341) (lf 86871619387416) (lf 33538124898341) (lf 33538124898341)) (node (lf 40136939708425) (lf 14227767372) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 91270471270436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 94567664795780) (lf 1008913529518686238) (lf 1153049061109858372) (lf 94567664795780)) (node (lf 132504104607889) (lf 102265185058846) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092016033906830) (lf 16376291444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 107764756545596) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056275853262868) (lf 12886237248) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638710399019) (lf 1080958476622889004) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 6272631650169745866760) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 6936777502612443775012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88859811120685952419553314) (lf 92368641032232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691372703) (lf 116560447045686) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8560027918612425900046) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 6936777505910978658346) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 140750106329148) (lf 11208302727)) (node (lf 103915728511141) (lf 864774699392434200) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 1008922872817385556) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 97867675353126) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 927828394321764486) (lf 107213658980392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929061901273685835922) (lf 139648580960286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 1098994318561935396) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 17181474884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080595979) (lf 1335372) (lf 2080595979) (lf 2080595979)) (node (lf 103916399583387) (lf 900825483422728238) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 6494019600652427411464) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529118) (lf 8707709969688055742500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26940786663433) (lf 1179694) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028284) (lf 900822188109135930) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 8560172033800502018062) (lf 1876163) (lf 1876163)) (node (lf 3244337) (lf 7674728333653995716650) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 140753864425588) (lf 110510650499207)) (node (lf 61026184060943) (lf 10201530392) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 1004399483054063624) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 127554758180906) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 113262784528430) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 102265856147496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728707) (lf 140749434413106) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 6272640672762163413028) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120958896783508) (lf 131954482544752) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738222026797) (lf 139646433067054) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 7674692286165279014920) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 8781713118765142343716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716705222821) (lf 1080969473349779520) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231151792) (lf 109964048269376) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 129752305074196) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 855785096081817648) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3178833) (lf 8707800048277673082928) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 14228258900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 8855392028460266979400) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 9002812830075578630164) (lf 7449927719) (lf 7449927719))) (node (node (lf 1269899) (lf 878288798956634136) (lf 1153055657642852412) (lf 1269899)) (node (lf 62126769446953) (lf 954849988058660894) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858300615) (lf 14966718512) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735759) (lf 129754318340146) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 900822190994817082) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 139649252048936) (lf 106115288719529) (lf 106115288719529)) (node (lf 778263) (lf 91268592222216) (lf 778263) (lf 778263)) (node (lf 16443539668) (lf 6567833613938326896676) (lf 16443539668) (lf 16443539668))) (node (node (lf 1466531) (lf 819742003264143390) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 8855274924974350483510) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 104463134605326) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 9002866883166711824422) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3375457) (lf 8707709977384637136946) (lf 1351813)) (node (lf 59926672416805) (lf 900803493190025240) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 983116) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 12349374500) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593105863866925062) (lf 13087522846) (lf 8781695128555888640080) (lf 9961593105863866925062)) (node (lf 1080969475564863632) (lf 9371810767442782191646) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843434573) (lf 2097375) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 130854501072956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 927851487487967304) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115755) (lf 139649520484396) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 7231862342004387381256) (lf 1630359) (lf 1630359)) (node (lf 1693419988264484952) (lf 846777896021753892) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 100616656707719) (lf 11275468840) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551866551) (lf 123157516910646) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348688) (lf 6936741461720796839950) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 1062950678538584106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3162479) (lf 936856486981271620) (lf 13355835527)) (node (lf 15906250925) (lf 109961363914776) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906181) (lf 14228062292) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 107763280150566) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026940559) (lf 11543085091) (lf 14026940559) (lf 14026940559)) (node (lf 3422855189) (lf 864783491727212584) (lf 3422855189) (lf 3422855189)) (node (lf 132505178595473) (lf 1004399485067329574) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363505) (lf 134154378182736) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269899) (lf 1080977171206242382) (lf 1269899) (lf 1269899)) (node (lf 105015911211163) (lf 1144019866924613678) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 8707628889501600137224) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 7674701308757696561188) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128485) (lf 1080963975791640630) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421881) (lf 113262180548666) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892547) (lf 9003056021156922195982) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 8707908131370195288106) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 1153025970828460092) (lf 84122371432581)) (node (lf 34637770743823) (lf 6715371534432717832222) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893197963) (lf 140751649488910) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152620) (lf 17181261866) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1677893651) (lf 13087211566) (lf 1677893651) (lf 1677893651)) (node (lf 11437512784544503480342) (lf 864783495485456424) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 64327135043605) (lf 134154580066420) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 7674593222366639472676) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960982613777399830) (lf 1335416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559227) (lf 113257751363630) (lf 12953559227) (lf 12953559227)) (node (lf 1810643) (lf 1153024867827154952) (lf 1810643) (lf 1810643)) (node (lf 141303419248833) (lf 6494019617145101828134) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 128105521160357) (lf 109960827076680) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 8855392024062220468288) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 6272631656766815633428) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 1098979475960266800) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 8560136023695180660784) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 109960827437128) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 9372026958916594040896) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8560027921910960783380) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3441023) (lf 8560226102284798001212) (lf 110511187435657)) (node (lf 61027123585039) (lf 756691606870229022) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249052440094493458500) (lf 122607895740436) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 107763951239216) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 837769597188259894) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 109962437656616) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 1099008065611399276) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 6494019616045590200356) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 711652313672171544) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244535) (lf 1144030862041055278) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415)) (node (lf 141303352131776) (lf 7674638259462424887334) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8781713125362212110384) (lf 1409359877)) (node (lf 1053936882281627786) (lf 16107307120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 9372026963314640552008) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 8560136008302017871892) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 13087473688) (lf 1153051259730493502) (lf 11476885643)) (node (lf 132503030833321) (lf 7084369466302363254814) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405532717255) (lf 1507423) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317913796814) (lf 13154844740) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 105564659515436) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777875) (lf 104462731952136) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 7674638258362913259556) (lf 17114783987) (lf 17114783987))) (node (node (lf 774711505958748292) (lf 1008893187614048286) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638307647519) (lf 9371810780636921724982) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 6125057700878335901710) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 828759099868315690) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 8560226096787239862322) (lf 1006706695)) (node (lf 11879686315) (lf 8855256894083166552088) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527523827993837576) (lf 8855446074954330406990) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 127554355527716) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124972175) (lf 878301994170105896) (lf 1153051262549065832) (lf 113810124972175)) (node (lf 102816619585683) (lf 10603823134) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843418185) (lf 1004400584444756004) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 127556100358206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119309428007049) (lf 1144024267454660680) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550600218) (lf 100063611633710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 1153011673687425032) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 1071957877390688292) (lf 17114816755) (lf 17114816755))) (node (node (lf 1035920284480454790) (lf 11543904300) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9371810785588751548574) (lf 139650191573046) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1153045214564942032) (lf 846777894545358862) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 8707709972986590625834) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 1062977067757174888) (lf 22541666164743)) (node (lf 26941189349415) (lf 8855392002071987912728) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 1144037459111116896) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 96768432144426) (lf 15906726059) (lf 15906726059))) (node (node (lf 14027202705) (lf 107214597963822) (lf 14027202705) (lf 14027202705)) (node (lf 7852236821) (lf 1144006672784932904) (lf 7852236821) (lf 7852236821)) (node (lf 1008921229322158224) (lf 1044951123838697520) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347153) (lf 17181769832) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550627475) (lf 14228414548) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1080973869248479278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778333) (lf 1153018270757289992) (lf 778333) (lf 778333)) (node (lf 141304358953151) (lf 8560172045895129923620) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 92919941079177) (lf 954865385248292922) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 1008908579166224442) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990851) (lf 96766955749396) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 1153051258388316202) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1153024870511509552) (lf 1335429)) (node (lf 8560118005452542083208) (lf 131951059927116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115941660810297348) (lf 1008916274136842312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 8707628896098669903892) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 92369916657704) (lf 8707908141265799938108) (lf 7379382255801213173892)) (node (lf 62125695688749) (lf 94568603549726) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 14161313828) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 130853695766576) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235077) (lf 954870335600754742) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 8855392010868080934952) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 6272532570977943535624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131109) (lf 7010528450110397169700) (lf 8121131109) (lf 8121131109))) (node (node (lf 303139) (lf 900803498022076440) (lf 303139) (lf 303139)) (node (lf 35738356211759) (lf 131949449314350) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056395) (lf 81373390077966) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1044936279760633894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 1153055656837546032) (lf 4630683653)) (node (lf 26941055131685) (lf 17046831230) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1080977167783411788) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9003056024455457079316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187973) (lf 107212987285534) (lf 8707800059272789360708) (lf 1187973)) (node (lf 106114751733905) (lf 7379535385880762466334) (lf 106114751733905) (lf 106114751733905)) (node (lf 8191291231262545068174) (lf 13959323728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 16376070260) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 1080969474624847936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532782744) (lf 116559775957036) (lf 105565532782744) (lf 105565532782744)) (node (lf 1777815) (lf 134149546344456) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 9002803831672416895012) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284114751620) (lf 92368640786472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 1144014369366573110) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827023) (lf 6936714440123032567822) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 8707655929791062081578) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 1062952878501363772) (lf 4764852231)) (node (lf 130303739125925) (lf 837753101628162072) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1144027563506466894) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 17181212708) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600770206283894702214) (lf 954855490918711336) (lf 1153055660998295662) (lf 7600770206283894702214)) (node (lf 1089973376620322978) (lf 1080950780041494558) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12396716473473078771784) (lf 1044957720103157796) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 141303419363565) (lf 127556503011396) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972878684850667656) (lf 123158389325900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 103916399648939) (lf 102262634922030) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967257) (lf 8560036922513145774088) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 7231970443788607258660) (lf 16846250171) (lf 16846250171))) (node (node (lf 26940786663461) (lf 116557896908846) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 7822320309438543102010) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 8707709957593427836942) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 8707718980185845383210) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 1071986466035187820) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 123155503644696) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 139654083887216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 104465013653546) (lf 16846250155) (lf 16846250155))) (node (node (lf 82814444134824463330082835) (lf 109964249595950) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387172460931350548) (lf 7084387486198430908456) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1080987069898621072) (lf 1071972721602969648) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419314353) (lf 134156391448686) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1548437) (lf 15033720928) (lf 1548437) (lf 1548437)) (node (lf 9224227823600260169882) (lf 123151745384494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 140749837500424) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 8707908128071660404772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716168335497) (lf 900825488254632000) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197695665) (lf 12483231802) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315726437) (lf 104463537258516) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 9002812845468741419056) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 9002866888664269963312) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1080977169931173966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026930679425286276) (lf 8855365006862502707272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 9002803822876323872788) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454317793767399556) (lf 1335440) (lf 9003074060844199149628) (lf 7379454317793767399556)) (node (lf 35737416605737) (lf 900806791724908574) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465358) (lf 14161362986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 103366038880306) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080579607) (lf 12215148598) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 131952670539816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 9002650693891923230728) (lf 729111) (lf 729111)) (node (lf 16443654356) (lf 8781415881189735350308) (lf 16443654356) (lf 16443654356))) (node (node (lf 1351843) (lf 83572548370456) (lf 1351843) (lf 1351843)) (node (lf 69823350956079) (lf 17046683694) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 96766553096206) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 8560136018197622521894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 1071957878330212402) (lf 11074084997)) (node (lf 59926403964965) (lf 9371657641756916432920) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 1080987063388209228) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 93469494558756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1153051260133146692) (lf 1171471)) (node (lf 864788446778294416) (lf 9371783745845017919518) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 16376389748) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 114361826410556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 131952938975276) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 6493992579054663139336) (lf 1827015) (lf 1827015)) (node (lf 1693419988264583272) (lf 8707664933691781955620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88859811084653856798556166) (lf 954855489643642920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 9371900852629469298742) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 8707601871202370748430) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 8707664936990316838954) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 1044939579503476798) (lf 13355786375)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 123159530176596) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 12349390886) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 927828394254614662) (lf 11275624488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4094058533) (lf 94569274638376) (lf 4094058533) (lf 4094058533)) (node (lf 114912858284177) (lf 1099000915631702052) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192074449) (lf 127557308317776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959676955) (lf 1597516) (lf 3959676955) (lf 3959676955)) (node (lf 138001394393259) (lf 954868679756480558) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901657) (lf 6936741458422261956616) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902398014) (lf 8781496945983028166692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128487) (lf 927841588460765238) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702576) (lf 109963645616186) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 9002893891570336563214) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 8560172049193664806954) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 8560145037491505184828) (lf 92919001325703)) (node (lf 34637770743847) (lf 1143997876692516888) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 122607895642120) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749317144620) (lf 129753781469226) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013756563) (lf 131952334995502) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 9371783751342576058408) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1990867) (lf 140752455090226) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 6494001601647080685604) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 954876376337989678) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 8560136001704948105224) (lf 1007643) (lf 1007643)) (node (lf 141304358904033) (lf 9003074047650059616292) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 97318121808009) (lf 105562780926016) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620231119024) (lf 9371846814931498893376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 130851816718356) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 882806693846089776) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3211601) (lf 8781587024572645507120) (lf 1597579)) (node (lf 102815948431499) (lf 1080987065535823968) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302181895) (lf 116561655005256) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 846777894948012052) (lf 16040927463) (lf 16040927463))) (node (node (lf 1400971) (lf 107212584878104) (lf 8707746012778725933118) (lf 1400971)) (node (lf 11215908654132681343016) (lf 1080950779504082974) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131405666967755) (lf 14161428530) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 134152364916786) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 1008900880973807660) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 93467615510536) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 828759099465662500) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 837756401773658142) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 102266795671606) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 107761669537806) (lf 15101305045) (lf 15101305045)) (node (lf 3391763) (lf 8560226090190170095654) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1613957) (lf 3408225) (lf 9002857882564526833714) (lf 1613957)) (node (lf 59927477755949) (lf 83567984361496) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 17046683724) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 103365099356196) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 87420906365067) (lf 1144021518340046878) (lf 1153049061915164752) (lf 87420906365067)) (node (lf 1080969475564830864) (lf 8855337962174994251806) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 53331750412361) (lf 1004393987374891044) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 134153036005436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462613) (lf 1080973874818842696) (lf 101715094462613) (lf 101715094462613)) (node (lf 67623924949035) (lf 837769590141796398) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023575) (lf 8560027915313891016712) (lf 2023575) (lf 2023575)) (node (lf 1693419988130267224) (lf 855785095276511268) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 127004935774343) (lf 1144006673993547816) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200551866527) (lf 131953610063926) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 8560054940210190172174) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 7010609518202224869418) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 1044942878038360132) (lf 11208417415)) (node (lf 12684992677) (lf 10201169944) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 1144030862041350228) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 129753513033766) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 11544059948) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852154917) (lf 900812289283047464) (lf 7852154917) (lf 7852154917)) (node (lf 132506252353737) (lf 122607895887910) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 17181573200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1532059) (lf 13826023502) (lf 1532059) (lf 1532059)) (node (lf 138001528610987) (lf 109956263641134) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 828759097586614280) (lf 15101272265) (lf 15101272265)) (node (lf 141304358985975) (lf 8707718976887310499876) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 57727112224777) (lf 12214992950) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691421873) (lf 8265096210403906191418) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892515) (lf 1153055654555844622) (lf 1892515) (lf 1892515)) (node (lf 3408183) (lf 8781695107665167712298) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 7674728343549600366652) (lf 92918464454789)) (node (lf 61027123585067) (lf 6862945487022662680606) (lf 61027123585067) (lf 61027123585067)) (node (lf 1053955576127045770) (lf 14161182740) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080994218402152620) (lf 97868346441776) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46730922074131) (lf 1335342) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091763) (lf 105564391079976) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 134155385372788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 8560036937906308562980) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10551960982613777399822) (lf 1597560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685107373) (lf 13825065006) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 8707745983091911983112) (lf 1810635) (lf 1810635)) (node (lf 141304291786976) (lf 6936741474914936373286) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 128104447385737) (lf 927851484065415240) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 6493992585651732906004) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 140749837828144) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 8707709976285125509168) (lf 1106053)) (node (lf 6789194545579406164104) (lf 13422952520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46734412161093) (lf 12885884992) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8707601874500905631764) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3473791) (lf 8707800054874742849596) (lf 110512261177481)) (node (lf 1450033) (lf 92369580261406) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 1062965520469164052) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574799) (lf 114361021104176) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 900827140072210486) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 1008898681950797864) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 140753327775852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 6567806592340562624548) (lf 16846315699) (lf 16846315699))) (node (node (lf 999903581552459926) (lf 83572547764248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244527) (lf 1080987063388209198) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728715) (lf 8781695088973470040072) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 9003074054247129382960) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1144046256412147824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 13422755912) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 9002857866071852417044) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 1144003925751349272) (lf 9003083069142965534782) (lf 13624500363)) (node (lf 106114751766673) (lf 100066161770526) (lf 106114751766673) (lf 106114751766673)) (node (lf 113813078204559) (lf 14161510460) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788374734) (lf 15570763880) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10671546503) (lf 900825489529700416) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 109962706092076) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827033) (lf 114358336749576) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 8560081973902582349860) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026915284316102818) (lf 1080950781652107294) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672815) (lf 8855337975369133785142) (lf 69823216672815) (lf 69823216672815)) (node (lf 1040479) (lf 6272631653468280750094) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 6936768498711723900970) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1153055656971763762) (lf 2617319431)) (node (lf 130304007577771) (lf 100065759117336) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 123159127523406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 129753378816036) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124955787) (lf 837761900606865448) (lf 1153055660595642472) (lf 113810124955787)) (node (lf 133603213631667) (lf 113260301500446) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192781) (lf 122607895871524) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 129755123646526) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 828746454143238280) (lf 113262784528460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559987) (lf 12214255662) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901717) (lf 6494001586253917896712) (lf 8120901717) (lf 8120901717)) (node (lf 17114816747) (lf 1098979475154960420) (lf 17114816747) (lf 17114816747))) (node (node (lf 8486322021408760414342) (lf 100065222246446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019871287689374) (lf 8855301948771138011194) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1153045214564909264) (lf 1098979473678565390) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 8781496949281563050026) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 1071984267011932264) (lf 40134926082057)) (node (lf 34637904994347) (lf 954846691940007960) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 139653010145376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 97867943788586) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559497) (lf 102265520603182) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852040213) (lf 6863008542915004121128) (lf 7852040213) (lf 7852040213)) (node (lf 1080978823360086160) (lf 1044957720908464176) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347121) (lf 130857722298476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627467) (lf 14228676692) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 109959216431150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 1044936277747367944) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 8560226089090658467876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101716705222823) (lf 1080966174814896186) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115557171377) (lf 123157785346106) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 97866467393556) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 9003083058147849257002) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 8560145030894435418160) (lf 1597573)) (node (lf 8560118009301034123400) (lf 9664659532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125908377215173) (lf 1080973869248512072) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 6567833605142233874452) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 107214598701110) (lf 8781695117560772362300) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 819741997224280094) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 14966620196) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567834670) (lf 134152230699056) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 116559507521576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778329) (lf 6493893499862860808200) (lf 778329) (lf 778329)) (node (lf 8121131093) (lf 7674611236765148987428) (lf 8121131093) (lf 8121131093))) (node (node (lf 319523) (lf 83572548010008) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 16107044910) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 90169483231246) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1062950678270148646) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 846777896961278002) (lf 4630814725)) (node (lf 33538393350187) (lf 711652307095502872) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120453701) (lf 113257751363660) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 9003074038853966594068) (lf 1908841) (lf 1908841))) (node (node (lf 1417361) (lf 900827138461597726) (lf 8707908145663846449220) (lf 1417361)) (node (lf 132504104607913) (lf 837756397210255390) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297806) (lf 15839420524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 2097336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 17180983304) (lf 1728711) (lf 1728711)) (node (lf 1144050111280365750) (lf 1153018272636338212) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30239724216359) (lf 864783497096069160) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405471) (lf 113261912113206) (lf 106115691405471) (lf 106115691405471)) (node (lf 2089183) (lf 7010501416418004992014) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 9002803834970951778346) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 1071960077756121148) (lf 9597689991)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (node (lf 110514274869385) (lf 139651802185806) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461608) (lf 93469628776486) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 927820697673220230) (lf 1080956280485314600) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1089971177395601554) (lf 131951999451166) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12396716473473078755400) (lf 1062972118612672548) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107217) (lf 129755526299716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850651272) (lf 131954482479180) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 103916399648923) (lf 12482723886) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288921) (lf 8781397851398063046664) (lf 6510288921) (lf 6510288921)) (node (lf 1144052310303654074) (lf 7674692301558441803812) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 22542605918217) (lf 131951059927086) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260913) (lf 8265042167208377647162) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925349) (lf 8781496933888400261134) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 9002866885365735079978) (lf 3391789) (lf 3391789)))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 1099008063799459948) (lf 84122371432583)) (node (lf 61026184060967) (lf 131951596797976) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 17046683768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 107763548586026) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 13086851118) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7379535391378320605224) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1098994319367241776) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 17181818990) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1810581) (lf 15033172035) (lf 1810581) (lf 1810581)) (node (lf 1548349) (lf 8053686318) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 7010609499510527197192) (lf 1007699) (lf 1007699)) (node (lf 9445881521099197104318) (lf 8781695104366632828964) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128105521160359) (lf 927847086018904128) (lf 128105521160359) (lf 128105521160359)) (node (lf 869299194305118384) (lf 139650460008506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 107762072190996) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 1153019372953288752) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1153025970023153712) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 13825605710) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1026937276495052932) (lf 113263120072776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 828760197903564820) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 1597584) (lf 1153051259596275772) (lf 2885804043)) (node (lf 62125695672361) (lf 86866519244830) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929432590) (lf 14966669354) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 104465550524466) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 11275272232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974931) (lf 81372987424776) (lf 974931) (lf 974931)) (node (lf 134706416615636) (lf 9002776810074652622884) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368227) (lf 10201727000) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 7084387493895012302902) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 12349194254) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 1153024869840420902) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1098979476094484530) (lf 13221568645)) (node (lf 59927477723179) (lf 92369177608216) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259986953) (lf 15033172044) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 96768029491236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603750411) (lf 107212987891742) (lf 1153055658179723332) (lf 25840603750411)) (node (lf 1080969475564863656) (lf 7379562407478526738462) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 44535523156041) (lf 2097235) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 127555966140476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056275853262856) (lf 1144019869408149568) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 33539064487963) (lf 11543707692) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023647) (lf 828752500516749320) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583256) (lf 9002812838871671652388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88859811120682653817520134) (lf 1008898685172187176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117023) (lf 8855446061760190873654) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 6494019603950962294798) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 846777896424407082) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 1062953978012991550) (lf 10134610055)) (node (lf 12685025453) (lf 7822320290746845429784) (lf 12685025453) (lf 12685025453)) (node (lf 128107132035269) (lf 131955623329876) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 103365233573926) (lf 1925227) (lf 1925227))) (node (node (lf 9731956873) (lf 13087604776) (lf 9731956873) (lf 9731956873)) (node (lf 4094058517) (lf 819747494782418984) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353743) (lf 140751649669156) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 129756331606096) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302683) (lf 139648916504652) (lf 1302683) (lf 1302683)) (node (lf 105015911276715) (lf 105561169854510) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 7231889363602151653384) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 9002857874867945439268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241161) (lf 954863186225037366) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028272) (lf 1008908577555447866) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 8560226076996030562318) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 8560226092389193351210) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 8707718990081450033212) (lf 110511187370119)) (node (lf 25841409253391) (lf 139648178307096) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214667) (lf 1044957718224109576) (lf 5302214667) (lf 5302214667)) (node (lf 13429734148748914294828) (lf 130853293113386) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7748434236364146507923) (lf 131954482479150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 7600923341861002149928) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 127557510299752) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 828753601907441700) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636696838159) (lf 16107724912) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575917) (lf 1008919572671741998) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 8707709954294892953608) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358904001) (lf 1153051257985663012) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 128104984289445) (lf 12886081600) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620096901296) (lf 12885524544) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 1044936280431722544) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 8707908134668730171440) (lf 1335443)) (node (lf 129205167038635) (lf 123154966970464) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217785703672605851654) (lf 8855446071655795523656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 855785094202769428) (lf 16577798375) (lf 16577798375))) (node (node (lf 1663115) (lf 10200834072) (lf 8560226103384309628990) (lf 1663115)) (node (lf 11216124835161333661736) (lf 10603577374) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 114912858300559) (lf 14966734898) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 17181327410) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893319) (lf 954870335869190202) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 11543101484) (lf 101717107875993) (lf 101717107875993)) (node (lf 581655) (lf 96766150443016) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 6936768495413189017636) (lf 8523817079) (lf 8523817079))) (node (node (lf 3020234789) (lf 864777999537930270) (lf 3020234789) (lf 3020234789)) (node (lf 34638576082975) (lf 9371783759039157452854) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843421) (lf 130851414065166) (lf 1843421) (lf 1843421)) (node (lf 3178773) (lf 8781695105466144456742) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 1153024870645727282) (lf 11074183301)) (node (lf 59927477723173) (lf 83570937151512) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 8855392031758801862734) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 104464611000356) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431691) (lf 92369915854888) (lf 8781713142954398154832) (lf 113809185431691)) (node (lf 8855301943827363070096) (lf 900806794946347038) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62127843434569) (lf 950356289404665892) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 17181409340) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094462601) (lf 109964249989192) (lf 101715094462601) (lf 101715094462601)) (node (lf 94902964506261946789871642) (lf 900819985864507438) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798002143725928598) (lf 8707601867903835865096) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 936849888569327652) (lf 2056315) (lf 2056315))) (node (node (lf 127005875298439) (lf 94567664042028) (lf 127005875298439) (lf 127005875298439)) (node (lf 140200551833759) (lf 9372026953419035902006) (lf 140200551833759) (lf 140200551833759)) (node (lf 9445746397716005191888) (lf 8707628892800135020558) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326245) (lf 7231970447087142141994) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 1044949475108126800) (lf 13356032135)) (node (lf 15906218149) (lf 1143997876692156440) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 139652204838996) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 130853024677926) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 11543273516) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852154901) (lf 927833887449923624) (lf 7852154901) (lf 7852154901)) (node (lf 123709085524113) (lf 1044957720237375526) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347177) (lf 129757942218856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671579283) (lf 1080980469741125716) (lf 10671579283) (lf 10671579283)) (node (lf 102816351084699) (lf 927851479636181038) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 6936768480020026228744) (lf 15101272217) (lf 15101272217)) (node (lf 141304358985967) (lf 8781505953182282924068) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57727649128457) (lf 1144014370574942262) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744829) (lf 8855392020763685584954) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990891) (lf 90169885884436) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 1153049059365027882) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 8560172059089269456956) (lf 92919001325701)) (node (lf 61026049810447) (lf 7084306415907579953182) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921925) (lf 14966489108) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957302050988) (lf 12349472816) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 5704458261) (lf 1597486) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 9371810772940340330536) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 1062972120223285308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 8781397866791225835556) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777367054) (lf 139651063988344) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 1080980466318344238) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 1153029265873731592) (lf 2056413) (lf 2056413)) (node (lf 141304291786944) (lf 9002776811174164250662) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 101716705222793) (lf 954873081829687368) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 8855446067257749012544) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 6567779561946705330196) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 7010609521500759752752) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p33691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22048db51afa35e05ea908c7eb0fe6220442287af108605ec2b585b8a3bb22043ed82f6a39f0e448e791dca35746ac43f520f8d3612aa906c5af076e1db42c88186a413045c1cd9208a3e3168c0aa85b71076220408a839f23e1482e2d783b721b947ce8f987aea413153c2d1815521e605ea903c7470e8a17a2412c4f50e8a1c223dbc7b7104a0f52804c27f201148162d78749077a1dca901c0c50959142e278850aa40313c42835197908a210a365c65f0d96465a8ffc0f1059543ce8798132812b04548e240938126001c04a51fd8e920e028fdc5150b7147e614983d6a3ef1a4c34b85e8a3eb053404c804f239947ae2d391eaa3e7220441d51b78b4e46da8f8c7af02f547be2d883b323db04a40c351eb8b7220ec44091b78f5e21fc8db4a85824e2a128f4c161017a06128f3c59f02e546ee2a484ef23751f8e3fb87e2a3cb437c1e991e39086209642287f28f4b13bc2a4811501fe04cc3d187a5110221f43d7882502f615ac28051e19076477e440887ea3bb169c39183910ea9476e0b185b121d20d9c0918129059d47660858172a3af169c39183a90ea947561dc812921d1474e2a785b8a3a31d548e7c87f11021fac1e951cd8212040c01151cb825243728e4c5ab0b3e170a8e3d1070a0147162d4838902aa05ea8e1c2c305d1112622491c1904a21f440351bf89de150c28091bda20e437a8ddc501026646e6412887d0f4946de0bd85210ea946d608e814aa36721143db51b19086211443a51af87a646b63d791ab91021faa8d4c1210e560c4a899c5ab2265469e0b08186834300bc0d051a58ab2168428451a38aaa04da315c09d226d18a631586290a7d46863a4919f8e561db286ac1970c5643528cec875233721143d551998bfa193a226c601089a19428cbc5fd0cf946560cc809d049e089a8c9c665013a094411351918c0a1a028c7c0a50b25463637682b6a317199411151898bbe19ea8c3c6e30bfa188c0f5864ea2cf066c8b351858c4607ac8b540578196015c29f5183814208928c0c19b0e060b3a8bfc19b0e0e0b3a3ffc8390ffd45f63e087ba8b93091404e8220837309d41998217042a172400181b88b971abc2e5517b884a008a8bcc3fb09f610328bbc19b00260b3a869c65d21a545d62ff915aa2db156429f50d580be071a282c0410a09213e434884e90ab197c33d416582ce059401148498c0645423c3c88110d500163c380048c3b1874369916c8f131e2400247ad8cda164a3c7c19521a919d63c787ac8b97196430985ca835706540d545cb8cea172c42a8879109106ae30181aaa2e718248b8c1950355105e1ff8416a2df017c29f516d8ece1a8a0d2c195007609740d2516b80b207128b4c60d034f06540d35135832a44d28b3c0f122811f0643c87c0a2cb0654021860f0355458e30e864ea2c3196c10b515f8cf2457633086630b2506fe2f48023037e17a4011872d02560c5a8adc7030e2545663e187c990f61f228a5c1e1032a45640d485cd0b9e452a8acc007001207142eb8224a2af199411251558dce19ea0d6c195001206b28a9c15d06cd45460ca81aca29f0ffc021860f082945360ca8603034d1f1e43c87c6a29707140088224a29314b418b514780261094088856108dd45162ac91438b42142a3fec8690ff9450638182d0a27f07cc89ec195034944ee0ca80430c1e06a289cc66f014e089a89bc66b044944d616582cd001617440d651338b3a155c2e0468384c219fe33f85cf0d0544c60c8804b04ee06d2897c8810f5d44b630e864c81a7180432640d181a200440694e2585fa0c9a4fec9fd1c4a131425b8a1493fb389450184bb13f944ae0cd815902ba0b42712ca09141a12fc4fd4e059c4a38141728f509c4b0b8c1738e24a253011c30c81b4a24f083c10386030c994496293852502b62af6053859295071cec1eb8a8190de21c43f7478d95062a0455f863315791e2e43988750f161e3440587ab088e147c09a512390e64486432880a959b16ac2ae84df0b812a16060911895072b34542863115052b3631a86371599195637586538caa1734329511f8de20af288ec5ab09e2155c29f511b83aa073469e511982ae061287dc5ad21f5445e0c7818d03223bca226c45b089a14fa88ac66d0449444e33386a0a2230dac887c74d0e9617a2238c161004511ae238852908d514161ff85050c16105a334c1950c1e06b2333c6690cce164a886c4790b26199c259510b82b2056c01151098ac20532883c83d220b21f4412510388ea1212880c47b096543fe72081f31d0943f60ca819704191d762d7853f0eba164a40cc78d103143e62ae85ab09a243e487e857d0ece16fa28dc5210a361d5287ec5ab09a243ee21084b0a1f310842d584d1095943de3a4876e8d531d2438382d08d4f1aa42eb86a6a1eb16a42aa811502fe04dc879c7af11021e8a878c7550f6e2114444481d844208940ae866d029f19bc2c94147829e14b40a343658876102c26787fb10f620721b1c3650b220d8a877c6130cba1a42876c5ff0c9943ae1b883d2a1d3058c0c350e7870a439616182f6a1c7155439b50e1871e436a2b2c1490296020c192450f89de143c2b28500a1bf168c2a185970b7143760ab8186a1b704640bd409b8136436604f8592a1af178c2e790d5807e06b2869c19104fa0ccc10b50d181e20b3a867c18d0341) (ReplayFast.packedGroup 6 0x1d6e2d3875a8933169424c44978b4a125a248c5a5092112562d284948fb31fdc3ec4803908a200a20fc869083d1e2643d87888ff721ec3fd47a190f61e823dec87b0f79203e432880e905b21c4416483590e221ba417c87d105d03b643e80ec901b21f440647d790fa1f5a3e7c87d0f9d15de44085768fcb22043f247e98fd22172419c7e910a520063f48800904320e4410479990721e623c9c8390f25001643c8004906321e442d4577906a15da417c8370aed148e4198522905b20bc29148039062148a3cec82d0a45107e401841e81db1e7407652d18e3e49ae3a1815524d54b3e30c81b7831e06da2dac5a30b694b362ff8712a59704640bdc5a902f54b262a785b78b4616da963c01905a14b1638180f306020b3a961c157258304740c347598b4e1d6295fc72121c543862d490e0a533158494c51a78b62469a8ffc19b23fd469627891a4a30706648c1516b832e45aa315c1990c552a162d88a84a23316c488c51418336450288ac199222943de2d790f6a20316b488046a983361aa2384c4f50e1103de27b80f6835306540d441c7832e071a0e4c197039108860cc82208b8b16ac2e245c38b56170a2e0c5ab0b8116fe2d585be838b065c0e241c3832e070a0e0c19703811436278850c8a1313c4284447d880611f2209c3ff082510561ff8414895b16b425645c78b56171a215c401085508a60cc82288447066411142278332089a112c199044912be2d684ae895716b425544b18b5a12c2259c5ad09651dce2d787728ed716bc3b5476f8b5e1dba168c19b05a10b4e0cd82d2859f066c16742cb83360b2a166c19b059943460cd90d0831716c40c541858b620612874c5b121d1061e2d88186831316c40c4476d8b5e1db23b8c5af0ee120963928824a32706648c95185832e461289cc1992271452e121914aa57b02b405492bb8046473408d8148a45f167c2d5922ea573167c2d5855d09ba170295bc597237543762d890dca56b05740b952b381fe04ca211c4230a7d4ac62d88a850152035c0118123223105e60bc857309254abe21084d508dd4ab60098110a557491c39b51cb8b5e0efc8e551ed877e47b2945c5d90c9d4a2607f928aa3d316840b9810f020e474a098c6370261474e0548022908716b4210853e90170b9c79d41058296053408292528f5716c48f447a9880a11a23d3d1c10881141e2d191d3108620fc422887110ea1e9c9444445a4aa1cf2098c4f100ce155409885210a3a04dc3d487ab10ca21144058875088a1cf4202870b0a0d030605e80c100454a262aa80670c6e4a22954c11d245916e62d185b8a54f138404281490a7611ba439c7210e6d04c627885550c6e4a9439d851f10e621d4432884510161eac2228131080a03e428452a58aaa019c31b8137233a1cea951c5a9022a05ea950ca8107a14a7e26486c6a53b03e4285480990e2202294dd21702614a269448136a53304740428148a4bb169c3a1925ca52f1cec435887f9102169c43f8754a52b46c439d52938e86169c1ce87230ea947ae2a68743074647aa901c5b10842135490152918e421cea8cfc5b1077e467a947c811100913fe27784fea51b49ec1ec528b8e1e46ea92dc5a924b54a26290873aa167101c85944478836111a943c6c910de21c44305271880e11023d7c3970e3e16a408a855524e21eba90ec5a9243944de0cc9136a50b045409950db8b520ea486d52618b5e4982941c147250305240908324a41f10849075273a2421ea28abd27310e5353e02d80ce9a83361c6a081d11a9d2046440881090bf169c38f885e827306648ab413182721454098527f874e49ba42fc6890d8e1d648ef885ea4fb1f6c3f5527b826649e690a87eea4ef1fd41ec5275851e26fa939c6c710c72194431527191021fac43587a307ae1cec0ef8136a4df06bc17d50fb89a643ea8d7c5a9235d49b61c48115235b0f4c8d691c4a4d70e8c878c5a721e1499e2aa9266a4d3495439b51d18b4e4742920d2410e6d48de2a692368f5f1ebc43f817b0aea1d52933c1332343467439b4311875a16ac3bc91a0861f0c3c29e8310a1e343c40bd5265821604842ad814aa4c715fc2c08366a3ab16c48ea52618776468292fc7eb21d5497638f838b23a1496e0bd91ad07ad47b62c0857923d949660429108a4af16ac3bd922ea4ab4414436525380f601bc01152518b62055c0c28a85017a03748e68148a28b13c48a2524f85ee0d0c926c7dd0fcf21f43f3524b89de101c27e47878f0e0bda3edc8810fb540c61619030a3eb167c0ab85b1023a157c86e91190b860f7c1f191f502e547662d091d8a38f13bc2cb90df0e1e471a924c7370f0f1e1c3ed5247a3be21aa922c41b105722044158522a4871c9439485e8a4830b94099514389e2450a91fc57523ad48f62d584dd0aba16fa91dc2d51c7548e62cb870f237d1fd63fb87f4a46f437c421884510ea48d63878736a467221c40bc865102d48c639090e4a45f138c2e2522d8b620ef4874522b8aa218c439d5229875a0dec1f7522782ae47ba2dac54b099216d2912c09b0045488e26d84b0a43f16c490f52218a6e14f490fc3af21d147ee3f587f3110221143d7884323f605ea90ed1d3022a211c0bd87b98fee1ee279cc2e31e71486e3d9921985ee1f7e43887dea42f20fc90ac8710f4d484e2cf850aa36f0f4c3a181550fd6)) (q (ReplayFast.packedGroup 6 0xbc4774823d164150965d98ac90752317aa11c11727560bdaa10d4171d920b6474b541b8636502ca108ad118de506c5e05421864205741d78187283f048c9f6541d8266485c2dc541b86f61c8c08c83a927560bdca0b82d928361c54764541b87c6506638a8ef0a82f3ac41f18ebea82b151ca09c70f0b364ce2a08c59b0e1e1c8499c44ff880e13fa84ec40721394aae9558754976b1c7c3908bb4a81f1cdca06d1b10b6d292638f87211491502e190837b07624f3407893eca813155441a92150e76148409954078e924f343b694058e0a4342a01c70321a15006190837b02ba0fcc15080390222006407893ff86ce44541b153fd801208929fdc2d51c954fe61718e38a7eb4fd474a53f789ae17129fac2dd1c7909461288138a7e715ac2b490f0a7e30b5482353ef87d2170a9f6c03902214f869f08a72a7334fb45e2939914ed4fb62a3871f26721cdc2cd886b23be2eac9498bd8a7d7101c76853e98aba170a9f3c70f14d14f962e183db0a5a061a9f1ca4714e629dc52793d78e42151c38793d6a7c32f046378bed27bf4a4c1ce87d1822e0b0c39187d0a7bb29a45d98c5f27b7316c5f193d9822e48663909293073a0b0c3e8d21911091f263e487d0a7af4aac94953d58842134c23753d3871e04649e8d10d07a54f3e044831f024244229e6c15d273d1046208810f23494f2e43f883aa793002404653c78a8a120a9e2c6890eb14f0e0508022a7830eac58f531fa63e125a9dfc74307421d529dec09d04494eee91f883aa7730bdc3ed87a2a76f100c2c9443188621ce29dac5970b6d4ece34d84aaa76314a425551f3a3e6437a98dc3a126354ebe903876aa75b19bc0538224a7571f843ef91b321b7221486d53a98c124e9e01d9150a74b1c7c39b53a38b9e08929d0c6430c9217a29cfc74906cd4e761da92070ed94cde0aa9336a73707647fe53998e42045c986469f90021efa34ec69f0d3a17a29cbc607082905860b080c703094e5633f8eb8a72702cc9c1809a885710ac29f52db82324b6a9c8c67f1d9d203e2cd9103101e13f29c7c4fd24aa1cca9c6c8350e754e2e4018874a71317fc87693878bb21c4a3dcc7b910ed4e168cb85b8a7071c043895381823e023a9bfc7490ee54df6090814ca6f70b8c71d5379884212aa9bbc075023e05229bac6330e794dce2b88488a6e302140a3457788ea15da9b7c52b0a7a05229b6c03d08254dae29e814aa6d3106c90752ef8b2e150c261840725dd4d9e31b9290a6cb442c0b953638106051a9b0c11d0f562a148e64709858e1c229afc60f082d4d763909236a6b7047488c53598a7a05329abc81710814d5608e814ca6a712e49074445888a14029a8c4050e354d3e1cd815525954d3608f92baa6970e0c3b65349873648c29a3c54301f24b5a928c11d24a14d160298208a68710143859200a6830efc0c3533f89e2142499ec03d261d4cee40b88870eb11126203859b089213fa99cd2690a014cde1d192a2a66b045c09a5333807a1052998c70721a14cbe24892330ea54cb604c80b2a657220c994d1050a014c9e29e8186a64b1cac1df8772a5b7055496d53158e3e4c52991c3bd26431d243b6531f902e1ed298ec54f01fe4b5a98dc6890ead4c6609993178a421cda98ac6870ea54c4e2b88752a62315d43aa530f813602ca91fd12f23be436e91f90daa61b1c3c07f9266a237155c88d530b88f21a5425553098e3e1d4a983c4ef08de11ac20c84050f3a441427e51c1a38213f2982c0a1226d4c0e00287ba8f531ea427e5301806202cc008808ca5ff1d0c97ec71f0ea94a76385929c8953199c254847ca5f7072410452f9822e04da97bc41b09254bd601b8412a5e7181433d52f18b3e2b32092c12b0249441e88384fc8907101c27f8483101f203c41352d78b2e4b5a974ca8501b602a405692e8a5df13fc88292ed907a16da3d3c59b080e1e9c27f52eb89221b0c433c81910cd4ba688c92e78246008a972c18502c60f0a971c52d22314b863058414a5bf1e2c39d471ba4aa13f238ac71b0ba21c5296ec59f0b814b6e3a1839b21e14b662f990cea5af16dc41e910523f54b562db91070a014b4e09180f6a567189c0e44339867215da953c437105549d63008414a44749d43995211906a484491184050e1614323cfc0050f3d49fe08a92b2a4eb147422052238c621cf2908c809106a18c4220851d0e75483e23a8490a3f71c3c28051f1808210528f5c689074e1d628dcd1b909fd46fe3438490a317009407e806b0f121e428b0c033006e14228a3c12b2253015429f511b8b3a16fa092c125004505e62d28178820b156c082436587f60d92886c5a3242122062d191fa8373063c0dc478b8aa61e2a43ec007228d20760cc881c90f71584953487982aa47aa438c72324fd21be2a791f090d3165c8df47a58b521e92432c5ad221919a601d866890170b94405485d89a6483a42dc5ad2445214e14a9274834317ec0d048458332462a41cc1d3223520de0eb91288fef06448b0417d8b5205f20d8c18f036116f62d185bc836b063c0da41b3831e06ca10cc191043108560c88214842f064410b421b8322086a205c3fb081510361fd840c88130fec204450389de140a249c5a509251406277850089fb13bc27e45bb8b4616ea3aac5a70ea906062d4818082ff16a40bf47578b4e1d5a3a9c5a70ea5) (ReplayFast.packedGroup 6 0x26245248a470b2e1c3c390873710ea465c2db93e30eee29bc2638a5c94934d249ee804894871c3c778498993124f9402483212692483418d92370e3a4c845244989a41a01242cb93490e1e0c8405b8a6306364fe44c48a430e6e21b488284fd14ba101426384c314b63a545374a438e4229245218777098e29129fcc5b7107e20d439b8721148d26269ae8988a7cb01249a483e327bb1c3ca0c538b8bbe1c5a74ac0872885012619080b726924834024831b1d2a4e2a9ccc2d705ed3a56531939907620edc5d98ac912d62f8a175ce9505d60b6c16b8e3c9d2b379c74a82e11c714e665da83e307b629a45d993dd022e10c42ca93991d7d4f8608c9218a7170c6c5d9934927160fa41bd8be312d60b0c564930305963a7a9c5c31b00922ecc38a938b27c22b241d28b82a7c325944b3815721ba4c0c0c481270132008c0568a1aa73316e441f8835242a49029a4d34918b54e2e6f68eb105ca3b229a4c32114e648342cb8543063603fc5e081172839474e05691d2a41b02dc9068c628d3f1a7c20552d382be4b4a99ac39b0232471c0aa87e123660602993c3af03114c7e091921ea41b483419080b714d9483605b8049241a3152981c12321b94836387920ca5cf055c0b9520d81fe1c546fb51bf97ce471c5dd4c89948e0b0c5274c438e9248843b6449588ea12525c2c2cf06cd25ae8e3896b269d295e09392e693cb131423a841b237d200e2a3855114ad03b63bc80ec8faf0e0c91847d598861a2c5c240ed81da170c295852d2419120e9c5873a85d3157426f846e81db16042bf83b7264e0edc3b640b786360c8402480ed0fae200c05b85470e42120c2cf84310e1e0b0c4f280ff022e1c546448e1b05d21ce416587d502b21f6c0b9923107d20e6c9f48ac093cb1c3c2a3872114ba166c4f292b7880e49a693484fca38f04649a449e58b3e10c44f293e914b527963bc93e2816f167c21887150e1e02dc527480381da01242cf84310636200c5f1859f24ae120c21882c313ca05cc0ac80af059619fc5968c5718660dd4339903a93cb167c92b85ab07d20f6c1bf85c50b86136429289e5059a0b2c2ef87070032470e0ac904788fa164a4f2c67f05862b245968c5718660e6c3399042900701242418803159125be0ac82ca92d746cc3f048038b3e012421889e501da04643eb8721058605541cd82f70fc246cc96547d798b60c8402487d701d91f7698f81808faf120c2cf843114e603fc2a48bed288e2b42174ce1b05d20b2c1b7850382b205ca076c31b17820c6c0768bb28907167c0ab817307d24f92218c15d06f605ca175cdeb05aa377a076c70f00920c8418d8715148e02de07f8df6809310c418d8321090601245d98a6301f2471c5dd40498642120c53193e1280203e4823804918aa2f8c9048a6880930c840e584ef023216a439092b712d629b44b78be70e1e0b0c0aa839b24621f743f087d7220a03b48cd91b310062e2c8e182eb0a064cd40c080b7034200a40249302a56f165c08c870f0a02208c3ed92b72692293a823cac915964fe45194431a7321de4190859f0b8615049f493e109061c5418d940123fe03e421889a9208e293c52393e72881411e4ee8a1b0e4204542d4870f0e7251045ea4431a7321de4190859f0b8615042e284b527d24f842418715063650048ff80f924ae1364a24904708622b145608acf159250bc5635047949e4f9c1619046a8932ecc5de8ba917562ebca17c631285d10c608a85a901f21c842188bd517c61c3c39c44318e42045407c815505860e6c17b87dd0fc21f5c88291b3030202bc2188c4101722e0a218c7210e1e470c2188b26a88f05541cd9445823243cc965541f81aa136406553e186424f849cc4483a7320c8418d940101f22fb45e08a730906318c9048ad127c3507c9054483864229cc62d854906362f04a008bed05864e648ff80f90b3e1de42e293e9096a309c51482ad24ae13646348c3b1896166c23a841b09054e66a00832106364e649f054438c961384235544185863a729ccc31b28020c8407c939927b950fe390871f17894e663879398a87b08b411d82391f8950ee1198235200d04b6077812ca55b001c9565439807e50de3069150a86b50d41d583a1154550d654783a3167950cea19839d07522a42a19c3a507320e9c55a5431801200640884a638a9a298a39cc4ef0862208c4149105105619d44368135086e1ce2a17c41b0f4d50b608a90f32545143e020841689071e9c24186bd1fdd10c6277850f0a0650b409a87a30cea20ac43b8430a85b10cc21e882b10d61ce2a15c5690b7150a63ac91e10b6d298e2a3855514c5509e2cd850088c31184228853e8c43188430f853ea3870dd48e153fb94ce153c62953f18b3649542804489901a12227bcc23304723ec279ccf7927e23ce481f53f185b20b747ac4f799ef24fc484d53f5a7ea4fea9fcc1170e1e4ada9e5d3cb0b6d4fd69fa82d927f1508e304825f22a1277e38f872113bd506e2cb9338a82f045c918540b85aa3932a00d41b28160c841bd831b0e2a50041c183af07c6505c77882d90e1e4f9c5da8bb318be508c5645421822e04caa00d40107da1c54a0d940b06420dec18d8039022203bc078921f06c6509c1259421284a1c3c9fdcebd27f63a72a13c71506365084a12870f1d7a3a7474782d51c96078c8a88e610c12))) (q (q (ReplayFast.packedGroup 6 0x539e1ff8401010a15842344f8789b6100c20093b29ac334c46b08f27039e3e1aa72c1f72299538e2d08508a9c3048429f54df9bce0b746ef504f85863cc281ad0351e8a0b5482754dda2a20a848b840bf817e11ec25654db89b21712a6bc5430b6d523e698921da91e3d021a0c59d0a110cfe1a08575067d27062cf8fce937f270405c89be99d715a42ba921c999f535c59d4cc9800e00440594cc19992330411c823f19d53306660823d199d31c68be8c70a9b300f43038416a9af2cac3438b3491fb23f447f85e89a130884111800929a5340e6848d03047e3362a6acca9196208fc6474837833606641b54251813a09420c7c18f106d31ce07082b498e331c463951ab8bae089267fc3d723561d62671d10d07ad332667f8ce304763322a69c5cf0351533ea678c8ea9a3027411054cf993608b464b54cd991e32c411d8c9aa9970c141e4517d8c46070a0d8d17d0361531e0aa92a29a8f15446a34ccd8c0607f401a81a898ef175c33e4c7198e231dc0ec8ccc98e3076c6384ce78dbe4662639ccc118e6077467349eb93560e244f54abba98e2aea5cbc3a3172d2f2e32d8218955716c45508bcb07560e845554bcb8b5e16c455d839f1795530e2cb887898e3077c6384cf98c4e070a5a8c05903812a86a6185af0b622a845a8839715212a862d785b107120e2c5504ce1891e43ba66ec033011d31d667c8cc719c2072c0e681d919ba336c63a54c980a6071266fc0530381336e0298623038932f666d94c9197a076c66f54c983aa07346664cdb9982339c0e88cda95bf1a243438adea5b701140354a7b94f62a241d28aea94f70eac1d38a7a86731c8c96d4337866e0ce25adc39707220e2c5514aed8b5e16c457685af0b622d6c53f83a315fd2d6e2d785b107120e2c5444b4b87520e745554a938b5e16c45a58a9307462d6aa5cc0472971531e1cd8bcaa98b189c0e254c38b5e16c41ca8393070e2ad2a60c6130c7552fe0258283297152f625c93caa9770aa43be4aed95da29f41cb8af4a973186c0da429d812e0a72066c09901994ed62a193b4a96f06d4a5ac63b214f20cc3e247c9809e033214ec7c9053940ae313916a99f333e467081db198d3f3e2af85c284e309c480a8faf04fa40aa186cf4720d2076c7fd42f5868e0c34166427184e2429c1358fce84e3099c1388fe685e70bd429082f2a96704ec09654b1845a52be01390ce849b18241268680848f19941239182a95b11648a747c98f92086270bd4ad1c2e0b8479854ad85ae0b5470054ab8d1a1d5aa54c41b097a124a4a4c94b1292008a616c55f0295305660a8c0f097a30b2a53cf4305b640ca605c4c71815303625d84bf1819302e26084c91815305625c84c3182952962a584bd0b6d528e2a585bc8b9717b42e5531b8e864c6aa50c1290766062a288c8871112205c8cb84910a2216da99dc68713ca1c8c99d549f8ab601ec0868148a93b042c2d0855b0a12142c30580ad01521054042934d0291526e04e8228a93300dc300845f0829525e7738e8d0d7a3b82a28c71f28a1525615486a2a927042c284549185420ca2a47cd67039e3e32976c86310813fae15983f29a8f130c9764d319a8e076c0ea81df1a61351e7f581dd03a2351a7f5cfeb1a693eae7d58fc31ea208b48024fab9f5608bc11c8f109f573c9c1198faaa91b00cc048548b81a20182a44c0d901ca12b2a43c54d098e503a7efcfdf04663dc2a42c1d103aa3c7a469c62f002e003c1ff88d111a6022c23686311195520ea4194851eba08f47a55485847208ec83b54839e42404411f8ffea90307440ea8f20a5ab150c96a5017807644f23ecc04906510bb641487d905d93c5e78b8f7504623cb27e8c33b1cf53d867e89017045a08c47b09419214951fea06873aa8fb19ac1115295846a37ca7f5c1d71de93e8e2a68633252a16e279ac1f522793c1e7838fa31fd608b479a4fa3846208d478d4f079f6a3e8c11d8f06a8f740dc70b82e71e6151e630481a6a8ef16742ab85c2a8eb187c39749939326131c4c754738a9a16e2a38c5990b6d51be1db80c0a8db166426385b6a8d72a14a175469832e06541055467807e010c28454658bb6178435253f38b4248029ddc1190e4215341d493f3253b4eec2dc42f9906a485494e4193831e064c17c4489891220f2a31c0f928c31684218545f8aaa04ca94ec555253a4afaa2ec57109214a7694e8132a8b71c0ca2cc6050e25515e16687070e0a1db2a2ac7130c161422a29c57f0b020da2a28c737248e1d4aa27c6290391513629d8127095a11ec011544b8cc611f2a24c55908dd10d621a882aa88f089433586650df139de13482731ced397e1368e5ea8871ddc1db83f2a88300e401e850881834c0c060533186d24cc41b1542fa21647a2060c0c108e34c0c0c58189024e11c2921d2430ee1508e2d090dd2606055c29681270312142404c803d004550760ad815900fb01f40388022a83300eca115401873642a29fcc099019d1bee269869b0df54f96334820aa7c7153c2dc52b1815a4ac29eec08701d11efe41987bea5db101c2cb9103101a4bb29a4c743279548360b18188a3e714b429d846c949347cc96549898852030c25640b78be6433c8be81b480934d249068321016e298c02489890e1e165c07f8501220a21b4414867526312626906804926920c8405b8a630636) (ReplayFast.packedGroup 6 0x315aacbcc610a9a560c41d883f225e4854ab9928518ae03e4a309596ab334e0c38982c706cd565e5f594c7073e2e3aacad14f0a194cae4f38a2714320e8c38f87430e1e4cac3aa55938e86130c9e55591810a1584a9792bca8232efca088c58ab1f2e9c9f08bd093bf28644ef94149407130c5014bdfa3f62f7aac6c70b2b17156ca955589884a5532ac3c07308dd56166758754ab0716649f1558186360ab4914557fa42e4f8aabec10b2abe55ee8b08148aaf30a4c4e9557785260e1c34583d10d8e218c3f8557586e249725cfc11524d52d6e387953a956b0e3c1c48b9e95532d6c5548ab4aae75484290928899ff0a4c38f8689072a33faab8c68b09294a1e943873aa4fb0f5c93e82f6aadf0dc49365241822a1c7c1cb92412ad344bc8ef9568aadb0e5c8d7857523a1475e08b8133288a1e8c2ba91df23ad496e0aa838924b54dce2b49372a4831fac92083d2a513166c944556b820e043c01152418aaa21ac3d1924090ff1c7c1cb83d724b61fac2ba887eaad30e5cab3d2fd0aea4a8aab2c67317d54fb62aa873aa40f15442cd84070e1e4e3a821c4750836549a7e2c199013a008a7dac6410c8e481a7d6d3ed02e5373679494331f5936fe3878bfc9b6b37346da82331b7d0cd67da8fcd20860cd483b4fb5aaca3f141988fb4aacb0cec199903aaac71004279853ea387006427b91c28d8b19cc36254698baa177432694688e37151c38d5199a33217f463b5561a08238a416f90a0aabf524c2ad92e12a554d36296934c9f5f14ac29e872b0ac93c5e78b8faf047608b47f14fafa04e08d47d742ed85da509aaaec5cf0bae1942aadc11b01ed5566292853302954dae295936aaaaf047c03055558baa17742879554a5031584042928126e1555632791f2aaa71b7ca0c8210aaa31c7c93450758a6213d416883149adf3ffc6b781df20e9553e2128060aa170214a8594f695530e24554554d88de11a43008416aa9716842ad952caa93013caa3c031011d55162b081490296022419252358a8e48d2aa1c5612926042c22c81489427131c25d8a12aa83170c2e084dd0efd4706277859b105d25868e084408f53151c38794130e6e03e44368149220a14ec3d447358e6a144c39e4449898a18c4224495f821625844af91ccaa7f1c7c343875924661252a9ecc232a6a2ef2a9dc59b0a8e54ea8abc70f0a8e0a6c319915726e954ee31884070e371c6c39e55398e1e151c5d48bd52a6f1c8492491c6984b30945df8c592a6b1c8493455338242020c18f814caa6322e445d8022aa5f047c03b8148aa5b524ca95860b28821052934c5510b36101c3879268aa57042c8a1552997ce48645dd538b8b9e4e2aa93c71f0e861a1c99755258e561c9416755238aba13442e055218aaa03fca09551f8316062429685810b81448e28583410e16101439e91230881547634384bb0d894f7627093dca96313642e085290a5a12b45a5c58f030913fe2cd84fe81df049c077802295530e141c58aa8895315f425444498a8a11223d3c5450f4d2aae1c88b4a95272aac5494c1598163052606c4c1181950ee2ff9162a3d71c8c8f552d58b2e4b52126c665049950d60ec94b098870ef46215433845a50ea9fdca6327f54be6a1a875128654a462aa9290883f155497c43fd87fa107aa6dc59f29b552ce02894b29e6b00d479a48038aaa200a9a0c0a1044121760949340834316bc42e418d831a06822e4c1990b91546e89792a2aa331c142ef85d90d4a1c1c3b95517823a487a1a0c557068130b63a1838b25f91b2618e8121185916d62da84c91082218c364516d8e521c9490391f70edd1d8e278916c8c4b12f420d8490894b1d8c3ba911d0c4a1294352551589e21684a89c5930953028c2545511823a05343d59252aa0b0ffc2f285d30b425412a87c47529510f3e75183cf1cfd3bfe1ff84010bb6174c2ac8efea9e341bc82682e31e8535861bf94f0861b02bc1868d6126c50c361ff94932a1625f42e985e10d02179438c94d7061a0acc837950d91c225543398976861b235c2e9800f22a20c32a85c5db0ba61944698864ea9af1c3c4b34d6181f20ffca49896729ae165c6b08970a9af542c4be870f0a02441441e8d6112e2535c25a94e712864bbc4aa4d618b3e27044aa9257159a1de46b08976aa17150c2a3854512d224fc95c90aaaa130dec0ae83b1273d524e2d09492a9f7155c2ce9200a163100c2f084010bb61364a7d50ab87fe10042ed85d30aba137c77fc46708d2021c3274d61930625f41ff85e10bb6174c3268943098a101c31890ab09b225743508687216135066b08d4103ae077477f550787fe17942e9855b2a0b1c4c90055038e9e164aa80c08929ed42ee85c90190d6642ea96bc54d12c2253c96b92ef096a539c49e54ff8a9a4b5aa7ec71f269153ee35184aaa9f30ea485054878e1e51ec16b90509f3f1a8c2594efd9b0e25e434688f69b0f1a2c34389029ac3361c7cf81cf1edd35362cc94869a631384a7348399a62358441c8efd03b23532a7bc3ff0802158423654f58eaa53ce290817aa9e30a9c1fb54ef8dc2038c6988faa86b70d6c2c954eda9d63eec11d8fa4a9d708b411a8ff8a9d3526c13154e18b5e13cc20090018e5653824a3d0011b9609a47df493b928e12e4261893a928f251c25e8938a927156ca4944898b3212e423a84892769)) (q (ReplayFast.packedGroup 6 0x130c32285b7107620448ef886f17362b4c559871f125d2e6ea308ac890df0ed43bb872b0ee21a1434d9369158d141e3eb81790a9a16642838a4710de16844cb82b30862296c26185b71076477c5278b9b18a229da5cdca4f114a0ed43bb91c107e6173c1bf8a4104463c0451c4a4597360842437ca5b14d219162a685991489141e3eb81792b0620ec89791df10de30141598f6128c2141c5ff93370c8a277a5ffcbef298e0e7c5ca4507ab0620ec8978599076a1ddc395920307e61dc474883f517fe1b3c1bf862b0636141c7758e7b04622b527b0d5832ae620ec897859917f64bfcac08b0f0a0e30725fdc3b50eee2f1c7658bfb17c530163eb886f02f23014ac1883f242a04542a68137106a20f4406883b0b32168c50384c3145a1c7c39d856d886e10f4415856d09093016ac1883b225e16641da87770e562f1c3b8869b09ca2ffc261850720c60c6c4dd4bff97aa2da4488c39f298d21be0bc8c050b4210c42cc8ba909862e744378b4682f305e45198179154e244427884110ab245148d283ff081e2ffc4d484e10e1615342cc871315a63d8438f8ac70e6e12e4a064bffa2921c4a488c9111592548438f8ad292230ed43bb872b0ee22b2434d931d09722b1a43cc71f2a4105e643c84e1122205e45ff84f1082215648a291a528c20ffc20791c10a9a1664527871314ee0e8c3a18f610e3e4f2c25c8a60a3830ed43bb872b0ee2452445091f69ec31c9c2f395a49a8704944214bff9a862ffc53b847f8e3e15342cc85a3149e29a49f3815507461d0c4ef93cb1106441423f91c097ff1d445ff4f01873e3d826a1c2b306f610c41d695812452498c38a80ad015202bc0cd82c505fe44f451b8a69114a28e40cf80230e1e3c04796807303a6350a0bcc4e10566153408a9583107e20d490a81790b4210442ac9145234a5414385840f0e264e0c2f385df026e1cd4031862f01d211bc95780990a6a10948e1802282f30acc2709583107644bc0bc920325ff4a6499b92d7aae62f8a94cd57318bd480e1da87770e561dc41fa83f31d223b74349869b06360dfc8ca84b9034a39ec595822d1c9905e6ac1883f242a20d441d8811225e045427082b30a9a0dec21883ad178e0fcc2be9453015a02a4057813700c603a49d180b5082e11ac31786d30e764de428e871f189e12e40bc4911980a45148d29461081e24445234c518746277a488c5992b0620ec8978b9d12221c4c9c194c70eee1c949a54c05948e55cc5d948798b3227746029145234a0ffc2078c512406293c3898879229229da901c70b0a9a560c41f88350e6e1c7c3898a2d22931c9c2f385d90eee4e72628c37b02ba0eb4acc4c0597be265a5ffca690e1e1c5453b8a4f076a1ddc854839f148111fe23f84fc97f70e7c5c14bdf822a4a2450d4bc78eee49825dfc3a127952ede0cc8262974f14ac8a44b9ba68a02324f9c57f0eee0ec43b783f328a60aa431549e78eee0ec41f849df8e3e4bf4ac28743149d256e1d192fe925f4efc54f46f9949e21e453b464587562d3a23cc6450df211e4340491387624c82488cb9d154e21e45e247d7ab2e1f5c488892d17fe24bc489936113e5244e2a685992586047448985b7107e20d44f38ba10e42551491a954b17f5244e2618bf1253227ca488c11d244e545c90589110e42244c07c810b12b65054628495b821603e439092c30706047488c85990a9a50445cd84b913be4b5c062895b26c12e6e2a685b7279620f43a1910517bd244e48887211226552c6118a71a4d2315a489d2991449244608e920b2a2e489c9618383176e24444898b9b177e16642a6871f0e864f2c2618ba713b629669b0929893cf47544f38bc68faf565c3eb8c0294971c7c9df49e78a9a0e0c1df94fd18091f5e3eb8c61240651ac53289e706f6315c4bb89752b62043c1db80c11449279e4bb897524062994a358c57021e1c842a6859914320e0c1db83af13ce29c452c95931495279e0878a19076e045c4f355b194de31b49ec8beaa8df1c7c5df546ba406055c62b8c2312ee25d42d09423098605cc1ef83db144a4ba483152038a9a16646118a458e1e441a3ebcc610fae2994522837b18ae29bc4bb897517d6104408b9219144a51bc63649e7807228641d7946b144e48644f34a4598ae25dc4ba8a25082251aa3ebc70f0fad28660ab95b321b91f5e2a68599244e56c450c87d701f22914390873710ea465ca3884b924062892adac0c52231480e542897712ea315c624956b08f6480aad9c189013203ba522d227148a4c662a685b9107e20d490a93188faf15342188a650e421cdc43587db14de25dc4ba8c5717d6045c3eb942294cb489c5de4a198a9a15f42d08a6517624afc43a919728e212e450c9203187d56c627c92270e2a1f647565597ab2e300aad7d3cf250156b639583b502420c740a3814b0ac2569aad4c10b2b5156ae21080beab53524c2d0855b2a56541c8ec803d0c16557c389952f0bce442aad3c03107de0c5c07081e900a6023a883c4c3080e441c2db55a58842210c05f8124ab47183438955a181f210c2acfc4af09661084276559d8b5e1d2455e8368ab37014c0e4559798c22b3cacb8a6f2b360c749328c57024231842a685990b7220f4882870f284e13f407c840702961584611559b8b322ef4390854d0b7220ec897934f17d60dec0ae91d9246e) (q (ReplayFast.packedGroup 6 0x319a602c48b01f2301453655bd87c23b2aaddc555022a04d2adcc0a7045156de2128762a31317448c455b384723ddaad8c2d51e8d122e2d08431091556960cd82c5037d122e2458a20ab372eec18d8b12976b0dfc33f448b976a0f340ba804d0b4202bc245959b02e602a40ac8be7166219cc1ba9095212e4e8c8a083e3044e0cd281dcbe716622eec3398375058640eaacdc0af07d22cc4accc6731dd5122e05783cd02ea0134356867e890f121c2b3848aab2f37b416b8e968f734afc3dc934e976b0f340ba804d176a28841e68175009a02bcacacb310ce63aa25dac6ad0cfe02bc356939d228a2ed285ec6312179564e39b951b10d543b610882070c4643b2a7ec3a307522e62a53c6330746217a581c6331605526e1fb83ef07621df2a37c3f707de0ed43be5275a5f6181c2c9874d0cf13e3e22b92749ad302bc40e445fa0ca194c2ac920122ca103c22f8f430c9e35a40e786231f1d05e60bc8874a8d7548c23e545582ba1d241b45411893e164a97dc6070cc619e296fc60d04964e0c1b55061a74650e405993bf00224e0c2e685ff25f53c06057867e976b1ab42768f0120c127fe2eb8678936b2ed44ff89b50c6e019c96f540d88b220e2a03c22904c5499e08a9266a7ab04549a553bf8b3e16ac0b4809b0b2602cc26c847ca747173c2ef8712a73b148ca2c534b8e3e499a9a2c7010e9e173c9c15255a4aa4dd299bc25f0cfd4cd6390871f15d54bfe390946ea5af41947a181dd1ad1485e10781bb0795480e82882e11e8d47062ec81c4a0db3fe483286b720d94526104959b042143ce2e7949a9fdf514c2184feb852e407a790c24508fd3c062628a0099e7182c01e84169833529c71049478c16148c389425b84b619fa3f1c5270b251f4e2d79139013a164c3a382268f171c0cad146178c0a181c28645238ba2177c33c4507880e251a144c5470aa23062039c47509721a34288875880e318dc3c5404d80e21f5c0398289009a03e44ef82ef1e020ff69dd8a76809b1f5c03880730512013407c89df0a0d0a7e25c9470809b01349dd8f20809b0bbc07c89df23fe0acc3bb816d07ee0ca40e58a4f0a9a046439085a9238e4cd416187e10fb61f8c81f8cf31fde465c435852306ea0a7ca38873b009a1f4c26184b90c2e0ff2790c0f914ee277e08c9583242e517a144ca6d0fae01c403980f90aaa277c790828918cd3c861778f0186f61ddc1d8940693bf01cc03880f90232517c3d1912f269e2f9a4ecc60922a10a261d491d680e701c414489d900e6291a37cc37b0eee0ec47f540738fae01c414489d900e603e437c871f06f6277c18d9415132e15342cc82b3114a228451b8a69021e50bc78085b7107e20d439d862f0c6e296c2708559084a561a780c4b5098612e479049df86f60eb43f389968df32f1c53b447f813a02ca039c9d9132e3c0437c871f0a9a166452788a511420e8c3a1847f13be4f2c087942f110a130c25c883514b6298439d855900e618bc9ea4f018df23c0453b4f2194b62984061807301d13c063bb8997076a3faa37cc37f149e28e437c8777132e0ed4395877105662904a3e8f008df3166437c49d98a9a03e4ac1883f242a4a12144ca6d00e21f5c879837b05121ddc5e383b11fd62762144c7d700e243cc5108c6717761c7c15983ad2b022e2c58995210756315408780af166244f4144819f1e4143ce07c8c0597ce04542aa8b8b073e3012831c60d22e1301687994c682f3466c942407182f22b2c03881790fae418c6024871a75621c287bc5a1228a565286dc6050e21418e53682ef21b61ddc8318a20a1b7155408c872118ce0ea48eb93ab1ec20bdc41a82df257d418e1bd82b328c21f641fb4f618f66436a628cfcb1f6208e478c4c0592d62f9a038c17900e22b2a5ffc5a10b2501c60bc807114d91f9e15983ee80e305e43eb8bbb00e228821a2c71f173d01c615980af00e20ed43bb872b178e1dc45988be728fa3c045c5407180e25184633887918a901c60578345022a1554633871f2a422f9c1d1874300e24bf444288350e6e1c2c8a28c5480e31c7c05480ad02aa0e8c3a192fd110a222441a91b30e6e1cec0c0870b016a25c44b68c2118aa049431b942f22862c4c03881bb0a5201821a2c36f06f62cc46338be70e8605541d192fd11061f9c1a2821317152e6e2d684210ec5168e1da877707e515b62d08479a8aa450a0d0c6370b36101c38d41798fae05e42b68a330e4215342cc8117034254845cd84790b6e20ec3ed8ab324620e6454f447989862b020d0c721135202bca908b9b03424afc38591451591068627082b30a9a21ac43a91df232e51c425c81a108f115b60bc854d0fae15b42d18bff28e2130c52d4bff8e4220ec41f87db106a471c91a898b949e518453445a38a9a16642d1870b228a4f9a2d1c5b9107e20d4390854d0e6d15b608c872105de15342cc85a32b064a7441d883d107e44bc4068835242a4d3c948841f13162ffc261856c97ff30a43bb8eaf17aa51843ec498bab0620fc41a92bf0e160bbc8a287d90a9a560c41f9215250a20d495f883b225e4d3c2cc929d13160dec96b498ba5321ddc17290528df70ec487b447995664a4c56941a1958e1ddc34d81a108f21bea497c3cb07dd21be527929314ed141e2a685990b7220ec897934f131505e628387d702f215342cc8aa71582) (ReplayFast.packedGroup 6 0x3812437cbe70e3e1d0c1d192fd110a20d439d863316260c6ca9447058d5a0dfc1f483db176a2cc433990a520520e6c14b959a891728841e68175009a1ab4057867f2b2911463399070825b1684278848b0b56155ca3b91332a0a1de43bd886f06f60574218810f1eea04b41f183ed08a202ac3828195049655ac1b1933102560c0cadb853f0852139a382c37b0b4213c42d58557226651dc3bc877b02ba10c408783e307da1144055898b06524f5438286532a464b7a382c0f925f644cc2ab95050b56409c82387051071411e0cb8309061656dcab5502789e2139c0498839032e0c24185956b085214fa4c5c37b0b4213c42d58557226651dc3bc877b02ba10c408783e307da114405580f92a0a05d418d9331033255ac4c59523208e109496f83670415262ea1f84e715be10a41b3820b0e0b018c4cb8555234256ea1b3c05d037a4474397874b0e0a0d9a228c0f9016611fc008836326620c0c18082ff063614fc89e808b27aa4bec41c84510ca504b67ba85a110de10c408780f906f60574a3b877b0ef2155ca829133025a0f94790836906c64cc42c6874b0e9a066c81380ab05420954ad2956b27aa17344c5949525f618cc90e952325be3a9a90ec98b09ce2b7c0498429243a0164259521da5f618cc90e5027a8ee21bc7ba812d0b4210c43bd825b01f21de481353d58e3e28b29d0d439229e53ea813ca2d0e3e2894754867324ce28e2096c5a10862041c08780f906f60574a3b877b0ef2155c89985ab09e205d41f79229287e04b405590272a46068c97d9061208e4b7ca47916520c653ea96fc5ab09e23e3ca7d93a30bfe11f49c18592a08f155c2d584f129661164229853f29f61bfc38985cd0e5d068e087815d0aae54142d585a109e2411c96f81950496068cab58079084a083c02e81bd0a7e4444382872ea08f16ac2788f8f0c9253ec9c193a3208d4b7e1088209296601e4a2750278aae16ac2788adf204e291404992fb291e41860e081c300ba18a2813d14f29f6460496f4adf9f1e4e24a7d412d81f250fc4c5810f0b4244cc2d584f102ea4c3c059874b0e9a0d64008812d204e548c3539061227a022c0e08adf291e51d42305061821e02cc00d85572a0a13c483093a129f619a422c8210a04f043c059801101f24c048138653227a0704a4792fba4ce28da813c10f09e24184a7d8f8f229e29127bac5a110de10c407c837b02ba51dc3bd87790b5613c405780a91eea0f8c81392f9103a4cc297cd47707c616841bd913301c602a407280af25e210c4087877b0b5613c418d8653227a2074876c36305fe412e41c8ad5160a18c47d5502798da4f545374f758b4221bc1bd913301c651dc3bd8431021e3c0407284d9015e4bc408380f90ef213c49148f752b9e1a9c9d1943923024efc87693830ca617340e1948f15bf2c6c56f90349eeb50fc4c5d26714dd21bea3b877b0ef2155ca8291330b5616840ba886f27de0fb4602904b131603e408793e106363dd4055902729f645943308263033255ac09290f32a46112c22c95b70616522a879d0f3082919862d084f10cc1409e087939d2746418ca744f758cfe44f4ae4867325f242547ba9026a5f316842789345261d262e2d0855710de4fbc909834102e6182ca20815102b610541a091330896155c909860b28ee1de4a8284f90e26179c37f911d022604944c5943f02ea155439b886b2a364be45f787b91789412ea3b877b0ef23c04057913309b24bc425a8d690ce6412ca7d9095204e453c7bac2391ee9412e97880ad128e44cc278934527464efa4a3c55724264b841a0486fa26612d4a3b877b0ef221bc14383eb07ca4bec4a3810720965714150959314ee293c51b94a71481564ea3b877907ca03e49f08ead054203e48b39593061e17340e2805d06261c7493355c58cfe570c51c8a77149e19cc1d195bf86ea41da825cc6d1c2f2fac1d18ea2928f51dc1f5877b0ef2155c89985ab0b4213c4909834102e6182c4a39441266616440ac8f8f2a464c3c12a86a7144a450470b498b9316291c90c8a769c2f3aa470b90350d5e412aac9d1410e260c3c2ec86ff038a017418952fb81ca44ca437d4770ef24bec43780f927c3564c5238a7727c2293aac9d43f24cd21beadf92fb0aae51dc3bc877b180a44cc25a85a124260d04202894710de0dfc1f781730706265c0a8943f0aaa564a437d5c31472291c43786731106203424355c3822a570aa03c45922c2105297dc55728ee1de43bd8c05226654142d095bf2b8a043c0b692fb2b9602aca0395cfa9f63e3cae6540782d2501aae6d06f1ff61af48345407a8ee1de489985ab09e24d149d18593280e11f40ca860d0936049438986ff2239572e08785ab0b4213c4987847f268a53ec3348f172b93570451c52fba8ee1dec2d585a109e24e74a7d8661a5f6181c33c86612b8f05a42c955c1822a5702ae2c5572a0a44cc2d585a109e2484c1a0860b2b8a05cca20933302b6112c38985e70dfe049429f55c58aae51dc2d085ab24261de41bf9345267d570e75486732b832cec9688b22ab7f51dc3bc877b180a44cc25a92f109b23c0435395bf0ce602bc6b455bfa0da4e24837534b8c164cca6b4cb3b16462c9c8218b2a980b31b4537834517d5122e602848b01f229b49a58a2107620dec0ae874906d213c42d0959d0b5e35a29a5c1152696))))) (q (q (q (ReplayFast.packedGroup 6 0x30823c3c2d70f0d30160a3825b29e2095479a4bfb809e032a43cc6d5009a0dec38a887917f60c741ed8c5517ce2eec387940097f721e436a871518aa26d6387907293170c5c187872705a121e61ef83e90daa1c541bf837b079a31545f38b310e1e21c463387770fae2ed4339898b214521c638783a320b1217ea49855b2a56182c2d095070e26179ca4e480587d256a236ac04d144225b4157c5a12a0e52720d1ccd919160b6c67a40718216524c1908147011200dcaaf404d809a068c03882af0b3e29a42a386d50ef217149f484b514b618c44028a6129b6265a402c407083611044028a4110221a2c05c84968dab01340d180710daa4bc44cb46d5809a068c0388a770e3e29a41578a5b0c62481a228c673164d01c603882af0d5a167c22893e90daa024c32989b48dab0124757445180e21de4516871f2a42286a10fc45908ae0844021c04326bd01c6157821f0b3e01c407285c480e34bc415682a726da1ab433f86530b3e1de41f680710daa2c1459386330ce6419210fc2af25e21ab410f865326da11444388879160a18cc42f902290f318c485948718d5a194c587863320460a445c14451a5e24db4356821f0ca615542cf877900e21b5422840718aaa2c3c60e8c5f0c66019c262871f204e1cec03895a117c5217e1488b688dab18c42038ecc88a33ffc582421fa5e21ab4024821f07ee35845da86d516b6114459346d588a22cb210fd2f100921ab436a80af0cfe2c9c10f8b688dab4bc402487790daa2d6c262863107de0e0c62f8b8310be0a340578b2c8dab0dec36a8c1d10f230a236ac63116b615545f1902718bd0abe36a82af132e0acc53742af8daa0abc4388a250b3e1dec95c85c501261bbc4dac9bb1b12281a438c2b325e240ec62b8b150ca6308c31b8067080e417497a8d66855f1b54157957318ad1b5636a89970b3e495c53746d5a08e301402486d5145a1c7c438952118ad21c608a85550b3e1dec95c85c5012612d44dd8d7f06f610c41f980f9075a4db44da8bfb16d221c45d44d7f8e3e548408a926b17c51b568238c050092167c3bc93e901261b5458a86531b12308a36ac7790b3e170c295804927d217144dd86d50b461f625fdc40700ce35fa36ac049012615541b7837f07b61f643b886d517f63624593819f0e1e03fc1764d898c6e019c6c45047980a40ee024859f24ae4bc462b8b151846166c20386370e1e1c6a602c5550b3e40ec3a88c0506f648a421883ef07ee03e41c1877b23ae2ef2602cc050ef63aba81dd2990ef23aba813c71f0e860e8c94b4fff8e1e03fc9f89374946f173c2eb864e8ceb00fc8b84661a7560ea417b445f8e6e21ac89791df26224a8a1b3c4650ca5087e339828d1ff1068e536804d2ae63152096c09901950136278812d0e1601342d5855728ee44cca7d9143204e117c0ae81a307da0f8c33083670cea087c8b2824b06364cc210fc5a1015651dc1f6815d0aae1dec2d584f10e1653ec93a913322860104083950504c6066410f956b146e4fd416783610ba2164ca3584149f1f0b647ff4a37833213c409293f506060d8429f95b70b26126c273448b945a26ec4e986330756122a33ac15d00823e3c33480b308fe00441b1933106020c0c18d853f0116112c8764367a8ee0f8c1f6815d226601047c787790aae541497880af01c64be49d0841506521754105942f00be0d9a330d47707da44cca7d8557228601047c780f90ef61de46368a6f0e3e155408a8133242a19d47b08877177a1cec18d9165162a4fd431b82ff281a308a0d1d02703461c2ca7d866104aa41c20d1d02708be51dc3bc92290b4244cc38594fb0aae450c0ba8661015641c48a791652a46068a330c66920e1117e38594fb0aae450c8138661207651dc22f83ed214a0f8c89980411f1e1de4a8285ab242e02ac8798a4f14ee1c7c1d1874325fa221441a87df2456471c52d8a4708b20c6c8239165107228da879d14301f2155408a90f322ca0c6c099921523422fbc7b08b9ca34350fc935896b178943ce05591430082541413191a103320494ab590f32b6e0c0c9fa5217932e570433989e92b7e28b41d189e8a34347fc9fa50a5808244cca3b877909e24bc405784150b9e35a670293be88bf1c2c813866129f6155c8a1903b08be51dc85283e522661de4a8281751ad202ac83880411f1e0654a569165242e55aa6b4d5c3132d117e2ab9143226612d4a3b877925e2136405793a108be35a2852c70b29f6409c81d94770ef61de41f795c505424594838d37b1d4140eea3b877b0ef23012330c70b0aae450ca7d94770ef616ac33050278e163dd62ab816d228538162e785d10e9d262e1cf8b8a90df03c416847d38b421c1628691450c2e4cca245c291201d117e33994f0809b0f340ba804d025a122c22f83ed07c2288435682a70cfe2cc45c58673214a0eac1d2839f18ce2eec9308be688bf1c2c2d08a210d5a0a9c156867f16622c4c339863308bd122e510848b079a05d402686ad0b4213c4382837b02ba02bc33f8b31015219cc3e9877d07c616bc3a4881d06d11f4e814828d17151c162458a6d022a15541e68175009a04b45f3870510de319c056898b0fa602bc356867f227a0c6c8ff903a8fa702bc5f386ad0b4213c433f8b310ce60dd47a99007287a05a43e9498b8e161684286914521ee105461086010c62) (ReplayFast.packedGroup 6 0x18c09d8089010601d4287887909ce473423d80ab013219fc213864903fa141c32194f08c9319fc07c820922a2435c2e686a30a0e41b4321c673208d18763878c56884f07242138627096511261f282ad053b3c84998421f8abe053408f81cb06f656a438a859f086204242e089c10ef61de42d583cd02ea11245669523043e4fe435391f30c92190c0e48207032a454499b824b045602ac9a694d71b423bb473c8ee91d1e39dc32c829c88930dec1f7814d023e14ec299843102ba21e46b484e708f6164c3a68449025a12ca224c6a30c3a189c107420d83e2167c4e0877b0ef2083422480f9021627cc5668f9f125d38be31481c69c5b174c2ed864e93e71124085871503e208344e0877b0ef2194c4978d6113e60f94771870f213527ce4e08779089207c40b689f293ff148c39785cd13fd30160ca91710ba64aea497c10b01f2141e97f850690cb065c0cc88391f562b52224c20d03e2167c2af85c113821dec3bc85ab0296051caac811b023e0b2c2248acd2a461164232808129261c5443291e70b224c3c4388fc5221617542ee81950bc619e435082631ffe301450d870f206a24bc3578e2c925f521c50d48718ba645c417548658e2a1dec3bc837f07d60f7c5da886510e224bc714c70f143524be70a8e2f0d7a38b2432d13d0e2a40ec7ff4449841a157c0a5811f028e551c2af81470b3e038c2e0420d83e2157c4e0877b0ef216ac43290a5041a04ec04480750a1e112405582a110f24732224c08900c603e403887150cfe38a44f983e503ea080c224450f8bb617943979562889353c484d867308922c9a106d0a503e221948ff810900e2167c2af89c10ef61de42d58175029a044c1068acd2a46143c324892f20c941c62f285e10806540a832c71520e24544667c6a70cfe53c481a8673199d143e08f8533021243f4a7b91f3239a143c0558e05261d08362af814d023e04244e0877b0ef2167c2e085ab041a408c8598d69239a139c0559064a16717542ee864ca0cb14ec299930f0166381404c912d2201408e2e985db0c9935a60a6811f061a4af2106c9c10ef20834497c2a1125d08362af814d0a6604244e087790b3e1704106821122a2435c6b4420da1fa157c0a6811f0a7604244e0877b0ef2167c2e085ab055a139c811847b20ca02cca6e8099041a4acc25950a582da219223dc40308f64732851c6210c99426e60e90750c62415283ac175284941c65de8beb243231b2832c11f0a66174c70291cd08f6164a714d53d18ad2196038871503e227043bd859f0abe17042d5814b028e55649b193770a76046c031807f01120b2c273886523ce164498782a110f2442ca6b8eac90cb1dec3bc859f0b560dfc1f583df176a3ffc38a816b08fe4c3c0598e0501324544432874f0bb219348329075183a41c43188e28a0eb1c3c2248f17164d41c6a7e8c5ea0cb1c5481dd47b05be57327ffc71518ae33d63878eac83e327043bd87790b3e157c2e085ab063a048493286c9029a1c5408481f106f605741d6922901ce096c790836306d2066c2c4858d0e9a33d47ff952300ee114c232853f0e5a444c15c903b01564734a6b8ee91dda1abc771503b93821dec15c80ab112647327ffc0e72a92337427395a70022015439680b3292a12ca67ac3ad06f60c749148f2106c6066c0ae836924ca04849e782a103ea080c9b695a701661844396801d221d07c64e087790ef60c7436481f101f24994090855f029a167c2e080e319ea3e7e50d85470e1e509c882886d26ea26ea4dfc67f227a53c43398b2b145a26fca9f4cf581f2315c2a3859b2655141ea0a8c5683e3157c4e0859f0b821de43bd86c902da042408180f902420c740a692650b5605d49e7953300ea139c7ff88790a0e3e7c059847f207607940f8806319ea3eac823cb2708922cb281dd0752076026c3108e050c9933d63188cf4a07741d4104809b1c0a4542811c15b2216507c6bf4fff87ca07a44c5450793821dec9e7859f0abe1704a9984e7063a49943bc86c902da4db4090814d00ea04240ba88790a0e3e7e055941f239a35fe2ed84010bc2100c7cf4507816611fc59a809918ae2fac6118b8f06ea141a6b0c6310c662c12438c71518ae2fac4388c6c99eb30742a3870f284e208c8ef8b6917aa4c6c6144cd98baa177432749f387de05d41e548798baa17740cb81950c9a082236accf510f21b5402683cd13e61f5c66c8c551ac2151c38780f9284e4414436937516260c846bf83f693e71b5438a8cf510f2013466c8c550a8e1c3c839831d177621cc390886b282a1f6c07c91c717ce27cc2184e318a8e4ce266cc6d518aa319c38f8cd91b1303e4a0a4cd990f233d436a871518aa1c3c84d871f009a38c466c82d7063a48d45dd886b02320ea48ee4bfb81322fea67ac6d518aa151c43c804d079a1c3c67a87d70efa358407c9427104644143ed886d26ea2c4c1908d7f28de526c8df4d7f855a28826b0c6d518aa21e402695ad17761c8408c923510d61f6c8e38be7076210c493182c105ee0e945c54cf58daa315438787150b36151c43c804d0eee319c38f8d6119b203e499c4cd98e3e1b5438a8c5510f2013467a8cd89ac31c7c3878547063a0f8c91a9413177621ac08c83a90fb64e6483c4cf58ac21c7c38785470296044c0908bbb246a504c82883a90f0d336662a8c8ba4d2)) (q (ReplayFast.packedGroup 6 0x19260988abd0e9227fc324832715be276c05780ad137e3ffa612c7151d592b7e2cf81750eea12444678c251ac202e456f49db8f0e276a6b0c8cf138f1e1c4e34d438aae484a612c59f0922233c4eac78713a919260988abd0e92057439583bb24c21dcc3ba8c2506d219245124c25957a04c44ff83bb24c21dd41b78c2524c21dd45c74c25822a0e4c1e987eb0fde44bc41a921502fe468ca2f80b91a8603e42cf8c2526da315c27d8ec09a871cd46118a25189210fc26c8ec299ef10048bd4cdd85320ddc1ec4abd957a27fa602c60704c52af655e924125312af64af9241145927fe4ff92f113ed27fe55e813113fe30144fb86ad0e9205742cf80af02e62c9433f80ad0ce626fc38a8dbf1f5a41bc078832707764f3266cc59f184b155ca208946980b04c41be8c25180a1d24978859f0b5655cc5fe84f108224c3a612cc25157a04c41be89f70e9233646678dbe99b31d245f9953b17fa333e05689bf937e44ca612c131157a1ab43bf837d183719fcacc8b24980b15742cf954097631c2c8a28dbe957b2af44ff4b878eea49824ffc9ff13ed2e16435922a963b1c7cab64adf81a23722213c475084d1cf6100832c888320d4404873d26861102098c13115be55bc4f4957317c6155c2aa859f25e2233c5ea913317d612d426c863117b6106c89180f9281220542248b4e95bf04c4ab7924117dd117e2aa871f072e117a367c0ab024912463ba93f6826304543678bc925a2302409889f685471dd491e4131aae62ff42ab85550b3e4bc44678bf32266300c58e8131096a13643188afd17f20a8c23a841b224603e4087940915be205476f8e890d661242597c4d922652c769ce9201228601049cb46cf822a2c945e492d12ae630245fe86cf0ce62af660188cf13ed1b3e5e48b2506ea0e049ca83810eea446c82990970dd21b3c193900d0e561dac3a388450d023f2c3048a71845a3d624ffcc0912be1c7c4f9d52117f926fe4a3855709e2167c9df85cf27464ccc900495fa8ee44cc497c4e30efd233e3ba922e919b2af440e48c98c624a1a446c5fd0c9921c6438829305322c72438cb8705162cba432c7290ee504ee09d8a6c85f70e3c3d19215225e1f6c3f7817f05f609b41eb4787871e0454099878707a504ee09d88648f0f1c8408a878705ca0b649dc945e8f0f1c8408a92bf0f0e499a432c6a3022a21945dd8b8b02660f5c510828b015e2cc2432c393071e2d0a09dc13b14d920163fa86d586ee0f42324c0af0c5504ee3519241009a04ec324878524c2319a324c6a302764904ab9815d18aa319c27885a10b5e0eec395874926fe199c34d86488d8744bc8ef95668d470134600464989e21684321c593013e11f2283c115288a4b2c16b921a82671c842aa87eb0fde1f6c41a921505ee4afc16f8132891718c426286c688f710148d24449897602e4ab844278d864bac430851d27190d6640b88268277013409d429d8baa179c389421f802606ec0959141063108362e69386827b15648d29145081e54149d187132706179c37f8411027a056c88581f1824a56da09ec4110ab2168427885930136350c23e413b94da2f9cab78c00809b013436a89c10ef61de42cf855f0b5605d40f8813b06420fb41f483e3100a08340ae8431266203e40818109027a05040cc809d0a1e4aec10f8acd2a460344aa7906109ea16245c2421f843e194c14e848b02ea02bc33f913d165a5094a41421fa5fe309432987150c3a505458a8c1b176218dca7c420d938204ec40283e307d20fb419081f10b3e1dec3bc820d01f247fc0a0821f159a141c50d829d8a8e166c38794150a02495499a421f8e2a194c10f8d61084e2c3c83a8d6f20820b64850420d938204ec1f483ed064207c42af877b23ce0564165820d06b254bc14e8cd91c5a442c01d82ea853b157ca9791e702b605642c8858b13821dec14e8031007a112214ec59f0b5621c498780231f8a17540ca829c889347cc0a4435993821de43bd81f10276201410f83210ca60fa48f3815905961c541f18359084f2d6ca9c4359983a41d43189560853b178c33c8262843f4bfc6128a712b1d08364e0813b07d2479c0ad880507da0c840f8877b0ef2167c2af85c125e202bc07180ad0ca644f40a48871269a065c41c9335119249a4466413b83e2167c2af85c1138208341bd815d0862042409d83e501ca0a7209dc21f0b3e0834218810902060dec0ae95a903e227043bd87790abe17042d583ef0706109c1ac813b0a1e112405586430c9201dc22991cd08f606545db46498e2a194c273808f1ac210a423d8cf70a7e19248b885cd0ba21cba324ccf704c653c47fb835706ba1acc2c9849d2069190e07c92ff0c8601dca0a895e8c871c54329861d162a5054291d0690c6e306a23dc52304a227fc167853f0b120daa224c71501f212d4059801119ba141ca9189be86b308341bd95a9043e109c2cf8431021203e40f8855f0b8227043bd87790b5605d40a68533023e41841ac80ab180a507c224865309ce20e46bf888d239911260849555269a38b4a7b435987de1c542d5913d08fe4c3c1ac85070892548c66744498ca6412a213c59f086204241bd89c10ef6157c2e092f1015e038c6b48653227a065c43288391ac2233a10fc20d06f656a438a859f0862042407c815d03e2157c2e089c10ef61de42d58449043e) (q (ReplayFast.packedGroup 6 0x2774402c72124690bb62b0804d279e20141768109143602146d080af227a2c3c6208b2d0972067c7214805809a16642a685b9107a4414176852381f247ea176d3cf02ba01342cc854d0b72211c3fa83cd250204ee0b9836f06fa0f641e9839310a62b8a026c13b05da157c026859f2a5a157c08594930b3e1704909860b280e0ffc27884110abe052408f859f0b562be20d0c631204d0136026803703422ff2207c2d90e6d00de176859f0276157c01b952d081d109e1c78b9c881f00dc21381a102760bb42af859f0b8212d42078523015e2cb414c8673183a23245d94523900a068462b440f806e201421381a118ae148c20748c98e421544464440f983a2ecc2a886310e422a0a01bc03702760bb42af859f0b8216ac04489cd09e21044a49810b2426550ca83840f26ee2be69c187130bce442c86c934c939b0684176859f159a286a291c293139900de2138805034204ec176855f0b3e17044e0804d064a2be432a80370a462c0c75345238e2a2c3430e8522806f524caaf810b006e051a57cc04d084e0c9409d82ed0abe167c2e08acd15f2524c0858459028d2be60268427064a20140d08fff161e0a6c15e8e7e884f0bb42cf813b0abe048457c957d0342170421384d91435109e57c813b05da27042af859f0b820134402877f024255f40d084b509ce109c5cb8c56960718c45814b97983a31045f1863106e255dc5c144278e560eec057937f0d0a315c60e8551084d2be609d82ed0abe167c2e081212a862b340d08a1a900b04ec176855f0b3e170426e84e30342552c50d456587522e5a0d0c04d02760bb44e081a10abe167c2e0892f009a04ec17689c103421dfc0d0813b05da157c2cf85c109ba28b4aa88a068343013427c82ed027627044028dbf0eea157c2cf85c1096a06844fb84df0aca2e84a9a8bf08343013427c82ed027627044028dbf0eea157c2cf85c1096a27dc26f9533034215962b28bf283432fc40d08af8900b1c3c09d82ed0abe167c2e084b51ad215945e8859b0a8e372426f8ba90e420e3c0578737164e21dc14c88049b93151c4ee8721071e046499c873710d621dc3ed87f505ee0b5cabc83d09ad30bb409d855f0b3e17044e0877517a2289426f953c97a31c3c176813b0b3e270427c87150eea157c2e084b51ad215946e48a072a6619545e88b049b93157c2e084b5159a4f3ca9189bb142e455c34589d29ad3157c51284df2a66308c0d08b148acb166c20386310ac92f463198ee295df2bbc3198bd08c9319242c944238e5a108a645c24b08fd21c6115930e905318cc3eb48278f021b6438dc72b07764dfa351c2d707a50bb61768a208acb154441342ed9ad21a8c09d804d02ea159407c810b0212333c38d8561010a368417688710a8e166c2809415220a1c74390886d0e6a18bc5dd926107761e149bf84e10db621f407480a901a90bb66678c550a8e166c28094151052441439087f510da1cd45dd93cf17ce2c4c1c4837107a2076c1764871827615940858c548e3704ec2b281090216104c38a8ccf18aa4fac61045658276013438d8561010a4dc442f92812b5e21ec2b28ccf0e2a1e14057887118aa2eec81685470b361c84100873726a247ca38dc13b2a96333c62a8c8b177635bc610859b080e1c6c5894c8b8e42322a6d0c42109aa553243dd2810c9621ea6b7c31f26c535a602687810276288442f8715199e3bc238dc6370e3535862d0855b2af9333e3878c5495070e3c5414c05906a48d255ec15507120dc41628515235d0b161c4815506e243ac8d782c50fdd11262a3938e82770134224813a93ff0f1c76047a788361e9a4edc4c524e1275638f9414889304c42248996938f453c6028414889304c49788a5b13aa29bc2628631138e15442cf93e70aae2cbc530841b0882205422449d5938e04c4467895f27cd209e27e8827220a44844369222938f04c49788a5b138e29bc318953b0e6a29a44358b2f10222984224c4491481271e09892f114b615444678a7712be1c7c534859b256d26fe31987348c931d24ace8369094b19bc23e42c5906a4c5a151c6311dbd083652a8131826227fc55e820d094a0c9c25286490b3e0a8c978874902ba04544e3839305260f5c3f5912f102205fc22480b5058a0df44df90f913a90b16162867f05763fe2252c4a525e2274a252c3bb0c92167c15192f102ba04541c9829307ae1fbc90a945f01f212943f8c37d02e5129633f84a505764042324c59f05464bc451244518c624a42106c9ff02620454324820d064e11441be80af138e0e4c14987f107ae1fac3f7912f242a05fca2f827f01f2336438a89db15bf0b9475649db9fe209147db49bf86d209147f944518d5a19fc75482c58ce61e1c590420d8c9204c455e874913fe1cac1dd87730d0a08349e682c508a2274c3f8c39305260f5c3f888630916281a228c15d0b3e02bc6678fac841b1d241dd872b0ee61a141b7837d08a208344e944a58ce62712106c74907761cac3b9815d094a0832213cb2d188230743398631098a109a252c70b0d5a12945b48b5b170512962cf85ab09e202b489994fb0cce136420a85cd0d490836356867f041a1c547748673163d08363a483bb0e561dcc930815d0b3e16ac27891330b26199c46684d9094a0db43528301041a3ab2228c6ad0cfe0e4c14983d30fe2218c24584511d8d) (ReplayFast.packedGroup 6 0x106c25e8cad29463b5441d8731102220ac0bb8496881349841e687850e560eec9bf86d30db61a6c2bc8b8b188e0e4c05c8ea31d863a0c762828f087e2c4c87a831f14d90bee0ba8b7107263b0c7418ec71d8a0a2c147867710ae216442788210c76132c05c86191b36396402c809901a904ee0bc80370276154417d8c370caa2eaa17dc13b02f200dc1e683bb0e5649842bc937f0f0a1a6c61b8b7107263b0c25e8c30827705e401b813b0e3a1cac61b854d0e6e21ac43a912f232e16e42b590e1175504ee0bc8037081204ec5b882fb186d1956439886b10ea44bc8cb8615a1c2133e2b585b885f715345d58721023248dc17d8819186504ee32a83d30fde20d409d8c370a9a4432204c179006e0f341dd92610af24dfc3c286db0d9a1b4c3568b7107263b247618ec51d463a0c76387150bda0a2c147867709f2215c42c884f0ffa208431d8409099e185430c8ec10a9a1cdc72c850510ee0bfc6f687f50d463a5a429c54d281d15e693088270f0905e601b817910a62f64421815507122af44b583710af21c2c3878bab235e1fbc619872b0242148441a913329f64474915844b1821214e0bc803717b230e455e87750e1e51dc619484397b255bc52e465587260e3c5a3417982f2157c421803710c230cc38a870f0b3e170442984b51d5a3bc460886311dc6275c39a865503f62eac43588771c961c841c781190fb61fd41e982d505ed218689988532a951e1e100865282f3210c3a485af006e297408a878717560eec395937f0d0a05e4608886118661c5438780ff237632cc6fb859502ba50c4a91889f8b26199c23e4861a266214e26f8a1082f31554318885318661c3c07f81790e69214e31891330aae167425a82ed10c21b1c1498b70908700dc421855f187227345084843806e30e452e8b870f0e2eaa2e5c9bf053649dc43b45158d4a4dfa09ec56b235d04ee28a9316806f04f409d80370a9a16642dc88470fea15e44f4413b827a04ec1e680370a9a16642dc883b107e211c89792150fea15e442181510b964a8c42f8a4e908716844928923293a293c94280f902e61d0605783808b970e4c5a7440f9d2234bc0ec8e4c827b103c01b85b3079a1e0475785990a9a16e441f8835108e1fd490a813b02ba1684421813d2a96172c1e9839707262e522e5c5990a9a16e441f9215106a20f4406883b23be0dbc1bb817301f24a1452d8a77113e228c261871f072e1d6497e873b0e82172c9b94843a87e0c9cac68736827b3abc65d813b027a03e4085928514ee1c7c1cb873707a63b2c16c82fd1d3d103e3a485af006e16642a685b910761f6c41f8835081e211c3fa9215102204ec27883cd02ba168440c88430b260f4c239838307262d1c2d9872b24c24dfc3c28b690d0a1a6c3128b7c881f15342074843827600dc2cc854d0b72211c3fa883f242a206446483d307262d1c2d7813d01f2042c9428a40903316840ae836f06ee05cc8ec80f9250a28e4220c0af132d0bb63188551106a110428e922a858b20643f9413b82760bb45f18155071201342cc8881108504ee01b854705da1c3c162864502762f52176c2ed006e16642a685b9107e20d441d87db10a62a0c521813b1839290e2cc854d0b7220fc41a85b3079a130c57c926114861e1257cc78118be3abc38f831f0e7618dc5874a43879a49841dd88271d860e4c5c142ed806e16cc38a83cd0e1e48dc3228ef10e421e14176813b1751275e7568edb1dc60c7c32a49cd89c61dd42e34523902603e4994413b809a16642a685b9108e1fd409d85231086013409d85230a9a1c3cab982c5149d148e29188538e2a16642a685b9108e1fd441f9215106a20ec3ed83cd0b6629a454181152ad2517c94c92610f0a2e0c176839305ca0f4a291c715079a16cc29187851485148e1e68523064e33d2291c70f05db0f342d98ef10f02209c39583bb1db63b249bf84b907261a6c5be413b8e2a01342cc854d0b72211c3fa83cd0b6604ec17687851de21c3c42142ed827601342cc854d0b7220fc41a883b0fb6148c541870f009a16642a685b9107a44141e6850105da03e443d4523827601342cc854d0b72211c3fa852310872f8c2bcc38921d5148e02685990a9a16e441e9105079a148c38782ed8a9a0b144f4413b8e2a01342cc854d0b7220fc41a883b0fb60f342d9813b0f0a3bc430e82ed0e1e2a0a176d3cf24c21c3c5878c5f0e3e3e8a09dc04d0b3215342dc883f106a20ec3ed813b0af215ec176884315061384429804c9087138450d84b5268e04842b0814908a614fc38e923685db01342cc854d0b7220fc41a883b0fb60bb4541804d0b3215342dc883d220a0f348fd80f910f6214a176c13b079a0bb450d816f2b5d0bb6090813b0af6158438a804d0b3215342dc883d220a0f3417685238a4656ba176c5990a9a16e441f88350e1e48d476d871d0972210c50b413b82ba01342cc854d0b7220fc41a883d220a20ec3ed82ed09c204ec4e68af902e527364e6804c82770bb427084b5027603e450d94ff009904ee9e782ed09c2057402685990a9a16e442387f502750bb602685990a9a16e441f8835107a441441d87db05da275c57cc0f923f62a0e2a68bb3081f1c841c7811905ee103c46449d785da057402683cd02e621ec4e6c36f1192275c429c5990a9a16e441f883510a523262a693d290a7)))) (q (q (ReplayFast.packedGroup 6 0x496e07f840ca4ab002c004834d0492089c2ef82d0a44b10f42055223812e085270ece1d1c460b8c700521d8b3e495a5a6c11702660f4a554c39316991f663ec83268e6712ecab847278e662aa2254c58f095113f62a184fc8e131c9c38442898a9a0a2227fc54509fd486e06b954895431584a974a9395422a4a90bc6d32875484e33795b8a4230394a7747398aa61ce2903c5a1267d234e20088d2a3f702b4a1751dd824651328edc5472835475e22291da86cb00a41b251c78e061c6287cc11921f146fe0508676a2db48fc8b651bb81fe4b528d8d12f23be1d5c3ac857529e545ee1cb87eb0fe644348ef91972856146a8b6c83b0b75455e010800f0221450e301878ea25b0d1c18b512398de33ac5e0512189ee13d4167511d8a9e4f4a87ec7a3242a44bc41f90fca227165c62d5101a32e46cc87ed3e30ad64a8a675c54f022a0ea4391929d19d615ac87850f98e4643c287ad1e30b79210e2a688428d8720fc90a90e088bf33ac08a854d0e3e1b0c22f50f3aaba1bda876c4d52b55322e01d8c8aa1c3153494250d985be0bda859c74902ba16bc1b488cd0c5614c49bf50a5871e0f5a850c4f3276d425608a925aa0171c3c5f14fc9a12a3f24118900aa137174c2f28716a0eb1a6c3c2506d8e1e21ca834c11528bd41963878bb289fb165c27e44278712109a825c55908cd411e3258466a08302e450b470d8a9a18c45fa84c9107e1c34908503b8ff6213234ec69d096540d626d93b28c7f18fc2354fff822a4a227d1c6451851185638793b5236218526c0cd811ece073c7ce45b58c6216d27cfc533023e4892039c59900e53d863878d4c96131d0c5844edb8a564d6273bc2f91ec115be26289e50d0e11d420d8815265e15bc4164dc9a2da1db26cdc59701fe1c3c98c4d6f82ba20da6b4d19b01f204d267ac0f92b7532b611a8e6a98371c3c3d24bf5899216f25f8c2510ded210e435884310e92f46a1692850ad655fa5d8c7e90f892e86318929e972f1424970850a970f106ca51883b10224d4a583c04d160d2c369c287f296131c7c94b4ab5807e44f24e6cd2f1c9a073c731487d82320e3c0bf4843a3be465c421487b8a8e1c3ca9b47a9851e0f5a399c39715691b1697686c68cab0c9c75745a983a652e2280d56b22890bee2a6838f27a6195416c82fa88930ac49ee429b8c660a6c3634445833606641b14435807e418a217c6850d8910661c991f8841b00dc3998bfd085e300c1068bf30f522fda106c037088a2e8c3998bfd041a295421a8acd0b2a36fc20c4435806e11145d187210e662ff491b8c00885f00dc5848037088a2e8c39081190e662ff42a384ef0b52165c2248bf31b7e21cc2178853086a21aa224c037088a2e8c390873317fa151c1068a551b7e21ec07c941a888b00dc3998bfd041a29542808bf70b361124601844517e61ea66df953a8893157ca998afd17fa2fdc2cd84e3139a302438f87a917e6101c31b8dbf08911ea62cd80850f511406106803714aa1ccc5fe8c010b2e14046018785088a2fcc31884c90e2a36fca7f90c701f235bc329444582422ff42a380850ac24f3c0a48afd1b7e03e431984448a032ff42808bf30c8a2fda280cbfd0b2e04842a38933126a02142b084e1029236fc07c8501220a21b439a862f10fa4af2584c04d17ed1cce10680370e662952581c57f0ed91cce49982ae885f151c2778733089221ac43a882b232e10bc2db4af98abe138c96e4419810a137c2a384ef0abe16a408c8721260e1cdc31784188887106c25b8442957b16cc0264419889221ac202882b083211a2541c119074a49ba4efc6070c0a4802413c7811d5d10de09a9273088d083601b8437180204bc1068bf68fbb12fc20d80b90fb910de01b85b317ee10dc6018785015e306a21bc03717ee560c41f9215106a20ec2aa8115025e16a44138ba3257e4a444ef841f0e4203e41938ca1105610dc5d88bf2904f00dc5fb8a831792560c41f92151076477c2d98115104e498460489d716b1209e0ae8bf70aaa209c3c085af0e920eec39587732ae61b6c09b8bfd00c654540744a83ab0620ec8978037298e0e7c5ac4a4397ea0eac5a949d78e3e0eacac249bf8e560eec8fb937e8fbb0e7c34587dc92bf1bb43c248a38fce1df41f8486199ee561a42cc55126cd215e08a8119148d213e50d8a07080e2842421d42b25f920864e982931449206601d809d0496534c11247318516290238ec5d300451c3607c94088d4749e41ec467780b2032a248c4910d36135c2be857f095614e43b54579896e4da2267c54d072e1c7c08a956919d6117e41d84cf21e100de01b8a11027704ec1e6845f0f0200dc2bc87151de21c3c619457990be15e230ac6370e6915e609d80370af2490461e4579806e297222fc45f006e284222fc3cd0276257c01b8c33187a1c3c22f8a5d0abe167c4e0892f0b81125e9508734881310246078637161110263198631160107c626f913282f307e40d2413b827605e401b870b0e1e30ccac5884282f304ec01b8abd17b105de20881f12ad504ee0bc8037027605dc20442fb8e42046417d4409986e15345d58721071e046446482d905f70bdc3f09197236618520bbc70d079a0eec39592610af24dfc3c286850d361b6c36686d30d5a0bec20481771d863a0c25e8b7d142e0a2c0578b2a82ef15442d4839316fa) (ReplayFast.packedGroup 6 0xb141e850138ec21d245475011a9ae25f2807c0a3019d33be38a8e8e997f2b44551c70f15912a3e7418427884e32fc5518387151d32fe1c2838d15211d7e2d7875f013612742c94081a01e404c357901080ef27043bc807701011c7629990a10cce026c2c9846d8bc611f2040c3251cfd01a6400879500d101de4e087790abe01dc9418109010244f408181950e3a11b40558cf68e3b27043bc855f00ee4a0c0848081227a040c3ba8df501561c7405784e70852326480040818abe27043bc8077250605b44e0855f00ee1de4941810b0e2a3a3c74082e31c6d01de4e087790abe167c6fa93bf01f2451c9788453010211648d2871500ee479c0d293dd200233bc1738cbea7bb069438a80f92a8a0c94299811b27ba16bc16586a927c30df498740778abe4efc07c8df5228e11648d28715010201dc22989c10ef2162c0ad815d02b21c74800832505964f7607c947b05b63802800c5af20014f5608f9128a78b0134204538185be39f28a3c0311bea038c04793bf01f2157c9c089c10ef20c9464c9146a77f37940a08e7ea77332643ae4c778b9a31da714ce29145136fe6df8c06a76f167c33353aba926458422c955ea623187463452e58e1e2e0a59ec33b04ea0bc459e52cb9f3e44641e04f9f824204741e0466782363e7a24ec667093a11f2933c6f10575480e0c19410a3db03640c24f539ea650f4a198fa69ea73c7c7a982311e1546b606294a09c3b0ebc1d982d29017387440592029e630b8c79851a785b241428cfcf3b05ba40ba81dc0f121a20eb4168463d876a1cac8d486a90ed917be01285ef087a13ec206903b0c79461e0ae835511993cd61298f34a30b0d34168517b84de1a42884c59f02e643d601c8a18a1ab0eac22f4f37875e0fc272fd3ab07d20f7c1f58ff28a231a3423a85112955394e58683d49c4f467c2c8885c9c3714f495995130ee5353e2af81290b561cac1df885d23da499c8d3858b0b8214fc2508d4e80bf017c0e24e1985260e1c1ea4e0986e246b26fac55f25b937be3f5917b1102477c28993109bcf0ee49614d8d8252437268bc11f00ee4422649d0971eb208d47e54c918a9e43d41e94b09a8624ab406747b78f6e4b2a56fc3a1161115de25c94710aee20ea1e7c3cf1d4111867508adf1bd11136240843b081501767048e271cbe017422684610c46070c0e282ff1c720bac17383e71d3a0cb42ff8aa10ca1118622684611ca51fde3e387f688c33864230461f8abe171a230ce5f1c6632446498e1b0ca617fc96287030c9e18842ac8716889b379c6f082ff22f90176704861f1c4e397c79b8ddf1bc201748c38df280bb46146c68c7d18fe188c02e85f9038a014c68b802708c211346f88def0876120420587fd103e132c6fa86d70c9e17fc16e8df689971ac42654f379c12389c72f8f371eae188c2ff864f0dda43528c6cd8f1c7e09ec71a50d585b63932265c48f0995118637784610ca540f68c68e7a80bb14b4184805c9eaf0b6c16f8e4a9e6f382472f82db1c65389e7048e271cbf180c01d917080bb43540e3805d0a7d389e6f28e371ca2382471382ff05b639f2713cde50c46071c1948aa10ca217fc1738e8e8c3f382430f8e270616070a713ce091bc2394470c861f0c9e180c2ff8e331c370b9c7304e198dda398a704c20103de39426ffd2e50791367e6ff8e8d1cbe367a6ffcdff04e60a0c7284dff9b2a09bc6c847cb9bfe1f2c70c82e305aa386a6ffcdff1c123d5c16f8f329c130b5c1728f369bff37fc70182d91c1138663e58e1905ba389a3e5c2e705c20b6c81e479981761e643e547cd8f8a1f3410cc1b5000608629d9cebf27573b2c1ee8e90a73302e408c817e86b313fc1ac8492a6770ea499d5395809e4fe29a9c80d26a54e3e08e814d2a2203740afc15f03094e368ff8e92a4df1364937538182964e040a35387ab16524c305810b0b42156c0a394072265451e2d7872b228d4e1608594608cc31c8c3304fd19d963f4474f537585fa0b2a9b9c1cf03b23e229b8cdf905b63a7a9b4cd7b087a420a9b3c01d001e02ca94fc01b001a02ca80ac0130032033a7c7cf8f202945962a6947e98e331c4830446da2ca45c4301846ca2b34a7c71d4215842a45640d9535f823a482a38ec1950e3a45c2086c55b021a55ea9acc70305994d4e2038484a6a33a343b38e90a68f04743d5818501d2057c929418182aa04641cd8180a68717b430c843f0d7618ea99fc5f1031e102c3fd87c2a4b717ec3fd925aa67338f41168e6aa66f0284114532b8e9216bc32453298cda089a828d0372b62414298cc5b102ae428298bc21306ea0b0c7d9504f833e413a983c3750586067c79952ffa5f6478461652fb8a9a16f297cc77928ed4bb618e9264a36b4b0c97383db23694bae0ab932d03094b7e25584af0852032a96ad1370022071295dc03503554ade02981e501213d0678e8f4103aa3bda700ce0105be3d1a959c15703114a7e73f81db1d4d4a667258ddf09f63902215c62908554a5e1f4832ca51319b4111479f8f3e04022bbc5a50b3215da943c4f109ea1c6293cc395278949de08e92e524cd49d61c691f895071c84541527382ae0ebc98f837b08623eb40878a18a4e31cac3b9526f818a52c42be8581095a49ae29d8184a4670c7492c44998eb248cc24c5267823a062a13ec7490ed5085e32e827d042d)) (q (ReplayFast.packedGroup 6 0x451420b4cad9ab208fc6564d599cea08cc75c4d4f909a214492d879300d933be0ff8141065933b673c82e305ce39ac674c16d1bc532c62ef860507021c642d0815d22b9326e1f382b499334e8c34046178bbe1a02291cc9b045632c4a678ce91932148c0b8816b0c2e457434045238a4608bc99c461782e2185a64ccc99045a323230bc16d0c2e37941168dde8c2f181430b8e8f05ce38da30bc16d0c2e181c302822d2532286a674ccb1299e08ac64d8c951cca38d411c8e6b02da05c40b58de322ba1a0430282e71cf132c6a0c8c9b8456326c6748cb1195e39d4117822d1d72391c0b68171007637cc98780b3286e00647748ced05be3a6a674c22b047a08ec1188e35192e39ac64a803b02da05c4059930f003250dc6768ce91ccd33b61a8870705a133a66f182df1cf1326e1158e651d16326c64c8235046e38dc740803b02e202cc987801902da379401d8ce9274e50dc2e88e8f05a24e02674c16d1bca00ec1a894371cfa0b7c7474133822e04ca672ca8523a525d608b82f88f630e240aa89748a33557c20945178a32145c878451b91061ec43a1851b23893106018808c939f273c27f4c059d060fac7584baf94ae14fa5c6c31d0e560c5a2b8c7232691159e2a684bd0ace52a440888171076221c2db856925f9159e2a6871f0ae2159c9e54b3386de0e0c8f24a9d8b42042c2ad91b4951f446400b801d019d2a2e0ab85b109e64c641a5907095131c7c93c435988ea0d62312d4a50d1a20ec40891df2626189253ec1151059273e41188110af1269e91683bd0e92386a4cdc39500e525d607f942c90ff045443f4931938224b606f877e92574be43bc87d907e914462cc84b90a2124a60ab837b075e4422493d34d02991d6e1d0868d0e861d6a251c4a30d4d23de47b839f07422a2247bca7d07562bd247ac60d22b60d8a43cd525122521960cd8197061d17c62f892248fe3058c3a483bd06d1086630d865d04f2086225dc4bb098a12dc5bc44bb96ca12ec5af47338e663bec0eb8d808e6706740ee8d808d3b1c7c3ac46839fa610f46ac466783ba187621e8f628a73070c67c88648a47399474082331c6d139e89090d10e0e164a268d29b0b71127e3878e3081bf01d406f8a28858b19cc77440c786e22fb2040c371156501d624f82c500ea4aa45624075893e0b1406f80c700ea0a1c4e087750abe167c6fa8ac512a62f64961811d1a9e02041b883831756139c1e887212a861fbc6028c32893f00dc06342c58b5e4444162449d89ea0b42162cdf5058a13444e085b3009a1dd42af859f093a02045608ac916b62b3a24ec97512822d6c4b242c5938216cc02680df018e01d414387790eea37d4273849f093a0bbc39085232a8a36245648c4125524b0c88c8be307062e0c05a8371058a1cca291c72105de139c30e954501f2315c2cd8e30893b27042d9804d0eea12745de91cb159d12762d9804d093a2b248e58bb2893b27043ba877900ea037c24f8df509ce16cc02685470b361c3c24e8157223221745a380b5175e55142918732893b1274553449f8b66013408e89a881bf37d40728074818f01d46fa89c10ef2031c06f935b021112769e7911e8937301c213cbf7009a2ae2101c6530402080c0a3407f823a061203ac07f00ea031e4e0877913ed02062d78157258604740c280c70eca1d8490180c92ac613dc8e680230062052203fc07513821de43ba855f0b3e37d4978807f01020426603820d157101fe0068927126224a4496955f16b624aa03ac07f021201d405788dc8213042403a415b806e266a08dc29313a101d603a89c10eea2082084c07f00ea27043ba855f0b3e37d404080af163e0a4c5998037151502062d78157258649443b090a080ff01d44e087751bea157c145829900fe23d447b9251139d01fe03a8299051627043ba8b8d006e2a7203bca23006e269a03ac5af222233bc808807f023601d403b809f08fa178c8e6407780fe05a42d7911119de27043bc80770b3e451c0b68dbf0ec21d2496183cf063e2a3c6df4075823601fc0b68169020604242af85af222233bc80889c10ef236fc3ba93110e2a01dc2cf8df5023e01d40a6831f0102056c88c8c990b26126c3a486a91cfa109c7c7415b80b64ee2040c075023e053418f80110b5e161c2c6849d08fa129424d866306d24b0c3b985390102036c068408180c207bc2138080823716bc8888cef1bea1364714407f8abe16bc8888cef202227043bc87750e2a01dc2cf8df5023605240a5807f0112020c0fc8205093e4cb433392f50cfe02cc94f861102b6027c0b991fd013614bc27a869c8ccf1dd4273449f8abe046c0a5807702920814041808926ee16bc8888cef13821dd4988859f1bea02ac273871d0cce127c25184a10d06055c065468382e61d743418ce519da1abc674471d82ba1fc2333c11b223201dc2af89c10b5e4444677814b063e1de46df83c1151d046e2d7911119de27043bc8dbf023a048480980770b5e4444677901113821dd408d80ad1c51046e08d855f26ee167c7e286670baa06542f1871d10f204fca34471d8a66167c04d8df525e2134405986790e3a05ac13151118b3e37d42af94932a0a042cac594410ada4d2c2f38701276e550a24dc5af0eca1d8429f809b0b26126c23e84a50b9e175c2f185df00460b3c02d91112595451e64c8592858b) (q (ReplayFast.packedGroup 6 0x1f14419806d085a18ec35686af1c9a39243af877e80db104c9708d43172e13b427285290dba12ca022c1e9008a303c68c40458d7607a41f385ed087e01146c7806d01fa38cc22d8e4904060aea22dc6130c76212c3e08279031d03f60f380fc80db072c0eb80fd1c65011603180b5012e011403641e98bda038406c80e51a32363c7218097008a1aec036c06d1c9209fc24790ef03d202ea036cd191b1e10fc0368e3303ce0f9c15b82038db63932036c61903ae18ec853913080bb01b42518e4500ba39020f4c7e90f35017671b83e70402196c02e81e9057d017671b83e70402148c721806301b2363c04b804504061ab436b8e4904fe123c05d879b0fd21a4430d816d00b9080e2f8820107ce05b4101845b250517c61f3873c89471e443348e84800b06dc11881010456212400284a30be21e446798e888f2307cc0d245f19c6e39141f3820103d20ada291c6ef01ca0afa251c4a321e101a602280290bee10ec034844c89470014753840d845633ca0f4c6ed1c9901b60f48e371a320f9c0ff8c72800b21240db8231020208ac002843d087201b4035c06b03d306940f981f91a3d01ae71b8d1907ce01ac58041918ab64802036c101036e01b40028849087210f4721822b046238dc0358cf71c9901b6002843d109206dc1188e7f1e6a3482035c0e101ca349a002c849036e08c4080800500d6069471b406b800a21240d28005109206dc080822b00d638cc07e8d8f00da09fc8c68e4919f20c14878406d8c5e06440e2862700d9064620280070022014c05980e51c8611ac2408b5c80db01b407e8d8f1c9206442408e4301ca07a415c440b87ce0afc0f4c6f11c9906462fb840b0c261abc32d87f910621a3c8778e4d0ea2123c1f5877f0de2390a07ec09901b219dc15a922716a101ae080861901fa064468c81d700d506460808005109208ac0708c9b1c7503f6080884900db00b46c04005909206dc0808005005200b46c0806d046207d42f8406d8462148c68f4005836e08c408080050c32353c002861919d20404002861900d900160db8231020200142518d4f000a128c11580fd03c2364401d879081fb040400284a300db38cc0f390f0800b072c3e188490bee0fec0db82310322040404b91310f2a212c42688510ff61e4c206880103d20114036800501fa346c0f08d8182da377a68dc16d1bc120060e581b70462040471b8e5103ca4b6c68f4795839617dc31d8673081620043ca8d1b1a9f38dc72881e31cfd346e0e592db03d133de1f5926699d307cc0f08e5483d307a468d81e11a3107a60f481f51c651f0e2fb87c31ec61f12251c1cb094633a40db8231020208ac2f88cf70a4738dc0fc8e7e8947072c42485f7036e08c4080822b04ee09e413a806b0be2128c31d884d0ff6102c2408cf70a46038c74344a38d5a1aec25181f51c7e390c72680e107ba499a251cd951d1a3a0c7439351094533de0fa8d8f0062038499645f19a32347c0f98d2080d7011c2f888510f2601aa2f8c0470bee18ec33985f110021e540354849836e08c411b81010ce208ac7188e81007621240e581f503ee07846918eb71cae33a413b8d990f2302643c84ce98c3210f401485f7267e063c33994b4909319c40808c971c611ffe115913c836f04041158e351cd206dc735803b047a44fc73241b79cd233dc7378849020238d41158fc5036e07e40f98d1d0ffe33a20dbce790bee10b489e81a7001600fc01a85d10c06378c68e8e731a9e1fe43e081b69a9f00b48bc4cf7820238d4676c22b0cd121260808e35109233b40f98e6899db040471a8c978456405a0dbc2df1cce0b3c17782ff1c9e011c30c81d7036d21260808e35045600ec89e8e65047a39ac0b681011c6a325c68e8de30ffe453c73747ff8456040471a803b1cca50dc73c85f510921ffc4288ced1cd133ce30193a699db072c0f181fb1c9e39cc30c843d0d7a18ea424c0250456040471a803b286e39e42fa9179087a21247394c97820238d464b81f91cd1325e1158c95806a44f2080c671045632b411d82351cca040468e80e12026303e1f38b0183fe0ad23d0c051027e022a1a8c1d10c32012ca5b4101a02608ec11a8e650ce232b41f3822b0202080481e4101846a33b4338823b046a399465683e702020d443568e7b0e2a1e14305c16d06810d463388d81033a040470d843d03ba018c11a823b1cca17e41a880e51ce211ac2408c0f05622c021a8c19d1c3610f40ee8027195a08ac0b68d891936079c7278619008e353c31d4101846a08ec73285f90ce23254656822b06a2040409781711cd20f9c3d08e790c161cf46c08c97064e0cb417781e71c9e186402392cf0f8a20cc31d842d2665325e305803d192e1aec73880e527251e863388cad02da0b9c6c4435182da4422080c2350ce232b46748235007a009c11d8e65192e19c464a8cad04560b6c17390131cce39e41f3835102e2040404d80451b261e4606c80b282030f9c1a892c5033600f41ff806302e2026c9a58cf3016610b427c80d900da1e443d0810101d646048e98cf705fe01821a8c351070144260ee81cf1ce601747344e1b9c363902878ce3b202708d47344fc584563e3e30693a69ec71fec419840b0ce618ea718ce351c8e08dc71e4c95992a08d46574e1b9d9e08d47374d89a52a378a6c0ce73046a3b7a6acc03d082a) (ReplayFast.packedGroup 6 0x12d408e92590c3e1dec25d8b70835323b425e88f282f72d9c25e8b7a81df0ebc012817b01de066c0ca88bf11ce4c1c0ca819b07b6413a0bdc3b7004a174c00788c1035205ec0b88a8a82f70ebc47480210bca387498340ef85de2a140e08157075e03bc08e936114b21eac056913d0046556c16685d10bb2194495891ed10722b8a077c0ad075e2d3c1778a850382009489e80ef07b60f74571819f1dee3c740e992b11a6d03be89e8a8502ae00948f480ef14822b8c5c18375033e03fc70140ef82ae2a148f4913d05de0ebc012943123fe03bc110837505863ccc7d9822d23da3fa20a9d3ff044a177c16740fd8392449a07dc7d1252502ee44388170af101ce30c821480cb106c25f868728ba4c22012c065147202ec59d8b370e3e00945918b9f151a03ec5928073244e2c82012c0bb167601cc59091d5151a4f040328a3900e62c848ea8025151903ee59b80bb1676019451c80fb24822a3207dc073164203ec59b82f901772c7c3a880bb166201cc59080fd02a62c941da83110ef22c8c1cf8eca81fb01cc5908a8d01fa36320a9cb37079a054a05dcb37017605ec54640bb80e62c8407d80bb164a2cdc0398b2123960be6aba8b3a82f702ec0a9c20d138902ee2d980731642019491380bb164611ec59b40bb80ca28e40398b21244e2a342a780bb16760ed40a98b2702f61ddc59a89c507362cac26082f90b790e6e26a8b1f073e195476142f9907644bc4888b1e82f701cc59083b502f63b2a0a9c073164202ec59d9227151a054c0bdc39f163d054e0398b21076a019451c854f298e3b2c897877710762fd459a40bb80e62c849138a8d00ca28e408a92d1166d01ce59b8065147202ec598854f00e62a3423d8b2302aa4d3c1cd87b924121ecc89790fd14921c2c07c88351076107c5969145252216f421f8b26817701cc54680651472045c4e28791166e083439092a515aa02ec0248eaf0ef21dec59d8b35247e2e1205dcb3700e62a344e2820d00ca28e42ab859d25f2122c59d407380ca01cc59882ef01760c9c51c8b370aaa1c8408b8791138a3294650879b24de21ac9228b2a8177019451c80731662045c59b8721261a2cb42ab859d05f22054076947716761dec59a80bb138901ce039815316760e9c58f41538f8a019451c811702ae054c59280730706061c29692b30a9e0bbc0bd8777166e2cd491b8655165a1ec42de417b9886515c59193411fa101ce3e280651472045c0a98b250a9e238446e8073166a19542de883b0fb605ec17b8b2305820ebc1bd926324e501ce0a98b250ff201cc59d47f9876e1ddc765407382a62c9403989c48cab131c594415382a60f3403285b305de1e0432a415380ca28e40ab85b10f8a054c59b923702662d3459690eb06de13c42d08b230fe21d2446647c58e422cda3e1c1170e424a44953841e8f6320fc2d082f889231dd4248479b966e1c842a8906d24562cb459a879589c644ca039cb1f00ca28e439183a700e62c8c94988850fbe05ee08b90e480e72c7c1d7920d165203140398b2a80cb01944e24153871a2c7a032cb3702f62c9c0328b3111ba054c3228b2882f71e5407c817b164a158404287971642019459888dd055e2cb459b87998e1e1c848ed4797863a4df23cac8e111ba56423c4c9cd15a905ee0328b3102f61e5459d8789151a04746f395b5163e2ca45908b2b0e46266a3c4c3cd0f111e560bd83cd25522a343c4c20d166d01965948065166e157c2d980750b3e1e4c0268b3b0f222a3438f9269023a55f459645738abe1dec8e44065966e16cc47088dd23ea0194546447b951a2cc44e285731676083423d86f91652131c59a457394724f0422f448b822a39da242c52b239111ee51c85550b7a20fc90a931d21c2518c596417f883612dc149868b0916219c907417b879a05fc0bd8b3082ff37d4271893082f7237447082af165a05ec546811d14b256d45938b2b1652351c59b417b9646238446e8389293a0dc48f28b2c82a70abc59640fba3aa2c8a05dd26f0f222cac4f28b28804b009459b8065809a2ca2012c1152202153c87e87e117a204dc59b80f901fe03ec22f8b2d167602ec592806515aa019c012847b164d02ee2a78bd101fe2cb42d080f9022a4434ab783d316460dbc95a4065a8c22c8c9188b2106360ed475140258b42153c08a90fd026e2f4401280f9221a237c46d806516521664ac1883b107a44bc406817b02fe531c2b9815316461e242188797164a0f5c242828f097202ea3c9d2b912611e4659392f113891d7ea339436885745bc215472d8a8a101c25b841b12c1053e0a7836c8cfb0acc1fb460f9d2648ec75045f18bb21cb416883128a470acc1fa4507875a0fc2251c7250599102e7c681db1f01086e1d29398840713dc278858b1f5900ce0198110813f0ea439181170e860b0c04f41e996a203a20f3c4d326f106de2ec8650831f055c975803902e504062a487b0813f055404f40fd96760efc546409f8a0e493a036d477009101ae1a382cc808b197c368867c800b011400290f080bb025c13f848f0f32086a002c045000a33b47524045800a06dc1188237020219c411580451c623acc74081f32275011602293a7034a183c87f404580ba17b46468e371c820f9c01e81e9008a390c059817102d605b404f80991b1e01ac20581cb03ce38cc30c8277031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd691381570b620cbc279841d07ea41c42d087d907f10fd6913920b076e1ddc29683f52a0a1f6220ed443244e055c2d8832f09e641c432a85950b42298c4c1871f122e25c44aa839d2979102632a891712e225544c1839d0a210cde7e08fa904723c3a0c9c09502ae16c419784f30b3e03b48384151812a0cbc27981510b56167c45d80ed0f85054645d8095003a005c913814302a2064c1db950525660cdc02483f907de0ab406743f98bca174c388832f00420b4c007837f22a2455c2494337812a064c905853d076e0cdca328770866f174c2ed864f012a064c1fc83b72416054419780210bca489c16983cd07fe003c00b8337011647cc27589fd0812427c85c9045066254341bf90848813102441488d2866f02540c983f9076e0cbc01085e5244e0b4c2f0801d04520cda1fcc5e10ba619e219bc095015e543419a83e91d51064e04a922703260ca417bc77d1d5d064e0a89505012a16c4197815709e601243be907103260ab40b883f6832725742748891105e3b720a8c095065e007400b852d2416446406781570b6213cc0a885a120e1054684d85d3244e178405786792a1a1f64808906e82870cbc01085e5012a489c16985b107fe003c2e99493258604743cd83b7061a143c02483db028645c438b87ca812b02542348151112e42ac4b8409588d225f449a895d0a9a02540c9882f05ee1e6c2de883b111644bc9a7888e85ef20bc4008916832702544be854d126a11a40a8895d0f52064c97d829f0982253a0c9c42d03261f444b3419387f2229448b859709de211c3fa883f242a20d441d87db0a9a169439083852522045c20f9421105647941eb819305ee077c20e833708ee462a3d4c54d07fe524c042847b29ee18bc29b883f106a1cd439d870f0e42243229bd471276a252a04ac46912fa054449a895d012a1584a708537105e4bfc44c40958f5222944be854d126a2574234882f0b7a20ec89792ff012a1ec2417c4c111251ec6234897712fa153449a895d098216f442387f5105e22b449a897d0a9a257426085bd108e1fd441791cb12051ea64ae893512fa55d4106854d0b6611a43d484c10b7a211c3fa87b1239622b4417c38723f11ec63d4895d0bc2176c35087831b0e3bba3d4c8b5239625e229bc5612a66542a234c95d126a05444be87b108d2225c1ff8d311d2a55d43d491cb041a226c458854d053e14dc42387f5107644bc04a83d711560a3c45647a98a9a20bc61e88d9053e20ec423912f0fea025445e812921ba0e0c3d48902905f227445484b925fd11a60a88469105e05423d8c1510f6211a4417d2b91a622242234c97125e211a23d8c97d02a224d44ae89170f62225a400c3850e4215342de883b107e1f6c41a921510e6229408b90d928411ec6390854d07fe003c0108401003a005c27087b10fde1fcc41a91970e76437c14f862f209625223d8c38521d511a61ff800f0802005c2ae87b109ba11a23fdc3850a611fe64598517809a25320a8c97d0bca174c28b81510f0a1fe44bb87112046250c3189011218d1fe64bb897d0b421fe4a8388a48ff316844b8870d1285146e08e850e8a2f16ac19784f30b3e145c28d87c382ae41c228dc5b302a2146c45a8973009a253a28dc517126a25743e1893f12fe146c443881713ca25423e1c51712ba1f0c45788bd097e410c45847c38bc205442ed85170d42408c3e1820d12ba18c4770868711311f0e2d9804d1271145e44b85170ff225f228bc59f2632145c3e1876101b617123e1d0dd0a5a036c96e4517a2324acc29687612391054649a895d0f86225c46784e30b560cbc2d284f30ff611d42cf9071226619540a881570ff225fc4b18517116d1fee19785ab09e6167c8388951041a055c45847c3928625c44aa895d112e25f42a5829f10762044a8780b5107e485441a85a50ff244649ad852d025254142a588a5122e1f0c27789668ff3083445d47dd9f964034118909688d3022c23447d18ab254123e2c341287253ea3dcc1550fb91ece2ab95048f630ffc200855d09ba411a3cec543220d124e249947b05ba38023cdc11d151d1d5e8288f31233d145e2cd85168cab1d0c4c1451b8716159a28bc38b0a36145c41745678e861a1c3ab4537870e22b2298c155149112f62d5859f02ba428225dc15d0789124ea3d8e2305b63d1a0fec1fd2575122e6568e3088f712d4a73893a88870dec1b143b38a6e14c4337822106a6164a1cdc25322d10c4630691c681df03bc4e942f98a5a472210ac59f0b8906a620d840708ea110c9478492820b1d0c97e91e128e503ee25b841b09de166c203879d101a440a077c0ef14820edc5ca83af020a0e0c07d8b4e820b0ecc5a340ef875e2d3c10a811d07660edc1c180ef16922d1447291192b6a29648fa80b516822cfc2b38b4281df08540d483b707060be45c987230e860c442cb854301de04149e540ef864203ba188c8fb23ea2e2217cc3b7172a4f5c0d4421583520ebc1d983b71202238c47393d711f106a654e8b8282f70f8c4e040ef815e03ba082c11d24b20be410a810516c62ddc25b8b6c820b0be408e9259020a0acc0bd8b5f09822d920bdc4c9097a2de2082c11d0f56496417c81a9062212d41d9934724b206a4188810501ae051c07c817b073612f459f879916c10e6e5a0879916e90c4647584bd11e10be608e95b4842b) (ReplayFast.packedGroup 6 0x1702019c14100651f4627a84f10bfe1c5a3e1c5250fc51ec60b6802302d603da226c48108991ea630d94bf0d232ec4348479da29e10d4900479b8c0a4a1a3acc4f117fd032e00b801d01951d5e2a2924a8ea7130c50f44a78b5a14bc253859286bb0d748cf90508997004c00c80ca86bb469c3ab435b86ba0d6a226c44d08761ff440f84ca84b3096415d474b82c64e7a397d04113a51cb621e8d828e1303bc96146f98dc6096a017c3971bdd000e01780028d87166c39646a582422e322fbc37b1e6d11362fb844c8d4316643ce469f87c601b2035c2fd00d51a7606b8bfa8cf300d495b46619afe01d22c3d0b100e912a62c384a88cab0954a7244a584be51e2053c0a7094918f67c38074837f21940df456f8b4e15ba21bc553086d189637395528c3f153c5e84615823219820b3c1672b3917962cd93c68b7b153c9424565872e1592060c11d293e03022bbc74b0e1106c62d08416800717ec34f818c8003000c00081b1219d15ce01e94d928924e5a29bc5f9219d03d61a780f52281148e29185371e4a07547b3453783a2073480c45239f3a3e140ed8efa8a3b14746a48f8103be3e3228ec51d03a607546b3451d9aba075c7fb440b881614747a0440b88163bda28ec1cd03a23fda28dc5b10b2614cc0c345178972285228ac993132100260cc8009003a028423845118bf252ba287d49709e713cc35986b71dbd13ce74586af1d1112f616d8e9288f704a44c5447782ae00fc0ca93030b62061c960852d022228642d085d307fe42849c1920088cf395c740826f1d7510267638e9b1cea2cf472e430d9dde3b743588eea83271744945417da45a14f49024151875e0314906414381720e4c0be40758286054423b807512fa064c18694612a0a03e42ac893b12aa22942cc86c325910c364be819302a22574a6b896712aa229425c91ba8327064c03a851712f905460c9897108ee4e144be8193112e0c34024950b0512535c18e847b0a6e20fc41a87370e6a1c8438f81510df224620c9c47700ea25f44ae85e10bca176c2e985b3097a1ecc3a48711032615cca6b86a1009a3bb44a7868712b1064e3d984770b3e0dec0ae80211f59050e49a8075006e25f2048c55d239101d6048807512490256279907080eb02544b888bb23aa22ec0b1895d028614b403a859f239212f42e0873f0e9212d43bf9327016a245c4c189770d0e10244438817092a255203ac075028614b48e4877b126901d603a81430a5a003c01081930b3e54142e084e30222003c00e871d0165064e0c983cd12ba17842ed86a10efe3bf477741939176050c29e85e10bb60ef4990937f0eea1a920a1c8bb245a25f445d85b10a1e155c2ae854100ea257487483830b4a22944b3891711fe50fc4a1898309de045c346841b105a221434e4075917616c408e80750286064c2af91d50a1d064e04a8970828722ec9548075917602544be8091124201d42cf85db023a16c42af95630bca1cbc2e08157023a16c42af9563003a005c0c38185060e033c06e935480cb20544428064812b22ec2d8809108ce050ca8b8193123a15840ab8094832702440a19517085a04742d8897d12ba0ffc2888157244e524c961920b061a025448f83e10b2e064a288c79b0287024449283af003a005c90680cf075e48848ea85b312fa003c2f280210ba6144484d82cf0fb2535c8ab851b0a2a0acc1f783790285146e1d7895d0bc2176c99185230d563bf486645158bc2176c28a877c8a23487c275c52d2a0911de048892488cf024445d892508ce260c4be895d0e3e255449a899b11fd11a634683950eb1119e2d9895d07fe10044aa84b9245a14b429e9323240a1e1434286d90da62e1c2338942888f0014745441f8a9e49d48f1946c883b12e42cc85130a3a16dc9ab920e88131a1c391875287f318d422343f58ef6138c30f433d82c64c9a048c09112f909de3a1931483931c7c2a68743177d064e00b85db0392003c2e98321028a19448b888391196236446093350c49025604a80fb876e4b0204ad1ef0a35024604a809101f61dec91788968287454424940fb92e2050c2a6809101f60fd40c980950eee32dc19780210bca0b4c74f815502ea25742f0801d0bb6005c11480d5039239ec6d18e63067a09dc2bb88ee87eb050c04880fb012a0fd419785e10bca008400e8193076a08a41688fd087eb1ddc0c9c8a513060e8c22f409192ee257404884c1028603ec97d883b225e229448885e10bca176c2e988fc812302444b8415182a218c431b88d082a324f431988ca812302540a180fb01221de44c1871f173e2292048c59f07fe003c00b8ed327d2408c7578ee500da0244697843d128503ee0a1809507fe176c2e9949301f6225c18683210c9e542c84d81510b6640449e28ee282a30ffca498095112e0c34190950b063a03ec0a1895d12e2259c43d8bbd118a241c260861481f7050c04a895d0042054407d831d061a22643bb819281f70fd41ff94932022225c2a683ff292634c407d890d1212241c2cb910681f71694390811912aa259c07d894283270c7431e4151812a15cc1ff94930286064c0a843f58ae625c20c9c0950ae60ffca4981431a620c34144831d032625ac487419388f6256c8f0853682a32244a618a1a828722ec0a8809512ba007400b92270286064c1fa82b3019e4acc07783b70811)) (q (ReplayFast.packedGroup 6 0x23be4778f4e91eb23d481c490785ce3fb2481cc8119860b7c6694901998a320c16f8cd4836f0b342e881b691f70c849b148f9815a02142b092bd055e562247bcef105ce37e247acf4905ba41ca46ccd5f0466354a139cfc704e636ea0b2c36b0b1e23640b248f388062362478cf49273635b2477c337045e3c92476cfc1045a400a474c8e911da08cc11c8e6491db38dc1178e3491d338f4735822d1d01239662888e514e24032472cf79045e3cba255c401080612ac03a48e19ea62384472822f047a3c4a472cf29046e3c12470cf53287a08fc6e648df89564c149d684ac8eaf166c3ab48dd91ba3cec7db822d1fe1237646e8fa504723c2246ec233045e3c7246dcef31dea08bc77c465d8cba3df41168f828cbb08e41198f7a80bb012c32e805c91b3100435280749087210c9d246778cee37f2352c4db0959179635285e491a7001475445e58bca3c7243cc19f052e3c7218bc98b062e03c49b5478ba27a2ad44694487898a101c243471d800a1ca438e8e8a8edb1bd4270955c8e53001473a471d845a391a052c221268202940c241e5806a079489e41ad844608842e781ac844f089c92a91508d4b53b478482311e8519de16c82311c0d19d699485928c4318a4310840a844f173c2e892c7044d17ee7f9905704763cf22f8c2351c251796a758fa485b33834705823b1bf5097e23a85e483570ec433b81ab1d620de401241ab87620b6471f81ab0396097c763867706de00942fd80730eee3a0c1f781fb1d8a1af40578a2485b30ec416c837b1d610b661d882d90e3910d603983ee85b30ec40d58ea305aa0b8418d8e97280637b20d5c3b104be3b1c0d58e3f05b23a0c21a85fb0eee17c476286bd162917c633b83b1035638fc16c8e83086a2b542fd877706f23ac439485ff0e3910d60e681db03b210d216cc3b105b110d67628e5919b634920d5c3b103560b662fd83ed1d4506ae1d88ea3076206ac1f48eca83570ec4741825f1d8e3ac41f98777086a3b2416c82e51d2e37b401f867501e206ac2e685d11d8a0b3c35e82ff162a17c472c4435886a1e2cacb425f87621a943b6825f1c7d1ca61d8864f22c61ca49bf476d87621a941bc8eb10eda0b54a2c87031d2d1db61d886a506f23ac438ec2e31d911a9601286778d4a0ec433b94191d8d1a961d88e3f0d4a39b41168233180a17ea352c3b10cee0944763467784560ec400286770d4a38fc11f8c050c561bea352c0050456183a33bc005045608ec71f860f813a08942e793a68bf70ec476545f1839a075471f8ec50c06193a2c4c15d06d111ee1da86a487bb395475381d11c750e7e12294528623162493842818e8a1bfc3b9418d837217c40c6846100164602039c073073e0a041d683dd054206e423d85f108c2207c2d083108be306e481d94030ba219d42c8447b8e3a0954a018590873f01cc1ee828106630a8410b427ba8ee270408842178372085c2c89167103d085e1cf81b99d423a4c30782d705b237a421a8eac831b1184831881e83170d8c8bf836880e7062c19883eb050201cc98191d5031a090c1b191810be106360c5807323aa0cc41f581630502207c122933080e7091423d82a105020cc41f5818b0be21db440f940305de1414751832f054e08ac039818d1c6a06e47198275135906e61408331031611ec3b6822b05420cbc1f58ea30be2207c282940305de01cc0c68e350372363c13d88e483730a9c0558676831b39a4752818d0f761f043e390d303723aac72a902b10f2365a039ce6b1c7a3acc2fd818d0f761f1c10b8ebb242e3adc0398e572056366443cc27b244501ce13a800100e5207e7508e3b05c237a23b6c3eb0be2090c47a45f184aa1646750937b1d5911ee0c5833107d609141b1439f873e11848a0800b20c50e7e01f886f0ba245c20c5c2a1050211ec579859103162b8c1cf8a868b232ba41cc8ae288f70a04751433185020dfc1f8418ba60604a40c5847b0be245aa140c8d907c20fb41f382a70542164418e8ebf0662545c40f87490a72398c5718275050239ec6d182430996393443c88da86630cc41cec8df15ae2b641ce8ae48663515c74f833115e5164615083290542236446e88e5054e0f9c1f683e111c223dc395876d1d7e15fc2c8874502e621bc12a940b1d3d238647089bd07562a1a472c2a115c52386930832891bf237c1d0839915d5237e57383a715e9237615092270651236e16a8e9e91b30fb4ade481f94f6207c56b48d380f6051a468c0c52565232e2b49450918b04740a448c18e920db245fc38d24f922f635886b91d1522ee0aa838911020f4a45bc70300d51a8ea7d91f11a8504de351813691670fa4748474b877a1d2a067c0a1019d22c636b86dd08dd22b64568395072e2a52456cb6b07262b0a455c7730db61db2454c58d0afe4ec42e0489da7f6298c2a1854914d52266405886f06b9224e83d8fcb04ea3e5a448d07b112240fa3a3c7450e8e47dc921489186763f2a414c8291a9518f620080750c7a032c34d84b2911f42a482c83e920f1222e07f870f1c45180630085ff240121462a6854318b521260909232905f156423c482990523e52416c55708f120ae2ad84789053077477c449d89ee127240fcae5075229e2169c4f509ee0d5c17e82d29003116497a465f8cbe4bca3fec5330a4a05322d4c26f0b511f8e2bd852501ca) (q (ReplayFast.packedGroup 6 0x18043274817867e21aa179c1af05e51ed695088728287050c05c88170f691a661e98a8121c50ece88a83b28237046c4fa46978c3645ea349d5170d3111361f388b2805300a4226457b8d6a2462101c57b0405197e0eb93428c431d2431045838d9a197a254c583095117a634b86930d3601d42f443b38766089222dc1d708b5247e1be91868b5b16b49014131825e04c22f9c8492b5d0d462f98350923b181464c491984fe3382399c0630e65199e21f86669223037c495449f81fe127a487c90f158d05fe530817f1481243e0bf8a9e921b0f341938ea0921729dc92e8a4e8f53123c14187a8921319442054817902e11d247ac60121451f1633487c488d325d43f7927481771a3405d84688a43058c4d3447588ea14821ccc40108060e6246ac44f011d04ae09581bb06292316887814f0bd122c61a391fe910f01d426d84aa907b04548d74521896e4bda287c395153d02fe287802480fb02fc03e4513a3a20f4c290851324f520de34680bb29551076346841d1335202627889df22bd1f5625680748353151425b81a88f6f1a1c4e7415f82be01f23cec3930516394a3c4c39507162a421acc28b088d053620d84b706b1047e08f806f029918a629f805f8c52017a3a3d1eb13a50cfe3ed87e5067d1c8e34d90fa8e2319cc61d411b8236288a364c9d10516270a353c72b0e920eec45546a38e560efc344c7850ee118f66e190091f4d18861de816306d915be201863c85e340bc7c582f120910cfe1798265067d12fe1c787b6838b12fc0e2416182c2032401145678ac202146d04551835e3e6a24cc4990d4e4322259c673004912662598499187e1a245ba450f8ce6315a259c7d518b11266346868716fd12563a38dc8885753240a343a1874204121fcc25111c90e66259807487230e442a783d30732473a1d3c3ab0d1246c21ccc56916190d9e916853d26450cf658a867316150a9e053835a84ef0c2c184842a83e316742ab93890c021a8a060d13309b2167492b92f903e209dc6138c6f18d230ec62580c114e6154c1538bc10e461252153c59d24ae31a497c8c6f187644cc26c8c4b03e2309c4f28817110e0a9c56891d517da4c6c5c842a7a26612d40f88c270b3a495c63484d918964be46378c3b13ca20544048a73038a2c5c40b8887054e56045f642a78746159a0e2c55300ce0fe2060c59d24ae09dc63492f918de30ec89984d9189607c4613883d0b0e51dc2ab84f10b560304568933b17820c7436481210f2e54cc3ce806f01ce0d9c58b8621038a102a13bd13309b212d497c859d0aae07c419e8277187a30443888c3084ef0cf42ce925703e2155c97c9133096a136413b87890d4a0e9c24c865307320a9c353850e873307c42ce92570aae4be489984b509b209dc3c4833d074e126432986a50b0e16cc0128699009a1e3454380e5073112662ce925725f2161c89984d903e216cc34c9581009a50fc5698ac1158e2a9c5198551092b045c2b743a78b3a495c0f8855725f244cc25a84d904ee4e143c443998ce63faa19ec59d24ae07c42ab92f9226612d426c82770f1216cc6368c390e3e0cf40268ace867b167492b8c3922661364624847503e2308c20d92f918da475419e8bbd171e02d434683a7093109de2ce925725f244cc26c84b503e209dc6368c231872312438f8743083611d4997868d171d09de2ce92f9226613642ab85b304ee125461e839914ee2a7428fc04d15a50e6697c85570b3a44cc26c8277092a30f42d9804d07322b4a24ac6310aa212d4176883684ef44cc26c84b525f207c42d98c291822305c343827708ea549c443851f102e486424a8ba9016a52840268ac0907b175414e86a2818303041f1938e906f019456f8b7c8f132fbc5ea8beb17b61c4617680648d4b155c9ce89df0d450e66352832f0b3e48740ab9227073205cc05794d123fe1c445e18b93262e2ce2388c6a5015e489c01283750e210e66913836f06fe1c445e18b9318d62ce41cc828d1cbd1c460128bc5172a045c1618399042648c4926833e8d4b49bc097859f00ea2fbc34cd27306f60ebc22246958abe2312253c05b0a5e164c253900e89a3102c28e803522e50f6e31584ae8313130ca5141519af63d640ee909080fb054406284db12121a640c48007001a134403e82ab0da21b6c89b81c5007600c424587888313242434a869b02a2031447984db07b617540ca81992b6a14ec09486a50b1a163c0c4883707860acc05786810a13238401244738baa179c389819503361f2a0a8c0c509b623cc2398151015a0f6a268c03101d101f647982b100fa03a2239c69b121111262a784d082a3179c0ca800d0baa066c0a880c509b6242422480e905624464296853b0252047445886a5064615f40b68b970e22124a224c90902a2031493795b50a5a14ec094811d0d4a15f4239858f031225b40708195032e14242248323107a102c46a483d832a066c369829d11e914261c1868506de20f41c18508907b24dc4ab8945121a229a284c5d5266605b428489531282152c2cc84c328e250a441e872326a6242a486c4c31921054606288f309b60acc074803102a20f6a484c0c509b612bc42d858f24d50f6e062802323ba2d2c4c4415182da179c0ca85d5235a054416580c525660f6c389849291df01d42d690a091db37f41728f2c866f0cdc477823311d9) (ReplayFast.packedGroup 6 0x1c7c2cf85c10a4a0e6c1c1913302ae16ac1b783d50fd61fbc8ef883525fa1cfc46680051dbe3b5c695843f246a3072142c28706de0ad41be83d10fd61fbc8ef8835185a402c9d240678de20a1c3ba8067056237d418540678de237d437687750ef60d9426692f1041a0ba451a8ac3050a019c94b8d66899b095c15a4365850e0dbc38f836525e24b7409d854105d20a1439d88770fea143c1e843659bea0d921cdc59f21ba14b42e04365945a26a44dd87af132d017e378877b00be301c18485b3084d0c262cf92e30b81017e02f82b10de2167c2e0852d22320c24514430b93520c2c51643538aaa045409b430b90fe265a02fc6f10ef6017c6fa832d1a410c2601b89a8860b001469542e9841a2a1a142c20d0c6e2b02141c57d0b81017e0d2805e84832814033899480bf095c3bd805f0569075e4ac898480bf017c12b86f10dda1b9c2d581d715aa44cc3f1859f25e202b40548b0508262074120843b1da909068578f65046a3f520ebc05f0de21bb436d877b03ae419c6fa832c83af4bc402f82570de21bb437386db0b5637d42cf92dd22661494294852d015a02a42589119082620741208dd72172075c7b342418b56167c054881d0b6609041a98dd308761e42120c48f147a09fc5af8a9900ce255a0ebcfd7046a09fc58f405f84ae1bc4373877b00be0ad456a85ab0fc6167c054881d159a44cc0568b05087e10f472184131fa608d4856405f84ae1dec15a81dd05061bc437686db0eea1dec0eb8d411e8a33447b5805f087e09041858f5e84830c14a6592770655075e0ee82570de21bb40eb8733199636c479f805f048209fc1428f0f1eb60c144ef424196d218dc0338df5147d017e2d5855d05d214ec02f41d783ba075c14182570de210fc12087750ef616ac1848da51b5615742af832b060a0c2c6d742418de20a1c3ba86ad0b660dbc24784cd103620c42bd92f10f2209043e787ed07a20e0c185d51f11590a0e12b86f10dda1b9c3ba877b0be20c2c4fb913b08d62ad435685b30d1a28e45ac83651bae09fc1418fd722963e721b2d13b0736290c6ec8ddb1ba617d41b24a43a27609fc1418285147a452c68483491f3128f67ed80291fa928e65f9863700ce294c2af9282861717c412b877b164a1bc437686e70eea28f43f191330d1a0c2c5ac835304fe0a1451c8fd7213e0d24a6843539b66376411a83531b7928e65ac827f14723f6c01492f126da3f5251cc7e306a51a3657d8adb15fe08343468a7f24de2bda185c1dd148636c41a992f11e1e09fc5ab863716a50c2663c8da51b56418418583090c5117c612b877b164a1b9c36d8a39034e173c24085f0947328f412b86f10dda1b9c36d877b0fc62bf45248a3906a716aca6893ad06aa0d4c2cf859294932c9452490c3046a3dba524c1dd1ed6290e21f92f117e528f612b877b056928e67ee81dd1e2927f64fe8a38896f173425b45178a2e28723a9ca050ea6283a25bc5d70d0111c606b93948787305460f8c35096e311210ec19908e237fc10e83c281e703cc1654a39a10a35cc21e907c92eb302c4ba4a239ae241fc21f907c8977055c25d47d58802100c3ea46ff80224f2204fc54f013d014e029813f063a0514717463d8dfe568a134c2690c79189e31392d48f7f08ac112465f8a221efc32f4a1980a244a201ac03520c528560d3913d0b9e4ff237dc9a70df61722506cfb7209a08d479d42bd9f263f0413c908880af270c02b42b7856e02bc15e49879eaa08d47e3496392c6261a501c27f15b927f64fe907f087e35c24fec439087635d24ecc9d9211927d669c8d77046a35524e6c9cd210d20a67de8f4b046a41da0e7c1cf1051277e0e081c3002246aa3b5c5cf036109f63b5827d251127667a882351f85073e0e781d103ae34e24e7cdad046a36ea0e7cf511aea073c7ca49cd9f8208d47a749c5817e30ca10ec21d14ad088e1158222938716c45d7461b94ae44620dac61b036918b6294852b0c5a4eba139c6590f5108663e3821884d309cc13582691b9d26f611d908c935f38f411d8eb8800710e400146138c26186c7ca49ad885a1052348c61b0d2252e24d3c66b090120ce21f845a890309149de40038902000a28bc517141918ee13286190c7620cc3e645a98b522ec434b499d815e08924cdc6af2981264e11589d8931f263c2638a02932308ac33f498f941a13244fd498b8c0e4cca324c7490c9126265218ab68a93152493f4087810e3a5432593e492ff08ac05942bf84560afa4bcd369212119b6336933692eb303460984c5185525ce2628a0a92c7272c03389ac8173267c4e480b913dd25865838b1092bb138447c495b94a201345294959932a01344c74957947a013451f49539582101c5644951871626723d6d2130f5912ce63084b3186d102600284088cef19b43a745f1800a3b9a16cc67705b208b42f8494f800a37ca4a6c0051d71223611582ba83a7074c781462584222384312888c8ebf325489e803f028d185e2e886168cd3534447241918ab619a43af8190929729bc3398a5c92934f9c5394945980619cc5fb4941a9760fc249fc3a921f124f64d7806713d924ee1f68ebe92731c3c6374937896a1bda495c3e307ca3fc2490c299251924660928b9a8d1f06ec105466180ea03144798660836b06d45d8868e86cb12041b248b3845608b49d48e3c8c03)))) (q (q (ReplayFast.packedGroup 6 0x1d441b7828488e30e5c3c4434580a21d443bf837d25724c0402f40bb8ea2014402f83451bea4d6c06e877f0e3e4ae4aa580ba88cb014402f801525721dfa1a2c0510ea21dfc95c805f002a138c93782c588e20c2200ac015002e310200acc410dfe001c00a804f0c3506862aa871f093e1c3c46540518b660f7c3bc877b06f601446348c6d17d6068453793df14ca17c20d0cc690b664b0c2f840518ef201446378a2d25e203046148c5f029b2d6c61e405187d20f7c02f805125e2030438a8093029a0b14401837b03420dec1b7870f0f5e223a162c05f00a2038c6fa414d86fe009402f83df00a2024c06092f106f61dec5f68c2718b62b441d18bb525ea30ec388909c81274acc06e839a80a30dfc1bd877b07d20fac1ef805f004a0b145148bb501261c540a6922721ba0e6c02880f308ca5734289870f27b641920a6c3450f5e05321a2cbe314d20d1456442c587d20f7c2d992c314520b149c38c330a43013456442c5945237d41ef92c306f61dec1f483eb00be16cc27c8715176a1c3c16284652b990b1638785470a4201341628bd88a432b14a9d8ac0858b013481386311821024e2cf85ab0aae44cc3e2809308b205b4a714051a1ba01446204093a2c213c4049808d148a014447a40bd809a30f204cca35009a297a02fc695017a472c06f805f058a2e8c290832707022f24161869901324e34225469580be0b142d9849a8c17295c86e45fb9eae3a741738e388acb173c70291c28a37347c74481dd1c6d028e0518abb17490c2e06989f8829b3fcc2fd90570d7a33cc82a40d3829a267a05ec05f0179028e2b2869480bf167c02f85ab07be0dec1f583e90ef2034c28d815721ba0254093830b01463dd228dc05f07be0fac1f4877901a60dec28d80c1144e385c567451b80be0f7c1f583e90ef2034c185c71526223ab2051d2b302ae0a749a294232ad6028c28d40d386fe0c2c06087c501a6009443c89ba81a71f1489980d30c150c2e18587910f9f0e6c06d92b28f231ccc18592f10e2a0dec3c888030f9e317c0d0cac917c6068460e47cf86f60dbc387888f0f5e1f3c53b47af8f5e1f3e0b6888a8f5f293c1d18a328f231ccc1bd8ad114e631bc5f68c5b01fe0e8c0b68e1e8e6705b40a346999b7e309222bd30524190846876891881a7084410384570c46034a34acaab15491a2e1cb89508aeb01d40ab885d015602c412e849303360b2c80a861a8897104489985570f6613c46a1856d068202ac14e87250896270a290c59f09510d2e3a8877e858b0b141e6805f12610b162cf8521058a12a41a542c58a420b142ba834b23962fb45e083850af30dbc1e987eb102228a4978926f184e312c5c8868b0af230ea346c22b070115d616285748a431484162857515a255bc5f6837d004a33743f7921514524bc4613855324fe4a1462d80f9015a251a28fc6730a3d15d602f8c688a430b14539451f93ca219ca8e417fa5e216cc52e817f0af50b161e6805f0efe167c16284690e8212a60ab8749077a05f428d84a9256511a6162868d0a1e02642cf91cb0a4215744ee846913a5143e8e583cd0a3d0b163468521079a0b14978820d158a2b045ad8ac9165e243a162c36f0d1a0b14287837d004a02642ba42c586de167c2d582c509e21044287874927c10b161b7868d0a421c54236837d004a19fc2fa8ac515460b12290c59f0b5616cc61c85f123962ef439081172a42315c278852117d60e1487387db24bd1a362d98a6f14ba15ec4cb92f102ff49bc0bf8a5a8beb16cc1b245f1959e013461c457b94ba0134519450f8a1e26a22bac8031352286c512811501fe2482289c71527ce322481b446d93d249b44d4434b879a02f63bf805f8b3e017c3bd834b09c64b7405780ad015205ac0848a8524de02f41cd434b80be1dec4fb414d8746278205ec3810a5a01d41a5405f80be02f40a68df4817b017c3ba8c6f08da053495c8c2712f625f42cf85c106120e6c2968383145249bc54280bd189602b43d88b9118760d1c41b874317d911b6033814d89c628a2033ca7315a231bc1b7913318b60e5c07f883d0aea144a02fc7752572019c02f8df526b61a54aa584e309ae03e405a846d185230f462f814d189d11b638f80bb940e286c9348a10813305b466c405f80ce1dd43bd805f14ee260c4c08a2d09c61e54542839b0e2a317c8e9816d11163894969405f80ce055c2cf805f0ef602ec271926f150a4b74074839b00ea14b404c80af015a0e041a5c34706961ec423687c281771c7c95c877b0af6135c5038a11142e02ec4e9457b8e3e4ae41b7913307360e0c2bd837d0be2497480586988be3296c534926914b915ee899838123aa147e193830a8a1f265c93689e880cf1dd42d98067099b147c61e4067a57216cc0338df509c60f4638f836515822b14934954b15910d960268a1080cf1dec3ba871f00ce4ae4271820d22662b0456492691589019e1b78067132d0c2e38a8e291d590a16485828515a649b45f74285a4ba49045594067935228b408a8b1c80bf019c02f86f10dce1dec06c8df52266295495c8285054a167c2e08525226616ac59283811b7e1c5448f80051dd10a1649e828485d3256c5184285865a36fc38a8d6a80cf017c03380d91451019e378805f0dda1b9c3ba877b00ce036451682871bea44cc1cd83832572200c14282a5004a) (ReplayFast.packedGroup 6 0x274c5148a4b13d10d2e67c917d0de90d1649d8e8085db05f422b87f08177149c05d40d38d16034a029c32100a50b1635a8832810f0ac404342bb8a8a276a142c9750785097e2f6899a83e30f7c49541a9802a1e120d0c01523cd05fe07180d70faa02b4054861a829f0f8c23b414da9ce23e20a1c74d029d04de3cd8cb0826b0054758411b8a6a129a089c65d11b504260e584d08203167441640e793ba1d1c51640db872e036a017c397005d036e1ea802f8fd600bc89791df0ad615a4a7a40bf877e4b0a05cc38507a5024e11586c880cf00147754051880e308a00ac06706fe009405f806706fe02e433f805125f21c541bd80150122270406d810101ce29bc5308a5b14d2024c53940e7802a0144033837f25f21c5405c867f017e036c0738c690e22432a080d1c90b3e16aca6d89e9144a02ec4e9867304263f8a073c0b9002a019c04882150b66014497c80ed096a02fc0268ac913522b045678ad129b618c407f87a7158d036e97c89c11c52252497c93110ce6536c10a84b50122036c6138c5b01ce312a06dc0ed25f22af465f40bf80a2019c05c801501da0dec04889c118722b1452e8c1117b2284408a94db18621ee45b840bb8a4a207494491248173019c00a80510922233c10a84b525f202444e08e29017e28a2049c6310d85019e06d8c07002a27040338093245e02ec06d92f1026e309c5688c3b0172316a06dc0bb0b66126c05d801500ce1c5401b8cbf1de102ee00a806701264724296821501b64462049c0bb180e024c08480bb002a2704028810124c20df419382bb02363ff2080cad114e62fb40808c5a8177042438a8015138201442d981350226498419380ba822700544e085b306de044a09acbf714aa2ae47ff8bfc822711b42bd41099452014400a8e27012627041938699002a27042348050812728a408980151382024c1938715002a16cc05dc109002a26d461940938226005402884910e2a498406880bb1b7e024a05dc4910b3e48f44e08a11026a296c5278a3314c202ec520413597be26a2089c05109221c542cf8015138247242548e270a5a0e041939119161215d2084c715009a32fc83940bb82aa050a05cc5530171014600a8051017651dca6d922f25e231bc089810918b5044e4e08a72821330ec07f8c4b184e1edc63440b98b3603fc20391b924fd014602880b881cf03fc12f40bf9436200c508884f101e285a028c01528ee0dfc04889c101ba48bca6d8bb5017e0144614814d18d902fe61980bf09310146a3b87150e3e009402895210e1e252c865405194ba30e40288c3081bb1c547148ef081730054a3b80dd0b66133406e8015138216cc38f80e725e20834084880315464e9443591df185a0d141be80b90049039e0eb89f7248226a206ec157002a08548e4852d030a036c05dc015239215742ab936d0e2a38a442790b6817348bca6d92f10b66083421380bb15a5028e4d4956f13d1024e05c8ddc80cf0054a3b405f8e4e028a028c6870341005602f805100ce005452a8df509c624b202fc01500ce014404980dd07a203746fa806700a2017c2d989310f26135c24d806326b602d45fe8bf317f206a45fb40dd802a019c028805f0b660ba41a582848127037c52a407789b242b200ac07700ce167c028805f00c6300c5fb801525e22fcc26280930aae2cbc8b09133172e2fe406e80f9180e04243189119022610da049cbf718064bc45f98bfd16b6301a00ac06700a22fdc03b812f0b3e017c03185b3180e1dfc24d91cb002a2e8c2ae87210b821164a908bfd29c653ec07c870b01cd01de097806700a2017c2d98775180e302438f842717ee0d2c3ca89f280cf01440338077012605fc498813482ff024c03b806700be19e409bca6f02fe29ca09aca33027629ca073c1170aaa04d48ce88728127024c073805f00a2019c03b836f06a64bc40318ad1184e0454ab7855317da0df40128299026d024e02f807701260e0c073805100ce0dbc2bc835281cf017c028806700ee0dbc1a992f10b3e08341628ac10c62112c2ab8b2f0d4a44cc0f88ac7158a12d4073841b05da13cc40a920e88971c5465f85cb1d5a3b8c1028a8686a731a41068acf058b018c049838307a61fbc90a91a30226035c88c4077858a037c4cb836f00be018c2258077145226a4abc83528a1f15ec539407780ce112c03b446586fa0092225c2c501be265c162805f0b3e037c00a805109520e048e5806313ba27a45148117070a143c2aa9231089635a43f042c580a21dfc033c06700a2017c3ba82c51bea1e4c1e88801187a1c546148c5f080e24e4768434ba5720052162c77500ce017c031836f14ee0b145f7926d15a6119493792b90f2a138c6278c2918be0c2405a81a918790b163ba806718de01441628ad3041a28b2162c0670eea31bc53b846524de4ae43ca91d5189e30a462f8bc5287e169407f8939022e1ce2142c0510efd019e0338051069502ee5608ac7158a2b3c14c851e80cf0b1414280bb0ea2138c6fa80668cf337d406e935a8a8f07e433c8314858b1d44142926f00be01443bf84e30589144e090831f02950a1651480bb8ea201441428df5125e02ea1e8cdf50abe167c9d5805e868b2ab45579269156102ee14280bb00a216cc3c983d0850b0144142820d01761d443bf84e322661c7c5198ac92a422b12142c3450176)) (q (ReplayFast.packedGroup 6 0x14c456840738e2a064a038c073031a01c40d781cd18c6077e5dd8c5517ce4f5c63341cd945201c40e641d398be3e8c61e41cd8a9a38a451689dd06a6491c43941af80e606bc631935f17760e7c5f341af94521c549af806d06fe01cc0c9c9dd032603e423041938f32074c5f1418d80da0dfc03982168303333c631407380da4e14a8b8073074a286c51489dd14221e6432280f9140e02240a3407380da0dfc0c082a900e61df40c683f080e701cc154806d02ba0dfca8487490762076c1b482d5048643440c983dc830301b41bf818d07dd058e3d6822882c30d748ff880a806b147401a840a829f01b41bc850681f701b41bc89e72935039e4a083ee813f11ec68b8561298a0c4422540958b32165c619407981fe1122036c0af06fe039c154809f2886055c91385b100f203ec024832100da16840558173012a02c4083814f132e058c1f980ef13d204146318bbb18ce25b4a1f941714ae186c3ef8161110a1d6c623410582ee2f045e28bab0b3204120bbc11714524864516416387c6225487a414f86fe027c07d80490b42055c07382a9288616c403c809502e6489c221838307e643d40a7829d27e903ee04f922700f20ca40ab922725861c2407d838313d226ec4ee82c305e61f7c442837c813f02bc0b180e700f207344dd831b064201b404f8ab3146605dc553409f813e06bc0c08c6280db1dec036409f8b6606bc0ef8a7318de027c5e041df90ae46820e6c1df1352073418d8a29052325ac4ee41df81ce058c154837f00f22bcc5438b1712d6168c57441af97de293c5f38ceb1739058e0578a2902c626a20c0c96b1775058e0b18a2d0e3e01e44f483a30e8605543aa888923660ce44ee831d2546265a0b1c9a9145201e407382a906fe168c4f4816313ba1f843ed91b310d6060442c80b50e5e1c8c503417b8216104422c4177a7be2b4a073c17b01ce05dc913837f00f206bc0398bed17822c5c1618049064216840ef84431d3d06be0ab922703960ca49618a9d01f60e0c5f68c69178230ec6318c6f0b32131c428857081cf039c0bdc17702f6489ca48846c81cf0f3424a8177035e01cc913837f00f20a440ef83f3076e03bc05784770aaa12640738bbb17ce4f7c63340e7a8da20ec8ef80e689332eac5ec93df187911de5368a4f14ba145453b859903910a460ab922706422a7407d8b1316162c3ca1f8f60835f05dc0e59227079a0ca49618a9d0e124d6c1f183e10e2a2d440d78291092906be8168f89035e4192236c17702f6489c194806d03bf0dfc0bb92270fb21684058815702e602ac10185b107c643740a7852d0a7614f4a828809176e270a0bdc17b258505de0bb80af145105de057836508ee11b40ef837f00f20f340bb845788ae2b2a0bbc9a9015627a40bb84958fae30e20bbc11525a2168438685a1112e22545038a2d082216bc395812502ee56dc9b2447783be0c744cb446d83be0c744cb8a2108d3366c50d44599542442a221d1ff0a060b2a0efc0af03bd109e5f38c6317760e7e565887b18a9077e0e68a2913ba074e4b589a8839b01e44f4418b8396109a0b1c9d313ba2a0c51441358a3604d468c81df1c89022e0e6839f26e6074a03cc18b00f20de422c91d52a2e058c1d784452442487c2968533125202bc2cf844302e647242e985db001e053c3bd864f0116235a221c3790b3e0574058817307c20fb4122844301e209ea22cc18b015e11364d484378bea28a204cc09914e90ff61d8877907e507361cf8d45039a35421cfcd6526e63cba0c5c39f0315076e0e181c10bb245da045c1db107232f43d091290115062e0c583a5959630dc0268c628317062c1cfd2272a2e0e920c5c18b086e0e7c1fe80af1452110651690d513a50ff603c8bc70e3602bc34289bb0a9e28a44e98a1107fa289221bc39f063a11021fec2910c6651b426386c483b3153c0ec8ceb0b3230f21d2c07906510e7e1cf80af13b90e7e057839f135201e41d28b1727762c6a1d4c3fd14e50e96194938510a20e945148e29287e4924541439f815e26a403c89bb07621d2429c8329270a0e7c1d2cb9126ba2e0a1cfc7151c520e942a842d586f20e7c21841db99be31c20ecca2d253a277209ac51b03b607646944079809201e42ab950506f21a7c22282a106360574494891128c24cc4125843718de2f0456883a90c2a04d416a8e3e886f03041b2c5b306ca26a203cc0790092059e2d0921f09d61a4a03cc07902ce2b4463183210636448c539416780920c6c190807902ce062e05789a882cf115ca3080f902ce187c2de87a3242a477c41f958316e2275c21b416787fa291a03cc31b00920de41d8844500f21ddc2b784952a12168499085d121a2057a03cc44d15a211345658049063616bc3a4815d09e20de41d885a102ce23bc2228649154e1c845678ac5098e16646a6916503161c2c3178ac10a02156403c92af13511136226831b17822e440d5c3a5035511361908049089a115e0268c36889b11042d0837902ba05cc05780f90b7a485441f95831421112e09085af0e5618a423d42cf859e0d7221bcb73074a2eb2213c63715dd07c60f8905287a30ee42224345889a0d121e1cc2725de30ea1c0c6af20390df61a98a2c82bf14ac39284788247134c235407d89b6057c29d812300f9057e06287ab02bd062e264863122c9054e0a9818a86a7) (q (ReplayFast.packedGroup 6 0x6640cd80ef06c606242f181950baa03ec0f880cb01da2244799823522aa0cd20f8c00f0332066c1b185e70bc6007c006801b032e175447381f107da06fc178890483e306640cb889283130dd449140ef81f6062402b80250bce06542ea819b07ca0f84077835d06ea1c644b68923270a17dc1d883ad114222e44c08ceb122906262f381950baa066c07d83e106ba1c641f2947681f7015c01285e3033206542ea868111c103be02b8025033206547ac8fcb11ca08b41f081f081db032c02b802506ea0cec82483ed20f5032e02b802506ea06640cd8fb707da2242055c0ab0049030e2cf801525cd02ce057802480eb003c0cc93c2804310a40619556802f003c037807b2216005a00ec20f2286081a00bd55b23a5003e44b8017001e03ec4be4017802e0074007897d016601d41ff94932a0a16843d9852d2b6a0e7c106889b115e1c3445a401d816603bc03a401781661ecc2e9800f12fa02cc2ed87852a0a1564076864d09da250c85e8976801f003c05987b312e1003e05995050ab2250c007818912a9003e05995050ab2250c1ff9493114a015c012897d001e1784010801d0bb6174c00b883b107e20d40658917244e54c41468983044a15bc00289770cf61934151428da3be25f44eb88fe819702cca82855912860ffca4988a50a5a25f403a800f08060084200801d002e11444bb88972b6a40d4a988ceb130502ce03a80b30196536c44b40cb819602bc44b40cb819602cc2e980750806178420080250d020a3426b88df09561b6c1ac88fe851b174c2f08681004a032c1e680b3002a01d420184012a1a1dfc9b384d9095623fc3b3828b2912167c859837d200d032e059893500ae032c3bd87790b0e4d9a065c0b300ea536c1d08934816702cc49a88ff016625f4065889701f70a3447940cb81961a144b8897d0a9a259c4bb895528da131c149884110c60a6c3638ba111ae18bc4a19501263a2292065c97112fa153407d80b309560e6425a85b71076211c8ef87f512ee2a244c1828d01961a8c93a8916851b01d40078021003a005c062820d2a6103ee2cb8966816725c403a800f0042007400b897d12ce21442cb80b313061c7c07d83a1110e255434288ff0cc254c41d5845f285222942618567128503ee059896700ae1df41d089770bc2174c33d807507fe54344aa90b5098e101c86084d5128502ce4b3859710a2015c01280b3074225dc4be88ff2a1a255414685b528da131c4a1884101f6218c21743a180ae4d9a059c05700ea003c2018401003a40d4059439f8ff225a21c0c19300490dfe16c8f0705be3c5a1bec37312490de611f8f2e86d30ebca294193832625321a9c0151d790d1678d8f2d05be37f2150c2a10fba3ec411b90288687001475c8e6b11663a0219cc2c306e21c3c40288170f690bce2a680b9870a02e416187eb0fe61f948cb82f30b710cc67c790f6865300bc1cb83d286374dc472643178a86165c2dc883f242a1522188c74306e2473a17bc01507f90bce2b5856906850bb683a878085ab2a148fd42a9877a0bb20d7c287035e0722150c7dd045e08f47f24291889e117429f42179926085c7bb82371e31085e119823f1fc9077e08592e683b3093c9de41cd839a406480f86b1204107360e686bb0d6a40920e6c3812035072685d86b90d7e430a0d7c6b70d8242fa0d5c2371b4d064e223822f0e51063616e8e3a82f739349d9822d1cf505861f6816102ef05dc11c823f1d1505de71b823d1c8d059e05093ad222a164a0b0c9af0689053ea6888e0824b53447d5410582420c5c18740fb80ea13542554057815e015a028c051187103be26a8efe81db263c5008973143902f62b4893e80db18d4613405780ae489c4d4843700d9027e05e8c6e80e72f5c5e7875717b901c605886ce80db28a402b922706fe01b41e6807108ae125415485a3245201cc976809f012a274c5088a2d140e03b44f4409f86fe01b41e68071092a0aa402b9229013d03b626181c8813f4f3c10b4073935211044cb40718d5a01cc3be8057029e0dfc038407380ae489c22b86ad06fe01b41da83ef00e60a84319809f09da263c329905e813f0dfc02b83b500e618cc03683ef054221942d7922708ae1ab404f89971d4e328c2348e2d0b4210442ac860101560494211405793ba015c07780fb01da225444b8a2d12524f7c4f440fb932e225444b91f481df113402b40e782f64762039c06d086901c6036833107ed015e514807300e20dfc077816700ae039c1c180fb1776319c53693d917cd03ee4cb80fb020a2e7207dc17713d1015e1bf80b102ce02ac2d884f100da0edc90592b307de14b429d853d04aa541402b829d02c103be22b80fb154e03ec0c680ef06fe039c1c1845f1789039e03680e681f703bc07d89a9022e1c841bf806d1d5e1df415483ef0706440430f88750fc2436495f40fb81de01c407d40ef81de27720c6c071148d03be4d4829101dd03ee1d48a3281df27a40d589d280e701b403980ef05520bda077c07300e20dfc03683ef01f60ebc077818d03be31945dc8be527be29aa0c6ca29012a50fc4cb849f18be0e845f140fb80e201cc1d2899713ba07644d4407380e60dfc036818d07e20ec407d418d80e6091412a837f0e2a01b41f2945502c103ee38a825502c101ce1bf806d07de03ec1c183b7084e01cc62d8bed1782) (ReplayFast.packedGroup 6 0xb4072800d029a00b4042807b002e015c012819f06ea041403783ed1c9901be01680e51bea0174029801700ae051c037816f07ca42cc3be410583162f4c31a8be8810b005c0e58653005a0034072814c80f700b40e58057004a01ec04290171ee102160ce823f1fbe4314332848080f7017401681cb00ae00941f6875f00f608cc11f92d704a23ee203dc02d07da015c0e5875f1c8901be8358f4903ba35b202ec0e1005b00b4029c017035900b602b802d0396014c04e8017146e0892029c02d0396015c50a800f005a017400680170396015c012809d020a330409a806f010a01ec0a080e32436494c27b80530a4637d4885828502e615f41ed40eb81d63d444de900481d703ac11c823f203d03ae7b6823d1e4d00b602e831d002e072c02b9017003600b463b81c2812f08bc699402d80ae00940e59017002e006c8cc8fab022607540e5805d00ae405c0128113222e006c18e812f1f5620e40e89485010a050490d8f05131637f40f48da91e460b5c01686050096025c1fd8f1b23021c0c075871709f21e7a02ec1cb00ae1d7c02e83ef002e072c02b81050036027411285cf0bae193c20581c3075a053a082c0170117015c33f405d802e072c02b878b040d005e0e580570566005c18e92290ebe065c0e0810500ba188c0b6842a80bb015c00b831d03960acc3af9158802f022c15981cb00ae00940db8125002e071c4724017824a06dc0458017065e0acc02b802511ca006c90883370226072c36f86cd1f5620e40ea81d1010a486c7828da900ba3caa0dbc1cb02c3015c80b408b8396015c80b81cb00ae277c09282b3032e022c1f98057004a06dc0f386df02c10bd68328bc083d323b478f41e78c562fc20dbc6eb01c620e2045c2b30396015c1f18251013a18ac0458224832f0acc0e580570ebe065a092c37b002d022e3b69446802f079c0db812507d2015c15981cb02da005c0f4808a802f003c006959101c6005c16685d10bb2177c32886810df907a60e184b70695079e09281cb034904960e58057202e049415980570cd20092092c1b707c60acc0e58057004a071c0f38085029e1b7c37288450d9a148c092811303aa486ca4081d1290a3c146d48f2b066601720a7c057029e00920f3c2b300ae20e4a6886df0035071e5a88cdf13be03a4372801a836f0acc0e580570ebe06dc0cbc67d032e0fba0dbc05703961d7c159800f001a072c0b6895d028e337c00b81b7081507060cb88f1001e065c1fb800d00de015c1d6807b109231d409083b5004a53448e9817102da02a43d8921b0592052c17a8529081655743a791c310b61b2c2f2419780ae00941ef8197075a534446e4197838e02140e085d50bba065c48441c787be015c0e3839f013a08942eb81e70dd60e2a0f3c057044a19bc33580e90dee4d04aae951703ce345c06a41c78dbe1b940f4840a8383021403783df00ae038c0e3801903820e7c112866b21e5070636f81c10815071e007806f24a6027400d86df096e071c205439f80ae122c012439d86ee2bf21cccde91d5a0b9c71d43919bd212f471d4181802a06021c5c1c308150e16007860a86fb22b44c4433b84aa07840d34335a6060d1c969417b8706015c012817b05e339341198e7a853b0b7c75641ad840e015c1bd81ad00ae00940028bb5053a3baa151ce2120660b7c837429d87d22ed4754429b80ae0dec09b420786f6081a146c2db1d35081e146820707ce2ed402b88d300490a3602b8025040e2ed438e4209aaca2f62103c05729a1066e5678673158906260b68492826f44e404e816b02e219d2084c517142604242608a0a8213284c50440ed826e4642057c0670049003600689330bce042449180ed114202bc0c488b9054605740cc819b07060e5c4608980831302bc07688a10bce4b0c14e8383053502be0b680ae81db02bc0b680ed031225946cd897a8313062445c800d12f6083444a41898b42042449180af06de03b42f38197033606241c88915077204a418c852b08f10426057836f01da0824450854f2ade02e445c89150212081c4c04209825e0bc445c8209051a179c15142f18bce0e2414682a385360a762d0882a853702bc1b780ed23ca2592146c0ed01f2042c4b2923912f502be2f381950baa066c057847312460a6c45c956f051a228214dc47301f203b42d9800d032a066c14e897b1e720d743c08109122a0c9c3cc810b12c90a36085871927e902be076829b051a11141c185e70bc617742ea88b9005e02bc012837707aa0a2c47e429b851a35bc39f83d1122a473c1bb8025015f02bc44a428d81de2602131c54d072e210a104c383070a0e1c1c582092586229a104c10911c5081eaba897a83e3393474f82dd1de106fe08e810b2a8a35820c4c199033618844c040ed81da25b2084c72b032e066c1df8129063103be3a48d6e81db00542f381950baa066c38993f4819703640728308803f1f0c2e0401b84c61422006c00d0bc6032c07683e90baa0fac02b8025033206543bb867b0bc9003600785e3003e032c07683e9001a006c2ea85e707be06fc1f58057032a065c0cd837b01de19ec36f82090212231c1ce9031118503be06580ed07d20fac02b8025033206542f240ed81da015c2f385e30baa1c4c34080cb00ae00940cc819503363c1c78b82df02da0b62076c0cb07ce3aba065c057004a))))) (q (q (q (ReplayFast.packedGroup 6 0xaa611582a887c708ac42a43318456185a0b3c22b066103b611580ec80e308ac0b3402580e2009202bc05700490f7e115932c82a708ac0a940bb845602ea1eec22b0c4d0f6e1158cc884fb08ac13e4135826a00921e8c22b09650f2e1159188810f08ac0434191845606421e1c22b0f8904e61158138876f08ac46f40a5845602920f2c22b03c90ed611594d0876708ac2c143b184560eca1d6c22b15690eae115891c875308ac8c84045845601121d1c22b2679063e115818e874308ac9d3438b845647f21c0c22b24cd0dd61159328869708ac944433d84564eb2199c22b27fd0c8611590b2863b271c01243138456233216bc22b27410b56115847e857708ac66642b98456453215ac22b28f90aae1159136854b08aca1c42978456481a144c22b0f1d0a16115918284d308ac3154261845644ea12ec22b2269095e115911484ab08ac8a8425384a60092127c2610049092e12e80248493092c0124245849e0092121c2550049090612b8024816302c4012422584920092110c243004908761228024834f08ac0d3421984560ad2108c22b0571083e115822084130aac0124207854a00920f4c22b0d01079e115881c83bb08aca688fa683a724c43c241c785be3c1a0e2c1771d0238dc8c982331cc9070e12089b8838308bc11e8fda837b22c49ac8398815f015c05741b9800a391a0dbc7c1043106760b795c682ef05dc75c8e3d04763a02007c00f2b21065e0078ce48317003c16a40e7801e039a038c00f00e105060078210826b003c10e412b801e18b2092c00f1385047e007861a820b003c46240fd801e249a07dc00f14ad03ae007869281c7003c52c40c1801e474a042c00f2839020e00789be80f7003c87a4077801e3ed2037c00f2ad501b6007942280d3003c8fd4065801e4ba202cc00f26c10146007910a8047003c011401d80da30f42d38069018201b4619854509de01640288017003a30c420d8ac51876297438f8a7d00c900762d38069018201b4619854509de0164028859f0b66005c562850f18760454318871f204e1cec2418875233600745ec843319ea10c200ec06d09b2536c61d805900d218c40608c33002a4bc49b6859f243a015c012806f041210c403b80f900920fb400e8b0a80ef416c82e86bf0ca60ab47fa406f80ae4e42036c06900b2014406092f126da48742d98057004a19cc262806d080e01bc403807b0c620aec20d804d0cfe01dc563407b80b201a402b80250ce601b40378807080e131406092f126da487400b807b14ea020c62684d90cfe42b2041c407038a2c640248ea480f7015c012867300de204c4f28407098a015c012867301824bc49b6921d0cfe01dc625406f901a121a036c0c118b6014406085b30a4101a69788c1100a24bc456085b3009a4bc46134059a43a31a42d9921d0be201463e783af0196030c542922725e248740608015002e015c33f80fb029e05fc80b878f0fb2173407e401d80ae19fc012865300b203ac00e913b156a0a5c0288e2a80b30164634863718450166319806c803b015c0128e11156a03aa00bc0170642007200bc059002e2c5a02cc01700b2007418e8ae880b3003c006805900ae00940378069002a157c97891c923ea02b400e86530f1a19fc1f6913d01d501a600b8069162501be00b806912c2016402b8025002a157c97891c9015a0074329867f07da44f49e280ea80d31c8491b800d055e005c587406183721644a01881e80b3003c1fa801710be00344ae8b1316162c145878645162d014e1a485e48043533c8ae401d801e0164081800d23a6018402c810b003a015c08f85250a4e1c540b4816f004250648ae86810ba22262010c061004200740a78059001a014c00e80570f1e01a43af405380c20084008801d00ae00941108f0100a62382010c05902161c54030801d002e015c01282ad05661d7c01091891131008638a802080c305b402cc00d055e015c47d875f0e2a0e6200ec05706f64e1400e88fb0ebe1c54405401d86f64e140068061003a1c5402b82ad0ebe0acc33f8017004a008619e94f0803b003c9c2871506f60fdc914800d0206057402b949b015205bc8e99253023e1ff4293881d003a1d7c0e3801b0042457423e84e706b900760078057001a040c1bd949b0152494c3fe816f23a6047c293881d270a257403d828907de0ec41c183f724520574a8b8025003a06f402c862501d2435c25a84db08fa1f0c39f806e80f7003c1bd800d01f24e14a4d895d18c60f0c62d406f874a50fc04a93cb03a501a600785d101063b6c9b1810310de01a409591d280d3003c9b1936102da19f43f387770795014e0078057274e18343018609032a02a41578025035a014c02e8069028e47343af82ad041e016403782691f924b945c8406f80ae00940378ff9045e3eea037c057004a08f411b8fa480d306b402e8057274e182401280e103250186007855f25ba047c07192bc80bb015c307405380ae0174315805280bb015c156875e80a7015c33f81ad070100b60168f6d04663f6a016c23f046e3c4200bc00f00f6003402e8053005a005c0e5812f00ae009406c80e5202e3afc1f683e51db6051c01c80a9055e05340818519269a473449386530a5201bc0308085062621bc8a09189033e53c469c8f4f1b5a01a47a64085838617342ec8717113101ee0e58057202e) (ReplayFast.packedGroup 6 0x16cc920850e84db04d405a8775018603e450d8a11145227545164135816a1dd40c780c30072167c95c80150b56155c89984d70dca1bc4006807b04da25fc02d8135063a006c31e94fa826b13c4153813484db0054055809d05ae006a05ad47714364ae45038a110b3e170c2969119016a030c9fb80f909fe208c4088475142d063e2cf801500ae1dec17c818e8493236469a4229845209246878dc11b6e07e41198da8849309246dc8d11046607d46d5424983e607fc68582331a1908a66e18d1303fe37120ebc01506562372064ca0d01923c2411f8fba819308cc11b8f4281330d8433b4075867a0aac96f40038006028403a84d7002a16ac6fa859f013203242c780b3099644cc7d640c98b56135c00180a10b3e026410e85ab09ae000c050859f013201d434e80b3191646fc96f93f70da6082c41c80b31375026619e81e70a5e0eda001c4d700060cf413484ae8007000c26b852925b9000e26b84ad0006135c141400380ea16cc2af800301660322001c4d70962075c36986cd0db6157c2ab855d00ea0f3424885b30166322c0018099187a26ac0988a2a80070e549b68003109e0f347428d9d04da3a94a658e5a80073a0c7638ec51c7e3b0c760828f0005075e2af8075079a16cca6d8a2903ae26a40988a10819303244e883cd153e04c45b840c992ae28ba03ac3cd09ae00542d58df50b3e0c24061839b0b82028406480392266149429481e700ea1c54985824901e208a41dc832706b90f561ec83dd07aa34d21eec23b047a34e21eccd631a7e08e46bb43d5847e357a1e9cec11bda13ec76443b18c120ff21d2c25513260ff205cc371017104a65498caa81e704a407943459efe09bc7f3432986de0f4a0d1c0150b5e1e040d142dd8652390a0c3c345030e383c16e8e14830f0b6c48340f5a58a1c0c07a806b030d076e17f81da86b317eca6f8df6831b3ab40c68e92869f0d3c4b743299be20b6c74c4295950e00bc57e41d391ee39320d2c015034a00bc18a84c1134506964f884c113dd06160c283e7048200140e98143034a0ca41a68294865306941948137093a0d566468c7d05b63272194cc8f1956067c57641438482050c002831986f60ed218ac015134a00bc4f842978e2a20aca4987010745050e120814300090a560e4835503a605ac0b8800d0482120419e85cf0bae177c3ac81050e32323463e82e7196507266478c7f05b6327a0c2c241000a06140f282408287074c12081c902860e440f2c3a103b3173c0ec41d3869217220a1c1ff03e602744d3816b02e2090400a81d30762120419e83b504ae22ac2e785df0f861c4c28587811972050a0e9c01503a60e2c938868926de0c9a0e9c01503a5050e0a1938b18fe3d5c64f41d38f060c6a0e4c34d0b910616120800507220d341da402f830a00bc1c4836f23ca00bc0c2836f117616640e48a1b0276444a0e4c02f2ade0646006811994ba0abc50840db802a2e2a017c02f0309024e385958b030100be049810f005e119406d828b052a046418f803715c10466017810f012604640b6936a82331194090811924ca1c540ba81e50e6505d60b68398823344b418a40db86de036c08c810f08ca024c01783cd002a05d40c8878107761c6c39586a70d9a111c1a681c8832300bc087809306de036c23283cd002a4984637854d07b2209c3f9831f232e2c6c86f85b9033e317c2ca81911c9905d61e681d324c200dc6354119821e1194049802f079a0dbc356829901b6074c930817502320c7c7574175827631ba08cc3cd057e3a42049c093006e2f02087c9e9079a08345f6402f823200bc0ba8319021e0e4c14b803717010c6614b803714cd0a5e0ba846506de150c2cb879d062e29020bac181006e00545358b8918a60e4c3d2402f823200bc0ba80150749086e14b8464805f00bc10d83cd041a043c1c989d2843700bc0878393172100be0178a770b5e13c404983cd002a291c38d926108ca16843c28a41123e1a9c3668358805f0dbc1cb802f07aa1cc4232413da2ba181c0f44119802a2f9c01b8a4d1552043e1b7854f022a4f42049c36f0126119408788c9027a046488e8a4c823304f41b7810f0126119408c838f001a4f4c8f291af07a6152c2b587f3232e16ec25a89e9055e05345e6413d82320e3c704410f82320e3c704809308ca00545f34093821e024c1b7818511920e3c006911d0652479453a82af18b9043e08c838f06de46bc2b5836f030a0e3c1e987f3232e16ec0c2838f06de0f4c3f5912f10fa02d49e9854b021e232409e8319185e086c5b743198972312a09ec723184d043e1b78185119231a4087836f030a232466e87f3232e16ec2638c3a821f0dbc08c838f0279024e1e683dd07160c640c2809306de12fc2b585af071e394c8f28541021e286a1eec18501260e3c36a802f14590c660c2836f119244744ca409386de06144648092830b005451083cd002a0fea092c389236d043e085829680df03dc011405b821e13c4037811f00b6049209ac1570b62484c3ac866d030a04a409a41cd8e16562c65f41c9824246a418c831f07b906be0e681af0d7a07221fec6030ded0cd600685a102da065c969833507fa489c9ac82cd0a1a17446ac43fd82da00340cb83350e810fee1068c6287eb46f427e422b89ee40542508124826f08ac09b42278456089a1f9c22b1389)) (q (ReplayFast.packedGroup 6 0xb7c67841258bc607a2088c80b01e20d7203ac25500ad008602b802100ea0acc4c840c788d653642b9842500d101d603a80c700420f9c1f68ebf00723c84a0c82f100ad01d6063802107ce0f841288fef018e00841f3805713220944143941903890086010825100e90086010816d28320fe402b40bb8072015c13d8227243a0c2204bc2490472025a010c25100ae0444a0c88e902d605c43cd802101750446063811128320fa40e94111818e015c3e98049094a23a204bc0971a69031e12880c700eb506403a40c784a25064063817b07e1031e063941902e901d6004807500ae0426109834280eb017c1f480c702e9017e004871d00ad002603a800907ca0fb41f5805e80eb002408883ed07d601d402b83b5055a269c38d806080eb0fac08880090566015c780848a801304441f58057001207d43bb825b091500261f58057076a002402b809d02120cf44d3812500ea1bc4acf83db0259042602b81f50eee049408883eb05a2094408442d187ca015c1f581f50eee04441f6848b00ae0f2ca2a9459113107d608883ed07d607d402b839f09020ed40ae809d04ae0cf4a6a875927161642084c4e902120be2152ccaf191a08fc65341f5824a1b9c3be41258ef604441f5859f00ae096c092839e83af1cbc4d44111822200ec4c98056822305840f0832b07ca0fac02b811103ae3fbc12e840883af05841568057044e015c0b081e107da0f94187811106560fac7f782d10ba20e82088c16103c207d41f283ed00ae0a9401f81d7061e2e9c078879719da4fcc08841d786560f941f580570666075c1b1433387ca0cac02b816103c247fc204432b80ae12042e783a0860f3d9c11f90b885f3390c76b823f1d69077e0ef8828835736d44e7823f03550b5e4e682d7046e08fc78742d79fb208cc7b442779a6608dc69f41ab835636d20c7c0051dbd032673c82331c95022e0c78057002a0be404583ed0ef2264400e80c90b3e0492045c2f9031e015c00a8277011600742cf82d7060e0322045c057002a1bec04580c884ef51dc17c818f00ae0f8402482770422039418ec5c70b8a14ac5814277a8ee012417c818f04ee015a188c7710ede14ac2bf85c28613015c00a80d71322053a183c12500ad0be60c78057002a26440bb42f79fc2424c1198f72824b0ed40ae812480f701ec06142d780ae063c4c842a7867a0d6c144402d805a27620c7d21d031e0d92147c3c300ad0a2619e834b231e083a13bc01d042108a633280b4844f0064005897e8427064c1098239045e506471a42139cca08cca0c8e3681d703ac47241df83be08dc1198f5c83bf3c3411f8fcc83bb00c401c814683af0a242e890d0838b122c0e286e702a70bc475f40eba8320a82004d31f244e055c02b80eb075e0da4004815283ab01440b941b39d7e3bac11f8e4c82cb02743df4137814e512c00d413585160dcc10981dc824b05cc01c82d4822704dc1224017802e3eba076c0ed049d0266383809881d3089c11240d785ee007206ac5a103bd031e1d5824e81770ea412740b58f7e015a042c30328090206880887480b3016408e911901ae0522038c1d50c75017e00e88a28097000c91780b50899000e02585b3026a013400183cd0ea2017c03889a8809728a4001c0150166000c2ea81950332178c0f4848a800700542cf805f015a138c96e852902ba05cc89980b315f20444078804b00060dac2c688a929121b340c9404b8b3e017c0ae801502e6138c89980ad15f2044407892ad01524b7429280b3079a1d4403885ab01aa079c0b2873f00960ac4373832d075a0322025c015079a1d4402f80710b3e05740b980a9016616ac27192dd0a4a079c0eb82ef226602b457c811101e20ccc95680d50a8214b429592f1026a1ab4074828f00c652342f586470a8e3eac0e583830ea20f3400a85b311ba532c0898619010218e442587c1259e06cc025828b04510206026871f15464aaa038c15d0b3e00542d580c304da49bc8ea80b309c62be406592dd061214940388327051e23742e685cf0d560ec202fc59f0ea200542d5805f0186055c136926f0166138c06592dd0176149414181970aca0a3a02fc471018e017c09a812501021c7c2d98135009a138c899801525e24db42cf8c2d1106221488288350a1e22e45608ac912a64fb427f862f0c6e03e45438173016602141b98a22824b2b4406384e322664bc49b6805f026a1d442d98277079a2f845e9840713fd031e09a80c717da049402f85b304ef55bc2874125826a2b44063c5b3009a26a2040c5b3009a2aca02fc1350ea20f342d98df525722be437584d70de2552c1368081018e017c1e287151d9232fc0268bed06220bd2063c3cd002a0c7c1e383ce81030054aa58751079a02041e28325079d02062af85b3010232fc0268bed018e0492040c715002a16ac2d98ead1d7a3a3c6598ee3010209dc0268e6106e207545784135826a2be4508414b8b1612ec09085130292052c018808f060e4f520ebc3c9266104d62cf8751079a00542d581350186055c13680ad09c6032c93780b325ba0c2429280710506065c14785cd0b9e174435591c3074a1d3c47091d50bfa0c9c8a481d6851f00542d5828911c245740f442838baa06542f181e911c104d65628135186616cc1cb8c3b1836143a09ad2b9026a552c14141358f2a04d2141cac51876) (q (ReplayFast.packedGroup 6 0xe0c04991e51731024e5f187210a9a1c3c2cb87b510a60a1c49b4073a5860e0c1b7807323ca2f82039c24f06de01cc88992c3070621447294073a5860e0c1b782870dee12d462d8b9117824ed4161833f1075016600680150126036c6318bbb25860e0c510872100b2038c2a0873710da4414039833918a9020e00a8055005e2b2c02a802f001a020c56482af005e26a2041c02f15a24d7455389a902da2b442f98ac10c8a2b1202ac0150f02020c02a80bf037d015608585a110561d142ad8c070b5e003455c820d00aa2e8c4b5821b1791020e60380150f02020c05f8ab9041a27da041c01518022ff4603935d1745015609084f102161684a4992650ab60abc800810d063e052402a88d481033a4c14e8de880eb0d34074405f8ef201d2029d16d0ad602f200bc16b02e202ac44f400f801e02cc029800f002e092c0b6839080a7020c00a805f0f024b343c286d305020e0c375805327061c2c00b862f01a24a5c19381fb0c964c940b682dd0ea60c544cb873510ee02043fa8329133d0346041800f0e2a156ca49810b002a017c3c092cd0f0a1b4c140846529323e7c0a44083802e020c007824a810705b41ac407f9c52084a03bc24b0319014e0b685ff0c06005c1ac400f80be005c006816d081a014c249807f0bfa01dc1bf81ad01a2003c069407780a6076403f4053881a05c40b6805f002e003400a92cd0fa21c5403b868d03461e043c283ab0da61c6c1408053064e0abc14b407f881a05b402f8017092601fc0d6820101a24a04069407f881a005c0b6849302e205ac02f800d002a061c07e86710476240c48081050f021e1441286d3010605f403f410582da044c0e081c705b103f6206801702da124c0b8816b00be003400a868d03461e043c288250da61b7c041817d02f601fe19283270c82562c08281cd06923c5a03bc05f002a257a02fc057081a03f41bd83e9002e06249d1919500bd005e8ba801707d20dec24e807701d205b40d0811280ef005c07e800907d2051c02b4017a2ea00540a5807700fe0d341a3895f0f0a1bac36986df0e364dfc29587252a4a4344005856d074a179478b8327002e38a20e0c1131e2d06b63768201057d051e20685e480ff1a3403bc16d03ba01dc8ba839903fa051a03bd17503ba562c00a87850da611940a5800d0c5e0704192834f059a192c0f780770bbe040c1c181ad00fe02cc99b89f71c52286c0fa8a05141e1a8450f41f586de274c24b834504d609947d041ad88ca06b20e0d17503ba562c00a87850da6257c0a585af05fa4b0c0e041cd839a00bc6df41c185fa119424e8113016638a413881c083bb00543c286d308ca052c00681dd065a0c9c17e8077020507768ba81a782da069a0e0c999005e27220d6c3c10205069e1258398834333f466382e71909052e00a878082071dcc93884a281fb1b7c0d640d380121cf2068c6ed0f0d029e41080a7171e0a6405940a790420a2c05940998d1a0d3438e4033938237d406f801512621e4c27181a70dca135caa580d10066034c07e8715014e322c00a835d19f6026207ec55f0b3e00542d581732ab24dac0a381dd03e9034e05389310f26552c38a8015034e27046fa86e501a200cc0ee936d0dd6157c081806301a603f40d08ed1029602ac21e81c08207029c3c9954b0e2a005475e81030297029c49887932a961c540d380331ff5040e6fa893109c6029c3c9954b0e2a00540d389c10dca034401981dd09ae09b4081827703ae052a13bc23d1dd1052e05389310f26552c38a8df50066135c271826d01561f246e341038abe362c07e823d015503460ca8199003500ce3c9954b01a21c5405382770296040c0198d2c829737d449884e30f26157c06f859f002a16ac0a5817284ef24c43c9954b26da37d44e086eb0e2a029c0d0828f1da10686498879301be2fcc0258c2881a7029c3c9954b0e2a0d4a068c9310f26552c6fa84d709c609b438a80a701a605740d081030066034413b81d71a2909de13b8df5138224c437587932a961c5405380df09c609b41be84d726da09f4147c43d1dc509f606881d71ba9034e6fa893109c609b413b80df01a509de3c9954b0e2a3b24053c9310f26552c6fa84e304da037c2d98dbf197e012c61e8939009a317204cc59f002a16ac00d8169014e02642c940e7ab16524c073934a846726c426189b6842300ec1ef41d58ac211ac23785350745034e06989eb0615070e4fa8277047e08cc6ad41a79bea1bc44e04111864a0444167414f9a02335c11f8d0682573d3c3788f5881af261c17b40af8e920d843c0821680f3165c03c408b80120e0203ac057015e022c147804900ea0f8418880d70dba039410840d7815e01d41f0831c80eb02bc02b808b051e01241d68195004200ec03a85cf0122005402b80d70255024602b801507b6167c0ea408b804202bc02b80150116069c13e8031007a00e41ea83410092024406b814e8123270404881c284fb008402b801500360b544678308834f008402b80150df6122a03ac03b00e904ae1118192815f121409580210b9e02bc489822300ad04ae006801507ee04ac0108015034e0e7a095c12b2391069e4898057056a09f2095c52500ae00542d7833b0caa00ec0d3812b055a25fc2cf809b0ed209261f8800907dd084e4348a1a83eb286402841c5904227da0bdcc871a0a) (ReplayFast.packedGroup 6 0xd60008eb68063000401d82550b9e0594084402f8002064a016c00111d100460008069020e0044430400780020a82001c001000a000c790848a80070004113802f000a00ac37886ed007a00e4018846b0f96202c00183b5005a0b5c0e1843f26ea077c4e589e3070e27b2001c001005e001401c880b0f9600c401e802b0de21bb400180af0f0216bc01a804905a6001a024c00108d600b416b81c3087e281a01ac2270069001e000815d013a001c1ab831302de1f2a01fc0011a05000e001803f096a085201fc0030002167c2d5803f05ae16fc04e852503cd00fe000826d07b604b42cf85ab09ae075c0d5809d18f6079a001c26d005e00cc2d9800305d200fc55c8131180d00fe0178bf680071dd413685b30006027c5694035aa4a22aa017c009005700040d940258b02162c0ae8288802f0004245400582ee0006015816d006a092c01a8241000a39340128017000a000473d4025800a3a42000c049006a00fc127802f004a0014697831b081e22dc9ac8ecb05de0bfc1338e631dd617e4a1a87bb0f8e00045e54049800a3aba01fc00502da074a01ac68d005f05b40028df9006a1c5407c8005005e50640e9403581f2119400285a1006a143467681d2806b119400b80050756019a017c465000a005c033402b80ae005c0028067283200ac7574025800a3abc0bc802500ae00ae1f3802a804b00940708179016600ae00b80051cf600fc7264025805600bc01a8049065a0c0c0b8800502f2393400b8e7b0e0601ac018816d03fe3a441168465004901260028179005600bc01a8e4d002e39ec191935903fe119401fc22d1d2100d6002817902da0c6a015c02f02f205b4002802b01ea0c6a015c02b064a04fc0a28179006205b400b80051cf6393418d8cb919760bfc17e83031432398c765853f011e09d421684550842114c77280cd1dba368c0d28350805700bc0bc816d002e00140e581ff03da081418f8e7b1d223b946fc8e4d0636398c015822d25b24d64132824f0f760cbc3fb8eea805f00140b6817903a500760708218802f091418c8017003a1a3200bc16d1f8a0c64346834d002d007600e81e504490076002834d03e100561bb8c028017002c019400f86ee2ff2005c05700160e840048021002a06ca005c00900ae002c007803f00be0074113827a801f002c006805f003a00ec048400b8042002401794770b3e174400a8fcf0016080c2e287150c22003c37780bb0f9500bea3b859f27d24db2007c00928ee4fa402b80150b56194c0248249001e122a011c61d1a4d005e002831a80270664141400f854e015a004c013013a002402b8005045205dc01d800f0169004e0048057000a0422007c5cf04a9002e895817301e23eb2003c74906e900160b6800507d2001ca0c839928b60e42003c00507d2002402b800707320e4438e94cd0e06461427b829a800f3f14040807511a50016005816d000a004c7e2808100ea5064469400580165064005800703f2078c0b681cb00b2003c0098fc503ca33b44a78005088e1ca40c783051cba3ba4767816704ca186497285ee8027092c005c16d006a01640b880b3000e02c40058055001e004c1cc8a450e0620bc38a4013802a1e042d7824f00b205ac0b880ab0166001c0588465093a0154007832706020bfc18182fd0416009401180130d5249c41768016804700543c085af0f0a127402c8055001a003c011808d05920a4430885e902061bdc2c6845308c61d72012c7030e2a087c23c85590119002e01a8465000e01640058055001a003c00a839106b21e04193872b016202ac0b5802501ee008c10f868f0376013c3b38d9f153e00bc5ac403580b2015400a868d02ba05b403b8035191e3234036806306b101b602c816d00ee00d46468c8f00da1a340ae800b068e0d3404c8e3f1c6a05c413380ed027a1c1494c8072806b05b4346815d00aa005401a835903920d54031c781064e1c541c583bb0b420c4c1b6403580da08b40b6868d00b20d1c1a68099006a018a036c16d0d1a016471b8de505b60b9c73e8e8f068e026401ac3b300d9001e005829500f201c402c800f006a01e40388059001e456483195a3000e470203cc07900e2069a03cc07100b205b464b807787320e44a2d809880e72a6c0178b5480c739e41738de280b309040b6806300b206a436d868d00db00543c0871526fe16840af406380c601b464b817480e30154196406383521b9c02a8063064e06a434680150d4e1e02036c1a90d1a015400a87810d4e0c9a031c16d02863aa202cc68d068e05b402c8063069201540368185252e3062036c063028606e4146894e80c7325c7e281f302860a8a02cc6e71e020962005c05500160c9c00a91cb0f01006632d80708017052c005816d03520cd42d0815709e216c4006800f002a057c0368761077a1d9c04d868d049e02c4120811f01f61bdc08d85ad0ec61392005c00b077a06a4006922d241a05f498181270d3603049fc400b8e2a01540ab800b00c621747568015113a36fc0c082f50172293c03c8be280171a3438a807701e61d040ab868d049e06a402a800d001e005442e90dd22320b3416587650ece174400c800b202a105c091856304561bdc12981bc80ab0154007801506de1e143c080832586047405f922d0ece1a340df824f00b201cc04982f317662ccc9614093a586)))) (q (q (ReplayFast.packedGroup 6 0x190a030cced001e010403085d108290186676800f00ee000c895886f1316005c0c4814f06c20c4a015cced001e05c403b8003005644ac43790d105fa0184044c4f129b20622030c0610b0a01d61b0813d002d01860c1831304a2053a015c00719da01dc38385df09ea003c020817100060034015857705fa088c03a80170dc633bc09480c710e100ae0038003001a0184193864b011205340ea401f800633b428280ed029205640ae9140801f003c07180fd05ce03da007c00f1c960b946ef400f85c60b846fb4003800e16842cf857d01220254001867113221b4437486e7095e018c1bb800f18022fdc2448bf8800702442d0800327163f142408016800705bc0af816f0122168405f8017013a00ac0018359003e0092015c0070b3e1e1401540bf83e6325a04ac091012a03641084095800e0254048801701b20a144468097a746000a04ac007012216844c883312832091c37390db00c605bca6c800f01920b8c94c4091811e00c60188004811f094403a407d800e0864110405d80ba11ac01b404b830a1b940004037806e2f545b4807d011e025c025837114b6309c1c38b4d23962ea2047c105158200dc5ea92c30706025c05f80d500fa037c6108851184e30745b48339175100de01b8c29011e308c03e8091184d023e5b4807d024a0254610808f0246107c4fd4095811e01f409280970196041404a8383077a2a5455f813324e9025604b808f00fa049404a80cb020a051c160807b152a2afc390803e824b048c092809701960ef4961898c824b04144d08123812e032c08286ad02462b0204ac095012e03bc48d40cb97aa025650381051582003403e808f030204940658c21012a153c2dc88470fea49d45b440cb865e01f40658b68824b025c197807d024a308406f80cb14750496356807d0b6602cc1b9808082471d241de816d11a254640a240cb819604d40594105940e01f409d8c26811f023c5d44097806e30a2049c1332149023e01b8c292396012e6138007011e281a01bc07d006e025c03e4037809600dc613407d800e2fca01bc037012601f40068105024655d40c089e2824755d45e641058e3e48dc610407d80fa308a04bcc23184e024e67f8b6880fb024403e8a06812300dc8e58a07000e0ef4961805f064e08240a84037806e2b0203ec007184e024403e808e812330846138c17012230a48ea8c110a9a107414f8b3f11d620fc0c08835100a2d82048c007011f08345604083800e2232040c0070f0a018a037c0070419015e36f86e100ad01760b3814b087e025c00040578246024c21d809e80ab05bc321403380a201ba010c1950332008400b401f841e04e43df938b0006173c12b80ad082e0014003800301ca038415886ed08d6007c2cf816f00aa0e6400081db031a2c1200fc00706be0d5c19e815301da007c3c040118ab20042010c5d502490026003803314b9001e04080210012015c041805d000d020604080090042015c1568161005501ce03980828103002402b818f0056015c0c782510101020e0488083011e0412041c0832b65024604880832051064e252802e831f002402b803b00420b540334001800227f2009c0010025031e00080c681af000406b418d8002073a04bc001012d04ae000812a81cf0004073418b8002454a0c4c0010549061e00081c2826b000409a4137800204da0c2c00112f1060e000858881df000407741818002062a06ac00101a905ee00082bc82f3000499541778002184a0bac001129905ce000890c82e300042c8416d80021d2a0b5c00108cd059e000833682cb0004101416380021fc20afc00108c1054e000832082a300041e7414f800253520a5c0011f55052600082ea80d30004034414780024f320a2c00123ad050e00091d8827f00047ca413180023d42096c0011b95048e0009082824300047df411d80023aca08dc0011f21045e000907c82270004840411180024222086c0011af1042e000908e8213000475d410580023d62081c0011e1503f60008e3c8037000400d40f7800237aa07ac001194d03ce0008ca881db00040b940eb80024212074c0011ae9038e0008ebc81b700047c940d3800235ca068c0011a9503360008d22818300046af40bd80023f0205dc0011b7502e60008fc2816b00047e540b180023e9a057c0011aa902ae0008d12814300046cc409f8002422a04cc00120a5024e0008d7a81230004806408f84760112046c00101d5020e11e8378810300040a9407980023ad203bc00127e901d6000810880c30004192806080e700041fc407184da1132036c0011eaa4224847865f1af101ae0008e5680c7000475f405f80020aa202cc0a103060d6c0b1404580023ae201fc117052622fa00fc169003d00e600080b3008a008407080d901ca0e84056800d1e021be40f482b10dce031c3328663245e105425780551f96374484c89fd211609fc2478b5e804b000405480e505620acc059804f0742053c10b803f00721efc012833d04ae1d6437985df033a4e2c4058111065a17ccaae404f800202cc00685cf009e12041588c970916000407080d901ca0ac42e78481056648bc05986d10dc6181c06380551f96374484c89fd02a2280a02ac377073a30045fb8bf3033e130c7b386671a4d013e02785cf01522672027c00101d602ca024c233136500e60008269042d) (ReplayFast.packedGroup 6 0x6642e484810b9e0032008c0030dce082415886db0dda1bc406c8043000e098400b4007800e11ac01b801900262064008801e8033001c23580370036206400f8683046e006200dc46b006e0c1c00c823f0045006639690ac8027004c21f84391a7608fc6be4013802608fc7b28f6f1a7a00a46d940139b0a10ec8574011887e10e46be82371aad0036056815d2666105c0d8801101d9000e012804f0071000600180130032195400080e50106004c00c80030caa0004072800d011100660098019134e006c36b81750bfa0f8a00dc0130032000c00080e50dba020a00cc0130006006c00080e50032094404180970901006e009801b00b2020a00dc01301b2039400c8021039607ac12880450036016c08686b101a5006e00c801301ca0084240865704a201140f581cb01b2000c084801b022e04b408d86b10f51008602180628037011406c80e500f200a4050401980360064009808300323c0200dc0fd0026011406b8235016a006c072808a8037011411a80130006061c05a8001017a1bb402580d90105006600180130dd21b8c000400d839607840f981f700320262001c00d0026000c041400d800600f401084130042006c0228013001a4bc4072814d002a0fcc1e8819b062e252a010c01301ca44cc040401b80062642009c03100365364278898b007a26440098021004e15cc36f864b057201ca013c0310036262c270800a8043181c0d88535084a014409e401b8062002c780800b006200cc01b84e10c7e006c74a800119ce01ca00dc0011d2a0ae200cc04900321bc427080430036082a00cc0490dca1b643788019000a03f403580cd02d600d401380568033012400c84dd003700dc8a780cd006a10f408e401980921bc437280450db21ab4645801b085a0064035816b008e042200cc0c101a203a405785ed0462006200dc037229e139400d8021091a19640bb805d018202bc13786970fd208c43e6405d8d2216a413c80b0808f196402381b50ea2003a024c04900160004021820b229e021c05940498db61b9c02e806901120114024842d00ca01a4044804500e201ac02f824300d9017e02f801f0262009c29b821d0f7606dc05c405f8cbe017a038c0890d5a036c08880eb0bda097c22d884d017a1ef403e85110255012603d80690002104c024911b00e10126000807b082601a428c80890db60874899804901a605ec4b1407b807a0002038c049013d01a60008003040d019606880e9021a097c42581b7043a02ba02fc5ed0486087403682c502050176158804280b7034408680d304e602aa02cc6ed00c5015e023861903a202da021c0430166015402b82510009015e05980ad0ffd01560c9802c8097048401480ba8087039407080ad015202cc04a80f301ea1b9c376817503ce00043b58480807f01e408e8439006900ce02b804a80430434089843d0215006e068811b087a04fa000c46b000200da00ac0a9150a00cc01080ad070a047c0cb80d9018a05fc03280fb00d202cc00a9419027200b200ac01b00860e8420685cd0b9e11ac3558037074a06bc00a8000803713dc2d8813700360164052835702de4b4a010c021016500ce006819709ee02a4056811f01b203140bf806501f60e1454280690166017c1da815710ba16c401f876100b60e8412e85cf00aa00ca02dc0b300363c0436f94d900b900fe05480ad023e0364059805f076a023200fc2430112098407280e108d600dc00f803f08763b3201fc2430112039476a401f848602240708d28803b03e400e400b945200fc5168085001628840388a2519fe274a005c00b025e01fc00f803f145a021400584cf135216cc007806323aa01ea005c03f145a02144cb800b144228a4007805b1352098c385958b01b9016e01f800b01aa016a03fc03f13a601fc5128071017d01fe514803f145a33fc042403f810a00fc514405b801e037201fc09300b600fc03f80771d5e498400f407f80b6265c03f81650e9205746cd8a1b0b4203b4083809b0316028ca92869b26fd026e0ae803f00fe016c4cb8d9b1436168407680f901360e0c30f89a8814705740bc409b86ce48b40be83bd02c601dc093869b019e4aca03fc03f1441016e0ae81430e2a38a450d800b255228844d4805b00fe0fd40ad89d301f210141dd839307a5024e006807b0126039c714871501c5024e03d899702e6472c051407b86e227a201fc071001a00fc512405b93520bec510403f80b601ec005899700e202144d4803f013627a201fc00b132e02145148147058200fc4ee82c7012641a490a87ef0832274a049c0f901fe040450d403f810a1c8401f89d280b728a4005899700e20e0c042805b1352026c4f483bb13ba031c049409b814e425202dca29070602140058997077e0ef402d8a1b0aaa27a44e9833913b9016e061859f0b5613c42ab94770ec21d9404d805a803b0ddc9464007800e007200ac0070029031e00381c4817f001c4134095800e0ada048c007128902260038218810b001c4fb4077800e1e1203ac007180d01860038bf68083001c55c402b800e2f2200fc007064d003e00387808007007c676808919da0214001807702e2003c0308169008201d40154085991e03cc1718cb48057000c03083a309c200aa020c007008202140788ced001a21bc1659375093a177c3838223002e536409488710282)) (q (ReplayFast.packedGroup 4 0x30f40078053096a0002008c017002230cc86f88470fea00645b840118022046200cc01907ad00a61c98ce2802f0e3c1c68a968007005c00140138026000a006c00d0005009e1d38002804b386400140238532000a010c6730005007e00f800280330a4c001c00b0032094400180308033000c0178003283200b200bc6ad014d004e3568990802303bc011400d8d5a0242003d261004500160ae80228007000c00c4001800a00040054005800a000c12d400580060064005830d134e019a000ce91011e0004006802f013a0aac003802500420062000c00d0022000401680050cca26440f48647002500060188011049a182401d89ad002e08bc00040179cde10e421d8e7305763472008c079002208f41178ed7049a39c2000c03f05760002009c607002600fc21c8016801b003401d87ff0015001e00388bd1d1a1afc773400d801600340024025835e1bdc00c40238056043c011401b8a82154c00d85c0804700545594019802a0062005c0b30015005600a800a8007000c0054013802600d2008c01100f100863258036803331a400c8ace803f1ab403b401b806e137c005401980de002a00bc2391c81004e72282391d11004672182391d0d00361288054800f3b5c76c86b31d0d000e00186f10dda1b6c37382090562036402180070022) (q (ReplayFast.packedGroup 2 0x18400a8ac50002000c0048c3680070454ab780050006167c00580ed0036008c00e4003986e00060008ac5022a153c5b88003005100060078001158a437c41d8c3d004e2dc2000c0010b662b140088bab003e001a008cb710712165c0aa888106e20092000c001158a1fec007c1911865000600885b3158a) (ReplayFast.packedGroup 1 0xb0002004c001804480030084000400386ee00142d9801f0006002a002c00100ea013400a80408007004c0068eea8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33691 : (runProg 6 (evenMask 217) (s33691,get4 s33691 0) p33691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7653,(R u1 Z4 1)⟩,⟨Z1033,(R Z4871 u8 8),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5781 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7192 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z182,Z3881,Z7779,Z182⟩,⟨Z1165,Z5199,Z1165,Z1165⟩,⟨Z1955,Z6174,Z1955,Z1955⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7334 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4418 u87 87),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1389,(R Z5382 u102 102),Z1389,Z1389⟩,⟨Z2178,(R Z6598 u64 64),Z2178,Z2178⟩,⟨(R u113 Z2924 113),Z7409,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z750,(R (R Z4730 u62 62) u126 126),Z750,Z750⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5574 u87 87) u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2317 109),Z6869,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7502 u28 28),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,Z7679,(R u65 Z32 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z4896 u8 8) u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z5809 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7253 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4114 u62 62) u126 126),Z7810,(R u65 Z232 65)⟩,⟨Z1238,(R Z5234 u87 87),Z1238,Z1238⟩,⟨Z2029,(R (R (R Z6253 u16 16) u28 28) u80 80),Z2029,Z2029⟩,⟨Z2834,(R (R (R Z7353 u16 16) u28 28) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z548 107),Z4536,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,(R (R Z5452 u62 62) u126 126),Z1456,Z1456⟩,⟨(R u43 Z2224 43),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),Z7426,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z906,(R Z4775 u8 8),Z906,Z906⟩,⟨Z1587,Z5668,Z1587,Z1587⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7066 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3413,Z7564,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7707,(R u65 Z70 65)⟩,⟨(R Z1116 u6 6),(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1858,(R (R Z5841 u62 62) u126 126),Z1858,Z1858⟩,⟨Z2661,(R (R Z7300 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z331,(R Z4260 u87 87),(R Z7839 u64 64),Z331⟩,⟨Z1254,(R (R Z5283 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2057,Z6304,Z2057,Z2057⟩,⟨Z2859,(R (R Z7370 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z605,(R (R Z4614 u62 62) u126 126),Z605,Z605⟩,⟨Z1488,(R Z5525 u87 87),Z1488,Z1488⟩,⟨Z2242,Z6790,Z2242,Z2242⟩,⟨(R u45 Z3117 45),(R Z7448 u28 28),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4806 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1619 u87 87),(R (R (R Z5705 u62 62) u124 124) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2483 u80 80),(R Z7108 u28 28),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3828,(R Z7757 u28 28),Z139⟩,⟨(R u70 Z1141 70),(R (R Z5040 u62 62) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1880,(R (R Z5864 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4364 u62 62) u126 126),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u26 Z1324 26),(R (R Z5337 u87 87) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2094,(R Z6456 u28 28),Z2094,Z2094⟩,⟨Z2878,(R (R Z7389 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z659 109),Z4680,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1510,(R Z5553 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2277 107),Z6824,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3241,(R Z7467 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1016,(R Z4849 u8 8),Z1016,Z1016⟩,⟨Z1656,(R Z5740 u124 124),Z1656,Z1656⟩,⟨(R u113 Z2516 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3578,Z7627,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,Z7657,(R u65 Z20 65)⟩,⟨Z1037,(R (R Z4876 u8 8) u102 102),Z1037,Z1037⟩,⟨Z1752,(R (R Z5788 u62 62) u126 126),Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3885,Z7784,Z187⟩,⟨Z1202,Z5207,Z1202,Z1202⟩,⟨(R Z1967 u6 6),Z6227,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2796,(R (R Z7338 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z496 78),(R Z4484 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1394,(R Z5393 u102 102),Z1394,Z1394⟩,⟨Z2203,(R Z6700 u64 64),Z2203,Z2203⟩,⟨Z2942,(R Z7413 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),(R Z4739 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,(R (R Z5578 u87 87) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R Z6877 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R Z7511 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7684 u64 64),(R u1 Z39 1)⟩,⟨(R Z1094 u87 87),(R (R (R (R Z4901 u8 8) u62 62) u124 124) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1828 107),(R (R Z5816 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z7267,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4120,(R Z7817 u64 64),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1242,Z5257,Z1242,Z1242⟩,⟨Z2038,(R (R Z6260 u16 16) u80 80),Z2038,Z2038⟩,⟨(R Z2838 u87 87),(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4558 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5486 u62 62) u102 102) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),Z7430,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z932,(R (R (R Z4782 u8 8) u62 62) u126 126),Z932,Z932⟩,⟨Z1591,(R (R Z5678 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7070,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3436,Z7572,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7733 u28 28),(R u1 Z92 1)⟩,⟨Z1126,Z5001,Z1126,Z1126⟩,⟨Z1863,(R (R Z5848 u62 62) u126 126),Z1863,Z1863⟩,⟨Z2670,(R (R Z7304 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z344,Z4278,(R Z7850 u64 64),Z344⟩,⟨Z1296,(R (R Z5301 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2066,Z6316,Z2066,Z2066⟩,⟨(R Z2866 u64 64),(R (R Z7375 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4626 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,(R Z5531 u87 87),Z1494,Z1494⟩,⟨(R u43 Z2246 43),(R Z6796 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),(R (R Z7452 u28 28) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4816 u8 8) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1623 u87 87),(R (R Z5715 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2495 49),(R (R Z7136 u28 28) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3519,Z7603,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z7761 u28 28),(R Z163 u8 8)⟩,⟨Z1151,(R (R Z5045 u62 62) u126 126),Z1151,Z1151⟩,⟨Z1885,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4380 u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z5361 u62 62) u126 126),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R Z2099 u102 102),Z6478,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2882,(R (R Z7393 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4700 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1516,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2300 45),(R Z6844 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,Z7475,Z3252,Z3252⟩⟩,⟨⟨Z1021,(R (R (R Z4857 u8 8) u62 62) u126 126),Z1021,Z1021⟩,⟨Z1664,(R Z5747 u124 124),Z1664,Z1664⟩,⟨(R u113 Z2521 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,Z7634,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7663,(R u65 Z24 65)⟩,⟨Z1041,(R (R (R (R Z4881 u8 8) u62 62) u102 102) u126 126),Z1041,Z1041⟩,⟨Z1772,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1772,Z1772⟩,⟨Z2574,Z7233,Z2574,Z2574⟩⟩,⟨⟨Z191,(R Z4032 u8 8),(R Z7790 u64 64),Z191⟩,⟨Z1208,(R Z5224 u87 87),Z1208,Z1208⟩,⟨Z2017,(R (R Z6238 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2810,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z509 u90 90),Z4498,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1408,(R Z5409 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2212 43),(R Z6738 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7418,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4746 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1579,(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),Z1579,Z1579⟩,⟨(R u109 Z2327 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R Z7689 u28 28),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1099,Z4927,Z1099,Z1099⟩,⟨Z1840,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1840,Z1840⟩,⟨Z2645,(R Z7292 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4224 u102 102),Z7824,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1246,Z5262,Z1246,Z1246⟩,⟨Z2047,(R (R Z6280 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2843,(R (R Z7362 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4578 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1467,(R (R Z5501 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3054,(R Z7434 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z957,(R Z4790 u8 8),Z957,Z957⟩,⟨Z1602,Z5694,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7076,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3462,(R Z7577 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7739 u28 28),(R u65 Z116 65)⟩,⟨(R u70 Z1131 70),(R Z5013 u102 102),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1869,Z5853,Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (R Z7308 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z350 u87 87),Z4300,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1305 u90 90),(R (R (R Z5310 u62 62) u124 124) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,Z6338,Z2080,Z2080⟩,⟨Z2870,(R (R Z7381 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z618,(R (R Z4640 u102 102) u124 124),Z618,Z618⟩,⟨Z1499,(R Z5541 u87 87),Z1499,Z1499⟩,⟨(R u43 Z2250 43),(R Z6805 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩,⟨⟨Z993,(R (R (R Z4823 u8 8) u87 87) u124 124),Z993,Z993⟩,⟨(R (R Z1647 u28 28) u64 64),Z5721,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7144 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,(R Z7611 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z173,Z3861,(R (R Z7765 u28 28) u64 64),Z173⟩,⟨Z1157,Z5053,Z1157,Z1157⟩,⟨Z1889,Z5972,Z1889,Z1889⟩,⟨Z2734,(R (R Z7326 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z4394 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5370 u124 124),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6518,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2886,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4704 u62 62) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u26 Z1520 26),(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),Z6849,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3262,(R Z7482 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z1025,(R Z4863 u8 8),Z1025,Z1025⟩,⟨(R Z1674 u80 80),Z5757,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,(R Z7643 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,Z7673,(R u65 Z28 65)⟩,⟨Z1065,(R Z4890 u8 8),Z1065,Z1065⟩,⟨Z1784,Z5802,Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z7239,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4048 u8 8),(R Z7795 u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1216,(R Z5228 u87 87),Z1216,Z1216⟩,⟨Z2022,(R (R Z6246 u16 16) u80 80),Z2022,Z2022⟩,⟨Z2819,(R (R Z7347 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z531 43),Z4512,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R Z5416 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2218 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7422 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4770 u8 8) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,Z5657,Z1583,Z1583⟩,⟨(R u45 Z2331 45),(R (R Z7059 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3388,Z7541,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3756,(R (R Z7696 u28 28) u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1106,(R (R Z4964 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1849,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1849,Z1849⟩,⟨Z2650,(R (R Z7296 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨Z320,(R (R Z4246 u62 62) u126 126),Z7833,Z320⟩,⟨(R Z1250 u87 87),(R (R Z5275 u62 62) u126 126),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2051,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2051,Z2051⟩,⟨Z2850,(R (R Z7366 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4592 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1473,(R Z5507 u124 124),Z1473,Z1473⟩,⟨(R u107 Z2238 107),Z6784,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3076 u28 28),(R Z7443 u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z962,(R (R Z4796 u8 8) u124 124),Z962,Z962⟩,⟨Z1610,(R Z5699 u124 124),Z1610,Z1610⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7097 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R Z7592 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R Z7746 u28 28),(R u65 Z126 65)⟩,⟨Z1136,Z5025,Z1136,Z1136⟩,⟨Z1876,Z5859,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z382 70),Z4312,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u26 Z1314 26),(R Z5329 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2084,(R Z6348 u64 64),Z2084,Z2084⟩,⟨Z2874,(R (R Z7385 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4648 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1505,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1505,Z1505⟩,⟨(R u107 Z2270 107),Z6812,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3236 u64 64),(R Z7460 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1001,(R Z4844 u8 8),Z1001,Z1001⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z5730 u62 62) u102 102) u126 126),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z7163,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3570,Z7619,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z177,Z3866,Z7774,Z177⟩,⟨Z1161,(R Z5194 u87 87),Z1161,Z1161⟩,⟨(R u109 Z1930 109),Z6110,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7330 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4410 u87 87) u124 124),Z459,Z459⟩,⟨(R Z1384 u28 28),Z5378,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2155,(R Z6552 u28 28),Z2155,Z2155⟩,⟨Z2890,Z7402,Z2890,Z2890⟩⟩,⟨⟨(R Z746 u16 16),Z4720,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1547,(R Z5568 u87 87),Z1547,Z1547⟩,⟨(R u109 Z2313 109),Z6853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,(R Z7488 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z1029,(R Z4867 u8 8),Z1029,Z1029⟩,⟨Z1678,(R (R Z5772 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2529 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,(R Z7648 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7654,(R u1 Z8 1)⟩,⟨Z1034,(R Z4872 u8 8),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5784 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),Z7193,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3882,(R Z7781 u64 64),Z184⟩,⟨Z1167,Z5204,Z1167,Z1167⟩,⟨Z1964,Z6176,Z1964,Z1964⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7335 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4420 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1390,Z5384,Z1390,Z1390⟩,⟨Z2179,(R Z6600 u64 64),Z2179,Z2179⟩,⟨(R u113 Z2928 113),(R Z7410 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z764,(R (R Z4732 u62 62) u126 126),Z764,Z764⟩,⟨Z1572,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6870,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3315 u124 124),Z7503,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7681 u64 64),(R u65 Z34 65)⟩,⟨(R Z1090 u87 87),(R (R Z4898 u8 8) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1818 107),(R (R Z5812 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7255 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4115 u62 62) u126 126),Z7813,(R u65 Z233 65)⟩,⟨Z1239,Z5247,Z1239,Z1239⟩,⟨Z2032,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2032,Z2032⟩,⟨(R Z2835 u87 87),(R (R (R Z7354 u16 16) u28 28) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4546 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),(R (R Z5462 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2225 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7427,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z922,(R Z4777 u8 8),Z922,Z922⟩,⟨Z1588,(R (R Z5670 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3432,Z7567,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7708,(R u65 Z71 65)⟩,⟨Z1122,(R Z4994 u102 102),Z1122,Z1122⟩,⟨Z1859,Z5842,Z1859,Z1859⟩,⟨Z2664,(R (R Z7301 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z333,Z4266,Z7843,Z333⟩,⟨(R u26 Z1255 26),Z5284,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨(R Z2861 u64 64),(R (R Z7371 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z607,(R (R Z4616 u62 62) u126 126),Z607,Z607⟩,⟨Z1489,(R Z5527 u87 87),Z1489,Z1489⟩,⟨(R u43 Z2243 43),Z6791,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),(R Z7449 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4810 u8 8) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1620 u87 87),(R Z5706 u124 124),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2484 u80 80),Z7109,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3500,Z7600,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R (R Z7758 u28 28) u64 64),Z141⟩,⟨Z1143,Z5042,Z1143,Z1143⟩,⟨Z1881,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4374 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1325 26),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2095,Z6460,Z2095,Z2095⟩,⟨Z2879,(R (R Z7390 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u109 Z660 109),(R Z4684 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1513,(R Z5554 u87 87),Z1513,Z1513⟩,⟨(R Z2294 u124 124),Z6825,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3242,Z7468,Z3242,Z3242⟩⟩,⟨⟨Z1017,(R Z4850 u8 8),Z1017,Z1017⟩,⟨Z1658,(R (R Z5741 u62 62) u126 126),Z1658,Z1658⟩,⟨(R u113 Z2517 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3579,Z7628,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7658,(R u65 Z21 65)⟩,⟨Z1038,(R (R Z4878 u8 8) u102 102),Z1038,Z1038⟩,⟨Z1754,(R Z5789 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z7215,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,(R Z3984 u8 8),(R Z7786 u64 64),Z188⟩,⟨Z1203,Z5218,Z1203,Z1203⟩,⟨(R Z1969 u6 6),(R Z6232 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2797,(R (R Z7339 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z498 78),Z4490,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1395,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1395,Z1395⟩,⟨Z2204,Z6733,Z2204,Z2204⟩,⟨Z2946,Z7414,Z2946,Z2946⟩⟩,⟨⟨(R Z775 u80 80),(R Z4740 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z6879,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7522 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7685,(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4902 u8 8) u124 124),Z1095,Z1095⟩,⟨Z1833,(R Z5818 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7273,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4192,Z7818,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1243,Z5258,Z1243,Z1243⟩,⟨Z2043,(R (R Z6264 u16 16) u80 80),Z2043,Z2043⟩,⟨(R Z2839 u87 87),(R (R (R Z7359 u16 16) u28 28) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4566,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1464 u124 124),(R (R Z5492 u62 62) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),Z7431,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4783 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1592,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7072 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3437,Z7573,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R Z7736 u28 28),(R u1 Z100 1)⟩,⟨(R u70 Z1127 70),Z5008,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1864,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1864,Z1864⟩,⟨Z2673,(R (R Z7305 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z347 u87 87),Z4280,(R Z7851 u64 64),(R Z347 u87 87)⟩,⟨(R Z1301 u90 90),(R (R Z5305 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2072 u8 8),Z6326,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2867,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z614 u80 80),(R Z4628 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1496,(R Z5532 u87 87),Z1496,Z1496⟩,⟨(R u43 Z2247 43),Z6797,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),Z7453,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z989,(R (R Z4817 u8 8) u87 87),Z989,Z989⟩,⟨(R Z1624 u87 87),Z5716,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2505 49),Z7138,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3524,(R Z7604 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3858,(R (R Z7762 u28 28) u64 64),(R Z164 u8 8)⟩,⟨Z1152,(R Z5048 u124 124),Z1152,Z1152⟩,⟨Z1886,(R Z5870 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R Z4386 u87 87),Z406,Z406⟩,⟨(R (R u26 Z1331 26) u28 28),Z5362,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨Z2100,Z6480,Z2100,Z2100⟩,⟨Z2883,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4701 u62 62) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1517,(R Z5558 u87 87),Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R Z6846 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,Z7476,Z3258,Z3258⟩⟩,⟨⟨Z1022,(R Z4858 u8 8),Z1022,Z1022⟩,⟨Z1666,(R (R Z5748 u62 62) u126 126),Z1666,Z1666⟩,⟨Z2522,(R (R Z7179 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3614,Z7639,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7664,(R u65 Z25 65)⟩,⟨Z1044,(R Z4884 u8 8),Z1044,Z1044⟩,⟨(R Z1779 u102 102),Z5797,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2576 49),Z7234,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,(R Z4036 u8 8),Z7791,Z192⟩,⟨Z1210,(R Z5225 u87 87),Z1210,Z1210⟩,⟨Z2018,(R (R Z6240 u16 16) u80 80),Z2018,Z2018⟩,⟨Z2815,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨Z1409,(R (R Z5410 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u43 Z2213 43),Z6739,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7419,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4747 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,(R (R Z5585 u87 87) u124 124),Z1580,Z1580⟩,⟨(R u109 Z2328 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R Z7693 u28 28),(R u65 Z63 65)⟩,⟨Z1100,(R (R Z4935 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1841,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1841,Z1841⟩,⟨Z2646,(R (R Z7293 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4236,(R Z7826 u64 64),(R (R u70 Z296 70) u102 102)⟩,⟨Z1247,(R (R Z5266 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2048,(R (R Z6286 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2844,(R (R Z7363 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4582 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1468,(R Z5503 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z6780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3073 u64 64),Z7435,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z958,(R (R Z4791 u8 8) u102 102),Z958,Z958⟩,⟨Z1604,(R (R Z5696 u62 62) u126 126),Z1604,Z1604⟩,⟨Z2435,Z7077,Z2435,Z2435⟩,⟨Z3463,Z7579,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z7740 u28 28) u64 64),(R u65 Z117 65)⟩,⟨Z1132,(R Z5018 u124 124),Z1132,Z1132⟩,⟨Z1870,(R Z5854 u124 124),Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R (R Z7309 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4304 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1306,(R (R Z5312 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2081,Z6342,Z2081,Z2081⟩,⟨Z2871,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4642 u62 62) u102 102) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1500,(R Z5542 u87 87),Z1500,Z1500⟩,⟨(R u43 Z2251 43),Z6806,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3232 u64 64),Z7457,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z995,(R (R (R (R Z4824 u8 8) u62 62) u87 87) u126 126),Z995,Z995⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5722 u124 124),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z7153,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3547,Z7612,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z174,Z3862,(R (R Z7768 u28 28) u64 64),Z174⟩,⟨Z1158,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1158,Z1158⟩,⟨Z1890,Z5984,Z1890,Z1890⟩,⟨Z2750,(R (R Z7327 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),(R Z4396 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u28 28),(R (R Z5371 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6529 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2887,Z7398,Z2887,Z2887⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4712 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1521,(R (R Z5565 u87 87) u102 102),Z1521,Z1521⟩,⟨(R u45 Z2310 45),Z6850,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,Z7483,Z3263,Z3263⟩⟩,⟨⟨Z1026,(R Z4864 u8 8),Z1026,Z1026⟩,⟨(R Z1675 u80 80),(R (R Z5759 u62 62) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3618,(R Z7644 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3689,Z7674,(R u65 Z29 65)⟩,⟨Z1068,(R (R (R Z4892 u8 8) u62 62) u126 126),Z1068,Z1068⟩,⟨(R u43 Z1789 43),Z5803,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z7246,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4056,(R Z7796 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1219,(R Z5229 u87 87),Z1219,Z1219⟩,⟨Z2023,(R (R Z6248 u16 16) u80 80),Z2023,Z2023⟩,⟨Z2821,(R (R Z7349 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z542 107),Z4518,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1444,(R (R Z5417 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u43 Z2221 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7423,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4772 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5659,Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R (R Z7060 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3390,Z7544,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3758,Z7701,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1108,(R Z4970 u87 87),Z1108,Z1108⟩,⟨Z1850,(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),Z1850,Z1850⟩,⟨Z2651,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4248 u62 62) u126 126),Z7834,(R Z323 u8 8)⟩,⟨(R Z1251 u87 87),Z5276,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2052,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2052,Z2052⟩,⟨Z2852,(R (R Z7367 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z593,Z4596,Z593,Z593⟩,⟨Z1477,(R (R Z5508 u62 62) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z6786,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7444 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z970,(R (R (R Z4797 u8 8) u62 62) u126 126),Z970,Z970⟩,⟨Z1611,(R (R Z5700 u62 62) u126 126),Z1611,Z1611⟩,⟨(R (R Z2459 u16 16) u64 64),Z7098,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R Z7593 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R Z7748 u28 28),(R u65 Z127 65)⟩,⟨(R u70 Z1137 70),(R (R Z5027 u62 62) u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1877,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4361 u62 62) u126 126),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u26 Z1315 26),(R Z5330 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2085,Z6356,Z2085,Z2085⟩,⟨Z2875,(R (R Z7386 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4658,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1506,(R Z5550 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z6814,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3237,Z7462,Z3237,Z3237⟩⟩,⟨⟨Z1002,(R Z4845 u8 8),Z1002,Z1002⟩,⟨Z1652,(R (R Z5736 u62 62) u126 126),Z1652,Z1652⟩,⟨(R u113 Z2513 113),Z7165,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,Z7623,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z178,Z3868,(R Z7775 u64 64),Z178⟩,⟨Z1162,Z5196,Z1162,Z1162⟩,⟨(R u109 Z1931 109),(R Z6166 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2782 u126 126),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4412 u87 87) u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1385 u28 28),(R Z5379 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2175,(R Z6562 u28 28),Z2175,Z2175⟩,⟨Z2891,Z7405,Z2891,Z2891⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4722 u62 62) u124 124) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u78 Z1548 78),(R (R Z5569 u87 87) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2314 109),(R Z6855 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3310,Z7489,Z3310,Z3310⟩⟩,⟨⟨Z1030,(R (R Z4868 u8 8) u102 102),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5775,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z7189,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,(R Z7650 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,Z7655,(R u1 Z18 1)⟩,⟨Z1035,(R (R Z4873 u8 8) u124 124),Z1035,Z1035⟩,⟨Z1731,Z5785,Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z7197,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3883,Z7782,Z185⟩,⟨Z1168,(R Z5205 u124 124),Z1168,Z1168⟩,⟨(R Z1965 u6 6),(R Z6196 u28 28),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2787,(R (R Z7336 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z489,Z4470,Z489,Z489⟩,⟨Z1391,(R (R Z5388 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2201,Z6694,Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z7411,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4734 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1573,(R Z5576 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2320 109),Z6874,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7506,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7682,(R u1 Z37 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z4899 u8 8) u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),Z5813,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z7260,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4116 u62 62) u126 126),(R Z7814 u64 64),(R u65 Z237 65)⟩,⟨Z1240,Z5248,Z1240,Z1240⟩,⟨Z2034,(R (R (R Z6255 u16 16) u28 28) u80 80),Z2034,Z2034⟩,⟨(R Z2836 u87 87),(R (R (R Z7355 u16 16) u28 28) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4548 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5471 u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),Z7428,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4779 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1589,Z5671,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7068,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3433,(R Z7568 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z7718,(R u1 Z89 1)⟩,⟨(R u70 Z1124 70),Z4998,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1861,Z5843,Z1861,Z1861⟩,⟨Z2666,(R (R Z7302 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z335,Z4268,(R Z7845 u64 64),Z335⟩,⟨Z1292,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1292,Z1292⟩,⟨Z2061,Z6308,Z2061,Z2061⟩,⟨(R Z2864 u64 64),(R (R Z7372 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z611,Z4618,Z611,Z611⟩,⟨Z1490,(R (R Z5529 u87 87) u124 124),Z1490,Z1490⟩,⟨(R u43 Z2244 43),(R Z6792 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),(R Z7450 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4811 u8 8) u62 62) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1621,(R (R Z5707 u62 62) u126 126),Z1621,Z1621⟩,⟨(R Z2485 u80 80),(R Z7128 u28 28),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3506,Z7601,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z149,Z3830,(R Z7759 u28 28),Z149⟩,⟨Z1149,Z5043,Z1149,Z1149⟩,⟨Z1882,(R Z5867 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4376 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u26 Z1326 26),(R Z5339 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2097 u102 102),Z6474,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2880,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4686 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1514,(R Z5555 u87 87),Z1514,Z1514⟩,⟨(R u45 Z2297 45),(R Z6828 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3244,Z7469,Z3244,Z3244⟩⟩,⟨⟨Z1018,(R Z4853 u8 8),Z1018,Z1018⟩,⟨Z1660,(R Z5744 u124 124),Z1660,Z1660⟩,⟨(R u113 Z2518 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R Z7629 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7659 u64 64),(R u65 Z22 65)⟩,⟨Z1039,(R (R Z4879 u8 8) u102 102),Z1039,Z1039⟩,⟨Z1755,(R Z5791 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7223,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,(R Z3986 u8 8),Z7787,Z189⟩,⟨Z1205,(R (R Z5220 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1996,(R (R Z6234 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2807,(R (R Z7340 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z500,Z4492,Z500,Z500⟩,⟨Z1397,Z5404,Z1397,Z1397⟩,⟨Z2206,Z6735,Z2206,Z2206⟩,⟨(R u26 Z2961 26),Z7415,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4742 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1577,(R (R Z5581 u87 87) u124 124),Z1577,Z1577⟩,⟨(R u109 Z2325 109),(R (R Z7037 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7526 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R Z7687 u64 64),(R u1 Z44 1)⟩,⟨Z1096,(R (R (R Z4903 u8 8) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1837,(R Z5819 u102 102),Z1837,Z1837⟩,⟨Z2626,Z7285,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4200 u87 87),Z7819,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1244,Z5259,Z1244,Z1244⟩,⟨Z2044,(R (R Z6269 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2840,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z559,Z4574,Z559,Z559⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5497 u62 62) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z7432,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4785 u8 8) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1599,(R Z5686 u102 102),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7073,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3439,Z7574,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R Z7737 u28 28),(R u1 Z101 1)⟩,⟨Z1128,(R Z5009 u124 124),Z1128,Z1128⟩,⟨Z1866,(R Z5851 u124 124),Z1866,Z1866⟩,⟨(R Z2675 u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z348,Z4290,(R Z7852 u64 64),Z348⟩,⟨(R Z1302 u90 90),(R Z5307 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2074 u8 8),Z6332,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2868,(R (R Z7378 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z616 u80 80),(R Z4632 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1497,(R (R Z5539 u87 87) u124 124),Z1497,Z1497⟩,⟨(R u43 Z2248 43),Z6801,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3151 109),Z7454,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z990,(R (R Z4820 u8 8) u87 87),Z990,Z990⟩,⟨Z1625,Z5719,Z1625,Z1625⟩,⟨(R u113 Z2506 113),Z7141,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,Z7608,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z165,Z3859,(R Z7763 u28 28),Z165⟩,⟨Z1154,(R (R Z5049 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1887,(R (R Z5871 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z429,(R Z4388 u87 87),Z429,Z429⟩,⟨(R (R u26 Z1333 26) u28 28),Z5363,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R Z2101 u102 102),Z6482,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2884,(R (R Z7395 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4702 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1518,(R (R Z5561 u87 87) u102 102),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R (R Z6847 u28 28) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,Z7479,Z3260,Z3260⟩⟩,⟨⟨Z1023,(R Z4859 u8 8),Z1023,Z1023⟩,⟨Z1669,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1669,Z1669⟩,⟨(R u49 Z2523 49),(R (R Z7180 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,Z7641,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7665,(R u65 Z26 65)⟩,⟨Z1063,(R Z4885 u8 8),Z1063,Z1063⟩,⟨(R Z1780 u102 102),Z5798,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2577 49),Z7236,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z193,(R (R (R Z4042 u8 8) u62 62) u126 126),Z7792,Z193⟩,⟨Z1212,(R Z5226 u87 87),Z1212,Z1212⟩,⟨Z2020,(R (R Z6242 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2816,(R (R Z7344 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4506 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R (R Z5413 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u43 Z2214 43),Z6746,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7420,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4748 u8 8) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1581,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1581,Z1581⟩,⟨Z2329,(R (R Z7056 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7694 u28 28),(R u65 Z64 65)⟩,⟨Z1102,Z4936,Z1102,Z1102⟩,⟨Z1843,(R Z5828 u102 102),Z1843,Z1843⟩,⟨Z2647,(R (R Z7294 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z300,Z4240,(R Z7829 u64 64),Z300⟩,⟨(R Z1248 u87 87),Z5267,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2049,(R (R Z6288 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2846,(R (R Z7364 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4584 u62 62) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1471,(R (R Z5504 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2235 107),Z6781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7440,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z959,(R Z4793 u8 8),Z959,Z959⟩,⟨Z1605,Z5697,Z1605,Z1605⟩,⟨(R Z2456 u64 64),Z7078,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3464,Z7584,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7743 u28 28),(R u65 Z118 65)⟩,⟨(R u70 Z1133 70),(R (R Z5019 u62 62) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1873,(R (R Z5855 u62 62) u126 126),Z1873,Z1873⟩,⟨(R Z2680 u124 124),(R (R (R Z7310 u16 16) u28 28) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4306 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1312 26),(R (R Z5325 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2082,Z6344,Z2082,Z2082⟩,⟨Z2872,(R (R Z7383 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4644 u62 62) u102 102) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1501,(R Z5545 u87 87),Z1501,Z1501⟩,⟨(R u43 Z2252 43),Z6809,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3234 u64 64),Z7458,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z996,(R Z4842 u8 8),Z996,Z996⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5723 u62 62) u126 126),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7156,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z3863,Z7771,Z175⟩,⟨Z1159,(R Z5055 u124 124),Z1159,Z1159⟩,⟨(R u45 Z1892 45),(R Z5992 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2756 u62 62),(R (R Z7328 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4406 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1382 u28 28),Z5372,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6532 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,Z7399,Z2888,Z2888⟩⟩,⟨⟨Z724,(R (R Z4714 u62 62) u126 126),Z724,Z724⟩,⟨(R u26 Z1524 26),(R Z5566 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2311 45),Z6851,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3298,Z7484,Z3298,Z3298⟩⟩,⟨⟨Z1027,(R (R Z4865 u8 8) u124 124),Z1027,Z1027⟩,⟨(R Z1676 u80 80),Z5760,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z7185 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,(R Z7645 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3690,Z7675,(R u65 Z30 65)⟩,⟨Z1076,(R Z4894 u8 8),Z1076,Z1076⟩,⟨(R u43 Z1802 43),(R (R Z5805 u62 62) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),(R Z7248 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4092 u102 102),Z7799,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1222 u8 8),(R Z5231 u87 87),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2025,(R (R Z6250 u16 16) u80 80),Z2025,Z2025⟩,⟨Z2827,(R (R Z7351 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z545 107),Z4520,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,(R Z5426 u87 87),Z1445,Z1445⟩,⟨(R u43 Z2222 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R Z7424 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z883,(R Z4773 u8 8),Z883,Z883⟩,⟨Z1585,(R (R Z5661 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2356 109),(R (R Z7061 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3403,Z7552,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3759,Z7703,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1110,(R (R Z4971 u87 87) u102 102),Z1110,Z1110⟩,⟨Z1853,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1853,Z1853⟩,⟨Z2652,(R (R Z7298 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z328,Z4252,(R Z7836 u64 64),Z328⟩,⟨(R Z1252 u87 87),Z5281,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2054,Z6296,Z2054,Z2054⟩,⟨Z2853,(R (R Z7368 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z594,Z4608,Z594,Z594⟩,⟨Z1484,(R Z5521 u87 87),Z1484,Z1484⟩,⟨(R u107 Z2240 107),Z6788,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7445 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z972,(R Z4798 u8 8),Z972,Z972⟩,⟨Z1614,(R (R Z5703 u62 62) u126 126),Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),Z7102,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3489,Z7597,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R Z7749 u28 28),(R u65 Z128 65)⟩,⟨(R u70 Z1138 70),(R (R (R Z5034 u62 62) u102 102) u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1878,(R Z5861 u124 124),Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,(R (R Z4362 u62 62) u126 126),Z386,Z386⟩,⟨(R u26 Z1316 26),(R Z5331 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2092,(R Z6364 u28 28),Z2092,Z2092⟩,⟨Z2876,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4668 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1507,(R (R Z5551 u87 87) u102 102),Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z6819 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3238,Z7464,Z3238,Z3238⟩⟩,⟨⟨Z1005,(R (R (R Z4847 u8 8) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1653,Z5738,Z1653,Z1653⟩,⟨(R u113 Z2514 113),(R Z7172 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3574,Z7624,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z179,Z3875,Z7776,Z179⟩,⟨Z1163,Z5197,Z1163,Z1163⟩,⟨(R Z1939 u102 102),(R (R Z6170 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2783 u102 102),(R (R Z7332 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z463,(R (R (R Z4414 u62 62) u87 87) u126 126),Z463,Z463⟩,⟨Z1387,(R (R Z5380 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2176,(R Z6564 u28 28),Z2176,Z2176⟩,⟨Z2892,Z7406,Z2892,Z2892⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1553 78),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2315 109),Z6865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7492,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z1031,(R Z4869 u8 8),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5777 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2549 113),Z7190,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,(R (R Z7651 u28 28) u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7656,(R u65 Z19 65)⟩,⟨Z1036,(R (R (R Z4874 u8 8) u62 62) u126 126),Z1036,Z1036⟩,⟨Z1742,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z7198,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3884,Z7783,Z186⟩,⟨Z1201,(R (R Z5206 u62 62) u126 126),Z1201,Z1201⟩,⟨(R Z1966 u6 6),Z6218,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2795,(R (R Z7337 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z4480,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1393,(R Z5392 u102 102),Z1393,Z1393⟩,⟨Z2202,(R Z6698 u64 64),Z2202,Z2202⟩,⟨(R u113 Z2937 113),Z7412,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4737 u8 8) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1574,(R Z5577 u87 87),Z1574,Z1574⟩,⟨(R u109 Z2322 109),Z6875,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7507,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z7683,(R u1 Z38 1)⟩,⟨Z1093,(R Z4900 u8 8),Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z7263,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4118,Z7815,(R u65 Z239 65)⟩,⟨Z1241,(R (R Z5256 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2035,(R (R Z6258 u16 16) u80 80),Z2035,Z2035⟩,⟨(R Z2837 u87 87),(R (R (R Z7357 u16 16) u28 28) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4554,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5479 u62 62) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2227 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),Z7429,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4780 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1590,Z5676,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7069,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3434,Z7569,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7732 u64 64),(R u1 Z91 1)⟩,⟨Z1125,(R (R Z5000 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1862,(R (R Z5845 u62 62) u126 126),Z1862,Z1862⟩,⟨Z2667,(R (R Z7303 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z341,Z4270,(R Z7848 u64 64),Z341⟩,⟨Z1293,(R (R Z5296 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2063,(R Z6312 u28 28),Z2063,Z2063⟩,⟨(R Z2865 u64 64),(R (R Z7373 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4624 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1493,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2245 43),Z6794,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3145 109),(R Z7451 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z986,(R (R Z4814 u8 8) u87 87),Z986,Z986⟩,⟨(R Z1622 u87 87),Z5713,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2486 u80 80),(R Z7135 u28 28),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3517,Z7602,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3831,(R Z7760 u28 28),Z161⟩,⟨Z1150,(R Z5044 u124 124),Z1150,Z1150⟩,⟨Z1884,(R (R Z5868 u62 62) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z398,(R Z4378 u87 87),Z398,Z398⟩,⟨(R u26 Z1327 26),Z5352,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2098 u102 102),Z6476,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2881,(R (R Z7392 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4688 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1515,(R (R Z5556 u87 87) u124 124),Z1515,Z1515⟩,⟨(R u45 Z2299 45),(R Z6843 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,Z7474,Z3246,Z3246⟩⟩,⟨⟨Z1020,(R Z4855 u8 8),Z1020,Z1020⟩,⟨Z1662,(R (R Z5745 u62 62) u126 126),Z1662,Z1662⟩,⟨(R u113 Z2519 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,Z7630,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,Z7662,(R u65 Z23 65)⟩,⟨Z1040,(R (R (R Z4880 u8 8) u102 102) u124 124),Z1040,Z1040⟩,⟨Z1771,(R Z5792 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z7227,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,(R Z4004 u8 8),Z7788,Z190⟩,⟨Z1206,(R Z5223 u87 87),Z1206,Z1206⟩,⟨Z2006,(R (R Z6236 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2809,(R (R Z7341 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z503 78),Z4496,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,(R (R Z5406 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u43 Z2211 43),Z6736,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u26 Z2962 26),Z7417,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4743 u8 8) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7527 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7688 u28 28),(R u1 Z45 1)⟩,⟨Z1097,(R Z4923 u87 87),Z1097,Z1097⟩,⟨Z1838,(R (R Z5820 u102 102) u124 124),Z1838,Z1838⟩,⟨Z2628,Z7288,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4220,Z7823,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1245,(R Z5260 u102 102),Z1245,Z1245⟩,⟨Z2046,(R (R Z6278 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2841,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨Z1466,Z5499,Z1466,Z1466⟩,⟨(R u107 Z2232 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3047 u124 124),(R Z7433 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z941,(R Z4789 u8 8),Z941,Z941⟩,⟨Z1601,(R (R Z5691 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7074,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R Z7738 u28 28),(R u65 Z115 65)⟩,⟨(R u70 Z1129 70),(R (R Z5010 u62 62) u126 126),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1867,(R (R Z5852 u62 62) u126 126),Z1867,Z1867⟩,⟨(R Z2676 u124 124),(R (R Z7307 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z349 u87 87),Z4298,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1304 u90 90),(R (R Z5308 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2075 u8 8),Z6336,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2869,(R (R Z7379 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z617 u80 80),(R Z4636 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1498,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1498,Z1498⟩,⟨(R u43 Z2249 43),Z6803,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3153 u126 126),Z7455,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z992,(R (R Z4822 u8 8) u87 87),Z992,Z992⟩,⟨Z1627,Z5720,Z1627,Z1627⟩,⟨(R u113 Z2507 113),Z7142,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,Z7610,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z172,Z3860,(R Z7764 u28 28),Z172⟩,⟨Z1155,(R (R Z5052 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1888,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4392 u87 87) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5364,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6486,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4703 u62 62) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1519,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1519,Z1519⟩,⟨(R u45 Z2307 45),Z6848,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3261,Z7480,Z3261,Z3261⟩⟩,⟨⟨Z1024,(R Z4861 u8 8),Z1024,Z1024⟩,⟨(R Z1672 u80 80),(R (R Z5752 u62 62) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z7181 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z7642 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7666 u64 64),(R u65 Z27 65)⟩,⟨Z1064,(R (R (R Z4887 u8 8) u62 62) u126 126),Z1064,Z1064⟩,⟨(R Z1782 u102 102),(R (R Z5800 u62 62) u126 126),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2578 49),(R Z7238 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4044 u8 8) u62 62) u126 126),(R Z7793 u64 64),(R u1 Z206 1)⟩,⟨Z1214,(R (R Z5227 u87 87) u102 102),Z1214,Z1214⟩,⟨Z2021,(R (R Z6244 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2818,(R (R Z7345 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4508 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2217 43),(R (R Z6748 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7421,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,Z5653,Z1582,Z1582⟩,⟨(R u45 Z2330 45),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3384,(R Z7538 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7695 u28 28),(R u65 Z65 65)⟩,⟨Z1104,(R (R Z4950 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1847,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1847,Z1847⟩,⟨Z2648,(R (R Z7295 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z314,(R Z4244 u124 124),(R Z7832 u64 64),Z314⟩,⟨(R Z1249 u87 87),Z5268,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2050,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2050,Z2050⟩,⟨Z2847,(R (R Z7365 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4586,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1472,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1472,Z1472⟩,⟨(R u107 Z2236 107),(R Z6783 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7442,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z960,(R Z4794 u8 8),Z960,Z960⟩,⟨Z1608,Z5698,Z1608,Z1608⟩,⟨(R Z2457 u16 16),Z7095,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,(R Z7588 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R Z7744 u28 28),(R u65 Z125 65)⟩,⟨(R u70 Z1135 70),Z5023,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1875,(R (R Z5858 u62 62) u126 126),Z1875,Z1875⟩,⟨Z2681,(R (R Z7311 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4308 u62 62) u126 126),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1313 26),(R Z5328 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2083,(R Z6346 u64 64),Z2083,Z2083⟩,⟨Z2873,(R (R Z7384 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4646 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1503,(R (R Z5548 u87 87) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2269 107),Z6811,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),Z7459,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z999,(R Z4843 u8 8),Z999,Z999⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5727 u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z7158,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,Z7618,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z176,Z3864,Z7772,Z176⟩,⟨Z1160,(R (R Z5056 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u45 Z1905 45),Z6012,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2760 u62 62),(R (R Z7329 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z455,(R Z4408 u87 87),Z455,Z455⟩,⟨(R Z1383 u28 28),Z5375,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6550 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R Z7401 u28 28),Z2889,Z2889⟩⟩,⟨⟨Z741,(R (R Z4716 u62 62) u126 126),Z741,Z741⟩,⟨(R u26 Z1530 26),(R Z5567 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2312 45),Z6852,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3299,(R Z7485 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1028,(R (R (R Z4866 u8 8) u62 62) u126 126),Z1028,Z1028⟩,⟨(R Z1677 u80 80),(R (R (R Z5766 u62 62) u102 102) u126 126),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2528 49),(R (R Z7186 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R Z7647 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,Z7678,(R u65 Z31 65)⟩,⟨Z1077,(R (R Z4895 u8 8) u124 124),Z1077,Z1077⟩,⟨Z1807,Z5807,Z1807,Z1807⟩,⟨(R u113 Z2603 113),(R Z7249 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4113 u62 62) u126 126),Z7803,(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1227 u8 8),(R (R (R Z5233 u62 62) u87 87) u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2026,(R (R Z6252 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2830,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z547 107),Z4532,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1447,Z1447⟩,⟨(R u43 Z2223 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),Z7425,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4774 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1586,Z5662,Z1586,Z1586⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7065 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3412,Z7558,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7704 u64 64),(R u65 Z69 65)⟩,⟨Z1113,(R (R Z4976 u87 87) u124 124),Z1113,Z1113⟩,⟨Z1856,Z5839,Z1856,Z1856⟩,⟨Z2660,(R (R Z7299 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z330,(R Z4258 u87 87),Z7837,Z330⟩,⟨Z1253,(R Z5282 u124 124),Z1253,Z1253⟩,⟨Z2055,Z6302,Z2055,Z2055⟩,⟨Z2856,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z599,(R Z4612 u124 124),Z599,Z599⟩,⟨Z1487,(R Z5523 u87 87),Z1487,Z1487⟩,⟨(R u107 Z2241 107),Z6789,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(R Z7447 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z982,(R (R Z4799 u8 8) u87 87),Z982,Z982⟩,⟨Z1617,Z5704,Z1617,Z1617⟩,⟨Z2482,Z7103,Z2482,Z2482⟩,⟨Z3496,Z7598,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R Z7754 u28 28),(R u65 Z130 65)⟩,⟨(R u70 Z1140 70),(R Z5035 u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,(R (R Z5862 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,(R (R Z4363 u62 62) u126 126),Z389,Z389⟩,⟨(R u26 Z1317 26),(R Z5333 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2093,Z6384,Z2093,Z2093⟩,⟨Z2877,(R (R Z7388 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z657 109),Z4678,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1509,(R Z5552 u87 87),Z1509,Z1509⟩,⟨(R u107 Z2275 107),Z6820,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3239,Z7465,Z3239,Z3239⟩⟩,⟨⟨Z1008,(R Z4848 u8 8),Z1008,Z1008⟩,⟨Z1655,Z5739,Z1655,Z1655⟩,⟨(R u113 Z2515 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R Z7626 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z181,Z3880,Z7777,Z181⟩,⟨Z1164,Z5198,Z1164,Z1164⟩,⟨Z1944,(R (R Z6172 u16 16) u80 80),Z1944,Z1944⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,Z5381,Z1388,Z1388⟩,⟨Z2177,Z6588,Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z7408,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4728 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u78 Z1559 78),(R Z5573 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2316 109),(R Z6868 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7499,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1032,(R Z4870 u8 8),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5779,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),Z7191,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,Z7652,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33691 ok33691)
