import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s28859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047613968) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 900818886352863260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565935583414) (lf 130856045232190) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693637) (lf 1062953978281427006) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760533807327459983364) (lf 864790095440904244) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053936882281627786) (lf 8265096200508301541416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114362699776136) (lf 738667308461096972) (lf 114362699776136) (lf 114362699776136)) (lf 2056435)) (node (node (lf 5301739535) (lf 774698303697944592) (lf 5301739535) (lf 5301739535)) (node (lf 4362477613) (lf 9298023804341949300790) (lf 4362477613) (lf 4362477613)) (node (lf 5436465225) (lf 7010555462912068419604) (lf 5436465225) (lf 5436465225)) (lf 3244301)) (node (node (lf 1237015) (lf 9297915701458217795608) (lf 1237015) (lf 1237015)) (node (lf 104465886920854) (lf 130856044838926) (lf 104465886920854) (lf 104465886920854)) (node (lf 614427) (lf 846773498377797674) (lf 614427) (lf 614427)) (lf 3375433))) (node (node (node (lf 1335435) (lf 819738698689306648) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 918836583665713180) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559217) (lf 7674485120582419595272) (lf 12953559217) (lf 12953559217)) (lf 13282128667113555558440)) (node (node (lf 110512261177481) (lf 1008913531129298998) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 846773496364531724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974951)) (node (node (lf 26939175837705) (lf 7084324422609508073488) (lf 26939175837705) (lf 26939175837705)) (node (lf 30240126951443) (lf 9298023806540972556346) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085573325) (lf 1071986463619252244) (lf 123709085573325) (lf 123709085573325)) (lf 3178789)) (node (node (lf 10330428896601853558792) (lf 7822239225953552613400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 116009483436068) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1071971071932629034) (lf 6510321741) (lf 6510321741)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 100060054863900) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 954875276826345500) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 7674611221371986198536) (lf 117111747289221) (lf 117111747289221)) (lf 8389501005)) (node (node (lf 13624270987) (lf 918839888039215168) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 8264961099116549947444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 103363489103884) (lf 130306960629957) (lf 130306960629957)) (lf 1711436586065690716)) (node (node (lf 11879456909) (lf 7527136352371890192400) (lf 11879456909) (lf 11879456909)) (node (lf 8929061900174174208146) (lf 7822347334334842257472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 846774597486788644) (lf 1728659) (lf 1728659)) (lf 3506479)) (node (node (lf 12550627467) (lf 8265042148516679974936) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 950363986388828202) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401323098192) (lf 1062952877964492848) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260771))) (node (node (node (lf 11208302727) (lf 138551552344092) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 8264952085320225423400) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 7674701293364533772296) (lf 1646665) (lf 1646665)) (lf 9298226494919463764140)) (node (node (lf 81000834017453136398098442) (lf 1135030262339436640) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1360121175547920422) (lf 8265060178308352278580) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 131405666967751) (lf 1071953477867274254) (lf 131405666967751) (lf 131405666967751)) (lf 2072769)) (node (node (lf 15944596496403) (lf 774702701744455704) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148056213) (lf 116011094310920) (lf 12148056213) (lf 12148056213)) (node (lf 12618104419557378146326) (lf 846773498109362214) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3391803)) (node (node (lf 1843345) (lf 954855485616750620) (lf 1843345) (lf 1843345)) (node (lf 1135011022429913260) (lf 950373882530496562) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1990885) (lf 130853829935154) (lf 1990885) (lf 1990885)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 864780748316999696) (lf 155659) (lf 155659)) (node (lf 99517145063557) (lf 1008905279020367900) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047669808) (lf 130857723125868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 1062957276816310340) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209028) (lf 1008905283517022260) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 7084360466799689891884) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 6494001588452941152268) (lf 13893214411) (lf 13893214411)) (lf 1990869)) (node (node (lf 113809185431687) (lf 864770297587531792) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288670225) (lf 8265060179407863906358) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 103364025581588) (lf 5436465169) (lf 5436465169)) (lf 3457297)) (node (node (lf 10268893331) (lf 7084324427007554584600) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 950357387842568212) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 103365501976618) (lf 1810635) (lf 1810635)) (lf 3342667))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981128999074) (lf 1135009369000722460) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (lf 16846266603)) (node (node (lf 7379454313395251101828) (lf 900827140340645946) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 8265006130714777223212) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 1071953477733056524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389615675)) (node (node (lf 10035389090457605750796) (lf 7084360451406527102992) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 8265096210403906191418) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 747687705076613156) (lf 123709085556937) (lf 123709085556937)) (lf 3309861)) (node (node (lf 10330573028832560988168) (lf 7527109335172172431384) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104749883086422042) (lf 950357389050527782) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 7010564485504485965872) (lf 8389369941) (lf 8389369941)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 102259078152220) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 1008919572671741980) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 792708308187611144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110016824868412175078228012)) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8264979113515059462196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 7674728317161321299980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2072813)) (node (node (lf 14026940553) (lf 9298023783451228373008) (lf 14026940553) (lf 14026940553)) (node (lf 31339638579221) (lf 9298113881832055013440) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200349672429731860) (lf 1062939679261130788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3277107)) (node (node (lf 1279072873654468620) (lf 9298077831044803428376) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224227823600260169882) (lf 1062965521945559082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556769360) (lf 1071961176730484784) (lf 193520556769360) (lf 193520556769360)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 810742501865848876) (lf 13355835527) (lf 13355835527)) (node (lf 96768366002312) (lf 8264961092519480180776) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535120437257) (lf 1071971069650927624) (lf 44535120437257) (lf 44535120437257)) (lf 131407344877774)) (node (node (lf 112711552835723) (lf 6346364587667236257808) (lf 112711552835723) (lf 112711552835723)) (node (lf 1360121175145234446) (lf 8265096207105371308084) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 131405532717199) (lf 936852086116188174) (lf 131405532717199) (lf 131405532717199)) (lf 3227907)) (node (node (lf 46731190542357) (lf 864774695634042904) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 950356287794053132) (lf 31339772796967) (lf 31339772796967)) (node (lf 14094483606) (lf 846774597621006374) (lf 14094483606) (lf 14094483606)) (lf 3375425)) (node (node (lf 303139) (lf 819749693805658140) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 116011630624824) (lf 4362592315) (lf 4362592315)) (node (lf 1990887) (lf 12617318456) (lf 1990887) (lf 1990887)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 900819985864507420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926222979120) (lf 846753704886501384) (lf 175926222979120) (lf 175926222979120)) (node (lf 15369543845) (lf 129754989428840) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 878304194132918326) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 7084369473998944649260) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 1071947980174835724) (lf 13893197963) (lf 13893197963)) (lf 2072789)) (node (node (lf 927820697673220230) (lf 954842291477118992) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 864788446778294416) (lf 8265096208204882935862) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223437) (lf 855787293226024980) (lf 6510223437) (lf 6510223437)) (lf 3408153)) (node (node (lf 1237139) (lf 9297933715856727310360) (lf 1237139) (lf 1237139)) (node (lf 35737953542185) (lf 950373880517230612) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 855787294702420010) (lf 2056403) (lf 2056403)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 1008895936929988632) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 954868679756480540) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 7674584199774221926408) (lf 46734412161093) (lf 46734412161093)) (lf 16040943819)) (node (node (lf 1006739467) (lf 954865381221621818) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 9298077842039919706156) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 103363488710668) (lf 112713566560397) (lf 112713566560397)) (lf 16980599019)) (node (node (lf 9731956877) (lf 7084369458605781860368) (lf 9731956877) (lf 9731956877)) (node (lf 133602945179827) (lf 7600959383852160712768) (lf 133602945179827) (lf 133602945179827)) (node (lf 1008921229322190992) (lf 7010528450110397169700) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309863)) (node (node (lf 84122707067016) (lf 7379562404179991855128) (lf 84122707067016) (lf 84122707067016)) (node (lf 138001394393267) (lf 950367284655325222) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 936845484885475376) (lf 8389369885) (lf 8389369885)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 109964249595932) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 1135030259721961500) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 936823494652919816) (lf 6912860231) (lf 6912860231)) (lf 139104127590605)) (node (node (lf 24740957921293) (lf 1135014321366990912) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288686607) (lf 7600923348458071916596) (lf 3288686607) (lf 3288686607)) (node (lf 8707854107422429315212) (lf 130851279798284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980484285)) (node (node (lf 3422724115) (lf 8265060158517142978576) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 8265096220299510841420) (lf 103915996995749) (lf 103915996995749)) (node (lf 990909030104334484) (lf 1062952877159186468) (lf 990909030104334484) (lf 990909030104334484)) (lf 3408183)) (node (node (lf 1564827) (lf 9298113859841822457880) (lf 1564827) (lf 1564827)) (node (lf 139100906021045) (lf 950363986791481392) (lf 139100906021045) (lf 139100906021045)) (node (lf 942181) (lf 1071986465498300464) (lf 942181) (lf 942181)) (lf 3408241))) (node (node (node (lf 1122313) (lf 878307491996762156) (lf 1122313) (lf 1122313)) (node (lf 3020251147) (lf 7379562412976084877352) (lf 3020251147) (lf 3020251147)) (node (lf 99135754527527676485877768) (lf 846754804666581004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315726417)) (node (node (lf 774698310208405636) (lf 7084234350616960499728) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 401453) (lf 7822257256844736544822) (lf 401453) (lf 401453)) (node (lf 1071971074416656526) (lf 1071971070053580814) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3350935)) (node (node (lf 117108257235091) (lf 954846689523630104) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 950350790370050062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1062940778772758566) (lf 6510288969) (lf 6510288969)) (lf 3506497)) (node (node (lf 1351843) (lf 918828887084204060) (lf 1351843) (lf 1351843)) (node (lf 4228341815) (lf 15973638200) (lf 4228341815) (lf 4228341815)) (node (lf 1925315) (lf 114356189265976) (lf 1925315) (lf 1925315)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 878296495538143256) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1008906378532012060) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 1071933686255026184) (lf 12953575601) (lf 12953575601)) (node (lf 15503777959) (lf 1071971073274806334) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 927848737836482614) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 7084387488397454164012) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 7010528436916257636364) (lf 44535388921869) (lf 44535388921869)) (lf 1745077)) (node (node (lf 44531361898509) (lf 7527028265980833103888) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564995911824) (lf 7527136375461634375738) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750363153) (lf 1062952876085444628) (lf 53331750363153) (lf 53331750363153)) (lf 3440925)) (node (node (lf 12282159239) (lf 7822230218754297856024) (lf 12282159239) (lf 12282159239)) (node (lf 94298575369917379513745432) (lf 950357388916310052) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056347) (lf 1062952877561839658) (lf 2056347) (lf 2056347)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 98966985670684) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 954873077803057180) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7674593206973476683784) (lf 117111747322053) (lf 117111747322053)) (lf 9224444023324234301610)) (node (node (lf 11476770955) (lf 900825483422728227) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 9298167914032467279916) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1062926485121597452) (lf 114912724033677) (lf 114912724033677)) (lf 1135045111048913082)) (node (node (lf 11879456911) (lf 7084387473004291375120) (lf 11879456911) (lf 11879456911)) (node (lf 133603213631667) (lf 7600977398250670227520) (lf 133603213631667) (lf 133603213631667)) (node (lf 942163) (lf 7010555471708161441828) (lf 942163) (lf 942163)) (lf 3326251)) (node (node (lf 1269907) (lf 8265006119719660945432) (lf 1269907) (lf 1269907)) (node (lf 138001528610987) (lf 950356289807319082) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353237) (lf 855787295105073200) (lf 16980353237) (lf 16980353237)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 116561319460892) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 7084324435803647606824) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 936852085713534984) (lf 15503843527) (lf 15503843527)) (lf 1135037413930598604)) (node (node (lf 42334217805837) (lf 1008919579315667022) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210727) (lf 7822320306140008218676) (lf 4228210727) (lf 4228210727)) (node (lf 12322785372643846045710) (lf 765690005736996878) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 25636585534)) (node (node (lf 12013723795) (lf 8265096187314162008080) (lf 12013723795) (lf 12013723795)) (node (lf 12148170901) (lf 9298167936022699835476) (lf 12148170901) (lf 12148170901)) (node (lf 729111) (lf 1071971071529975844) (lf 729111) (lf 729111)) (lf 3178809)) (node (node (lf 1253521) (lf 819747494782369820) (lf 1253521) (lf 1253521)) (node (lf 864795044787683500) (lf 130856045117488) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 942147) (lf 936852088532107314) (lf 942147) (lf 942147)) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 1135014320024813612) (lf 40133852274697) (lf 40133852274697)) (node (lf 102815948431499) (lf 9298023796645367906344) (lf 102815948431499) (lf 102815948431499)) (node (lf 114362699792580) (lf 846758103201513484) (lf 114362699792580) (lf 114362699792580)) (lf 202317388120144)) (node (node (lf 918828891648401540) (lf 7822104113566684741648) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477585) (lf 7527136373262611120182) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 846767999343181844) (lf 53331750412365) (lf 53331750412365)) (lf 3293449)) (node (node (lf 954846693886673028) (lf 6715371531134182948888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 116011094360078) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 1071971071664193574) (lf 1007709) (lf 1007709)) (lf 3195205)) (node (node (lf 1351717) (lf 1135001672419213340) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 14161510504) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 15972761656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473791))))) (node (node (node (node (node (lf 90117) (lf 878300893047848976) (lf 90117) (lf 90117)) (node (lf 99517413531813) (lf 918833285130780700) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1062965524495695952) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 130854635929662) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 878307492533633076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 9298167911833444024360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 846766899294666764) (lf 1663051) (lf 1663051)) (lf 1990835)) (node (node (lf 9961593089371192508422) (lf 810727101253779472) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 8265042165009354391606) (lf 3288702993) (lf 3288702993)) (node (lf 44535523123217) (lf 7674638249566820237332) (lf 44535523123217) (lf 44535523123217)) (lf 3293453)) (node (node (lf 1677910035) (lf 6641602569237720039448) (lf 1677910035) (lf 1677910035)) (node (lf 855784546461073558) (lf 950349691261059092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007643) (lf 7010555475006696325162) (lf 1007643) (lf 1007643)) (lf 3408201))) (node (node (node (lf 1597579) (lf 878301993096364056) (lf 1597579) (lf 1597579)) (node (lf 127004935774343) (lf 927843783054671900) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581245) (lf 1071934785766670344) (lf 1581245) (lf 1581245)) (lf 1925227)) (node (node (lf 110512261243017) (lf 1135014320695902262) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577771) (lf 7527136367765052981292) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 7010555458514021908492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 974903)) (node (node (lf 44531361882121) (lf 8264916043329066860560) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225610018867) (lf 7822320309438543102010) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858316945) (lf 6494001601647080685604) (lf 114912858316945) (lf 114912858316945)) (lf 3195173)) (node (node (lf 10330573011789929414664) (lf 8264961083723387158552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 1062965521542905892) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 130853293064234) (lf 8389402717) (lf 8389402717)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 107214597963804) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 1008918473160097820) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 792708304966385672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8389500973)) (node (node (lf 11476885643) (lf 918841539252813888) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 9297978767246163886132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1062952875548573708) (lf 121509793800333) (lf 121509793800333)) (lf 208915598770268)) (node (node (lf 14026940557) (lf 7600923328666862616592) (lf 14026940557) (lf 14026940557)) (node (lf 8929061901273685835922) (lf 8265069192104676802624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 103365099323428) (lf 1744981) (lf 1744981)) (lf 3522863)) (node (node (lf 1279038238836817932) (lf 9298059816646293913624) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150620029082) (lf 950367284923760682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401323098192) (lf 130854501613616) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 774711505823563816) (lf 13355786375) (lf 13355786375)) (node (lf 96768366002340) (lf 6863008542915004121128) (lf 96768366002340) (lf 96768366002340)) (node (lf 40136939708425) (lf 7674728314962298044424) (lf 40136939708425) (lf 40136939708425)) (lf 1135037413527748780)) (node (node (lf 81000834017453136196747268) (lf 1135030264486920288) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1360113478563840014) (lf 9298077846437966217268) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 114912858267791) (lf 1071954577378918414) (lf 114912858267791) (lf 114912858267791)) (lf 1843393)) (node (node (lf 46731190509587) (lf 810731499300290584) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 950373879711924232) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728711) (lf 7010555472807673069606) (lf 1728711) (lf 1728711)) (lf 3506491)) (node (node (lf 1843393) (lf 1008898681950502940) (lf 1843393) (lf 1843393)) (node (lf 1135012671898681516) (lf 1062965522482430002) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 1071986465632518194) (lf 1876163) (lf 1876163)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 1135006070465789980) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028280) (lf 5239505895649074839560) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 114361826607184) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454791) (lf 1008913530995081268) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131661) (lf 7527082324569524437036) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 747674507715854348) (lf 15772262603) (lf 15772262603)) (lf 1990837)) (node (node (lf 13892722831) (lf 900799095143366672) (lf 13892722831) (lf 13892722831)) (node (lf 4362477585) (lf 9298077847537477845046) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 855765297222058004) (lf 53331750395977) (lf 53331750395977)) (lf 3490065)) (node (node (lf 1253527) (lf 7527046284777389129752) (lf 1253527) (lf 1253527)) (node (lf 35737953558569) (lf 116008409301012) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 882798990016839722) (lf 2056413) (lf 2056413)) (lf 3391821))) (node (node (node (lf 1089541) (lf 918841536568459288) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 900825483422728220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 6125057697579801018376) (lf 1630403) (lf 1630403)) (lf 15906726091)) (node (node (lf 7379454317793297612932) (lf 918841538850160698) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884139) (lf 9298023798844391161900) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912724082885) (lf 801717703244398604) (lf 114912724082885) (lf 114912724082885)) (lf 1007723)) (node (node (lf 10035389090457605750792) (lf 8264952072126085890064) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 9298113878533520130106) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724066449) (lf 6494019616045590200356) (lf 114912724066449) (lf 114912724066449)) (lf 3326245)) (node (node (lf 10330573028832560971784) (lf 7822257240352062128152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105016045559987) (lf 116009617260582) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 1071954579660619824) (lf 6241820701) (lf 6241820701)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 107214866432028) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 1135020364117164060) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 1071953477464621064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127639757)) (node (node (lf 15944059559947) (lf 1008911880586788928) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 9297996781644673400884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 936825695286984716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072797)) (node (node (lf 114910844559497) (lf 7527172381168909221904) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 9298167925027583557696) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 855787294299766820) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3309875)) (node (node (lf 1279072873654419468) (lf 7822347312344609701912) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557187765) (lf 130856045068330) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843421) (lf 8707800048277673082928) (lf 1843421) (lf 1843421)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 864785690750451747) (lf 11208417415) (lf 11208417415)) (node (lf 96768365985928) (lf 9297978760649094119464) (lf 96768365985928) (lf 96768365985928)) (node (lf 57729259970569) (lf 130851011362824) (lf 57729259970569) (lf 57729259970569)) (lf 16040935630)) (node (node (lf 112709673787525) (lf 6641512492847125954576) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 9298113875234985246772) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1062952875682791438) (lf 131405532684431) (lf 131405532684431)) (lf 3285391)) (node (node (lf 46732801155093) (lf 900803493189877784) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 116011094343692) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 103365233541158) (lf 6510288981) (lf 6510288981)) (lf 3408193)) (node (node (lf 319523) (lf 837764092583575580) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 116012436029496) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 129754989428792) (lf 1892547) (lf 1892547)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1135014318145765392) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 918834384642424860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421873) (lf 7010393326728413020168) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 15973449832) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111943) (lf 864791194952532022) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964941) (lf 7822239236948668891180) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 6494019602851450667020) (lf 15772246155) (lf 15772246155)) (lf 2072757)) (node (node (lf 1187857) (lf 1008885487810871312) (lf 1187857) (lf 1187857)) (node (lf 105564995944616) (lf 9298113876334496874550) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750395921) (lf 882808890990297108) (lf 53331750395921) (lf 53331750395921)) (lf 3424537)) (node (node (lf 12282159251) (lf 7084360455804573614104) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 130856044888084) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 882808892466692138) (lf 1728667) (lf 1728667)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 1008913529116033048) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1008911876090232860) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 738665112659066888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943787)) (node (node (lf 2885787659) (lf 954870335869190202) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 9298086849239174463532) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 855760899175546892) (lf 130305886871693) (lf 130305886871693)) (lf 16980598971)) (node (node (lf 97316511015053) (lf 7822239221555506102288) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816485367955) (lf 7822320312737077985344) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322158224) (lf 8707628904894762926116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162411)) (node (node (lf 1269787) (lf 7527136356769936703512) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 116009617653798) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 96764003024944) (lf 15101305045) (lf 15101305045)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 112163272884252) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 6641602578033813061672) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 74773770469384) (lf 13893181639) (lf 13893181639)) (lf 139104127590573)) (node (node (lf 42333143965709) (lf 1008918479804039244) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259879) (lf 7822284277342989189172) (lf 4228259879) (lf 4228259879)) (node (lf 8707854109071898083468) (lf 1071986463082381324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980484285)) (node (node (lf 10134659219) (lf 9298077826646756917264) (lf 10134659219) (lf 10134659219)) (node (lf 12685058227) (lf 9298113888429124780108) (lf 12685058227) (lf 12685058227)) (node (lf 729171) (lf 130854501515300) (lf 729171) (lf 729171)) (lf 3424567)) (node (node (lf 1237135) (lf 9298167903037351002136) (lf 1237135) (lf 1237135)) (node (lf 139100906021037) (lf 950367285326413872) (lf 139100906021037) (lf 139100906021037)) (node (lf 942183) (lf 103366038847538) (lf 942183) (lf 942183)) (lf 3441009))) (node (node (node (lf 40133852209159) (lf 1008900885470511148) (lf 40133852209159) (lf 40133852209159)) (node (lf 7181017131) (lf 7527136365566029725736) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614661) (lf 7010402336126691033100) (lf 114912455614661) (lf 114912455614661)) (lf 7315726385)) (node (node (lf 918813498284261508) (lf 7379382255796850196496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477609) (lf 8264979114614571089974) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416623758) (lf 130851414016014) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3514795)) (node (node (lf 117108257235077) (lf 1008889885857382424) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 950352989393338382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 1062952877293404198) (lf 6510288921) (lf 6510288921)) (lf 3522881)) (node (node (lf 1368227) (lf 927836086473162780) (lf 1368227) (lf 1368227)) (node (lf 4228341815) (lf 116011228954686) (lf 4228341815) (lf 4228341815)) (node (lf 1925283) (lf 1062963868517138488) (lf 1925283) (lf 1925283)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 810731499300347928) (lf 1335431) (lf 1335431)) (node (lf 3691323431) (lf 1135007169977434140) (lf 3691323431) (lf 3691323431)) (node (lf 12953575601) (lf 6493893499862860808200) (lf 12953575601) (lf 12953575601)) (node (lf 130857387475110) (lf 130855843201104) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 110512261111941) (lf 954863182198259747) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 7822257251347178405932) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8707628891700623392780) (lf 44535388872717) (lf 44535388872717)) (lf 16980287669)) (node (node (lf 26939175854089) (lf 7822176171160722800656) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446778294416) (lf 7600923351756606799930) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436416017) (lf 130854501384212) (lf 5436416017) (lf 5436416017)) (lf 3473693)) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617616424) (lf 116009483042852) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1126020867216195738) (lf 130854501564458) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 107214463729692) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 1008916274136809500) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840344261) (lf 747672311913824264) (lf 125907840344261) (lf 125907840344261)) (lf 1941613)) (node (node (lf 13624254603) (lf 900825489529700416) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 6863008549512073887796) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 855787292689154060) (lf 130306960662733) (lf 130306960662733)) (lf 2072701)) (node (node (lf 14026940559) (lf 8264979093723850162192) (lf 14026940559) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 7822338327135587500096) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745107) (lf 7674638258362913259556) (lf 1745107) (lf 1745107)) (lf 3359023)) (node (node (lf 1269899) (lf 9298023787849274884120) (lf 1269899) (lf 1269899)) (node (lf 102816351084699) (lf 950357389318963242) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 882808892869345328) (lf 16980353229) (lf 16980353229)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 123156241842204) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 7822194198753371848744) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 103363220668424) (lf 13893165191) (lf 13893165191)) (lf 1135037413930598572)) (node (node (lf 80999653353768227677749252) (lf 1135020368882270286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2886000655) (lf 8265042163909842763828) (lf 2886000655) (lf 2886000655)) (node (lf 1504246261309063182) (lf 1071950179332341774) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 25636552766)) (node (node (lf 12013756563) (lf 9298113855443775946768) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 950352988990685192) (lf 103915996881045) (lf 103915996881045)) (node (lf 974919) (lf 765703199876530214) (lf 974919) (lf 974919)) (lf 3211577)) (node (node (lf 1581209) (lf 837761893560287260) (lf 1581209) (lf 1581209)) (node (lf 9298023808194401697964) (lf 116010422566962) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 106994141370981130044981282) (lf 103366039240754) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391859))) (node (node (node (lf 40134926016521) (lf 837768490630152227) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 7822320299542938452008) (lf 129205167038635) (lf 129205167038635)) (node (lf 936859236700815496) (lf 1071938084570038284) (lf 936859236700815496) (lf 936859236700815496)) (lf 202317387923504)) (node (node (lf 1171471) (lf 8264825971336519286800) (lf 1171471) (lf 1171471)) (node (lf 532529) (lf 7600923349557583544374) (lf 532529) (lf 532529)) (node (lf 5436465229) (lf 765693304271880212) (lf 5436465229) (lf 5436465229)) (lf 3326217)) (node (node (lf 954862087250813074) (lf 7084306412609045069848) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104465887019174) (lf 950363984509779982) (lf 104465887019174) (lf 104465887019174)) (node (lf 761883) (lf 130853024628774) (lf 761883) (lf 761883)) (lf 3227973)) (node (node (lf 88253503491431971867082756) (lf 819754091852234780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 129756533588076) (lf 12953575611) (lf 12953575611)) (node (lf 7315726437) (lf 130857722282040) (lf 7315726437) (lf 7315726437)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 927840484519739420) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356228145) (lf 130856045379664) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 936856487249707076) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 927848737702264884) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 6715425585324827770924) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 7010501415318493364236) (lf 5302231115) (lf 5302231115)) (lf 16846315699)) (node (node (lf 9731956875) (lf 819734300642738192) (lf 9731956875) (lf 9731956875)) (node (lf 35737416572945) (lf 9298059833138968330294) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223439) (lf 1071953478269927444) (lf 6510223439) (lf 6510223439)) (lf 3162383)) (node (node (lf 1677910023) (lf 6715389545532692463640) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558581) (lf 950350790772703252) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388744587329562) (lf 8707655929791062081578) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3424585))) (node (node (node (lf 1335443) (lf 878304192119652376) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 954865381221548060) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581233) (lf 846758102933078024) (lf 1581233) (lf 1581233)) (lf 7315742763)) (node (node (lf 6198790635083801870468) (lf 864793393975787578) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460059301) (lf 7600923344060025405484) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 7674638245168773726220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2056315)) (node (node (lf 44533509398541) (lf 9297933711458680799248) (lf 44533509398541) (lf 44533509398541)) (node (lf 92484965266054652776169490) (lf 7822338323837052616762) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573321) (lf 747687701855387684) (lf 123709085573321) (lf 123709085573321)) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 9297978751853001097240) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104751532957909018) (lf 130856045019172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 1071986465095647274) (lf 6510321693) (lf 6510321693)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 102258473984028) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 1135019264605519900) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 846773496096096264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315497005)) (node (node (lf 13624500363) (lf 927848738507571264) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 7084387492795500675124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 130854501318668) (lf 130305886822541) (lf 130305886822541)) (lf 2072827)) (node (node (lf 114910844559501) (lf 7822284257551779889168) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 9298086860234290741312) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 936838887815708708) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162419)) (node (node (lf 10478164980977407000588) (lf 7822338305145354944536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150619963546) (lf 950373881993625642) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556802136) (lf 7231979457584931782704) (lf 193520556802136) (lf 193520556802136)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 819747502097350696) (lf 10134610055) (lf 10134610055)) (node (lf 792726454291169416) (lf 7084369471799921393704) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259986953) (lf 936823496263729160) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877774)) (node (node (lf 81000834017453136398098436) (lf 684626310076760080) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1360121175547920398) (lf 7822347327737772490804) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 131405666967695) (lf 936826793187803150) (lf 131405666967695) (lf 131405666967695)) (lf 16913268928)) (node (node (lf 46732801122323) (lf 819738698689249304) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 116007604387848) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 7674638259462424887334) (lf 1728663) (lf 1728663)) (lf 3522875)) (node (node (lf 12953264273) (lf 1134999473395925020) (lf 12953264273) (lf 12953264273)) (node (lf 1564735) (lf 130856045133874) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 104466221613112) (lf 1876131) (lf 1876131)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 918841536031588368) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 837769590141796380) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028272) (lf 6493884492663606050824) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876165) (lf 1062963873886077008) (lf 1876165) (lf 1876165))) (node (node (lf 110510650499207) (lf 1135014320561684532) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 8264952087519248678956) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 846767998806310924) (lf 13758980235) (lf 13758980235)) (lf 16980533429)) (node (node (lf 13892706443) (lf 918813493921284112) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766697) (lf 8265069186607118663734) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448841) (lf 1062930883168108564) (lf 5436448841) (lf 5436448841)) (lf 3522833)) (node (node (lf 10268893319) (lf 7822194189957278826520) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 116011094409236) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 93465468141610) (lf 1810587) (lf 1810587)) (lf 3457357))) (node (node (node (lf 872488965) (lf 927848735823216664) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 918839882200645660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 6493992579054663139336) (lf 1663171) (lf 1663171)) (lf 15906726059)) (node (node (lf 7379454317793767399558) (lf 927848738104918074) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125901) (lf 9298059827641410191404) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 846774595876175884) (lf 114912724082829) (lf 114912724082829)) (lf 1007675)) (node (node (lf 10035389090457605734408) (lf 9297969740255699828752) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 9298167921729048674362) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085556881) (lf 765702100364902436) (lf 123709085556881) (lf 123709085556881)) (lf 3162407)) (node (node (lf 10268893321) (lf 8264979098121896673304) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559979) (lf 116011094556710) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369933) (lf 103365904629808) (lf 8389369933) (lf 8389369933)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 105564055535644) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 1008922871206674460) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 7674647250169005228040) (lf 1630279) (lf 1630279)) (lf 139104127639725)) (node (node (lf 42332338626571) (lf 1008913531800387648) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288686631) (lf 7379562419573154644020) (lf 3288686631) (lf 3288686631)) (node (lf 8707800064226900869260) (lf 8707800028486463782924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2072765)) (node (node (lf 14027202705) (lf 7822320286348798918672) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 9298113886230101524552) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 936852087592583204) (lf 14832804037) (lf 14832804037)) (lf 3424565)) (node (node (lf 1269911) (lf 9298086838244058185752) (lf 1269911) (lf 1269911)) (node (lf 106115557187757) (lf 116010288349232) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843409) (lf 1071971072335282224) (lf 1843409) (lf 1843409)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 864785697394393132) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 7084387486198430908456) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1071986462813945864) (lf 57729796874249) (lf 57729796874249)) (lf 16040902862)) (node (node (lf 112711552868493) (lf 6715299469142098378768) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 9298167918430513791028) (lf 4362477613) (lf 4362477613)) (node (lf 1071971074416656582) (lf 7674701296663068655630) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3293443)) (node (node (lf 46732801187861) (lf 918817891967795224) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680295) (lf 950340894765252622) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 936839987327336486) (lf 5973385289) (lf 5973385289)) (lf 3440961)) (node (node (lf 352291) (lf 864785690750451740) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 14160822328) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 15973449784) (lf 1892515) (lf 1892515)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 89620398440472) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 927841584031383580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575613) (lf 7674476113383164837896) (lf 12953575613) (lf 12953575613)) (node (lf 16040911047) (lf 130857722937452) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 878307492667850806) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 765688906225369100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1876181)) (node (node (lf 9346855575561) (lf 1134986279256293392) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318323159184) (lf 9298167919530025418806) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436448785) (lf 936852086518841364) (lf 5436448785) (lf 5436448785)) (lf 3375389)) (node (node (lf 1237127) (lf 7379508360984463310872) (lf 1237127) (lf 1237127)) (node (lf 31339638497305) (lf 950350791846445092) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 936852087995236394) (lf 2056395) (lf 2056395)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 1134996726496591896) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 1135012667535654940) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 6494001586253917896712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846250155)) (node (node (lf 9597722763) (lf 1008913531397734458) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 8265096202707324796972) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 882782497342423052) (lf 121510062301381) (lf 121510062301381)) (lf 16846315707)) (node (node (lf 114908697059469) (lf 8264961079325340647440) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213615283) (lf 8265042170506912530496) (lf 133603213615283) (lf 133603213615283)) (node (lf 1008921229187940496) (lf 792723698129174564) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244331)) (node (node (lf 1946378251) (lf 7600923333064909127704) (lf 1946378251) (lf 1946378251)) (node (lf 105015911276699) (lf 1062965521677123622) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 1062946276330897456) (lf 15101305037) (lf 15101305037)) (lf 3440993))) (node (node (node (lf 1105927) (lf 113262784528412) (lf 1105927) (lf 1105927)) (node (lf 57728186064937) (lf 6715389554328785485864) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 1062924286098341896) (lf 15503794375) (lf 15503794375)) (lf 130307497500845)) (node (node (lf 42334217707533) (lf 1135019269370642508) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288653839) (lf 8265006135112823734324) (lf 3288653839) (lf 3288653839)) (node (lf 1695823) (lf 1071946880797409294) (lf 1695823) (lf 1695823)) (lf 25636585590)) (node (node (lf 10403094675) (lf 8265069165716397735952) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9298167931624653324364) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 7674701308757696561188) (lf 729159) (lf 729159)) (lf 3506487)) (node (node (lf 1564815) (lf 774711497837576220) (lf 1564815) (lf 1564815)) (node (lf 106115557138605) (lf 950373882396278832) (lf 106115557138605) (lf 106115557138605)) (node (lf 942187) (lf 1062947375842525234) (lf 942187) (lf 942187)) (lf 3457393))) (node (node (node (lf 40133852209157) (lf 1008913530458210348) (lf 40133852209157) (lf 40133852209157)) (node (lf 7181131819) (lf 7600923341861002149928) (lf 7181131819) (lf 7181131819)) (node (lf 110514274869385) (lf 7674485122781442850828) (lf 110514274869385) (lf 110514274869385)) (lf 7315529777)) (node (node (lf 918828891648401546) (lf 7526956208386795044880) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670225) (lf 9297996782744185028662) (lf 3288670225) (lf 3288670225)) (node (lf 1071970524325265550) (lf 1071986463216599054) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3178761)) (node (node (lf 117110136316053) (lf 1134990677302804504) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 950357387439915022) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 130854501531686) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 1400995) (lf 954857684640038940) (lf 1400995) (lf 1400995)) (node (lf 516155) (lf 116011631607876) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 130855843004472) (lf 1990851) (lf 1990851)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 810731500307120152) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 864793387331960860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 846754804398145544) (lf 1581247) (lf 1581247)) (node (lf 7047258185) (lf 1071986467645784144) (lf 7047258185) (lf 7047258185))) (node (node (lf 92919001391241) (lf 954863182198366262) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 1071950179198124044) (lf 59928820162573) (lf 59928820162573)) (lf 1135040162306883764)) (node (node (lf 44531361898505) (lf 8264898028930557345808) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1071971070456234004) (lf 6510223377) (lf 6510223377)) (lf 3490077)) (node (node (lf 31337759301641) (lf 9297969744653746339864) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511025036863824265240) (lf 116011094540324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810525) (lf 7674701312056231444522) (lf 1810525) (lf 1810525)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 100059182293020) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1135017065582231580) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713432342661) (lf 765686707202113544) (lf 112713432342661) (lf 112713432342661)) (lf 8389501035)) (node (node (lf 10403045515) (lf 900825483422752832) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 7084369478396991160372) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 882808890453426188) (lf 121510062301325) (lf 121510062301325)) (lf 1711436586065690716)) (node (node (lf 114910844559503) (lf 9297996761853464100880) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273753084066) (lf 8265060184905422045248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728707) (lf 792723701350400036) (lf 1728707) (lf 1728707)) (lf 3408175)) (node (node (lf 1532059) (lf 7600959361861928157208) (lf 1532059) (lf 1532059)) (node (lf 138001260109995) (lf 116009885696042) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471756) (lf 936852088397889584) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 123158389325852) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 8264916056523206393896) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 1062952875280138248) (lf 15503777927) (lf 15503777927)) (lf 1067481769849749676)) (node (node (lf 81000833945388945089052676) (lf 1008922875703066708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228210703) (lf 9298059832039456702516) (lf 4228210703) (lf 4228210703)) (node (lf 1504246261309030414) (lf 846773496498749454) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 210014909153342)) (node (node (lf 7748434236364146507923) (lf 9298167898639304491024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058213) (lf 950356287525617672) (lf 12685058213) (lf 12685058213)) (node (lf 581655) (lf 846770199574429734) (lf 581655) (lf 581655)) (lf 3277113)) (node (node (lf 1843353) (lf 864783491727163420) (lf 1843353) (lf 1843353)) (node (lf 1135012671898730676) (lf 116011094655026) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892581) (lf 1062952878098710578) (lf 1892581) (lf 1892581)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 837768497676632116) (lf 40134926082057) (lf 40134926082057)) (node (lf 837764100167843978) (lf 8265042157312772997160) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514207752328) (lf 6272631652368769122316) (lf 110514207752328) (lf 110514207752328)) (lf 202317119488048)) (node (node (lf 1140973579) (lf 9297843639466133225488) (lf 1140973579) (lf 1140973579)) (node (lf 401425) (lf 7822284278442500816950) (lf 401425) (lf 401425)) (node (lf 44535523155985) (lf 846770198366470164) (lf 44535523155985) (lf 44535523155985)) (lf 3178765)) (node (node (lf 954862087049461892) (lf 7822176175558769311768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104465887019158) (lf 116008007041038) (lf 104465887019158) (lf 104465887019158)) (node (lf 680011) (lf 1071986464827211814) (lf 680011) (lf 680011)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 837768490630152220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 15973638332) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 936853188714823742) (lf 7047258181) (lf 7047258181)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 878304191582781456) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 954862082686615580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047669808) (lf 15973638248) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1941733) (lf 107764756840516) (lf 1941733) (lf 1941733))) (node (node (lf 79791760605869320014209030) (lf 954870335466537012) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 6862999537914772619308) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 8707601870102859120652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2072819)) (node (node (lf 9731956871) (lf 837748699420655632) (lf 9731956871) (lf 9731956871)) (node (lf 4362477609) (lf 7822338321638029361206) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412305) (lf 846774596413046804) (lf 53331750412305) (lf 53331750412305)) (lf 3375377)) (node (node (lf 3691192343) (lf 6862963498122637312024) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813353) (lf 950352989795991572) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 846774597889441834) (lf 1810643) (lf 1810643)) (lf 3490121))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 819747502366670982) (lf 1008908577555300380) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 565315) (lf 7231790284410349322248) (lf 565315) (lf 565315)) (lf 16040960235)) (node (node (lf 7379382255801213173892) (lf 878307492936286266) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 8707655913298387664908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1024123)) (node (node (lf 44533509398537) (lf 6862999522521609830416) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 7822347331036307374138) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 7674593222366639472676) (lf 114912858284177) (lf 114912858284177)) (lf 3260709)) (node (node (lf 84628054252196339615170568) (lf 7084387477402337886232) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11585104751532957843482) (lf 950352991003951142) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 846774598292095024) (lf 6241820749) (lf 6241820749)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 102265520603164) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 954876376337989660) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 7674638242969750470664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005)) (node (node (lf 7453250302387237781643) (lf 954868685058244672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 7822257255745224917044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 7674701295563557027852) (lf 130306960629901) (lf 130306960629901)) (lf 16980599021)) (node (node (lf 11879456905) (lf 8265006115321614434320) (lf 11879456905) (lf 11879456905)) (node (lf 31339638579237) (lf 8265096213702441074752) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 90166933258276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3227955)) (node (node (lf 1279072873654468628) (lf 8265060162915189489688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9224218816401005428890) (lf 116009886089258) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556802128) (lf 7674701315354766327856) (lf 193520556802128) (lf 193520556802128)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 11208351879) (lf 11208351879)) (node (lf 92919873962120) (lf 7822239234749645635624) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729796874309) (lf 8707800026287440527368) (lf 57729796874309) (lf 57729796874309)) (lf 16040935654)) (node (node (lf 112709673787531) (lf 6198790635077291409424) (lf 112709673787531) (lf 112709673787531)) (node (lf 1360121175547887630) (lf 9298086853637220974644) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 113813078204559) (lf 130851413622798) (lf 113813078204559) (lf 113813078204559)) (lf 3195139)) (node (node (lf 29139004497941) (lf 837753097467166744) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930803) (lf 950352989259120652) (lf 34638441930803) (lf 34638441930803)) (node (lf 1630359) (lf 792724800862027814) (lf 1630359) (lf 1630359)) (lf 3350935)) (node (node (lf 123158188458128) (lf 810742494416699420) (lf 123158188458128) (lf 123158188458128)) (node (lf 4362592315) (lf 14161510456) (lf 4362592315) (lf 4362592315)) (node (lf 1925351) (lf 114361826410552) (lf 1925351) (lf 1925351)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 864791188308672540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047669808) (lf 630578718380752904) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876133) (lf 130855843889232) (lf 1876133) (lf 1876133))) (node (node (lf 92919001325703) (lf 837769597188259894) (lf 92919001325703) (lf 92919001325703)) (node (lf 24741897609229) (lf 9297969755648862617644) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 8707610877302113878028) (lf 15772278987) (lf 15772278987)) (lf 2072805)) (node (node (lf 13892706439) (lf 927820693310242832) (lf 13892706439) (lf 13892706439)) (node (lf 97318390276241) (lf 9298086854736732602422) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535388905489) (lf 130851816275988) (lf 44535388905489) (lf 44535388905489)) (lf 3375385)) (node (node (lf 12282175639) (lf 8264916047727113371672) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 950363984912433172) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1062942977796014122) (lf 1728715) (lf 1728715)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 927847081589604380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 846766899026231304) (lf 1613893) (lf 1613893)) (lf 16846282987)) (node (node (lf 7379454317793767399556) (lf 954865381221548067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915728511141) (lf 8265060173910305767468) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 8707664920497642422284) (lf 130305886871749) (lf 130305886871749)) (lf 16980599027)) (node (node (lf 79724190736521) (lf 6863008529720864587792) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 7527172407557188288576) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085524113) (lf 846770199440212004) (lf 123709085524113) (lf 123709085524113)) (lf 3211559)) (node (node (lf 10268876937) (lf 9297996766251510611992) (lf 10268876937) (lf 10268876937)) (node (lf 103916399648939) (lf 950363986120392742) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241755165) (lf 855780690384846896) (lf 6241755165) (lf 6241755165)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 1135023662652096540) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 103363220275208) (lf 5302198343) (lf 5302198343)) (lf 130307900154029)) (node (node (lf 15944059559941) (lf 1135012670153392192) (lf 15944059559941) (lf 15944059559941)) (node (lf 4228259883) (lf 7527136372163099492404) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898132620) (lf 1071971069919363084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980484317)) (node (node (lf 7674638247921714299016) (lf 7600977371862391160848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1387139475112755220) (lf 8265069198701746569292) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295802005) (lf 103365099716644) (lf 14295802005) (lf 14295802005)) (lf 3359031)) (node (node (lf 1269903) (lf 8265096191712208519192) (lf 1269903) (lf 1269903)) (node (lf 103916399665325) (lf 116011094638640) (lf 103916399665325) (lf 103916399665325)) (node (lf 876645) (lf 130853695717424) (lf 876645) (lf 876645)) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 864785690951942188) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959791659) (lf 8264979106917989695528) (lf 3959791659) (lf 3959791659)) (node (lf 99135164195684672269221896) (lf 6493893502061884063756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 131407344877774)) (node (node (lf 112711552835717) (lf 6862873421732043227152) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 7084387493895012302902) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 936826794798612494) (lf 936862535504150670) (lf 936862535504150670)) (lf 3326211)) (node (node (lf 99516071190675) (lf 927825091356753944) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 950349690858405902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 91266444886054) (lf 5973385241) (lf 5973385241)) (lf 3473729)) (node (node (lf 417827) (lf 900814488306286620) (lf 417827) (lf 417827)) (node (lf 532543) (lf 129756532932664) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1062957271447273528) (lf 1990891) (lf 1990891)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 107212584484888) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 954863182198259740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575613) (lf 8707493781512778776584) (lf 12953575613) (lf 12953575613)) (node (lf 16040911015) (lf 936853183077679166) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 918841538581725238) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 9297978762848117375020) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 846770197829599244) (lf 1679437) (lf 1679437)) (lf 1876149)) (node (node (lf 26939175854093) (lf 7084306408210998558736) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995944592) (lf 7379562422871689527354) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223433) (lf 103364025974804) (lf 6510223433) (lf 6510223433)) (lf 3391773)) (node (node (lf 1499287) (lf 7527082313574408159256) (lf 1499287) (lf 1499287)) (node (lf 35737953443865) (lf 950352990869733412) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 103365502369834) (lf 1663131) (lf 1663131)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 1135014318682636312) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 927851479636181020) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 747672308692598792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772246187)) (node (node (lf 10403029131) (lf 1135014320964337722) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 9298113870836938735660) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 76972793724940) (lf 130306155323589) (lf 130306155323589)) (lf 16846250171)) (node (node (lf 9731956873) (lf 9297978747454954586128) (lf 9731956873) (lf 9731956873)) (node (lf 102816619585683) (lf 9298059838636526469184) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 846773497975144484) (lf 696403) (lf 696403)) (lf 3260715)) (node (node (lf 3959660571) (lf 7822284261949826400280) (lf 3959660571) (lf 3959660571)) (node (lf 105015911211163) (lf 130856045035558) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 130853695324208) (lf 14832804045) (lf 14832804045)) (lf 3473761))) (node (node (node (lf 1006706695) (lf 116559171977244) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 6862963506918730334248) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 882808890184990728) (lf 13490512007) (lf 13490512007)) (lf 139104127393965)) (node (node (lf 24740957888517) (lf 954876383787122766) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228259855) (lf 9298023803242437673012) (lf 4228259855) (lf 4228259855)) (node (lf 1504246261309063238) (lf 1071947980309053454) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 210014909153342)) (node (node (lf 12013707411) (lf 9298086833846011674640) (lf 12013707411) (lf 12013707411)) (node (lf 12148170917) (lf 9298113889528636407886) (lf 12148170917) (lf 12148170917)) (node (lf 974937) (lf 936838889426518052) (lf 974937) (lf 974937)) (lf 3522871)) (node (node (lf 104463940632718) (lf 810740295393411100) (lf 104463940632718) (lf 104463940632718)) (node (lf 139100905971885) (lf 116010288742448) (lf 139100905971885) (lf 139100905971885)) (node (lf 876611) (lf 855787295239290930) (lf 876611) (lf 876611)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 1135001675037114412) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 8265006128515753967656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 1071934786035105804) (lf 114912455598217) (lf 114912455598217)) (lf 7047094321)) (node (node (lf 918828891447050372) (lf 7600743184681767469072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 401449) (lf 7379562420672666271798) (lf 401449) (lf 401449)) (node (lf 1712209) (lf 846766899831537684) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 810731505810817156) (lf 6346436649659320827928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841239) (lf 116008006647822) (lf 105015642841239) (lf 105015642841239)) (node (lf 761931) (lf 936839988938145830) (lf 761931) (lf 761931)) (lf 3178821)) (node (node (lf 1466531) (lf 1008900880973791260) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 116012436914256) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 129749620686904) (lf 1990819) (lf 1990819)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 878300893584719896) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 900822184887795740) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559217) (lf 7010402333927667777544) (lf 12953559217) (lf 12953559217)) (node (lf 7047028777) (lf 130857722282088) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187435657) (lf 954870335600754742) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511147) (lf 9297996777246626889772) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 792710503989641228) (lf 59928551661581) (lf 59928551661581)) (lf 974963)) (node (node (lf 44533509398543) (lf 6641602564839673528336) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 8265006138411358617658) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858317001) (lf 130851816669204) (lf 114912858317001) (lf 114912858317001)) (lf 3522845)) (node (node (lf 31337759285257) (lf 7084369463003828371480) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710483300376) (lf 950363985986175012) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510321749) (lf 1071961176327831594) (lf 6510321749) (lf 6510321749)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 100066497314844) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 927853678659469340) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 846770197561163784) (lf 117111478853765) (lf 117111478853765)) (lf 8389501029)) (node (node (lf 11476787339) (lf 900827140743299136) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 7822239241346715402292) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 936852085981970444) (lf 130306155323533) (lf 130306155323533)) (lf 208915598884956)) (node (node (lf 9731940489) (lf 7379562399781945344016) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 9298077853035035983936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 8707655926492527198244) (lf 1990867) (lf 1990867)) (lf 3457327)) (node (node (lf 12550627475) (lf 7822320290746845429784) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 116011094589482) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 103365905023024) (lf 1843297) (lf 1843297)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 138549404860444) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 9297933724652820332584) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 130854501285896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135037413930401964)) (node (node (lf 81000834017446539126980612) (lf 1008922877850550356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228177935) (lf 7822338320538517733428) (lf 4228177935) (lf 4228177935)) (node (lf 1504245711217672206) (lf 7674638246268285353998) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 2072801)) (node (node (lf 1220629) (lf 756688302966538264) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 116007603994632) (lf 12685058197) (lf 12685058197)) (node (lf 974871) (lf 792724797640802342) (lf 974871) (lf 974871)) (lf 3359035)) (node (node (lf 1581201) (lf 927833887449874460) (lf 1581201) (lf 1581201)) (node (lf 1135012671898730668) (lf 950367285460631602) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1925349) (lf 130854501630002) (lf 1925349) (lf 1925349)) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 837768491234181172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 8265060171711282511912) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114362699792520) (lf 6493992581253686394892) (lf 114362699792520) (lf 114362699792520)) (lf 13651140118578511626290)) (node (node (lf 1140973575) (lf 756683904920027152) (lf 1140973575) (lf 1140973575)) (node (lf 35737416605713) (lf 8265006136212335362102) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 846773496901402644) (lf 53331750412361) (lf 53331750412361)) (lf 3195149)) (node (node (lf 954862087250813060) (lf 8264898033328603856920) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 100617260679318) (lf 1062965520066510862) (lf 100617260679318) (lf 100617260679318)) (node (lf 1007691) (lf 792726996664057898) (lf 1007691) (lf 1007691)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 864790088797028380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 950373883335802942) (lf 12819325111) (lf 12819325111)) (node (lf 7047258149) (lf 104466221957182) (lf 7047258149) (lf 7047258149)) (lf 878285499884830736))))))
set_option maxRecDepth 524288 in
private def p28859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c2cd4c218b120b7414f83131cd2099a210c2dd03ee0a7c2108ec3188231642098e6b18720b6c6108133062d39ae16e842118b2104c734c3750801108616e80f98756316207ac0f5001e03e216ec42505b90e7e5448a850716294a16ec39f1882318414f82dd1d050e7e735839e87b7185c3198e69045d0e7e62c8c611d0e0a7c1cf8353150e0f9c2108a88873f0a7c0fb839f18ce0d4c1ed4edd8c5a09fa76dcc510b1230c41278c6487b7108436883da873f16246188291053631047618c14873b0e7c1f5839c9d0f31442c48c31069a30a43adc1f71d0d0a7e14f8c390eb631a476cc6170ccd0a7e14f8edb18813b3603285689d0f055c1ac8e768eb71d6c60a82b518b11d6e3ad8ecd18cd1d6e14f8c410166162461880370192188c2f3828703ee07a431d860305921d6c1d083ab04ee318439a87dd0e4a07f416e82d9046230847538c388eb70a1c14f8c410b12032431d82c91d0e30c430180b3006e188c2f785e718a207dc0f4834106860d141b282010e421c8c3f087e30e661d6c13b8ed918c20b7416c83e7184230e4753823107353b661ba8c3905b63b62743c5891862180c05980370c4631440f4815718520d341008721083e1f84399827707421b341ee832f1d0e30e476dc2d905b6318476cc1d518410a7e14f8c589daf01b41154ed5817e0a02769c427093e10da768c6d107c51df63d7877c9d9f1624618828f1d313b3615b8c589d9717743334ec988aa11fa763c23918713b1630986209d8702e413e4ec18986166a75fc4610c413af622b80289d7702cc0714e8783ee179c2f7822f00320d0a72fcc4703ee30e416a8e5f05a630846348c61017e3a1a75cc0b1022e036a751c0510a9e05f273fc6190ad1391e0288e468e93189c32d45899cfe16246238c690c2e319433987490ccd3a6e0e081bf005139fe73f85891cbd1bfe3f186fe9d1b17bc3334e7f98a216246238e7f080a318462c83ad1d1a07c413f863318d139fe7468e7f0b12311c0f88e9b18c23a8c61c8eb9002e02e405f8c15029e308408b892118d218cc30b827f07f208ba75ccc651d1a162462381f10ce6399c6334eb780ce0a042f3822e9d6706fc1e14ea38b123a8c10c82688dcf1b9c0054e9f8c16196a73fc589188e07c41438e9f0bbe182c6338299051a305473f8c409d3f31641438589188e07c474f8c6705323aca75ac6350b353a7e14381f11d3e3ace60a804b06ba085a225c429098a112a74fc2870b12311c0f8828b188218b41ae8e9f05013ac626084af0b351d163f087449d5f165426747cb8bb61f2c3f087be9d5b10046304eab8852112a754c06d0ad13a8e0f8860f1d4631641ae82a504213a9e033822a9d4b31a461080bf0cd93a8e6208589188e397c1688ea300ce3082751c58903e2397c115861718d13a86366869c8f8b13ac2b4472d8fc21cb239cc1f100a6184410a46f18e72176c37887c49d3f0a1c2c48c4703e2003c05c8217182a182c14c8c669d3b10ac03484eb0c2a117a74dc589188e07c416b8c69184218cc05f8e8d05013a667358c409517311c5458c589d2f196474ac6290c56166a749c6270ccd08962fc8029044a00a4748c19907013a361528c589cf7007c13c8340989b07c43078683042e004419f4a8b87560b3c63047498c4e319a2c4c1f11cf631442c48c290e920d141a48e8d189a316412d860f1872085c0088e7707562a2a73ec25b03e23a3c10985dd0bbe39f2747c00d001e08ac2f382809d1b39ec740c1f10c1e08423a4c74904b639ec0f8860f04220d7462c4e678c5a0a02545ca8b18c1318e0a8832495170b647338c408e9339ec61c8a8b18c63a0462046eb8dd61d22740c1f118c2399e16f8e6698c72a2c63082d918712a2e7408c5918ce183c73d81f106ba085c007804b00a6305463184cd093e2a2c1498c41075a09f2740c60f1cf61b24740433b83e20d4419d4e8b8852014c30884469d1310a4029861108913a1e1d9866c9d0b1f843994e83984204e418b4e818cb6189c6344e7f81720a0273ec22b1cd3005c14045898b120d6c62c4589809e39ec269c1f11cd113362698589099939ee1578c589cf3123426747038f5e1c0a3bdc7010fba1dea73bc683068139d60f880530c22084a739c419062d39c63ee87249cdf180c01d82009cdb18dc06282829cd70ebc62c4e698c1e085a3bbc6fd0eee038c0b684369ccf308463480bf0cc718cc140433b87560cec19e80110bc2085a32fc65f0bbe198a732c0c50b35398e05f862d05093986313866e9cbf30e462382cd1881397629d8568986708fc1198c329cb7148472cc48909dd395e05c82a101e1395631986689ca718d41404e519ca219dc33a8df69ca336cc3388db49c9f18c43324e4d8d6e1ad42fc4e4b8ca6075c0dd80289c93115422b822e9c8f10a42a7860d089518c6318862f0b3539163d98e438fd21e6a720c1bb018d38fe3ce87df0e3138f62d281c50b8638ee38b8e398fd21eca71bc48509451bce37987949c6b05d40d84e3388a6122428f84ee89e7149422984f29c63114c29284ee9c5f30d46218243189119b631982848cd719b42f3866a878306dc1d243bf878216641df4653832206e40eb46518c9619442fc464d8c9a194c2fc4e2d8ad6167c2e24e2b8a3a38a62b985c89c4f15cc2e04e25816e02ec2cd4e2382ae0cfa710c1e903f9) (q (ReplayFast.packedGroup 6 0xa236ec7e707ca0ffc54886a30dba32267a0892098431fec77285c68f2b359c12c8e2e8dbb0e3c0ec898885d32aa40de86b305d20f1436e8f7b017e065c43682810bce3a9c1c046dd8fce2aa4548875513121a8c1fb821b0db91d5654886b3037a0f14436818b03ae076405f8eb706df0fdc49087e70622086c17a8d6285d31f9c0de86b307ca0ffc54886a304361b744c4836f0b760764490831105ea1d54552850702020ba23aac489179a166a3a9c067044d1b760c3857306e61d3c3f9870f034a059c3498a8886df2a8c3f383ff1522086c436818b03b2248418880f505ea034c6448b6918410ba636e836f06e60c742ae83c709ba09b43cb82e90e871dd43a146dd8eaa1d4c3dd87df0f2a1fdc26d857f0db93e2617984109f0f086c1b94f8585e6103a7c1c2e71f031fe439fc7d70e7d3dfe0b481c69efb3bf43b54f7b832e3de60de81d69eef1ab41fa86d69eeb06dc7a54f738ace0df27b8c4890b353d562d186a71ea93dbe38e87bb0fd93db62c5858d07853dae741840c9ed30be420847518ea23d9e3f487609ecb14dc21885449ec71fcc3a747a58fe61e942b04f619e2a103a7afc7750ee53d763fc87938fae1e4a7adc07903513d661f5840a9eaf05a40d24f558dae3c3c2e24f53863e0f022e0c5710a2e17027a8c10b1c653d3e29f859a9e9b38940144f4b82ce071a3e0c75d0bb61f343e04f4980f2068a7a3c6a31e5d39ae73587f09e8b15c428c85c29e871fcc3f88f169e8314742e38f3f9e421ec279ec5a51e113cee3568f369e731ee43dd87d90cf93cde1f48f329e6b3c24799c7b11e631fcc3f886d89e5f0fdc36b4f2d8fbe1d4a795c5a50ae63c24794c1a51e4f1ed4389c7df0e253c961f78ee09e0b0fb47828f169d073a0c3f84f238ed23c863f987f10db53b862d28ee09e3f13943344f1d9bce0d346a64f1b8a4612242654eed89061342774c6410d853b963dd87b89dc315cc765cf1b0b893a960db81c698833a1c3884a5f87ce296252ec3e50819296e0ca80af88ae15a2056c0ad001a02ba52cc30b0819295e2ac85c494ab1a2c34b85f894a705a429b8eca93ab1aa435f4977865a0f0a431c38906e11f9e7728a570d5a2754431897714aa1f9c52c8a5314be1b8c52e86bf1c723c22529c9d514aa218c4bb8ee514ae06dc5294a558b5616c452d869114bd1f9e4ea886312ee3b9452b81b70fce297c529c6910d26296c529853702da15bc76547e793aa218c4bb8ee514ae0fa40db8e730fce1fb43f487bb0ed61c7420581c7072605a4529869914b5218e4ea8ee514ae3a9452981db14b20fa44318a5b0a6e16ac0b68eed14ba1b7c52f8e731dc21fb42ab87bb0f421522431cee514ae0fa435688630a761a4452f85b11ce63c0c3f28a550fe6063c3af83c1063a31041bf4ea59dca295c4ea86ad0d261a6452f8a5b0b523ba452c86e31d4a2972774c69914b614dc7728a570d26297c2d48697036e1ab4774886307d239cc77087e50fda155c0c587f30f761d7c3d083a50a920c740af81b106c601141094ed78ade14dc76b47578eea1d5a78dc40b1e2b1ee43dd87709e27167c78a4f0f8f623c2e3f987f09dcb3c2c52d85371e1e29640f181db14ba25dc4ea859f0ad605a47724f0f9e16296c29b8f0f14ba07744bb89d50ade16ac0b485490f421eec3f68e730dbe297a787cf0b14b638b43d887f30fe23c4c529869314be1a9c7878f1714aa065c78cc32d06f93c5e35183ed0dad3c560b58ee69e272754788c16d1dd93c3e1f283ff0dae1a8c52a4f0b8d22297c7878a5d0b461a9c7854f0f8d22297c34c8a5313aa1b8c52c85b11ce61f9c3f4876b1e1a07744bb4f0d87260fbc2054ee99dd2296c3488a5f0d3227541f185b10d4e1b8c52e8f0b8d7e1f9c3f487b30fea17142ab86d49e1315cc2e24f078dae3c163f887f30ed2102a779c5a31ce63b843f385571de53c0e35183ed1dc13c0617d840c9dff114c23f4efd8fd21f9a77dc7eb1de2152277ac7b31c593ba67748ef50dc6297277cc7a10f761fb435f4ef59dd227542d585370ad63bd42a4816d14a61a4c1e58a5f14ae1aa47524ef79c7238b277ac56b13aa16ac3cdc79b1de71fa43d985c49de31f7c3ce4ee994b227547788a5507da3ba2778ceeb07fe065c36683e31ddf0d4c1be4eed8b563b9e29b8ee69dd70f7c34983d89dd316ac29b86a31dc2297c3498a530dbe05b452e8ee78ad63b962a48ee39c8a38b2770c6a71ce61b5c76fc7e71db71fa43fa4ed78a920694767c79b0fd21c42765c5491d871e743ef8719038d3a962b586bf0b8a38e671c87e68d0f1a1c34785f89d3338ec0e34e878fd21c5a741c7f30ed139ce35386be9cd71fcc38a44938382124c2cd41fd807e07f2734c5b70872154272fc0b90cc5319e3198666988315a430c8ed6984339fc1144a8b8bde17cc0ad83408e6717cc2f3806104551c9605c80f0853f1d1439040f981f2397c07c81f70b120a7c630837518d2185c1358228884318b405c82ad05050a7e07c8c47053e0b3c620429f853e03e462381f705ae3a9214fc29f1d310b761b2839a853f2a2c07cc2dd053e03e4743429f8b1230c42108c15006e3b6c16e829f03d230841d083b31d9e31040fd80b30e421c943f087dd0e661c0413b86230c4a319c6348e69092e037c0898e729cd33b2c32e4c2198b20b742098c209873) (ReplayFast.packedGroup 6 0x1eec3c445618f761582385c7bb0e151c763dd871c8f0f1eec3c346e98fba1ba2373c7e30dcd1de63f187788e471f8c391478b8fae1e32384c7d70e111d363ef874c8cff1fa433f47678fd21e2a377c7f30ddd1d7e3f9875e8e771fcc39d44878ece121a3d4c7670f911dfe3b3877e8df31ebc37c475d8f9a1d722edc7e10bb51c163f087048cff1f6c33f45db8f7e176a3d3c7c30bb516163d685848f131eac2c246ef8f5216122b0c7a70ac1121e3c4848680171bbc00546e98dd2002a7dfc613043b07ac10e4ed583ea3b52753c1f31d4d397e0fa8e5e9cc707d47314e7783ee39da626c357189939260f98e489f7b185c72a4e5383ea394a336c1f50cd9085e0f88216842b07c410a44438852110a224c429089105762a0815c842307c4108421383e2084a107c1f1041d08b60f9822c845f07cc117427d83ea09f2115c1f3045508a60f98228844f07cc11345518a76154224ac42d092911162148444888f10a4223445f8856117a142c1f5050909fe0fa827e850707d4141428183ea0a02618c58918610d060fb8340868707dc1a1433f83ee0cfa19ec1f70679388e0fb8e229ef70ffc7bd442183ea1082736c1f51cd939f614e8e7c9f7710f426540ab808e02aa7dcc0c902593ede22a8568979b114c293847e8e1b14145e6870c9f6b2a8c5528641090a1282793c57303523c9c7134fb38912133a7d8c04101493b5e22985688fa70fdc7aa479d80e210bc23d42e98fce0ba45558aa70fa62624353856f1df62a240b485370b6215243ce87df0e323e8c54c8ed715223ebe1968fad87fe065c1be4fab890603242674ed7871e061c76b4f9d85d23e743f34fa99f462a647d3c3ff1e313e8e2d88ea48fa707747d147858cfa1f4c3c24fa58fda1e3e3dd878e9df714dc2d88efa87a30f443f64fa385d21b927d0c6a70b621afa7cfc18f03613bee35f816d1df53e76490831b061224845558aa30cbe03d432080d3194d3e5e24485b50a42132254dc5ab02d23a923b9c3e708190ba63b98eed0fce0ba41c886df0d262a32174c7e71dda1dcc1748a9b07d21ab4183840988123cc6798876895371b7c54e47b99d0610223b9ceed05d21f9c3dc83910ee62a6a79bc76908191dce18386ad07d23cdc20685570ee61b5c3ba87fc95371a4c54346af8d621abc2fc47b99dda0ba43f38f97060e10443b887bb0f7238b43488a9a9f371f7c3c24f999e4e06827cbc3e90d5a3cdc2ab8f068e3f1dd438f4f958ae63cda3f8c7f30fe21b5a79bc5a50d5a3cdc2e247478fba1d1a776ceed1ea53e4e3f987f11cd13bb61748a991dda26247c7cf3d1f171ec47c3c7f30fe23e163568e8e9ddb3bb47a9c6df15513bb61748a990d5a16940ec89210a3a171c3d88edb8fe61fc4747c3f50db139a635683f30d461b5a3b0c6a31cce3ddc76d87609ccf1ab41f98f528cf319e426b863b1dd92f360858aa481d703ac01445478a6e151a542c0d3039125de743876a923f113c2384869870e1c1a3e9c7df0fa51e863d885c68f230e2c7c2471782da071a386c5110a2e14145518aa11c662a92376c00b0f5e1bb2331c1f50cc51b760e0848d0b35156629b815f0a910ba636f82e887a31eec3d0439f8eea1c321c3c7f30f210dce35983d112ed0dbe02080f0835707d473341a1835615640d0431187ee3e1a174c2e907a21f9c1b78373151a0c444c183971e490c461e885a5070e06f40c581d703b20e7c1c080670fce247c1828869062208ac1f78bd11cfd0e7e1cf8e68870f1f9c1f283ff073e1b74542437386de1f9c1c88e8f0e2e263c1c383731ef6079c085813905e60fbc3358dc886e71f9c4c78a9507da0dca1c3c3e507fe2a541b9c6a3030e086c1c383731ec61da238bce8f10e61f9c1b78391037a062c7c581d703b2248c18284110ed61fa438b8f8f1f223c1454a8bcd07013e462c18579038d3e3e0b6869115693e2e74787e706de0e441f283ff152a1a8c7918386979b1f9c18882f31d4e2f3473f4e8f9d1e0dba7a0c1a50e261db2747c5a50fce0e44734c7e705e61044717c7690ee21fcc3dd87f10f7217142ab8c8987de1b6a3eac0d309fa04a23aac53b1cd1101e3de8f5f08210e1e17983eb080d0dbe55487e706de0ffc7bd838703ce042c09c813b154a19ac17b85051b990e1e0cb83ff1ef607641c383808ea71f5c3ea4387924221b43f383111d4e0bd43aa436f95520f4454487e715220e1c6448e2f037a062c0eb81d9152221b43a9836e99130f4454487e715220e1c6448e2f9312059c0c38f2a99132a441f286a30b4a076464447559cfe185c5ec42e98eaa0ba252bc1b3038d1d563aa8a570d6606f41e283c303ee3dec19b8e2f032e0e02717c0bf00ce3a3c75385eb0051295e3aa8a57152a0fb47c54a578fce3d043f38f8f1c5e0fb452b4e2f930a0bcc1f78e2e9f1f07643f3831105e60fbc6dc475587ca0ffc3aa8f8a9f1b1da42074f578ade3d5a7c5c7e7152a0bcc351838b1ec33c8c207475587fe1f9c3aa8f4187221a4c1cf4e2f9ec23cf252bc5a50db91d562d283e50fce0bcc20787690ee21fcc3dd87f10f721b6c3a7c5570b891b7635182f30436103c3b487710fe61eec3a787b914ae0dca174c6b30fce2aa42d281bd05d21b741e1875513120e3c1ca8a91065a2a223aac6b3037a0f141e1886d10e2062c0eb80bf0eaa0cdc1c080671d1e))) (q (q (ReplayFast.packedGroup 6 0x3ff63c987b69ff713e42314fc995522a9c4f682e900e6028c2cf856b0b8a1ecc72185591f913fe622985309fef3c2c1c386a70daa156c26e4fc99f9206c27fac06104c53e9e0698fa69fe71e4c3fc86da9fe301342234e238d0a388a1e8c3d10d7915860c386a30ac21fec36a40ab81561fe27f7c4d71eba1b527f6cc3304d5339667285489f93159c7e4847c9fd716a40b585489fbf17340f347a3808e029a039c0730b9a3f7a0e2c7990f463c2c38f86d50b0607127f4c05d014d02be053801902ed019603280ae9fcf1abc2cd4fe585fa19f27eac6a70da93f3e0238041099901ce7ef86df00e53e9e2d78e870ece07142c084a29e5f01240784ed3891617e2544c57f0da926260de843f865a3dec1e183bf0d6e3b52055c79309b501ce7ef80731242262421f80ab154201e428d8fcf0b6a27b4555807313123b4c3538a89154e14ec7ea8989154201cc49080791e5d2a2655586a713122a842ba8073124201e44f68efb15123cbc54881971f4e01cc1ef8bf71a2a294c7d4c043014d3cbe2ba87df830e1a8c0d1870f1e163cba21fc921154614544f68aab12422a8c07a865f01a6190466640ab93da2aac03980ab13123b4c7d48aa7087e1f7c3aa80f10d323f5e00f81769f531a9c2d889890ade3bec5448fd71522065c2a487a30e3e3ea27ebc56f0a6e061c3518fd700e2068c38787110f4a390c2268547085e11e27ebc5371fae11fc3cc844d0f493f565488a531fa910fe04d843f09013f8e02084ca9fc302fc3314fdf80e6079a7eec7b70ea61ef41cf892105fa04b406484cd09d318ec33d44958c6213a424a4fdb820233c27ecc48d09953f5e7e484809fab30cc0534fd381f63f4617e812a9f9f248418b8fcd85fa311a7e5c6070cb53f2621785449f8f122c2cd47e183321f82039c1e100e53916722854480e72aa403980ab0a2e14145508aa5179b02845e64ed382d23b4c553479b8f36151a3cfc78b0f3d3f1626e8f5d0db11e263c487fa9f8706440144fc18d4e1b5a7dacf910d7d3e76320867a8fd71fac35f4f538c1a111a7a5c48909d93bb62ff8e209dbb3adc2e14e918322057273dc617045d39661f281d69c7b1bb43d34dcb8b622752672cecf03451f7610f8e908abb15740d447d780a6184410b455d8e261ed42e444658f621722231c48509ad067674387be80eb169471340738fba27b473d807500e626242b98e270f621ecc3da83871d0e1c4c0ce81a30aba372c231419d931227b47698e7a80e701cc0ce85cd155106764f68e7b033a26242d28e270f662a8c77e84648d8716fc37244658b4a1a447748aaa88c726240c38463152106764f68e7b00e606744c485730b4a389c3da87130f663a1c3d88387027614ac2918aa1154a113c2318a91030e3d2a231cf7b15323dd4361419d9da62622039c98903c22aa42b98e7b00e62624231819d19c9118e4f68e7b00e6262403a8e270f661d9c71e87b70ea61ed43898071034a1f5c550846305d63964232867c88c739ec03889ed00ea262471387b30ece1f5c550807315463b742268463089e2a9408584ef029e120c06484a29dbb39ec4f680751312396671387b31d0e1ec41c38eec8faf1f5c3488aaa9c7b26240cf8ce58d222aac551865f0c8237ca039c9ed1cf601d403889891dba2a842ba807280eb16c42d28f53155501ce3ee89891cf601c476e8aa100ea01cc4f68ed3092e044c437886b1c4e1ec41c38e591f3a06740c381831522372c7bd8ce5153206dc71e80b10e1b1c3406f4f9d9cf63b7455089ed1cb2262471387b50e261ecc74387b1070e3b4c7a5c1a51ddb1b0c1c48f7515222a646e58f7a9cb311342278aa502163962773c3f70db53b7621c84809da7059c3614e7b93da2624553856f0b5639ec4c48aa702d216ac2b78eb78f66390c2a44e7b8b861f72737c581038d372e07d810b09ba2a92386c6e90e0102ae055892113da0ba438684f71f3a146c2848aa1154a10e4631c45308f11c3605581e70b9a27b417487e7131202ac49080771f3a1c3405684390eaa11e4021806301491fa602e806309dd02ae05589ed1dda1f8e2e686e48d871a6454440ab8fce26243618aa100fa27b417487e3026e04fc3f485010a1a145c5528aa31552396c2db848900c602ac26547e98fce1b0c550861f0fd130ce02180470aa1294e0cc87f380c615a23f4c9ed1dda0ba4705869907c51f8e550870d0a2e1f760f08aa88e1b1f743f346c393da3bb455585b113121c3427b852b0a5e2a8c55486411c4e1ecc77e86c28fb721b443886d90daa0f943518e4b032e2a42386c9ed05d23bb455587db027e051c3ef8aa30cbe19040f0870c8fc3064c014470d8fce2aa438682f71b951f7e2db8439099a132c303848b0cb51f6e0f087da8fbb0c4c17b8c468fb727b47768aab0b620ba44c48aa90e1a3cf43d987670faf12045e6842f08723ed23bbc4270eed1f36313865c8f9316ac52943118d460c423e1c59f1dcd1efe2d88f4a83fb18140fe47bb83ea3ada3d7c1f51db91eb63008ed287b707d41ed47ab847a30ca3c6c0211cf507be0f78c628eeb07a4737432983de0ca2193c1ef064d0cae0f7832a864b07bc192427783da09da219c427086510d62138434886f109c21b420183d208022a4c5370a91151629b85448a9714dc2a541ff83d207fa0fdc1e903f51d963ba87648f13) (ReplayFast.packedGroup 6 0x436e030822aa1b3018411350d7822a015c03f50d5a14e1b62869c5711665434636486e4a19f097c03090cd8c2e08aa865c0590439432608980f2a18f193c2fc50c5817e19b226cc5c70b9215dc2aa84d8a18714742e450078ad6401a860c6171d4d1dee20e865281bb00e4219877b01b942fe0188e20a17b18b41518ed49e3f189c30b8f1ea17700dc71050b9810642de3bf86fa86e30e241b850b58a0a136a859c683067d41b6020812f20d942c63138658a15f04347204fe78b763f9a856c5710b9142ae28290a70daa155c2ad85c321533ff426b50a78ff21fec3c98ee509ae15542e14ecb8b4a3b2a852cca11a6e0a6c6e050a384fe0a1405c82ca9be337cc6d886731be14286316860b0552197284fc2a7009603da84ec2850581419e83387b6a0ff16e42dd8eaa986b004c01080f0985730d4125823f04ae30aa61ad07f04a208e461a507fa0fe30b284dcd971a9e0a246df50999a9e330414a8dbe9ad3361c6eb82d91ad1425e6a6828f197d422684b9089192e0a4464150898526422284bccc31aa20a3c6cc5095801e007c0bc5093801a00640bc50919c0236441498cba9dbb15ac76e508f873e1ef2846c0d30259422e6a68cbf052a36f2844c29b1a5d421e025820ea10b1c4474381c2a10738ec0e450818c6609fa83fc2451a45405e80b8f74a0fb0984107507b803e05f22bdc04902f9033e30b80ce8397034449d41c3838615ec0e550798a3a144447a507789b615dc2e1506f8ace06440ca906f09dd41d62d085c2a0e7168428885c2a0e3043c837c10d005141b605a80f2a0d7013c0298550a0d317ac2f88668a0cf1d4c33d487d83ee07d41df887ca0cb15fc26b50638b1616341e250619cfe08ba82fc5330eaa14c222dc65320ba075c725859708b613ba82ec567032a13bc2488028a0b7012402685509c470f1471183bea0b302d408850578f521caa3f8c5050fe1042622d810909dd41563518f54a0a72a942194e9183723a42828c4e50a61413e02080f2a09b13e4825c48509b54126342833e9f8706547e144878a1a121a823c44f09ad411632086c0a087190435486c08f3b11343ce50418bde197277ccef90a911c0673887008c8f191c360503ba076410c8208d80a0870a2414a8c96a0830a3c650503b9a6e40ec697503f85120a5c6cc503d8522370281dc28b190540e602784d2a06f1b6c78785c2a06b167c2a449c18ad615bc2b689c08fe31fc42e141a5830e0692819c4310a8d394e1e18e53077d0ab615681aa9ccf0c34165475784f617e23a8c7570ff90dc60c3831f07e61a8c733875106e140c60c38f56a05f06dc2d881c8a05b14742e35011a02211e2795c1671e5540ae1fa83a4a02b059c80a47f18fe21ec23b1c71d0ec53bd603b81a082ff3a1c77a417b82fe00440bd5029801e029a4c6c98d204f1b8c0054edb8d5a3b6a812c04b01e1408605f8028a003024c01447bb817e1eea4c6c00b0dc22632553c63d1c7926261fe83cb131126368008aa7131a2adc55a901d9e7a1ecc747cefd1f412a9e5539001001640744c789911c5a1ec478587d3130a0ff40cb837d2042261c3548e8ea0430cb480f8982a03b2a9c800800b203a3adc55c83fd032e0df40b49021153a408e7d186a91db73b6c38a5021865a2a3480fc6a71df5407655390011d6e2ae454a81690b562a9c35386a30a92406e3cc90199e161b5275bc5ab02d23adc79e4e9f8c5a3a7a80bce3b1e7940561c481a4a02702e41404f639ec61c3a808c0471d55403e216859aa01b10bc265500b8f7a0e7c095500982021372803c59f0b85400600586e300161b8480089f68fa71a8c3e9500589121342800c9f913ea2a9c4b08e2d0f66390c7f589e70f623c2c00590010d4e0ff40cb837d065a3a3c4f550019c5a1ec478589e91fbb1a9c7a34fd38c6e03141404373837a0dca7e4c04b042d3ed630386270bf11e9e3d3877d0865332621d8478955716042534aa98c8227c2553caa7131a15cc55a4aa78ade15ac4c74aa58efe1caa3c3c7870fd92a8e22f856880e718ec21784d0801701cc0ee800a95430e943b2c7650fdd2a6624684d095233b942e249ed816a03c2490c45309d9002e00588718d221b92437c7b310db3a1c77e8fb490d715fc25347db811e06340d847cb8b2e133a324c60d0891121e227846285d3112430484ce819f019c117409d8f961922005caa71f922a84554856b0a2e167c2e187b31c861564802800b00e627b4174809d1242025c5548fc91542145c5538aa30a6a03d4222843101a63322005c07313da0ba4802809d1242023c04b81ad00e2002c5548fc91542145c553856b0b3e170c3db87530f7a0e7c43688710b76033c2448fd31c96074480084f505fa04b433d80c90c76134422482758bba177c33340cf95523f245508517154e15ac2cf85c30f6a3e6c2998aa5089e11bc2178fdc801727b41748aa91f922a8428b8aa70ad6167c2e187bd073e1ecc74387b11e1601cc437886d10d621c4555900500e206b404e8097011e24843ed8fd31c960f9417e812b025a03f407f80cf04ea034c0058a9884eb0f947bd8a9102c71a8c7e0400b8ebe14dc35481b71f460e9c377816304ea121c00547db95522aac7e48aa10a2e2a9c2b5859f0b861ec478586a71fee03ec3ed500580e6400e0c581b0a003158c22c859b0d621a1a7ffc6111d55)) (q (ReplayFast.packedGroup 6 0xe4c1c48b009e533ca42e4522d8a0a171a915c60f0d3948a63539227870a3c128bdc2c722f60b0253dc2991905246e48d807914f548960278216a44718b432d52218c0e1a7285ac5812169487e216842909a112a619c84a899bf1a9c3604c7598ea048466f521d8a8214fc19f521b8716103a90cc6db0ab6419290bc6a70db1485622c84eea42718c43334311871e0c428f2c51723c9483e03b920ea423114c28f847ea41f0e3c0d4520d8ae626f28d1c4f923453c5678a85c8a41714145725209891a031a807c53d201d481e0d78268a1f7032487d5205927e141c59852038a2e147449f52018a3213fc4a1415d866e05728aac1f722a947fe4a4869b128947f624484f0a3f7153c26651f99c721b028fbc59f0a8947d635491f38c861b028f8c4410aa1157628c80790ab947be3ad8754a3db109413551eb85fa3e728f4c303227d13a6244851f09d2133a8f3c4890a3e24827a7c079025535de2fc8e4d1e9d355e6328d57046e35da8f2c50516613d362b2818d1e99478e22c85689fe73fcc23151e19dce2af28efcee7141d45b62d0916ca3bb195c00551db82d215228ecc013004a05da8ebc6091d55180e018860303fd475678391d3a38e102a8e8c157009e05f2882c0512209473e10f806ea39b0c0420650a99ebe42a28e5c5170b912a465488770a27b16ec0768657236505be0b7913ca3933c54716438383ee07cc1c151c78ed63a1c7c851c581f638ca8e1c1f703ea0efa8e0c16b140146fe0248178a37b179c32d51bb8be6196a6bfc63b193e0a4c14c8d7e9df316a477c4ecd80d23b328dcc05d005125de2068977039144f60df913c85d30ba426551b78b5e03640e450f1809602e415390f1050146d628c812ca367122429184cea3633d7c20651af8656174410051ad81a20722854c301082121ae32085b101a614540e4871b0e3e1e2c3f7886a9efb1aa47be86be937b168c2e248f7889e13fc85448f391e6142428d89bc91e723cc28088f689c313842b451ab9ede07228d4c6090885469e05181b08c8f16b432351a589fa38da8d1c55b08c54686229852508f53af62158ebca33f143c096519da0b63d4a808c52508a640448a8519b8a2a03548ccc645094d305603c850f0b9a305277cc16b1df1465e13682c0a32b028423f51938096458a1a5cd431ba60d2c6844aa19542275288ac5eb085617c42169114a323063c1c0518f8546197a8c6c97d00f623e28c5c47704d63ffe0298ffea3131114745804704d508560278214a30f0bf46d75185809e45a28c1c5e50be619728c0c227045201ac73f4f539ea6441a8bfcf0b1dcd03160628284a0831784820517d83e207d416044a983ee0cdc11244a5894a15dc2544e678406399a32cd17d0c12166c35b8658a2fb18243158658a2f7182c10a51798c5a19628bbc457012611f28bac05d014945ce1ba834283270dec1c081930681455e131915704d50dde1bb8568a2e30bf447d516f860624d28b6c48509f2429c36d516b88ae11fa8b4c60b042d459e13c83c4a2cb18ec16351638c1e08528b0c4531cb9457e1358ff50082399a7facff504d545765828079126d456e10682ca9feb3fd4053515986c60ef416147658eca0e9a7fcc47d1ff21202722c26d0789142e28584311c8a170a8abc061045d45560f88362a2a709bc1d34f7d9efa10328a8c5251dfd37f62e68dfca29f0c1c17f87e690d721ac360514d8f9e1f4478587670dae21ae2bc886aa0031494229847908fe011c800514b8b9a36f28a4c5cd1c19379e2e68de6a28f1e3c3ec51459c0236641d18ddca2870a0c2ef8216a28310ac29e8568a27f191433d513d866605760c4815ca2770634037513983ee07cc1bf51378a7e0d041bf513580ba010405449558a2a144427d8954a21b1fd47b383a4a067215c42c80288113210c41f8028810f021c00080889ca3169c8194df19ca237c2821c5ad20852a162d78a84a02b061c80a503d8c5a4432773c6a31dcd3b762cf8edc8cff0a2481e45398a7219fa882c60d220944ce3538f16a15f1244857509f8172427a83ec04520f944c605f827c86e70ffc1b94feb8ade3faa0fec1e903f91eb601c87aca0730d8481c512f863a0ea413682c706a20b12832d0650db14426196820b04124422823c4ff208d12562cd80c1092944b60518e34a25706f435991298b76166a893c0791fa1449635690aaa24715cc2b788dea2431fd488fcefd1ce5445e2959116a23b1ab435388b6a22b199c27a4c2b84c2084a3d5cc2b222a1eac69482491875425e84b8d94876f0edc2cd511ba1460b0a88cc57709b5445e214842b013e11ea64fcc9f19720a3464a51159856312469e82371acd444e0db87c8a22314f4215818f0ad1443e03a8e3b1ee94436151865c9bdb080c186826a9bbf377c6f683471aa5442e4618431119144261bd821f04423a6c72683c287a316a41e885489f3b14547ce51078b661542882c54f0891440e00681768f9315bc3e45101860643fe321867a9e1f3cf47878e6888970134304844aa1fb12dc74550fb80e204b287cc1f703ea0f1a156c0b905590a7e14f832aa1ef018405250f58bce0a02879c01301ed43c62ef8212a1df02e413e50ed8c5a0eb413f50eb84960a543f350e9808a084a873c7290df201fa872c08321c71be439450e18bce197286fc4850d4e42aa86ec067044d) (ReplayFast.packedGroup 6 0x46c654b83eb124a0be48d88e2d25d53cfe79589f89d971dac55c857313f23b2c54f8faf151e3cac1f7855f1e7d1dae3b581e112491dae4fc86e3001607744c892ed071a0e4c54b8a8f1f5e2a7c17c87730ed63a1c54d92eaa5db4bb4389876d03c2249418592e7081d4bb697681a100e207844928079155a454455992e708164bbe9748768a5db059c0b48a8f25d71a6455b52e99e160e1c2849218a5cf1b8c1f7800aa5cb03ec7bd52e389f619043538cdf12b61f923c7c6410a2a1e3a7a4cf6b0db11e263c48f769d5315d47a44d6da0d6134a6b2c5ab1efd2a8e7548aa29a8b38ec5424d3b86ba3a02693cd271b6235b41198d449a4f359469d823b1a4d359611a82471ac9310662081a28623061c18840af808602ba2e9c0330ba521a603c844f0202140c095886909b94b866b7824b1abd483e29584cea0ef15cc80a4ecf830e483a0d3cecf034d0bd62b9807705ea141c080812b0e0e1c241c387b720ed4b7e17c87d4a5bb1bd403f52db828a12e407a526382a2498a96cc0590c26091410e52d7802e03c27f8c46109723fc2615c04518554b56016849b0ba54b4e2f7869ca5a34b4406a80d911c94b4647a80d112d94b3e143865ea59b0a1c07a52cb88c2029a964c35d09a5486e182921aa10716940db80d12106171a765c3e91d954b1e3028435154b2a940fe52c580ce0442961cfc30ad14b06227850309b94a0e35686d88aff4a0c80344df8afe137a3a1c7430f2d301e3398c06a56b0bbc95a4a899512411a95fc1690a8d3c961c98f24a36f0b4c6b54f3f9e7e3cf27d2cfa50d81191e8db85830c8d4af62d591da8fd73bc42c187eaa12714842654fa9a1263ea28d2c5af01a64692798cf3108154aee2dc859a8e9f100c37246d78e2a3a1c78587b30e9e1b5a95cc1010dcd4ade04b81b0a2a71fd47b3915294bb49942e3470d81f6045c52e81d685db0bb438652b581a204b2949c3ef22d946d603c91b4a393472494950d58b4213e486a4ea59d0e3a92959c4e50cd508563078215077e418c1ab86830e72351a926c60f04290dee0fb81f306f5174e2fe924c8013002400283690652174c10e52b19b420b6c6bc52afa55e349c1228d56a55f07e41288d56a55b16dc21c84c8a5570bd492b4f999f321712954c01b00420442953c53f06814a9617e88f88183030408852a38bde0d0a06ec46b01b934ae1498d2aa37b17748de4f4d83123d3281fce0f1c2619c470a467fa54640fc33f8d80a54734dc6a8828d1a5d1c5e2d5871695570abc83e40ab820202ac36a478f8b62034c66f87ed0e3a1e3c55581c8a53f14243538f9d0f9e256e1c38f0b247a118a4a2c5b123e5244628885c691f33d4c4a2891103b623e24acc5dd0d39244694f895b12224a8c80e8958a23f447c3d952a39ea61b8c4a252a19dbe410a8cbc0c9232d443635683f3063e44347345153836e454a94fcf530dc225121e0c6a90781435624290d4a53b0e14205529b9e7a4a668bf87b09c5f38bc20652979522103294ac3ef1e6b1a9c2d18f34a5270fa420544df8ab6137a948c20304c54a3e35391ae9f8f3f1c2fc528d8a4247f27a9c2fb07de3d4a8eac6a307da4752945cf850ffa3d7c943528980da08aa943c2fb0ee54a163de8f5f1eb12a863548aa0a5071b9c3d851af871a3c128c6c3930ae63c542054f53881a1da43b88f0b1dca1b6c36c85570af21a9c2e2895b0dbe25624a6c5b318663d4a3d3c0e901de00a22e7c4270f4d0a7e2e785d5053e080248dd18d123601f403b894ca31b46344df4e71850e19723a3c7351ce21d1c8d752818c4a09da93fc2910ee949f600b800f014949ee2ff81fea4c70da49315279846a07fa93bc5cd1c3106961c681a49eb715d47ad52759d7a00a4048847aa4e7017482c52719ff214d2937c45508f949b600c801f022145ee007917a9fe713ec7f9526b8b3e16842d28a40a2f702fc8bd513ba30244ea934c51301aa499e9299265a11e04a2931c72d0e8a432c2e98328a16f17f42358087216e10ca930c5410a7605f219ec683067908561b08214a4bf015c01681150105497605f8284a4b7017405390a5801e044253dd0a514f544261fc91088dcf0e1c78586e6a4b31f946e5525784360b9a8d1cf0b070e468c36a51438c5a18a41e246638cc6005c1154d478aa21a72141c351054a0ebc1418341003e450a69acd351a8e08fc69250a5a4ae429414a8cc2a4af0a6c14b8ca094f7354453d90a4954739fc55152558c6a09fa631c51f18c548ee71980fb061648ea929c5a10a26171a3eac48509fa040426d88690fa9494682d80ef1319449e29d853f0d393d3e28d91268e6314647a746e789ba136c2ad8a88819b109c39787310ef21b9c37c8433019a020a141c011001e0ebc15282830bde0d02927c02d0bf6127c926c46b08650dd61ba80cea497308477352498226480c28d8b34a48f05b463c44078616101c81652458c5a3b52921c8932483063c89c51f78b46171a8fac5a323e9412e27d904aa06b15ac81a415d837e057289ac56b23ed39462b68e508c6f04bc89a40c58c6e0312884c1f122111dde01c8776a0bb064482e4ce58ade339231cc48b0c7148fe1ab86830d3948f62ad86d4a3f3168c8fc523b825203242745239878a0e0491bc61718cd46c68d887bca46b011c32450ad8a3242b2919c45508f148c60b58edca45f)))) (q (q (q (ReplayFast.packedGroup 6 0x17c401385eb0a0a39bc454852b109620b40bc88b302d23a663328d1c9cdf01d466b884b034a01d466b84ff104a1694916882d0f621ecc45983871d0e05a4737904689ff335c2df8075034a445c454844f0ae213fc46b81e5114e170c3d883871e1644444488d8387da419241dcfeb1075247e30f891e905b10a400a8027105a34c62db855099c714143734cd783be16fc216853d22561b9264cc3f715653086011801d02223dea462c15f204522362e68d1c910f3b7c360482f91c6435446a481987d23d221f9d039220d0dc6214842b00e201e423e88be80eb0dc4417927500ea1b8441b4075834a01d41f985070ae617243d88f0b1cd20dc441786e1214a228a1b8c3f30b46069493a8075105e141c1b886ad110e205c0db9083245a308440c87b10f66208c3af8e871dfa0ff40cb81c90d820df4064863b084a44ba443c3f30b46069403a8507002a009c011801d1c4e30843d98efd214a372c044482f834a01d41f98507118a20bc46885a31842476a417c3f3118a01d40d285070d22232480387b11e1639a48ed45f58b423cca285c56b0a150fce6c191c900ea0e842fa802706ca0d0c0898c9886e306946c1927500ea0fcc46b83710a0e20bc40f88170ec24294411482f9c4e1ecc3f8cefd13a90dc6419888b10ba0dc48e443f3918a360c1f988cd0dc2238a1f9c1a51b0649d403a850707e6223441b88d7221e21821f9c1a500ea141c93a869107e6207c417859f102e06dc0b68cd687e7069403a8d8311ae141c34883f31c4e1ecc72185730fe24af441d47f18a0e48c21f9c015004e008c00e9033221e221a03ad2751b0623140d286ad00ea23344148573214a225435183f311ae1fc266bce99200d01d60ef90a51b06203c93a87ff100a1a8c7bb87fb1dca20040d2850500e932660d285f1004617ac00e822f022219bc0808ce319ce0da466b4c85993234e4698828b190930866108e68a3b7429444a51c9a14a228246bc8d710ba16c42d588d891af168c46b4f33890a44926c1c1dd118a1b8c41488ad109e444c46448c587d2360c46281a51e6620cc8e481e10ffd472618591a7a5de1032799cd83222207744508e690ffa3d7c0ec8a59101d3be61f492829b073be46c14f0d83b223e26c1c8c51b0620dc88888a31cd21fec7728f0d11af16942cf88d69e1b48b40d24d83918a1a4493a882f0d5a0fa454d8f33200d2a6e28281a491b7080c43348c59536236c43088d707d24a0c3fd86df1189236e54d88db0d5a360c7ca88d891b71ab446d4a9b95361aa46c190a5251e228477cc3e91de5360e0cd88ad214a46bc44f4a9b8d5200540138023003a2a6c85291af01112a6e35488db95361c5478583e90db12366471869111bd235e00a802700460074819869110c12316772871d153638b442e48ad885200540139107105b1a640bb41a5834a20b497848998d66403a416d275105a360c462928f234d22162b78ef8834b069446d8d83118a49d441688d90ae626f43d88f0b2266469a42ac3932391069693a882d1b06231446c857310aa3cf43d987b50f7a3a1c3898f5f23b622b4359900f0b72235c0b481a511320dcc7868884a3b749d44168a9b23b54bc636f88daa5db0fb482a52758316450291fd2991c59476e34888d6a01f06f48074e6787aa399a7c9cf930e29360e0ed88551b06235c4168eb70dc6236275bc56f1d6d360e34c8d82a34f429444c4d8383b61b8c46c86911b06236a852c1972281360e41685a3110a21bc42a4ca38b2215a264ccc99052a0a3c6c14c9999460a2464c4c81990232541488cb8a11f49942e14fd9a11e1cc269dc2af1a753e360a180f486b7013c1ad820e90df3cf40b3886e9e7f183c91f4ecb8a3a420a0d3c56d034e39426a2c17d001a429255ccee523ed2ade4de85571f812ace2b99054956316ec7b84aad871a3d622bfc5050afd2a7e17d8f48952f0fcc3518ab31cd12a3e18583ed25d23e324fccf0b1911264623f8481087a3af2492c2351b651dce36f831a8ed71ab47a4431b8ed61dcc54b8ab7153e3dec07d83ff032e0c6c4c889f91e7a1ef41cf8faf151e077c1c08925155a2ac47e84aad80ce249418d8403131a2644038807700f21f9c55691610222109434a826b001e085a547c773152e3ebc547831b1322002c1c98eca956f27e418d8f8f13211dce3b5831b13221dcc5478389030e3cfa559c751063d2ac628e85110a0a145c4928ab115663d4455648799e7a218e1c692848ed71dac55c4773863626443b58ab90ae627e42d28f3d0f66390c34c91db156d0c7e0c3831f10c50c6e18d876b1572076c0058e2d0f7a3d7c3b9431b83b60c6a43bcd4524a50c6e3b58ab903b2249455b89f90b4a4bb4556887910ee0c6c0af817302e238ec55884390b6e469c3d98e870386071c7c880c90b023f6428f90ab15653f667ec9274a34f1dac55c81d9124a453e2d2902c9c77034c9298e3b03850c6e0ec8ab713f2002c8a783e303164bb455689250eaa06c455880f501460c2c069831b1941453e3b58ab903b224944fc818b25da2ab40ba87550362469c5588071229e144c929908f21194bb60ec89250ed62ae485687bd1ebe1dcc8d8c1db00151dce3b58ab903b224948d882f90ee62a7a975c6a3252546c649282f913f2100c8d883ff1f5e0f8c1f783171b7146c649285a5152e46c45478385080d) (ReplayFast.packedGroup 6 0x11122e8c001046a011c0288b5b170e067c547844583aa2dca174c39916ce08d45e282e9008e01445ad8b8700b2048c11b42e98e561ea42c7853b0b0e2f1c309862108c20ba422243998e561ea411a85d1178a0e645e345d1809a14ec25c8bc7088a184c75f43998a76112c3388bc8805708740154001800208762ff8bc68003000439787230aca08641c08329005749e4015803100762d6c6998b868003159410c838106522f041b58235043a1d1439080011f7e2f1a000c235000249ec5e34329868a0d1c90e8bba843b2f0419482d3043a2ee2194c613178d08765df841f17820dac2b28219070208d429f8541043a432c000800716b6051c1948bbb06860cfc1e7831686532f041b5856504320e0411a853b06520c942e883e724f22af457e872706be1d745c3839902d2283a69ac0410a7a150405a91b89a6714ec2a08d29835e05e2692cb8d033e2d8211bc23700620d340cf90e724f1327e6e08ca10526360264dcd7f193e0a2c6c74c879afe36d263ecc7d052a0a641458d3298fb31f46438289193531f6146829718f9348e143831699af1a9c7a44c7b84620c62629c607224d31262b68f649887028c77f44e78ac6139c2cd4c3ba1c602121dcc49f03f90ede1dc83b6986f47e42e444ff860613fa21ac46b086904d605a813509ca4b12616c033216d308605a917a8abb15d42ae4a9b85fa4a7a0fec03f03f92a3e01690d694bf00fc963495b8ade4afa285c5a10a1522ce2a088b2886f181421b493385523a7a492c56f2579236e88a807491b30be4177800a91ab3a9c2f38ed4844b0dec11248d38a2a47a2461d18b231122ce2b29136915715c48e548a98b66467221bc03f086d229e36a8f5d2581227e289926683fb181482981fc8f2b16dc8f8423d847a227c3ca825504a630ea44fc23d186e357c12b8d6e847b227c453823d047e314a453c89f188609146d9489f8476090c1208c488467227c1198d350476090c69e489f913e4b84123824f1acd227e6928d2304aa34a2119c2330472249244bc5df25a5225633a8d048dfb1c1437e486f87de485a416cf95100e24cc411c5a514be203e3b88ee52059201e0ec89a08fbf15ac77d46658b4a21ba27fc0d1025106962dc889880eb13fc03a81a5085a14f440387df0cca22d4407882310664444450885d112a238c89592df11a5208e40386650fbe100c402c19b03cd19960ee88ad214a1f7c40381a50be217ac3328823100a3d4c3ff880110070fb4351838d030e200a411c01503ba009c0bc850906162234416882307da469a416c82d108605a444f489587da44cc3fe88919ebe2962416c38d151d1f7e40387df0dc6202c0d28509002a009c0ee8829115a05e442788c902d217c42f585cd1d311f7e27f88cd112213fc42e8075116a076c4198807101e069400a842d0be214f401385eb0cca142444b889501a6234c895882d11c6237c0bc91230d4e05a477d888b084a3ebc68288a102421f7a44bc3cd10ba076c419880f002a10b429e8027004603cc895882d11c6237c0bc91230d4e05a477d8d1d1116109425e84bf1a0a403c8ac830911b5225627f880f034a142442e8833002a009c6678531105a237c0bc816918f5224627f885d100e203c00a85f1004617ac43a80f101a2199418184251951201e27f880703c2077c466482b8b5a4b8a403c4ff03c20764419885d214a228435183ed071a061c401928f11b1200e7ab8f210e1d13fe0d284ff100620ac03a8895100e13e42d08485214e20bc36d83ed214a2242403c1a500ea13e445388070dc2447244ac4ff100620ac0d284f90b4220bc949916d07ee225407d87a18dce1e8244acf7b03be2252417c4f90b42155c2ad85c31ffa118a415ca9b00ea22ac0d281df11860fbc415924b0b8e225c3d88f7b01f61b9a415c5bf0b3a15e42d18899105d203612a824f1859201e2d08485214e256c36a87b10aae170a401c4ff10060694403880d03b61b8428388d5106e16844598e26901b13fc0d288030a0e16fc00a8023101a230c079884f01a617c42f585310cca333a406c4ff034a200c28385bf002a17c401185eb10561a4493580f3101a14c433285c70f6222a444b83ed25d122a62838f77002a009c011801d24960222415c4ff1056201c0d288d518424bac451482b8b7e01d4214842b0a62335c23c88a8900f3b7c2df85310b4606944018507002a17c401185eb1eaa199407988071056389c3d886e7199e109408b8dcc9eef034c6674f559eaa069440388c29eab3b7c2df8f338806079a76fc6bb0b7e39be0ed86e4901b44440f34803834a20344018813100f168486f4803834a203434888f910061b84405480389f2401c3d883871ff6156c94944ff9cde201c27f842d0a7a44ac4098edf0ffe15cc4de87b10f663c2c7218f3310063fac41688f89e673ebc7ee88049dbf204c0ed91111016201435183ed24523d54401856b0d3223e2737c5bf034a141c46b88b30b8d2a263518a8891674ae43d8480789fe01d40d288070a0e335c4548e6f0f6a1c4c76f88250ae610a421590a51122061c23e80710346057c69888b302d2212a76fc1a500ea13fc40385071cde1ec497490a51122076c1f688a69cdf401c459869123ee22da66bc5bf00ea0694403850708c214cc03a8807034a008c00e811120d23f6a27fccd700ea13fc41281a5002a)) (q (ReplayFast.packedGroup 6 0x298c5328a6b080a1aa43b289d4858b2dfc3398b7c843b015400081f50c6614f430b8a5482a3015400085651fc205440f4821d053f0f6c1be83ad2101087617580cf052a07f65b782d5172907a61d7908082a3015400082eb06c6420419683db019e0a545ce40cf84c608cc3f3405583d201540a8821d03fa0b3416882cf019e4acc5b840cf9e3e033c5bd41fd80aa08741a8828b04da0bac06481fc846f189c30386c90cb50876167805502a20b341688bf3175a0dd45bc41e980aa0d4c0f44201806e00d45c141f997de12745f541e997ee19dc5fc405582a201545c48bdd051600d4059835d1732080439487030a76158c0f481f917c2049406f8497093a2f8c8eb91a9008e11fa100c345046a2f6a0fcc1e905160d74064834503f20804313860921620f5c32e420184da0bac0fec2c508460ba20fccb99006a0a2c059826d05d6032424b84b7058a2f8c93f872908461c0c005830b01bd07a6059828b06ba2e6401a834517be181410087290e062f6c12381e903fa037c2308113024a045c5f08b7509ca173429941e9892e127c11b8be282a301545f2835317f9033e29f8541075645ca02ac05507460c740f4856505a205441be80ce82a30b4402a83a1074605440fc831d06c607a40f9826d05d6032420a81d51702185c0f782c51dd507be29f853d1f6905460f7815103de01541d18b9f173a0e845d2826d05d6032410e8061053e0b1420b8eea853f18ec3138358843b0bac13590c105a22dba0f7c21d03dd09de12e90da843b0d740f8853f0a7a2ff430786170bf2189c5fc867317f5033e5bd80cf180107be02a83a303d30b34168839880ab087402a81e882a30b345ca4055843a0a2c059834500aa2e2c5cd803502a20a7c3a3827680ab08745c581f9043a0a2c059803502a201541ce8bf080ab054401a828b016607b41a2832b03de17642ea82770e6a1ba402a820304124b245f3405586ca0154113421d851602cc0f6834506520c9c3908235068600d40a8839d065607bc2ec85d506ca0da413b87350dd2015473d821c873b07b43a586eb0e6e4a0413b82d10c46175c16682cf0dda01541ac8399975e07545b843598a7e14f40f98617045617e4105860717450d0e1a2828b01660ca41938721046a2e341ae8b82864f3a143a2827705a21754166832706560d940a88b6d019e2e12194c28b01660d145c98bfd02a20d745d282350e423a143a282770baa0caa174c2fb001508d601b824703f508765d6835d172907fe08980c683d30b345d5413d8de209da063c425063100060008b97177e14fc29d860f06ba3a82042c49f185900ee09b9174805711840564001977a00045df4009827a0c62000c03b00020ad40a0841f062d0006004802b16ce00dc0008b5b049a2f1c93d87270e521d7437c835f170e067c5478b7303aa0e745e0400180022e9c042803b977200ec5e3823503d20afc25f8f8c80772d9c01b802b1772091c14a81fb0e521be43818bc7018e108c0ff821d17860ba401d81fd08ce1b343f18bc48077125c24d8bc5029200ea174cbc3052a11840fe8bcb092e127c5e482378da6181c858421d843a11dc11ac67717890876023853b089218240f441ff978e2ee45b38295006e07e429d8b5b04d60484875807f010e0b14002846108d6037c5e184972351031e5e38bb90012031c5ad819f06be2e1a063c19b16ce00045d381f30b26163c29e853b0a8201840ff821d1786011c01480c7026e3fa447c8477024a2f1210ecb67006e00ac123829503f61ca43be8001174e14ec52f87ad08ce2f245e2814911f2045c5b98f1f179507fe2e88b87006e00ac123829503f61ca4381800900022e9c0b48eb916e60d4c5e58565019e07541be403b8b9a14d2004c03b17722f1c00481e98ce62f2201dc03b16b600045d38085a19e2f2a01dc02b03d2159403881b1170e067c126803b00022e9c0048bc90c061ca437c81ff16ce08745b98057010a01fc08e811b178a2ee415a92db178e11ac5e1421d80e207cc29e85410ac6019c05a8029009a2f0c5e3847d08d626520ffc009019207fc30686cd224d07a629d854103d205f4021805116b608740ffcbc30c0a00ac5b38037049a07fc394877d1792493c5e3421d805614ec0bd819b0a8205f40218b5b049a01445e1860503d22d9c01b81ff08461ca437c87031da22a3c5b9853b050e0adc5dc812100fe021c002846901be2f14218839880570d141a68347177e2e1c5dd8bc7049e07a45b385411d460d645e1802b16b507a60249260805700245e48bc708d60a6c1dc40098da6314a000c219000200241a28347065222cc5df83ab1775002610e800100120da45dd853f06ca15041a183ab177d00260048b6700561c843968001046a07e45df82190aca2f1c3098fbf2196016c5ad8b731a6a04bc89c886504c6104c15a8316801300ac1748bc3007e1ca439087450e5a000411a81e9001208da1acc53b0a82010c1ac817c80132efc21385d1170e1cac5dd800902a21bb402d84448e5714fc2a083ab06a60d022e8c53b0a82010c694423780560ba45e1803f0e521be400082350a762d6c02c872b046e01fc5c3819b177e0d7c0bd4399827623e2174c7290df20e645b385d10a760ba43d48b5b08ee11242ee85df0cce2f2a3d4c037000208d429d854100b21cac11b807f170e066c0bc472b822a) (ReplayFast.packedGroup 6 0x1a4c3708b07030a281c5188a17071206d61f6857308162a448d741858dc22c1c59281839e7a1ef47af87b31d0e16942b9889d15fa226c55f839302ce3cac2088f990386071c0c18185005a04840da82ec964b3cf43de8f5f0f6a1c4c83b8aad15a52c1e4d089b713322b7e35183ed253a27e64fc8768954b4a648614a9f8a3a492a520c0d1038527167c58e2a85d32a9459d8adf138a076447c8a9f16a22904174882316492b7e5528b3b153e2d4452082e91f2a2c92552caa503b62712552ca4116b62c1c1fe8197153e2d441748b25036e15cc356837d063a1b845a989bd0f621d7c81542e9953e2d44520926b16ca2cec5528adf05d20e4c4e281d916cf23e41f7827685d32a7c5a883ef1dc2102c4e2877103b23b941744b6588462a945208adf03be23e40ed89c502f6059c2128b5f85fa33fa552cfaf153e2d445838a41154a2cec0ed89c516b72a7c94d8b50952315e45484a9f953e1b8c59d4aa58b4a0fb4436924b138a14747864aa18ae6218c4de4a9f951e1b7c5a947b99e2e0e343dc4a8f8d4e298e1f78a9e932b43bc53d491fa0d63fb22becf870fc910de7f7857d0ac101f62ba807d123d03062da8f7080d301a42b1859b09ce030216bcaa5086d0aae16b82ab12d1246663c8d19052633f2473c29318a9230e93585c490db0e347704415882a363c640828f1a911f9e3f38d4c90cb1acc1e3480f8516365a3f3cd95051236f2276c42b085a13b403a47e39b5a32c414c8dea8f830ccc75945a78b4e31223ddcd431b120a246d647ad802600940bc91548f530084879477d9b5a33fc1a48da68eeb327c3ba877d0516330a3becd990eeb0a641468c968ecb14ec95d4763803200340be44318a1a10c4252445f98fa117a3aec5b91ad91d2e64d8c8688bf117c3a5829b1a551d2e63f829119251d1e007907a8e6f06bc02181768e6b183c7e444f59ee613d2395c2eb024e046c63a47278a3a402c71546f98b463f5433d855f0d461a8434f863f0c7a3c9c3e0839a8de314749328e2a8ddb09b417246eb8cd609d480846e98a2a3dda369c5e91d1919b694c8e2a8cbb1f3c33d4623877e41241e246038fda1c740e146018a3a144448c45d99bca352c2ec834d0eb634422eccde51a960d1c6eb45d7836e2a822eac3f507ee298a2e8c1011f89129e9508e68893b0fd4701449ba4da35121a8c5150c820d4224ac7b324a5117e63e8d3f1b0a0a3c65344459e163b9455b44338b621454069864106a22a1220bc2811fa609fc0e0859a882b3204149829b1a59104e24a81d6880b16c443643d79c7e39421eac35722c500e6300803908650ee61b583691b510eae05f8110873b182c1598c2b096e11fc74443998bfe094471043758bba43821aec5bb099d04ce099905886b316dc7b843538b6e3eca1a8c5810b063e942534343836e21aa195c4231bc90ca60db85b12356372a193c9ed001a4162182c0ed099d0ba681688f885bb08841c042d782da059c4db42cd801e3f5a162c0fb1e9d0aae0b58a30854b169480b429f8a3a24da141cfd90b4a3d1213bc5a504a7203c52c42479f461d8c1e0423f82d625ca11ac61508bd08be1f389ea843b16c435282019dfa1afa0fec391060a36b20fdca3d247629120f4cda7074636020a8c541254d033e1f48f7c810b2a8c1c0405582a2015400080cf075a105c775815107ae033c20b823f010a1b942e68c090cea3012067c0851802033c042834503d207f41008235043a07ec393875d00aa00045f88405048e02fc1698285176e179c03382dd045d091e16b8b80819f05440fe823500aa00041d783cf048e0bac2c98565019e1eec0eb42478aca0df211fc15100aa000431682ab1daa01540008151047e02145c082d7180108fe15590ec84770e847314235852a08760fe8085174907f61ae815083f30a645fd41e983d208fc11d8bec83d307a40428bb683d307a40fc824704962fb20fccba104aa2e6a0f4c1e904ee0d745b0825317cd07be0fa853f0a7a18b430585f883d307a4129825717d907a60f48b6504aa2d7a0f4c23100aa00042ee804504260a940a8cbfd010b05440428b8a82a3021402a800102a23f8486283cf17cd0546042815105aa2dda0a8c1e9050e0544100808500aa000417583450a762f9c15583cf17362ddc5d58bef0162045c30b87750cda1ca400b87030456037c24b81f9093e230c5f441e9810a015400081fd17ce2eac0f481ee83fb054404282eb04322e6c14a80ce82a3015400080850a7e2f9c15282831fc207bc5bb82d5175502160a8835d010907be2b2829e810b054402a80010c6607d429f853d010a185c30785f8810b2eb410e815100aa00040428fe103f902160f78055000207d429e85410552080c1068279005207f402e8565036203242c7853b0b0e2fe45fd8b611a4a048404288e717ea04ec2678ffe843b015410e800083fb0b545bc41ef847609545d9415180aa00040fa82eb019205440fe82cb03de185c11a836300aa00041d98bad05a62fca11ac2eb00aa00040fa81fd02a2032416581ef0c2e08768628b7905aa2eb20fec055000205441e790c507aa0f5c155828704020bac1a28353043a098c11981fd0aca0dfc00090c5046a1ca438182c50162045c75c80df0b5e0b3417482d517510b3653181b705990ba624b853b06d22ed424f8bb10cda18340078eaa859b))) (q (q (ReplayFast.packedGroup 6 0x293404e82e91f1641ca13bc6e104ee0bb404e8b2b05d21a9c4d58f3d0f663bf42d7904484ef237437089d1013a0ba413b84a7134123767c782ed8dc22d6459481b7013a0ba482187ed0e3a2a1417644c39d9e3d8c18842d781b2466204ec6e303b602720f2c5b10d4e2cea04ec497013a273c52681e51652108c0ef88f9084a1b8416b817b15d2059c5af42d796b20fec0de88df11ba125c7d78b110d46297455a83f705fa37246d78bd10cd609d41c784891502080c69c82d71b8a2b1c26184c11ccd2b1e3188d77156f185c9484a5d8d4e251450bc7e513ab3c2c7ea48af87ee461a0f2c42303c920b620e882c83cb1b8c24b809d03ca22ba4bbc5b1128a3dbc8d648af949a22c455a485985fa36e20f2c1e5092e027437086e3149a2c445ac88579cd222bc3fa482384da45920f2c6e30d5a125c04e8a4d0dc2065c1fe837d084a2d6418e85b1036e3cfc6e587e50fda1d7c38e83a9232e072204ec2e9013a03fc0f289710d5a208c51883e91f0a1fec7858ee51e1a147442b90c3148e15542e8482383ca076c4b841e583ca271447c41e583be4a2c51840ff813a0ba407f81e510b2076441188f890b31b0c42c800b11631ab41fa91531f0921667c585a50b82453c599885911f1227644e88af9dfa372a44ec7b30fea0fd455b48598cae03b489e852b06ba2d0424191248d57034417f897683cb027407f81e511f20f062d2851d1f16171a07fc09d01fe3e3c94589b681ff03fc04e8f8f04ef3e141fa87f5032e0ff47b3837d063a0f0437089d081ff0ba404e86ab01fe3c3c2d289b707e24a1c13b877111f23b944558b510b8d20b62128db88d571aac7c789a08d5716947878f850fea3bf437089d513a103fe4168afc813b0ba407f809d0d55215e28e87070f621f3c856902d1472167491d46ab944a076c355818f0b7e07640de8f7b07fe0e043728a3105f6215c42c85bb0d662b1c0348ad90ad11aae50b81db14620fac0ec88f90a3a1aac52791f7112322443de46ab8a3a16ec3518ee724961fe43fd85790aee1c243a98ee5015642b4523923b1471027644e88b1115e169407f82e903b62c7452e85c70f621ef43db8f0b1ebe1d4c17d83ef0db621bc8e686d90cfa19ec34f86a10d5617ec04e4abf9ebe0bec1f5840c94bb147428b850511f22c8c7a88b26913b03fc44e8a5c954303bc8ad4a5d95421b0c55f8a5c95b30fbc5e84ac78d660c5c18c83d304420f1413d8686957f169417d83ef1c5d2976359818f0b4a06f47bd83ff03b203ec1c088f90432147417e85c714ba1ec4068873b00160b8c1e98e4495733a0c7734aa183b22d9c2d281d911f22a7c57e489d83b603fa238c0d114b906167438efd03921b04064916483072ae43f640ff85d203fc0c18a2508e20614518447192e21b847bd81df11f215cc52789bd0f7a0e7c3d880fb0a3a0bf47a78ff7025628e437c8a468307060c238889d15412a9e1c98d0895432c74549cf3d14cf1ef47af891b87de3c0244ec471030603fc2df889d1ef63ebc0f380fb021605ec5338faf07fe246a533cf3d0f663a1c3d8838716922b4c5a090b50f7d246e1f7891b1e6a2baa44ec5bf1ef60dcc1ff81e701f6042c0bd8f3d0f6222741f7891b15ca482c373491b82ce0e4c685489d99c62d02238c18305d21b8444e8b2b123615cc4de87bd073e1ec40ef88f908e203ec28e82fd1e9e3fdc3938b23164e1be6038921088e315cc4de87b11e160e1c1a2840305fa3f54238851d0ab6402459344718ae626f43db87530f6a3e6c3d88f0b0d4e22c44578e33247a2c8c28c807908e2187c37c491b8dc2227459581830cca2b1a44ec6e1030603fc1748faf02f6077c7bd81bd032e23e407d84030ae6227435389bd0f663bf448d83cd128a263248dc57301f623e444e89bd0f7a0e7c1fc838107060df447c80fb14ce246c1108a930cce18bc91c4a93a3ce2a4c0b38d1a95273d3c56c491b80ce23e407d90c10456479c30c891b1e9613dc7e84a6780ce0fe4201807520b20eac08883c50d6e299c4c680d105de10946504a678672299c110830d0bf2081c1604a67884a308244ec2fd1c56147439382830f621b9c0388b4d24222d5a43cc42519fd060e07f89ab030621e244dc3ef1de521e64db81858b7e3dec1ff81e70272042c1f7866b05f637220c1c6e102c327442d28b07223e47da07fc2e9030a060c55f80ff02c22c4c94a8afc82c305845278aa1146103ae07380ea82c3326443c8b4881ff2afc5a98b130ae626f43db87530f663bf43d88f0b142e226c44e8403068a1a9c07f823103be23e44a282fd0a3a1be454980711bd903fe50b86a70ae626f43d88f0b1136227453386d50abe1a7c35082ed05ee15cc4de87b70ea61ef41cf87b50e2601dc28e8727025a068c33d80ff01fa00d40b0863f154d2d4e55f8b531932293a5a9d29b157d2c968d6858312892bc625c82ca957f25c44d089d1080e26dc1f582fb04ee103447c87711dca2d4a203cb0712e2169492589a0830706142038183149e326450b4183880e05ec0c285a51e7a1ecc7438efd25362c4c55f8af103061efc0b3858323e62a4c1e6842503be4a9467f4407830a0ba44b889a113a226642d28b25136e0e1420388f9250a2d4e8fb88ab16a314144df8f5113952c964d085a516492cee8f9917f0fc92c969258b078a3a0bb60ef88f8830b) (ReplayFast.packedGroup 6 0x141c3d0474f8b021efa2ebc5b10bad160e0508480893323e443b80fe83931d3c36f81c887d30fb43dc41c98e9e07742c181c90e9e0fa424c8a8f174a4a2c5cf81670d322b2a24cc58303921d3c24c83e983ba26ac5478699115a16cc29d83e9032e0ffc1c1897d0d2a393473f838087d30bec4e589cf07d22b0a4e7c6a307da0e347b049cb957e26924d0c8ad134126fe9368652880b101438849ab83ba2a3c4e889ab11362c4a4d5c9d11f5e0fa4575434f94be0d3a4d0c75523b2201a461c3ff0aa60212403c52908721a24919886a8e9f07242c188c30e9e1a445b38691100d26665d38b2c918707242c1874f0d22230a4bec1bd14cd230e55f8f3311f2230c0c58b1107fe3dec07d838104320be41f7897d14b1230e07f8b9524a518c6545863090db39fc435c53b0d2a16dc3e4ce4d1f8d1e262d7893506a22c5227cc4f9176a413210ec53b090608742cd46d79c9e18542b445539ee2478c726435181a60d4443541c983c2072224cca8f25162caa0e4c58303921a443a7440b96761ec21f4c16707260fbc8e9840a839321b43e481d913562ebc4e781b70d5a0fa424b85af0dae072479d88c30b8e154c2ab84990f1121b6549886c88173c1c205855f0aae3d02436c7c9100f4a2c59447c9972e0ba455f87c910da201c0ec8f7b0216272c417c82f252521b60ec89ce8f932e5c17485af0f9215cc5c447c990da066c0bd8abf16221f24574497d8ed21cec173486d90da0d144be8b6506e607644d08573172e0ba42d78b8892fb07645cb82e90b5e226c4e785112495226e1c683ed0d463c8c7ac486d972e0ba44be886d133226fc0ec889b139d26664cc8b591e4a2baa4ccc6a713323dec0858b271e7a1ec41f791a31dc20e4c5724b2797722ba24ccd295162121b64be886d137e48a40ec899892fb3ebc4be81d916262c4494a89a092fb21b44be89bf83b227424bec3ed172e0ba42d78b4d22662c9c82a87fb0ae23b942e384f903b2272c4be8bcd137d21b61f6928f10da2d625cbc49701fe2eec5748b97162207644e7817b0f930fbc0b387c8972f125c5dd8b9703b22eba5cbc49701fe2ba40b38b969777125c07f8bbb0d262d625ddc49701fe1a9c5a68ae903b2273c5dcc3ef07263cc25a6c1d91f5e2d344e74bb78a76181c74b4bb59ffa171a5d9c4ef00e92316462875497633a5432d4baf81fe273a5cdc5ab17350ebe21783ae9753146c09643af890613221d6c3ad075e0df25d1c80307012e8606c8950973338b45cac7bd1ebe29625c2c59303ad29661f78a588a1f143c03d908c87af0f5c0e14b278d4e2ea23b5c3971f11137e1f784df1911160e2c186df0ed5299e5938f7a8f93100c1ff8f7b03ce04e417d8d008ed72e542d587c905f60fbc5c283ef05f61dac5cf816d15911f265ca8a670b560bec1f78b8507de0bec0c587c907fe3dec1c080fb04320b9c39d8f368f931f241f782fb15823dac77344df89be1b625cac6930b05299e53385ab17422e543e4899a94cf2e645d08ba314ce38b25d1d28b13592e662c18373157e16ac5d08b9513452dce30a8e4e939b16ec78d41b5871a06d22c1c5830e9e2a3c0ee928b174226ba4e1cb8713031334267843b1da5160e3a781dd0b05197628492e90cb915662ac8362906b1fd47ea48038ad239fc94445838b062a3c5d08faf133a1f260b68b9e8f23148433546ab8b561f222c1ca8f0e9e2e8c2d5854310060c2c5d089a507da2e644ce85831dce1fd43fc87fd1c861c2439f87531ebe1e444c0820316e6273435589c901a61454096807122a231244e146ab906a20dc2da85210d56146c4e18e3303a6043476b854120011aae244830b0cf648ec31d84cf099203bc324458387da1dcc20686ab0ed2160c7a1480391fa200c49b4bad8b9a31623f5c0d10c0625123e4c7c90fd624925d5c07108fd0e2e183838b07da1a8c7b04ba987163c125d3c76115d92e9694589ae974707843a74ba182d22e7e17d83ef14c6471c2064b9b9d863942110c22104c52e660b68b96957f3b9c55f87fc972f0e148ea4b958ad62e2617d83ef252d2e1e32a90c6970b15ac94b4b838b6a2dfe2908fb296fb040495544ad895a12f42cd4b7b97ee2fe43388bfa96ef374c6b5836d1bc92dd66d68db906d635825b9c1010a120b9c095821900e2099a5b8c30b060e24725b7c61f0cf92db61c9841080fb140403e4b6596220dcc5744b5b82024b02037c10700dd07260db81c896af142493b48d391a6451c8cd4b5385fa1f525a8c66b1119136e28481010cf6136c094863b1f552d369478b1096773c2c4374b2780d215a2591c50116812c1e3fc875323d52b661fc8f18958f1a8c50b86c0956b191418d4a81a29a3e7204ec1db0139221e32088868cdf1154337416185fa0fdc8a6867a813b1b8c3708161149a027417489710ae6293c32085110d4e30da52ec3951de9191e069889e880f1c4c76742778442319a0b0c6e102c2191c203864702c23cf43d88f0b04ee3b9c5894277813a0ba43238f3d04ee1eda323c161013a0ba45ac8b1107ee1a8c7e087f904ef1d4c0ef91eb11f1058613b8161139d09de04e82770c8e077c47c8f7b01f6237e17488dd81a60bf444f4647813a09dc7d782e903be23e406985af16b22ba40b381c30e3e1fbc77445958b2a165c1e142ed9dfa3a1c323427784ee29344b88573144a)) (q (ReplayFast.packedGroup 6 0x3eea27ec521039216d40cb8113119e23440cd8b3700f2146c5ac8c2917220f7452984fc8e1f07245a2850916a10d3e0b386a3202a1c3c3888f0b1d0e3e4436a419d8d4e22140ce834e843b19ac68d419d8d4e22142d8821d033a1a9c442819b02f6059c2da871b0a521c748f3874d8da609d434e471d8392065c5a085091a2a2e4444683dd1f6e06f4727471b8d4e22140e485b50226065c46388c9033605ec0b38b3300f2146c5ac83dd1ef6118c5a08521021e30a45c884fd814e2ca432a8fce88c7113c3a7419d8d4e22140ce834f83c223e20cec6a7110a072457e85b1033605ec0ce821d86a20ba20cec6a7110a07243b08b1d037a231c46481670b6a0874599819d1682479c719827503aa074c2a983f7171d067635186a70a123d1c0ce87f70aaa1c4c80a421d8d46061c0b38ea913aa1c3a079c1c9001608741a784e7032e3974226816703921c6c59f80d303861c541c380f322c22d1427e846281e7072459f80d30226066c59b88a901e6305238dc1970392233c0cd88ad0a761a5446181c90d2a044c0cb88cf033622b42d9853b02ce2cdc03c851b16b20f745948aea869f07245808833245e0d3c273c1e112910d3e0c3854302ce07242738b3f01a6070c38c871b0e9a1c4c3c58ea903422cdc038807722a22d141a791a489cf06f40c381c9119e066c4568807166e138e754917f0e1d08760e4800b043a065c271880909ce07848b089411056250a273c6a7117607840cb8e5d0b6216cc0e48941127e250c320850d0d821fb438e8f750f7e24e40d98f7b07fe2edc273837d0762452245dc1e1117520260cb819b115a14ec0e481e10d2a202456388c39f6e14a434488c2958f07240f088090d2a065c0cd88ad0b6614ec45d89431652268659d8938917707240cb853b02ce135455189a1204624e2271c1971cba16c40cd88ad0b6614ec0b381c90016044c45d835109c61a547db8ac720462c62563c1c9118206f47bd8e4d00d1138e2d883510226065c72e844d033607244548b2f00f2146c3a78b3909c60f745d644e3832e3dec1ff84e301f20df245dc197033622b429d869511763edc29487550d124764461cb870bf2122c95648bb8d2a065c0cd88ad0b6614ec0e488c311762b1c5988b2916572cec58b4b29837a154a563c1970a76059c0e484d5154626848118b169343065c1ff83809187044c0cb8e5d089a059c0cd81c900f2146c1c183dd16521d3c290902316351d3e28d8167033a157c754870f0e220e1c743874f09ad06763538fef0daa16040ce87f48707065c0cd88ad07fe0e0c461421d8d4e16c40e4821d0d6a078449889410c822b1a35ac19b039207844988761127206f44d08b2b127d10de2278436843b1a9c2d885b302ce072435a835115f21a8c3b08389163206f45958b2f043a2ce429284530daa1fdc3898bab0341087635186a704392cae35186a70aea2caa35ac1c90d6a0f745b288c50a5210e457784790712379c229850916352d960e48b6515ee1d8458b4b658226059c0cd80790a362d662e68b299a2a02bc62c46b58d2a066c45685b30a76059c0e481bd13422ca406086b70d6a2d64435866723b222ec28d888c96b3122429081bd0bda11642a981d309dd2ca60de86a70b6607245948af716621a8c10ecf470a121fd43fb821d0e263fbc2aa90149653059c5944b2ba02a40643874b298a3601e4089819b15d717343358d1d015e31a24c7c56f203d230e34a81970b6614ec0de88c28a9706f4403433986723eb21d5c3ab0dc20eac36f898f0392002c56a818b0a962bfc3488b4703b216ac0b68aeb16562c7a575c1c9119a232c35981bd07a63dec1ff83c5070248e413c827b00ce04445fe91e30d0d152e0e48ad50d461a445a38ee70fea3a1c721854a8e2f0bdc92b454b82da16ac0e481d90e2e070c7c889470b0203240698b3d0cae15242a5856d085e2cd42668c6309ee02ac5a1498f83921b844dc48f3953a06dc57543ab83920eac00588f303b6263a479c3ab0392409a419c1c916422b5c3b08b0087572ca447983ab1066076c0e48b1f03922cec5a54833839226e44d689d307ea065c1fe837d063a175a418cf670fea3e121d5ce6f039226e44e9899b07f20f347bd81bd032e077c47d837d07020ce40338831013a05ec0b6901f171a270434e8f3f084a3b5c30383ab058520c60e489b907f20df419c83810b6220c4419853b1cfe21ac1a889c691e7077447986e303922d364d389bb167716c4589d1211f0923ce0ee81c911e6078c4c948f38dc6072441489bb104e16c435381e11ef606f40cb88f101f60d444d985b516261b542ab901f136e14ec4d086950aa626d44798e730dce1f92595cf851d4a1fd2594cb2b1652076c4d18b2713a52cae59486e482c31a8c320851501a60582594c6e303ba07244dd899f164f1a8c1fb8fc116273a3c3fa4b1180ea042c46d4aeb952a2a348868a9c95cb06ec0eb4a9381a22e82533c6a71289297e217895a92373224741891a94631d5c1e248a9815e2532079c5b320b603cc16688a893a3108c41649cb826227b221ac5fd086909061a48240873300c41cc4039893e00e24adc5ab12b5256604e8a30819b00b406645e98bd225621e5c3cb221109061209262935701c4957435f86be1d521f9c2cd137e440c08841718fae0fca0aec17102b921de1c981a08f73) (ReplayFast.packedGroup 6 0x1ad637186b48e3b33dc68c829b18f11ad60b3871d10661a9c3f586b503c213f238ec167033607841d5471b8cd638521d5c1bd050e05c42d9853b09fa1a545d88711059a3cbc1d5471199ee34643ca829705360a4467f8c791cae33f235fc6e1059d180e353888487af108c1eb43d9832e07844be43d780920a1c36683e285570aac0ef83d685570f5c0ed83d70dc20aac1ec89c713a61e3c47d43d98556012447d80d113360f5c37089d307b202740b686031f410f66155804911f603444e983d9065226b21ecc2ab0d2a16dc29d88fb07ae01240de89d3050e2ec43218303084610946e043d7855607244dc81d900921c4415581c913721afc38d8b4703922b540b6828701ea2cf406c83d703862cd438a8f0b0e3a0f6439b9039248d1c760c581c9128e036414386b305de1f545a184530ad2161c38e471b8d7e0aac3888049050e1d7438d8737850e03d40e48b3d01b22b541ec8c8319620d1c1a68cad0eb631e238dc6bf055607244a38711167a16bc02486b3037a1d9424188d28e231afc15581c91372012438885bb03922b545a3816d03b2251c06881c30e2a3c2c366871b1f0a2c7a38dc1c903b2251c181818b050e1acc18b8ee7179e1c6a38ec3171dce2da438dc97d15fd1c4634886bf8dca0aae37182aa8baf0e1c5ad454b9aa20d1c6ee44fd850e072427e450f82ae15ea155c04903ba0aaa27ec0f5086e197c66184e78c86191459f43f38a3645221d5c31714f50aae0e4899307560aac1f944e38cbe34621f9c1c907e61c7c3f78fa10dbe26ea1d5c6df03c20724478828713760f8c2d886a707560d444d943ab839226ec2d9853b050e1a5432189770fd606cc0af8bb10eaa0eac8a44437839210da231c317194110de06880d9128110166a98cc5051e366a1f9c1c903c2070c06888f08757146c4d843a78a3e11ea15bce9b005239348b342b58612143a123c5b5056e0ad45bf404980921b8412342d385fa20b2123c0490392091c167c6df15a9091e0e4800b00920eac36f82cf03921a44169839514ee0c3c0e4838915fe2d1c1ca8a77033605ec0b3824722262c7a1d2c7f50657390c492424787a60ffc12342d383921a445a3819b02f6059c6848b8b07a62c7c54b8aff032e0b4c89e8b3d06563b5c59a432b836e2e6a169c66b1a1d0b3e1d580490dbe20120c2c07900ee29c2079cedb150902be0e78e3080930eac07986e300922a34444888b15da02bc0cb83fd030a077c49582fd059e0c3416e8db907ea2b246e181bd067209d410e42cf87fa077c495819707020bf41be831d059e2b241fa85d6859f3dec86084251b8508767268a30830b02bc1fe819715da1a9c54683cd159206dc1be831d059d02be57680af151a2b040c281df1256087418683f710b108765608a61071e0caa0c2c6a70b620f941fd816315921fd43fb81b71ece3cb41d3831104da29841868184815f2a341e68ac110ae2b22024c3ab01e61b8c057831b02ce08740cb83fd06fa0b4c0ef895d074a2cb4024830d07ea2162024ca83072a01221d2c3fd03be25740cb837d11c2238c0de8049072a2a0c18682dd05fa370c13a8e4d247101260cd842500910b4e10e83fd032e0df418e83cd165a06dc35682cf87ea20c41d2421d962a26641c483cd07f60872057c3ab01e61b8c05742778192208a123cd1119fe346c16782d319fa09dc67c40af815e091c0ef8922848f059c1f98a9d11e6065c1fe837d063a0fd412343f390e621d43538885013a16c41fd81bd07e6065c19c838107060d4455743f387f62a541c4832b87ee0caa057c6a7110a02740b380af07e6077c811893a87e714ec0cd83cd07f606f48e18437032e42947bd833907020df40ef842507060cdc4a8840522c20fcc335905f12aa383a21bc3fb079a077c49a8389043b0fdc6f240af815e08741fe8423032e0df40b384250eb62d7a024cd0902ae012210ec423084a02bc10e81670712408c579421d85fa36b2057c1130d4e221404e853b02ce066c1e683fb015e065c8528f7b07020df419b8425080a45841f9821c880b200c033856923862a8c74e810d0052081468d873704d501266848dad02ee1cdc0248c4f024232c2057c3cd084a059c1fd81bd2386044c3538885013a14ec0cd80af071210dc450878916121a542db84051606296c3aa8439059a247c63189bf00511016450816708c62c342a98181080a3aa2057c1bd022614ec0cd8de51a1236b471184e309ce02bc39b819122c226fa273cdad189e09ac09082a71961138e8c091b6886f0e541c48a68870714ec43640f3875603cc372434f8a020672079c1c901e60d3c0f08928869f072456b85b1069e0d44567434f83922b5c353834f157a138c0e4888111062b5c21b81971cba11340e4811315ae16c40cd8acd0aea01e428d84e702be0e0c1ee8b5889cf441c21786bf0f0e11ba1a7c1c915ae0d3c271c6ab15a50d3e0e4888111060d3c21bc8c50a962b121a7c18703921a9c2d88acd0a360674568834f02be138a1a7c4890a421a5429d85b50d4e220444187950d7e41bc3f28b291e1639a4562419d8aea1a8c21b40f38392002c079819d09ce03cc0e4800b033a2d240b3834f167e034c0e187191de224921a7c1c9001603cc0ce8b490ade0d3c5808197119e23440cd817b02ce16d43878521091213f476b8e330a820434087802924a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26841e78a850fe22caa039c1b70b6205a403947f186be1aac1e78b3b163901ce7d180d9057e01ca3d2c43703c2252c3d281dd12d11e964a589090d7617343f8800b07be190c1818faf138e283c51586a3030e0d7c4ac85370b5215bc66f87e50f4a113423f47f1929617343f8895906be2a1451547f1950a28ac1e78a7d143a16a45078e690fe21fd2542c51b00f2314253eca7d03aa38cc517866b0202339a53ec1971ddd296e0b490851ead036606c8f7e886f0784371894b14a610dc1e78a5b094d10de35d800b0cbe03d432184371971129e2d88351894e0d4458c885715f1129e4a08939094e24c252dcfaf0afb15f459d8b188afb1a9c2d8864106a21b042be893894a71b8c51685850fca3c2c8ef8faf1f0a2872518c43d08f527560e489d506162414914890293ab0fbc66b42f383920bca4ccc9991205252e547894a881b1afc20649c78a3601e418b8c4693333fac47c45858c8216124a5c1dd0dbe07244a58999138e0e4c1c68a0b1f5e286a4e3c1c9138e078448a49c783920c2c20887690e762afc50d81971ef60ffc07d83ef05ce08641c0499b8a121b9a4ccc1c912ef4a2c514494b8dbe25d238fc9a710ae267a06cc7190e3e3bc406c4945889e0fd42e8492b823e04946054923824631ba473cc0f11ce30f2463c8c718ee048c678491f88da43941cc48c7823a04546674805900a231a470c6271db119463268650886b00cc21a48d391c2216a097c12f24e5231e7058c5908d6381208bc8c7022e234a479c28b197d23860e488ca885b10ac2168bb2918f231c63848d399ba04646de47898c5a1e243d748c79942047c65f4017802e40a208bc125022e33a214acb9d179e0a545b547898d66105a02ac055179d194661a865101e909466a78cc1051e365a124c2491a6e31141288dbe8237046c3c48c44918b1d8c3ed46638c2e198a461c4b91c1122ee00692d6911b0a1c140488b827e413a444c0b9054e40923c4c7891b7921e623085348fe7017c3f94875808a458a439c28701e121b603192c290473f4c3358c671fc2208a2c5c58b1d5d1f2e2c687ca90b312c4760466f88fe3bfc3374833987e31741498c10906334945f3462f8c5e199a411c61509dd202616d8d9884570034115413380ce04ca402c8051c0e11b462b480588ce11a462d47958f2a38423f7c7ef1a820d2467b47ef868e0d34683478b8f163832126c24d1a9e30bc12c8d42849b1fbc126824f18b51fbe6f48251189d08a611482270bba003410947d5844e08a400b90f48f2b353c1488d9680cb019482c478b9b2a0a446a640dd8162045406e4789823a33721a9ce8b06a63a22179c2f905e623fa13fc28704fd0fce7e181d68237046c62c811f1839095e131861722ad092e1f9826a81cb011487b40e18096014c268400381c2000c072405580aa2daa124c249185e095c6a742498496092462d478788c2111a08dc127023633a23b0c6330ec11c063c3870121751e1e01b8eba8c6f097c02e813323ce18da3b0c2a120251d761538e5e8e9f14743a7422b8bba08aa3aac60b056630aa3a7c5110e9d03762fd849f01b91d3e28b894a81b702c408a80da8e6f0dac7df471d95fe086c53b44e589ca3952388c2fb05ee29da387c70f06160c2453b470f96e2251a31ac0770c691bf637e8a1d07e2283a2f0c3ef0bc11bf61f383eb14191afe17e82fb12111ad637e81028c6b01e453e45e187ea28721d7c3af169516162d68cde89fb13f43b98645148913f63218aa889c7031475a43ab87562ad45aa446394a2190452143af8c822cf21d5c6430c822aba166c5e10bde196a155c6350d71036629b895b075e1612039c5370b621c5438c871f0dde3bc43f7848312b601cc3604049809205c40e486be80930aac0b880490336035e348817a8093012415583d702ce0eac0e4804905560f5c0b882cd0dbe1a443708b470d92044c0b38141050e491c38e891901ae03643eb907d1cfa344c68b8c2519f211ac2e98059048a42e2166c2ab02e2066c36f86e103cd05c61eb82ab009205c41668aed0d4e118c57481690fd6138c495446380920aac1eb8171059a2bb4353846309c6057c3f5892a88c7012415583d702e20b3457686a7128a1fb4385846309c707240ef8ad488c716c449580d106060d44570875515b601e45d443f380823fd21d5c2f119fd0b361f981df07e60aac0b3804907ae05c40cd82cd02f602744c783ab12b90b361f982ab02ce01241eb81710336118c14382cd1e5e109434a8287244a29ec911903a88c70a1c2128cff08c603d45498c7888c70a1c69887d719ee1c4414a84c518f10fce155804907ae1b940b8c6e303c207240b88ad70d4e24a41f98ad302d21faa1f9c171039224a456b86a7050e14ec2d984fd0d2a190c3f5897702be06cc3aa8bb107e62b320b8c6e302e10eae181887882e307840e4816702e2066c0bd86b5032e2e342e687371a2a03440e1871f0fde299c387851b1dae2cda0b8c6e30d6a07840cd816702e20b3414381c909fa0eac79784e312920c0c068846289c7072435384e3158e231449c44e382ce1faa0b8c28702e216cc29d81c919ee1a5427181e10e2234241d58fcb17620d1c5458d068d6b1b8c35a81e10e9d138e14384e709c51d3e0b381c90e6e03440e187190e3e1c4c3f78a67160248bc8188b488e6f07244a4898f11f1) (ReplayFast.packedGroup 6 0x1f741bd82871312065c0ef84250b4a17542b98f3d0f7a0e7c2d988851d96034428e908f116e03ec0968e4b00e2082413545d58baa3b2c1ef89ae8e871694068851d211d175645888ee8453077c1438715062a1db411483fb0e8617523c0ca9f11f91d0e5e7918116e917562ea8f3d0f661ef477e839f14ce29ac49b829f0e8517564d283df11d908a60ef876d050e0c5438a876f083a27445ba85d521b208a4124476f916224bc1ef8af48edb0a1c18a83fd032e1c7c1c0474380ee4ad238fc715179e200a38cc10105c91bf637e8517162d1c5634985d68dfb14142888b1b1ea22c62253d073094d0426172874309b903ae24485232366042407546ef90ba072446646d795fe072450c468ba2622b9413e44458fca11143f646039f1617022ebc42300e61b92253c9b3094e26c22d9cf3d1c72299a129c59f04a515f62b590d28a9307d48108e4a8a873bdc8fa45198a76200a253d14f0b8623c42828f511369125617f929687c714642898b2e85db0bb424a43df8b62453c3d98e871dfa2c921e7cafb020224c21d8c35f12c60e144b2435f871a0e4c4fd43518d4e1ab451442bf80f2467a123ca4b03922d1206cc7810f060e1c72180d909ad068617e8868833b11bc2eb878081eb1e8c7f1406380c6396a06cc5770a91031636c86db0d4e1ab43518af480bf017c0318e5c80e7078412386df0dc60f7403981c903ba036403880c5057e067442f8861122a282c7bd830b072603ec7b4876d0ede1c4c38481a1025605ac28a8a4f01ea291215fc1c913aa0afa123c6df00e607241238faf151e0afe55f8a1a848f01cc0e48977033b2a3c03940c583ba01cc0e48a8f12e901ce3718073150a16fc06283d681e714b426640c583c201cc0ee86e301b201c436f89bb1292031459083cf1f5e002c58080d1030e1e942b781691882070a062c6e30dbe1e940db80c5137501ce35d81dd0dc60364039884d109e25a40f080f313fe0f74301895901ea28b4454858510561f945178f0b23be065c8b040f58b6630cc29d81bd100e005c43680a681e701cc37180f5079e3ebc0058a0f0c8603cc35185a9142e337a07ac0730dc6294c2da89090d4e07744b486bb01b228741ef86bf0b9a3e143fa87f91c861e4c384875309b628bc24482bf01ea150c1af819c81eb10bc4ac85a90ade1512079c69912b101ce2df83d703c201cc1f186e3079e002c35d89a101e901ce0f08072818b3e147358d6480e70f8c03986e30afa16d437186bb07be077406c8b3b07621734062835f01e503160cb8b170d32146c91a82bf0b1e165c24480c515461b5c92d92b119e1067634c9235033a122415f419d96661c7c4a28b4080e70f8c37184a701b2077403980ad0d761b8c1ef85b50a520d7c0ce83b115de29b458e856f0985067635d8a5a80e71b8c2d883510dc61aec1ef82030d4e036403885cd080201cc1d88aef033a0fdc17e82470877095c6e4419d95de061c58d85091e8e06743fb835f0e262c7421bc56f02d2068a039c5b50dc6215c039869915f90f8e0ee86e307c63ebc37743e383ba1b8c53e43d98c7639e215fc4c9057e132a1d8c9390392241a1c7c93f0392242a06cc1e1086e252c37180d903ba25a41c786df146a294c4ff83dd0712180c50789590a7616cc7d683b107b10e3e06c894b0dc610dc0ee8969109a213c36f8a35071e27fc1ee8389072a180c0de8a0f13ba25640cb83ff06720b74435438f81b21b8c4a586df146a0f8c21b81dd12d224241e78a1d071e065c2e6843b14560d7c4ac85a9162510ee23080790a362d8c07c86bf06fe311c1238aa2871f283c37e838f13ba1734101843b145611fc7248266887701e428d8eac87c703644a586e303ba25a4484800b06061b7c51a83e307be1a9c7d78a0f0b9a271c515835f08fe256422685370ade158206cc94b0dc603642df80490dbe03d41e789391676252207ac94900160f7c5338faf0fca45fc49840d98b7e012436f86e3129603641e7800b01a210ec07a865f09ce305c2e68ccd024e0c5c653443b8b6a1c544a586e30b7e012406c83cf001606f436f83030e32234446785cd138e2cdc23f84810ac6115421d868b0f911c664a586e30b7e012406c83cf0016268438ac94b0dc616fc02480d91f5e077436f89bb0ddf2a344cf40d98dc61b7c54585bf0092252c06c8b210d3203ce3558b1c81b306dc37186df07be2a2c4a58b3b01b203cc59f40d98d5a06dc2df80490dbe252c2da85cd0f4a14dc2d5816901b2071c15f87150e321bbc7788483201a256a545c1dd0dbe252c5a64a5b94b62d2442b8afc94b71ab40db85ab00e605a452d8b00950b1b7c51a47858c3e1e1403e4885916224f221bca8b12961b8c0ee8969086e27fc36f83dd146a1a9c442895903c21b7c51a85cb0b9a25a4426884f121206f45428a2b100e28b45db86410a2a37ca545c4370b7e0f5a52dcf93038d10de0f0843712961b8c36f8a3503ba26ec52d83cf1642444c3d24a5b929228d400583df01a23ebc580818714b61e9634c8b48886f1b8c0f084368e3f2c8c59944378f4a10dc4a58a8b03ba267c38f8a8d879e07940054a8b83ba3ebc53ecb3b134d06765778b17033a2c6a21bc7a50d76252c21b800b07be3ebc53e81e5126129f600589a19f5e1a9c53387eb0fca05a478586990fe33b9c57e44378b9a1e9421b894b079e)) (q (ReplayFast.packedGroup 6 0xb8c0b38a5d0f663a1c520831b079a15cc80a83fb0f6e1d4c3de839f01ae0bb41ac829f114629ac17e830d065e08140bb81911ef203ec7a786470e4e2c1458580710872114c1d34191a38606f40c882831f8505de33589bf02ee34121acc3fb079a470c852813c85db1e8c06542e39e7a1ef41cf87b11e16169417e8ee715863dec07d87b91e9e191c3938ae715ba1be457142a584ee070c06b80cb1e7a1ed43898573007a24b480a89371ef61ec407d8ce312ae065c409881107f606f43db875306720e043d1813d22c20e0c18d874f12a60bc489f428384f2188a13bd01d019504f61e6853b07f606f40cb8381067239fc09e41c38386147413b80cb1e7a1ec4785803d05c60a0c17e82a51e7a1ed43898573202a2bd40cb87b31d0e059c520831b06fa0e0475b809d0a320c3473b875b1a0a340c959865285c70f941fe80c4850709dc33280ca84ef070c065803d110a0ff401e80cb1d6e0274171803d019622140cb83810a3208c429d856900da0df418e837b2282147479e87b70ea61ef41cf87b31dfa3a1c3d88f0b0ebe16942d982ed061a108c13b887f10f60bf47f28fd50cf617542fd869f0d4218f410285db1c961f1c07d82830c410bb67c28a8685c7271456541c381963cf43d88f0b01ae00f40e182a50cca24f20e1cf85124d06ce29d835881971b8406581b301ae1dba0d9c1c30196035c59388ec819706cc1fd81bd01ae065c7bd80fb06720dec1c080cb05da0b8c41b83c1070627242e786468783027478880ca85c73c4404e81b30672065c8a083fb06f606f41c0838301ae41e40d991f70f663a1c0cb853b07f60e0473f833922820dec0de838307be10cc171898a85db032c0d983fb032e0e041bd8339037a035c47e87ff0d4e1f7c04e838311ea41e40c1c1830b09032e0d983fb032e0e041bd8339037a035c01e881f11d62674065809d0a760e0c73f899705da260c171c3cd027b1a5410e40cb83660fec0cb8381043238b43db87530f623c2c39d856b007a1a9c06b88eb103a206c7bd80fb0742169428e83df05fa1b54847867b05c61a7c35080cb0c7e18f409e42018a320e020d9c1b301ae23bc37089af03871a9c2d2914f04021eca0d9c6e10782035c44e88fc81af035c21f8f3d0f6a1c4c3d88f0b0ae6077c01e81c923c240540d98b0103923adc3488afc83673cf43da87130ae640540b387b31dfa390c74385a503921efc7f586a70b0a160457e81c319be2be485580c90c7616dc8d98afa81af00f40ef843f0d863cf43d881b31ef603ec09d81390216338c0e4866b15a2059c37e80d71a391bf60e4851116721a440bd88951a0a348417891dc836700f40ef843f1e7a1ec478581c9094e072415286fd02ce065c79e87b31d0e1ec478583870b4a1e8458d810b038e3e440d98e590db11e860cb85a50f4203ec90c83e514ae075a253cf85158910fe0e481df0b4a129c21f899f1dce1fd477e8e730d2226ea253c1c903be169445484a7134e3dec07d810b10ae26d2253c1c90b4a3e143fd8ee5094e15ac34889b69153077c36148859e7a1ec47858ee71f0a2aea436d2990b81215e28287a08d8324c44cd8afa894f170425343a987fe0ea221fc5a50392267c4db856b1dce0fdc35187fb206e3b9428b84a6807b1a4c01e43a9837a1c5421f403d807a1b0a198c33106f9083610d83f71ac500ee11e823324fa083401d83f284ef06dc81786a90d8209dc1d4471985fa1c62412c073229120860398de6885b10b482e445b885a116a1d8c1c907610d7e0e4835e8c6f433c31b43d78e2a0f5a06dc02d01b506660cc91ce8f5b1c543d640e584ba03921b1c71506c50f8638a83e087bb1c541ee47a58e2a2aaa3c1c71522a9136e17e84da8f03065c4be476da43e26022acc7150ab11d0e0398dfc8c630544318471f87ee2df227cc5a109f10e761ce8ffe8e2f01cc8a545d58a3a175201ec6e10079175617e832e888b141470c403d888a00f40ef85cf1e7a1ec478582fd0f023e147d7893c8b9f0bf447e44458f4a00f40ef85a50d4e173c17e88ed24960fdc33a84450d79173e7d782fd167623ba114c1690a9107961fa882c81a3065c56c403d81a200f418d822903be1dbc79e87b11e161e0428e8f3d0f6e1d4c3de839f0f623c2c38a8ee703ca29ac1868203065d079679e87b70ea614747f287b11e163b9c3de839f00ee0bd430f8727211a2c3c58280fb03c908a67d781df0f4a26bc1e088fc807b1e9406881df045200f2197c67b0c7609ac87d82ca807b1694197803d0fa615ac2a4c699013900f6353871511da14748a787b10f661edc7858e430ea61b547f28f9d0cf61a7c350863b0c7e18f401e84610c3e25e4101830d22bd00f64108699013a44d43e1803d0b9d0cbe4748a9f1309089e7c08716832b437411381951ef108a63d283fd032e0e041be832f1f5e1c542ea84250e3e080c3ee822911de209428e914f0f6e1d4c7ce867b135218ec73382c301de15222eac98704530fd44e840d185e203420f2ce33161503460ef876d0baa08a41fd81e50ede15cc79e87b10f7a3c2c1cf878101a214743a1812d01f601c47bc84250ace09ac77387828f4b1a643d1ceb701391e0e038915d020211f423f8b0f0d32147c7ff47819dce24da3b7c5a50f0226920f2c5b307be079447645d58ede16942ea85b3153e22123b6c22907fa) (ReplayFast.packedGroup 6 0xbf43518ee707ee1fdc3fc8f2d0ea63e7452181db12e60394513831f14121c54101810f0cf618ec8ab85e72235043e28d85091476292412b91e681cb0fdc42d885d061a0f341fd81bd1b9236bc36982750712087455b8a0881a3032c01d84a701a228344e281db12c9034617e851d107a2104421883f0b460c3411883cd07f606f40ed89651c5615cc3d887bd0f6e0574785839f0ea63f5433d832f0d421a7c31e863f040608142ed82830f8e0fcc16286208197244c48283f703b62acc472403b8dc600ec06589e5007a2a0a065c6e3019600ec07280d707fa065c48e838107ae065c06b80d10a32027417e898f03ca29847d78a6e81cb00ec4f181db12be23fc07289c513b5039601d80cb03b6257c4f188ff0a3a47dc3d98e431f5e0d644eb8feb0139032e01d80cb13ca00f40f18a8281971b8c01d80cb01ca035c53483d7123a219c77382fd07ee1fdc3fc81e50e261d4c5378f9d037a0fec087819514fe10940c38daf1ac637241dc866b05ea179c0e38201886e15220e3c0710c6a147c33740e580760f044f140cb83c600ec06580d183b6035c4bf40cb8076076c4af403b88461b8c01d40c5970e071a01dc03b0196035c17b80c504020a9403b842507fa065c1c081db01ca2d7440140c581ae0344024403b819600ec06b81db05ee08344e98b1507c60c443a880c4841b035c15282e303ca2bca01dc0cb021e10940ed80d707f606548e181bd041a228401d420d87f6065417b820c85eb0cd48e1869704390396030873301ca49f47d8909c854b035c0ed81e5135908060f2893a821f035c02440cb8dc60a940ed83fd087e080408789750196271407d8f7b145108061fe819707020bdc4b9820105ea289a100c3fd032e0e047bd8faf2182282421283951b6d043e1fe8197087e080404e85a9070238b43d887b71e161d4c26182f705da043a17ac3f5084a0bd2087cf85021e3e744b38a23143e28848e280ca89873dec7d785e91d4d10fe0cb8915122623942b989bd0f621ecc1008f0b1c8626647c28faf120d10ce28e91f685eb2f4440142a583c6076c21982a50b460bdc21f890512ca0bd471580cb021e28543db80fb14221d4c71984c2887f129c21f42a592ea15cc15244c39f3a284a253c5a3153d128e1fa8f831f09089e1fb8226878327942d183c0893700f402444338866278a203ce69080e1fda24cca1b14162a5c4ba443f922a0b8c472443394a22864171897287c72cb41f88b1487bf165c2c684cb057a13221e7c4ef09e2116463343c191fe276454f89e2874f12dc57842838382007c14142e386220fdc3a88162854b286c48a84c312e909de282851d121d070e33886751b7d069626482ad0995060e288818282ff0a646de415d9e721712087c309054903fe38a87c0807b0f3c0bf83c1007a043c07f92530f623c2c06b81c911be4b943f8410f85c60f0408785131c5a1ef41cf87b31c8615ac01e811302ba05fc06b85a50b7e072454f82fd0c8e423407d80711ef63fe455e842f02da151a087c0d7007a07240bf82770782169454f8af906e63c44567403d82ba05fc0de80d7007a072424b80ff1c5a1ec478582770d6616ec44c81a5021e3b9c92141a58b4a0f04176849701fe09dc2dd811302fe035c0e48a9f15f60dcc219816d15a105760bf81bd01ae16940e483a703860f7c21f83e30b8e1ecc3b382770d6616e43b2848302ba034c251842f0aa2057c71d415d87be09dc01e817f034a0e9c0e1843f0392035c2d288c1153e057457c443f8a761224895827687bf072406b817f074e16942be85c50f623c2c21f8f7b0fe20f7c24d85bf24920b8c24c449b953e2bda21fc0d7074e0f7c07d843f039216fc92482770d26237c24cc1c91dba142c0b68ace88e317ac2f8866709d910fe0e488dd165d0f7e0e480d7074e070c0bf803d04ee10fc24b80ff0b4a15f40c583df1ef63de41f290370d461a4c76e816d15790f7e35981bd0b763dc42a08489113216942e287b31c8600f40c580d701f60f7c32b83d31dba151421790f902be13448388041036110fe2df924887bf16940e4800b11b211c20e1c1c3079f1a4413b41c38b7e0e9c089853301ae07240e1817f007a062c3358c05079e0ffc04243cf81ae07242be83a70226070c0bf803d0316169421f80fb079e3de435183e507bd10fe0e485a50b8e1ec40898a9f0d810e9e1e082770b7205fc359803d0a76035c0e481d9127e1e041d3417f82fe035c0e48277087e1a4458e443f82fe035c0e48e2d0f66390c1718ac502da40d21e0c3c101ae00f40e481d911f23c44494410f88a616ec28f8e331ee2043c08685410052026451843a7874e24c2219c6b31ef61e0424d866b1725089e1138ee687bf479481b43c184ee1aec0bf80d7007a07240ec893923fe3ebc91f8930874f16944364173a22205760c58f7b07fe0574087810d070200a428c8173256d0bb608087b8853f1c7c7c08f46838f1c5455041c3a40248120dbc2fd020204aa0bfc29f05c609dc34883a1036e035c0e4817f093205b471681c30f6105fe2d281c702fe1262171c5bf01ae1a4c372406f80523af403742a58b82145c30f8f38853f076401e42778d86035e0ed803d807a035c2df81e683873c2c25341918ca60d020bbc2fd1a0900f6370803c819701dc1848726807b032c79e87b50e260a9401e81c304ee))) (q (q (ReplayFast.packedGroup 6 0x2c2149271243e0c5c18d83f503aa424218dc84b007a22d218bc3fb20c50bb62f8803b00460a042f186e10cb600ec00a802301e20c3420f82ec861b00ec00580150bc60b1c22f8715042d0bd618c8dc085db17c40118281045d0b1e3ba82c700150b26427830b100108be1649089001508363569226815745fc3cc400b81560724005820d0d321a44055803d02e202ae18d800b05da02ac1f589e881570c6c005831712c202ac0f089f7045e3dec1d480fb0216279c4f9839305ea0bec186422f8636002c11782ec8637077c055431783b202aa176c0ab03be0bb44fb81e101550bb617682f581561414288851713e627c47a889ee85db02ac17a82ed0ae617243d88f0b0db21b6c35386ad0d460c6c4f5837313d10bd600589e701564634176c1d912c102ae1ac80ab13de240419889f701ae002c5ca90ac81570cc44fb89010156114c1c1818b1cba0bd42b582ed154a27a2176c33113ee0dec00582ed0f7a0e7c3db875301560e0c229818b0ad224042c3851d2476236418b8bd50f623c2c5ec90511ef63e144f543838662079c1bdc33113ee240406b89e903b619b44b0435993d24a64176c33113ee240428e82ec8663409c547877285db401c8fb82f50d220c6a055c9f3120202ac198896081571424080835913ee0bb437387070f9e0dec45386d5015627bc3fc84850f2627c42da852909b50dee080835913ee0bb42ad92e70ba10d6628383418ae61b9c23242ed8af21a9c3b982ed13ed0cc68d8890103ba27dc197c50707de0bb42bc85770ba2156c055431f8a06113c1f786a70ba10c3620887690ee20e1c77284d885eb027400581c913e908a6114824a85a72cf40e48a42858b072451f42b791960a9601e884c850b22040e48838850707d43ab40e781ce12341ae42579b9e37343388dd08497386c33a8e1e845319dc70e410f9356355c7638c3081af1b8408780d7007a28a40ed897503be271448a410f83be1b8401e80d7122a00ec18d83f90606147421181db12ea38ac3d887bd0f6e0e7c3a98f7b01f61bc4671873124d203245258a3d148a13a428f91e71046418a06bc1df021e035c01d8403041b076c4c6410f81ae00f404e810f041a38b43db87530451043e0ed80d7013a00f401d89891c5a1ecc3db8e430ea6043c114c51d220108362a18906840f29ec392867e8403265433f41e5a13243bc84d41c780760c520cac5730ae225aa06bc03b01ae1a640e386a70a76065c1fe83811cfe0df41bd90a50d761a5434481950bf219044f885b703ca0f844f58631093907960de8382838f190c353819583b6035c0ef85a30d7a1fb477285a308663c24472403b83be00ea0bbc2f716dd058e21c852b0b0500ee370803a827b243401e895081cb3e144fe40d1960e3e12062c6410a2a0fdc17e86a3150100ee37180c501ca00ec18680d1027a3ebc01e8203165a257438a819707fa0e041fa82fd1b92238491b82c2827b1b8c06280e5027a00f401d80d103b6274c58a8187165a39a43fb87131bda01c4100413d8dc6039401d80d10406031418683fb01ae257458a83f705fa10ea072c6e3018a04f4514891514a2076c072413d8dc603447d780c514a2245450d81db0cda25d2068c6e3018a058c0ed80d1018a00f448a8a2901cb27144ba40d1832a031401d830d079a0fe41bd81db037a065c19c82dd01a22944576895d11c6274c10e81670bbe04f4333817b02ed03460ca83f90076065c16e837b018a00f4430837d027a1f7419b809d079a031401d830d007a38b443089150f7a1edc06880e4832b03140ed819507f6031401d830d03ca035c5768b1512ba071c4e941e5922a286c5058975038f0e24457419582c600f424c8a2882c70124528415d89c60a12062c6e3018903f6215842908f1032e049916a818b03140ae803d01fa00ec18681db032e0ff489c82dd09361c5410183311bda1a64038809d0d2e058c19490a50bf2032c064862d0581058e2d889ad0d4e08a40ca89250abe406a0aec0fd1f5e057207ec0c501fa00f40ae81db0e2a058c1fa9023105a08a48b8416392762bcc1fb82d281fb00ec0ae820301fa0f3406285b1061a076c1fd8ded23861a9c0b186990496027473389c10c761af41e887e504523c2c77389a282c701c41fd81db0b62026c12b915704c617ac30c8699013a071c0f283f702c61fd4721892522e237220f2c9a305fa08a45ec8d05212a4b0a0e3c8fb126a08a40c381958d32339404e415d81fa012406240fd807a0312065ce6701920ca2062c03b061a032c0ae83fd032e0dec16e819501fa217451382fd07ea3e146e487f90da61d4c1be8f9d0fba0e045218219094603ec3bd8e4b018a0d0207ec1950196057428e81db00760d94118828708060bf421987b10f6a1ef43db8f0b1f361c4c1cf87531f0a3f547f28f9d0cf6212442289670abe155c2ad86a10d3e18f431f85db0eb21f1c3108f4f00f246d42ae8ea901fa11bc3bb839a832b057448989071f0a1fec77281db241a23920aec0cb00760c341e683f923861f740cb8fad037a0ce47bd8faf03b60d6416e833701f602740bd815d10ba244c4b98a09043a0bf40b582751a09057671687b30f7a390c1cf810f032a0574038851d1fa1065641d881682bb0344135410f93322392072c39f0ea61752068d1c3040e081415b40cb80760c3406580d11432) (ReplayFast.packedGroup 6 0x273431f8577049616ec17d86191456401c2278ffd0cf118fe5178301060e08144ef457784961f3c1c38f0b0aee28cc5248a3b1df2113c3738d83144e03ec7bd86d68aef1f6477287cf070e401c5238a390b8215dc82345838496292451d878513c5092e1258a490a0228ea125c5170a0a28da073c00b00a601142958480801718d4125852b00161a4c29e8583041d002e29585bb03e2106c00580e70b1e122c1d480888c6b0784372424b849607c42dd8623083603b434984d1099a163c245848d0752458c198830f1cfe05241344195832a1722318c1951e29188e34984d28c33256401e8b468c0b166c12bc1bb037200a2125ce8903c221c2114c257045219cc12543738bce122c1b945f985a236622fbc1c9007a2d2a2f9cdb919760a2c6c845f186c23cfc74845eb9dc644d22f4c1c90d7d0a1e143874885870a1c16145e5850e421a182c2870d15002e182800a802b005400543f987f2002a0f2c28703c9178e1438d6c840f0a1c10343df87be002a1f9c3f300150e9e1d3800a807700ec00545d9850e46f21b7c28706dd175e14389c68bab0a1c41145d1850e198a2e7c2871175171e14387888b8b0a1c87445b9850e1f521d5c28707550b3614382cc8b670a1c79744fd850e13f22d4d2910015087610e800a87930f2400545a5850e2ec20d5c2870355161614387a886eb0a1c1ba4581850e1cd22bec2872049105e14384168abb0a1c8774553850e272a11bc287046d0c9e14383268aa30a1c46a435b850e0d6a2a4c2872489150e1438c2a8a7b0a1c3eb4519850e3a02289c28724a9141e1438fd289a70a1c2694503850e3f2a276c2871ca513a6143916889c70a1c8c244d9850e1eba261c287208112a61439182894f0a1c84044a3850e3f8224ec28713d91266143913088e30a1c81c43db850e0f6a237c2871cbd11961438e7488c71e34005445f850e39b221fc2870f990cee143833a88770a1c626430d861a002a219c64f00150af615e800a85670acc0054205840a002a10bc287042d0abe157800a85770aec00543d387a6002a153c2a700150ac6158800a85730ae400540ef81de002a154c2a900150a7614e800a85470a8c00542a18542002a13dc27b001503a6074800a8407080c0054211850e0842109c2870425083e143820e86270a1c1894315850e0c5213ec28704f910ae143866081ef0a1c07b42cb8596002a214c65500150b06160800a883f0a1c32d430f861e002a13cc2790015106e32b800a8833065c7db441194be1202076c0ed00150a260008bcf05122e7211fc23f14110ff648e803d11fd0fee7068d4d052e36f2141c37b0701005600a828287f300544e143f3802a1e9a1f4c01520e101be00a806e81d7005407543e1802a19421ebc01525850f3600a83f2843b005410e43cb802a1f221e4c015170d0f0600a88068773005443543af802a154a1d4c0151f850e6e00a8f4c872b00541e5438d802a12a21c1c01520010dee00a87e086e700547f34371802a3a6a1acc0150d5d0d1e00a8a5486630054343431b802a393218bc0151c950c3600a864c85e300542fc4029802a00a2176c03d14050b261788dc0858717948dd42018076080400542a58da2175a148c34500910a16580864115f10a061d58463007607241d7426fa3ca2cd42808b42849f480c9248946807f181401f824f08ce414c93d422580760bc4005420d8c8a190c58541f7807643ba0d3c03b0dc2197a078c95501e21414284895081e325544a7851d169d022600a8fb70d0d004e0788013054a022207ec1c9108d004e07880890d8607240fa81f7002603f442381bd0d660f241ff8adf107d004e0788285034e072404480250026008400d88150d22215481941a783924904106883e811303c4044884d034e1b7c0b84089834e03c414281c9004a004c01081f303ee006c1128089032e0dfa112c1c924521b7c42f41a781e2234a0d1c1f503e245f481d800a83030b0c33f800a81fb0a14078c4230076002c07e826f03ea07dc07885f303e217940d3818103463504148865b2289069e00a81f503ee0efc2fb85f303e20094009802103e617940d385d9044a223c1b38b7684df09bc20d803b001607d40f886c90cfd09be0fa85f30bda199c6cd85f303e617b43338e0305b235d20d3c1f503ee07cc6b441a3830203f40fa81f7077e07c41d185d8830303f40fa81f103ee361c69783471b1103f601d800b01e221f42f981f50bda199c13783f51b3d03c601d800b0be607d40f885e50dc2196c20c867e804f00540fa902080472b540e48a08802b2c440789275002a20a40e48816803b05ac43b401581e2008c00a8027109e03f400e87bd1ebe4294556884281fb03c40118015004e213c16486df10c2429442180758d4e0fa2013c1c902d2059c46486991105008e40081c91015007637788d70ae614742e1401581e249d403a80150a7a10ac00e802300e2029c07e84f70a4a1bbc46b85730b861ed438981a3030215a2011c0f1004607241b88027007a1bba013c0f124ea01d42148015004e22b48d08179117e309c28d910b0a4230a2011c0f124ea01d42148015004e008c00e884f03ce22b48d090a502f240cc428884300f2146c1c681871852069c290885281e31b842f1803b0be2196c37182ed0bc600ec2f8802305020054078830d1856085c38a847111b6)) (q (ReplayFast.packedGroup 6 0x2de20f7c2f303de16040f782f30b1e158c2c384d109d2011423e41ef85e6198c28f858f0ac6161c38a831509a2182c23e87550b8a199412e800103de19e6335861a862b198c25f804b0e2a0bcc29581f10a82158c23e8315051a02e433c8028862b098418a4679a2ee43c2337c0010ccb2dac1458bce85e7198c29585290b1e161c33284d1056614fc152841b0a760bcc91046658cc614a429581f10a8215941f98665012206c415d82b10a7615042bd82f3840600ec5e782f30e1e125401e830913b9199601d86630a5214ac0f346638ac611e2330c09d136e07244b8465f80ea264a06aca9314860354489465b9b2a23cc6de46578b5e16b4528425984b2203232ad09b0ca719dc6e1464f8912193a328c4ef09e21164333464f89de47f430a8e928c9b37ac1498cb084ef193413b8509149118063008a7f0a2a2472326c2771225191e37089328c7f09646f54631a59a21cc26380b71c4a172636385a4885718b4305842a8a274b345b5883125a111162838513187209f2218c07513fd100e04e8ad28783044c43943ad897e4b32176c04913fd0b9e0248a0882e739443cf843081cb044c9664075839203944fd817312c601d45048573036a218c2e441b58a22147428b8505140606d4481407583920784481830b02e603944b189fb03921b7c03a8a0a82e707240b983ac836b28047a88a0482e7072407289fb03ba282428e8a9f154a3b9c197859d0b4215c43fc8a05140628043848753247503960e482ed1ef606f407289030c62065c009840302e6079c1f781b505ce145428d86df140628048f383c10e990b9e93b92b309d62ffc2b441b5940a19ac5ab4173832e18c41c0821903920bb40ee8a091ef603ec07289030616004c19783ef140a0b9c0b981b50e8103960e484450c62065c0f081d91412258c2b981c901ca1fec77288ab20e638b41be8a01140647bc5034445839218c47bd81e1021604ec5048a050cd60fbc22246358b422442318c40307fe4a2c18345df9d2200a21b9c5df06e50a3e1478700836f14240db45efa14606021e9c71507a5090e121873680cf07cc03345e78f5a004a2ebd03b058117063c18012843b470c10e42cb94f60b2a2d1cb31039228da2c1c5cf062d0a360008bcf051a2fea2bfc1f50bce17bc316876c87a70f4c22f40a7891216d40534171868a05c214bcb9d17f60a5c5e744d782e228aa1eec05d004d09be137858909ae0f7460d43d3865a1652137c26f07a513b662e8c45052e30ba24cc0bf09da12622bbc41b0999152601e89dc80cf02d4033802889f30dc41e344d789ae1cac2c444df97ae166a26bc72b1255134e57f803d141d12564a3803d1211120e2a4814e81eb0c0c2da84610226066c24485210bae029e03180f5014d018e02e80628693120c6d58db706923412241c4830ce6347c6f083491bf1120e6fd8de3069234821f6c1af03cd0f7608f8119181909be08e826e87a731d409389228763144428a8946858b144428282c507610ee61dc8b430a12251a1dcc51d0a0a250a1d8c5110a0a2ce21c4cd8d1bee0a4c65b4183808a134a098c1c91419008e38a80730262108c0114131807a108c098871513fd04c60e484030e2a0e241ee8a0b0b4604c41d88a010772060c50143b98a7606f40e4871500261a2478183b9083227ea1d8c71503920e2450585a3081617021c4c69102610bb60e4928b13f906d67728e2d140d04c6098803d0e2a281c71687b11e160392098c03d0e2a04c41c4856b036a00ec1e989ff13f64bb450541b5807a0e240da82ed0ad61c544fd87d3141506d62cf856b007a1c544fd81b507da258c24a83ad83b2240a1c4c03d0e2a281a098c03d0e2a281c01e87151c5a1ec43de83871e163d7c098803b13fe0e2452c890287133dec07d810b09be2812098c03d0e2a04c406b89fe85db1c5437089fe826338b43de8f5f14b23dec07d803d0e2a04c448182ed021613e45024131832e00f41d68f7b07fe1c5448181390262002c1f78c84860f27f40e48ac484df1cac63a81151949092e58f81c9144d08fe305841e832b38046c8828d1b71039e1d8896913fe0e2450740d98d323a2203ec60b050d007643283c507fe42ca005c1df0c6a1b7c07386350016014c348804b139a16ec0ec801d0e2a1b4424d84cd09a213dc241807d05f603645248a3b12e628242c1844f0726081426b90a90f2d036624d81950f7a3d7c31f88f712d62db4500407d8c3228cc5178a2b11ee401a00ec00b03b2039c31a80530d22012c4e6801d039200f4137861913722cd45a189c102d2113c11f8a7701b201f211fc1c904120a4456a401d8c6a002c07380530d22012c4e6824b003a18645198a2f1456401c2bf844f0f6203ec1c38f0b151241945078f7b0bc1007618386350016014c02589cd0d22039c2bb81d905f608fc31886930c9a27341258647003a25c2326ca010c3e275a323c24b1e26291c51c878513c118c6029804b139a092c0ec82090c8e281c4b8863116d9191e125801c8c7f25bc5b68a04803b401c3da87130f66390c3d883870b7619ec31d84d1090640d489a801d238225aa00ed04708d625bc00e8a04847f18d40058691009e0c1c0738a4d1476187c4f181d9041225cc11f8aa714110c1e31a800b00a6012c4e6869101ce15dc125867d0c7e28cc1808307040a278a31fc0530096) (ReplayFast.packedGroup 6 0x13c27481f105aa044c70882c900da35cc12d90cd00320b7c70481030106118413f8353096a03aa081c0b102050b7e02b80b108d6497c081c6f50e0a040a164c073088e33ac2818c5d09d2117c66182d50c223824235925f0dee1de496a8494829701cc26a871a81bf01cc70a406d85aa0cac039803508e2346201ac07305aa0b7c01a814b219e40fa01ac07305aa0b7c12d8e1108be330c01a84e9088e33ac058811318ba10940a683131c1a11b470a925f219a1bdc035806d0dfe1de406f92d5092e0b2470442df80e635cc16a82df06570c3c27e42df80e635cc2818c5d088e057c2748ceb022637ac0cf832b05b60b7c6cc8e151c020ecc2534503828e0b5227ec07304fa0b542238ceb06260a7440444e980e60b54274814718b913a60398e1100e618fa24ac14d1c19117e0a082d580e63854039845f05aa35cc6e08495246e0b1a24ac073088e33ac3ae85f888bf01cc16a8d73246e060216ac073088e33ac16a8dc0888f04ec0398e0d027207dc70842c99cba3ffa13fc07308c211ac2238e0884fb01cc01d842505910966039908a83d701cc23881eb04b2175a0f5c6c900e611c430382ad050e07ac3f380730ca9007e13e827f003e4a8a21ad27d06dd109e75891d686c3010405a83608847002c0f342ed80ea0bb2018c031123d10860ea8cf0883f181c20a41938d06064c19e44158c5a107a1c4c66b08090d6e199802886ab30246038bd88677165422f432b9bd634646ee8d7318ba0904017805925b9070e0e18e0b0ce636f2191ccc1101e36fa190ccc50516366a186c04b0c1618c214bc35523a10a260d381e5007611c434183570d9248ac29e8d3083cb109401d807303ca175c16582598c5a1b2428141f78ce219dc6e041e5807607940ef92cc83cb109401d807303ca060414b80b903ee0ef41dd888d0c6609620fbc42500e607940fb818084b31094256822883cb109401d80730d92181c26384bf061a108414485a50842077c212803b00e61eec05b81cf06de078c0ef8425007601cc0f291ed04b2046c1fe430d837a1b2420e803b00e6450c2814073884601ca180c31b0c2a328a179c5731e51019676b806480e701cc36686e485a309dc50e830b07d60b442ab85730ad615c44b38a25143e062c4fc8277143a103c90d838513b644b421842d184ee28741f58891218509de0ef89070dc6289c06b8a0d03b619b44b3427392d200f44dc421b80661c7401e821a84e305542bd421b8436283a122c27703920ee2115c3f5134d030e0618e64842329dc0e489e2841f00c461d90be83eb0c0405941ed83e207d40c041eb897e4b3a0b3c4e7039213f206ec9310a122bea066c5090a362cc2059c0b3019a24e2059c0b31212037447c803d02e224a47d781671261033605980cc82cf12540ee82d11212252419586a31069037624a86df121200f40b88699125103367c28f0b121249644a440b38dbe1252040c68d06190156179815080731b1435c40338a9229da011c41507121d2c059802311ce1e9465882931b11008e05980550e961054019846b019a07ac14980391ab61dfc6c4825b0df61c54011835b042233ec2ee8ea719b2045402b80dd02ce02020f5cc8b04b632c438a82110456083a066c0b300aa00cc21385fb082a07ac3098059019a4b641b281ed192a189416c8271196232cc011833b064232aa0f6c0b300aa0164122846b00661d2c01c877f0df6020c0b2c113062901563a5841502ca0a4c6c580551b1105963a58415196a325402a864c819b1cbc3bc86450ba502ce3a584151b1e32e40f680b31bd6008c3d2805511ce37bc235802d084e17f469d84710462096c6868d7100b209cc39780cd0ef2059421a427380b2184c0f692d906ca09cc21d8dd506430c841918e3c86971fbc1a544cf8bde11ee319862703010e7642f81c9119d0b461ce82d10dc623ea1cec8f1039223921b0c05d00510b4601e88e48577023c01442af84b60c62152c581056108de04e8b1c8307158c23f40558e2a14f415740018306014c29d8fff0b1e15042b28587000201cc38a853d00760aec152920f099e11dc0be847a8003060c29d8fff03e2163c2a08055046e000420d835d07e6032c34991928003158c23f81830a763ffc308858f0b0e11942a182d10002222436484ce846f158c02a847f030614ec7ff861103e2163c29f858706c211942a182d104ba0004444857f099e0bc411b861a86c3060c29d805506c2112c5bd43618306184429f853b0d3a0d841ce8055830611dc2b284e906c206c40c1853b1ffe12e4294852b00aa10940f344e98306150475181830a7a00ec29d8fff0a5214ac23b856508f706c40f3439d80aa14ec7ff858f0ac6161c1ce82b1099d0c562128d22800314ec000828d08961992168c5630a5646520f7c1c91489060e0c1836103dd07e65b581f9179d07be27481830aca0c540d8856308f60b4438a81ef179e053428944e98306159418a81b10ac611ec168871500762f3c0a68fde862b0b4430781830e2a0c542a18bce862b0b440c18715040600ec5e7814706310b460c18715062a13a4000866303e234d4168466383060bac02a44e983060bac02a81ef213d015638a805483070c540c18315008a13a4051916289d300ec2b1831508f205247ef43158ac611f2179c5930b2214fc2a083c5078e0ffc19f42d185a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc0fe436180e61df2163c073058d0d4e03987e6842b01cc10a434d80e640fa165c07305950d2e03991c2868b01cc1a5433d80e6377a195c07321350c960399096862701cc2eb430d80e63db2182c07319810bd60398bf885bf01cc6ff42d980e632f216ac0731b250b3e0398dba859b01cc5fa42c980e633a2160c0731c1d0aee0398dc2855f01cc62f429380e6384a148c07319890a260398d52845f01cc117418180e6060213fc0731bb509f60398dd884ef01cc5fb425580e63452122c07316c1090e0398bf2847301cc160423580e60f12107c073078508360398dbe840301cc6de41f980e632fa0fbc073182107d60398c5883d701cc65041e980e631120e5c073078d06fe03983be832b01cc61f419380e636b20c8c07319b905fe01d86e1032204d429e817f00e6007c13e841d1eda16542688280832301cc09a86e1007614f400f80d71e7e064420e8f6d0b2a13440c94191807605fe44b823e826b05fc370803b04fa065406b813503220a445284195832a10ec01d419580e600ec20e801f1eda178a0c9c07300761f8c20e827d028a064c1b3820c82ff00ec29e81a709c634c20a5c299000903c60788003800604f6039817f197d040e3218004809701cc0fc401f883a012c01d814b003d012e039801f027a040c21281ed083a0b1c025803b0aa6077c0cb8582803f1b8408181bf00e600ec2128103003e10740ca86e1039600f40c883e2839701cc01d84250206007c20e819507e209da00fc03b0aba01cc00f86e1083a1094081803b0fc609f40a2819306ce06fe0c88a1b007a2c520c9c073195a0a646d341918076190c13e401f803e00ea0a5c19706090516039803b04fa20b414c8cba827b01cc2128103040104d63218aec82071b840818073026a00ec03e81df17fa0c3209ac03b0c16105403e8289026a01cc01e8425007610742f981df064232846d38d810746072a09ac073084a0a24305803b082a10742f9807d04ee0c840f4410380e60a2421286e1034e00ec08185d7098a131c166860703d60d8c6a341038dc2022620f803a810f2cd401e8a2a80db072401e8b42809f122490a402580e60094364822e804b01cc364801d004a06040a2878b00da1e52012c6c900e606043708d23003b01cc044801d004a106c1178181009e040c04386930fb6004c80183f30c6e064c748410380e6106c00e8025045e03b401d8103026a1a4c1a5807512520c1c32f89c5059d04d6044801d0269040e044801d004a040c09ac6830d260642081c36300e600ec0ee834b0085038e53681c913b50226349807300260074012841b045e03bc07480ed007616ec1d486df008607440f3900306960cf40a886c506e60ddc3f98f71095a022411a80e281d737d46fc86711bf50076349801c80d711742b4806b0c35007603980870b76009420d822f003a06fc359854101da00ec2568f7103ba010c33580e3848a016c68e408780e6106c11780ed00761b7c0f3406d8ce2001202dc0731e39007603986b3037a0072012c073083608bc012869301de1a440be404f80e6106c117803b01da0c640c040258dbe0092021c43100ea00f456a402580e605540128541083608bc076837302a6060401d83ed0632099c73f8330807f17fc11c8ec4806305bc15d401980e632341498d5c800b000c002801904fa02cc0e486df122a0fbc90b87fd1ebe1032001c27d00e600c46e08003000a00640fa40318062000e0018005003200fc0c5813d01660724489851100e600645fd8e0d0a6a3b5c298403f8032079a001c073009e010c002801903ce02cc0e4800304620bd403982551bd5000e03980050032066c230849707fa028c62e8c2d010e382437b87230dfe0e640018d51198612e4158803e809f01cc7084043800a0064021838f01660724489851720ce22aa01bc0371dd9010e00280190bd202ca01fc1f71c19001e039804b01de128c0c0400580e6001417e8dc0800b1094039800718ba0014708400780e638540278ceb0206330c09192b31c190016039804f19d638549598073009e33ac02e806d1ae603ac70a80310206330c70681d51c02016c6a8822f006e3bb486287210e520e8439687450e0637ac1b58043048600fc00280071c120c940238ddd004e0ccc19b8abd0a2a0724071405b803204d2027c0730062040c661806d1ae6006402d811518ba013c09ac2610631013e0398cc31aa208bc01b80eb1c2237ac02787210e5a090c7df8e0106ca0da46ee83b30801040e0398e150ec236640368d7305b238040ea82db19d500fe28a803e81d7006463d406d80e6385400c90cf18ba109403680eb055e040c6758115198601cc70a90cf18ba0064157810319d6015c6a88e110bfe0c64118813503ce066c107846108d6230c29a413589ee2092081c0730c2e04d4272822e81d701cc2128e15219e317430b8bfb1c1a048c08e8cc319d604cc75381cf1c2211b407585cb242503ae0398e0d0032079c621851d2492020e0e48a3a80db1094018404380e601746a883450a960d340098d190086055c0138361045d013e0398d511dda384201ac04d093900c600c8d22805b1184882401980e60b540a6903f00e6140c62e82d509d2384400c8d51088e33ac02b8113029a3834018845f0baa08ba00cc07301be19ac0a5845f1986140c62e802d088e33ac02b80351a32) (ReplayFast.packedGroup 6 0x14141a0438d87620e5428e838e84f709ec13c838c86530e3c03c8328886b25b40e4832888470ee4719824e8007000c21140438006010a176c00305d9086e001821a84e7000c13941678006059a066c003019908ae001822a8863000c32f40b3800602ca06ec00301b90e76001839c81eb000c07a44258006134a20fc00308610fb600183ec883b000c30c424b8006092a1d8c00307610b1600182c4860f000c18343b980060ee2073c00301cd093e001824e850b000c142440d8006234a169c00305a5101600186d6848f000c123440180061c421fec0030bc10fee00184e68013000c00443f1800629da1edc00310990f56001882687a7000c58043d18006224a1e6c003159d0eae0018af8872b000c59e438f800625021bfc003145d0dde0018b4086df000c4da436d80062bea1b1c00316850cfe0018afc8677000c59f4329800626ca18ec00313750c6600189b8861b000c4cf42e78006287215bc00315dd0a7e0018b188533000c4d3426580062292121c003146508ce0018a0e845b000c5164225800625a210ac003146908460018ad48417000c55e420980061b920f6c0031641079e3d58265006507960aa91be83c707b426281a283bf3ac40edc53b00023a220e3c003056d027e04f8076838b0f541bf41b587e2069e2408076830b000c51181c91635028e0518076826b1224490807681e308cc01940e38a42029c0fa40c5840609aa036c00300da28ba043c0030801020e2078a91081101de03b8087010602b61f7891b14c60bec2ab8579252d021e36f807703922a3c51e40178ac6163c00b8bfe80ef000c03b838f03c2021a03bc003010e16fc03b86df09ad01de001808705fa02b4066807702021b9c3e7867b1fca17ec3f287991456038c59985ab117a22e436f8b370d4e43fc31e80c50fea1fe43c984dd0aaa156c22880f115ee0a7c538862104061f1c2ac85db063a14e2078c0031f5e372c58b40c580063b9c7c280f0815b000c51580e31666021c05686df018a2cdc06481dd0d4e2e0c4d8863b0ade05a41e840c58006021c51586df166e031457b8faf06522c5a062c0031456038c599808703ba26c40b485ab0d46071449240ad800628ac59780d3015a2cdc06880c501e32c5c7d78af681c7000c0568a2b010e16fc0b88699159902b636f80868107000c0418b3480ef000c2d140758006079a019c003006607240718077015a084407889e50fa648a42b580750d322782078c0030066072405682111dce1fec7728e2d01e1038e0018033026a4a2c07141358066065c1f783ff04862e8a078c69113c100ce0018033015b000c07881c90dbe29e405681350a4a14a453a882b14e504d600180f10392078448b813514ea142409e417f8fea1fdc7218713028b061c29b856f12b610dc3ce8560826b000c05680f10392078448b813523ce38cc0ea81d321820e0418c82fd14ca0fdc5e88ed6826b000c36f80f1039229e40f089170f1e29ca056c5cd000603c40e481e1028a04d40cd80ad122e061418c8fcc828b000c538851b122d04f6001831905fa19ac6e64135800603c40e481dd12f503c636f800313ba2a3c4f240df840207a423482ce81af010402282ca81ab000c2fb8a34810f000c0434089800614245174077800627640e48a6480e7063c0c4833e8097000c516803d05a500ee09e8004803f000c00f90d1058d007e00186e5003e141c36486c50096166c0de8444803f000c36586e4802f0754277400383be1b8c00b86e1003e000c044841d03ca06fa00bc003084a060416580b90076005c1b7826a802f1b8400f81c7000600ec20e81e5037e005c20f82ca802f007c20e800303ca06fc0e3803b017216cc1a28363002e069c25f85d9000600ec2e782e7007a035c0da89d7045a349a00bc00303ca00ec0e3801f083a06fc05c85b306c60d140ed843505ce0e6401e896313ae01dc4814003884a037c00b8135000600ec2328647083a1b8c14c801f00e60c342684003828a04d406f80170076000c11e85d102fe15440d380df002e035401d841d0dc60a641e984f501e105fe00b803b01be051400185b90479000e0d38145026a005c01d84650dc649c43008002828b005c01d860f0b8904d606f801721e1037e00b86e1083a1b8c10a801e81ab00ec37185e50269005e20e80170dc6007a04ec66b0451005e01d8017111206fc04e83950875027600b85810075005e01d81e3003e0a640de81bf06ee078c00f8299037e04d41ca820903b606f4370842503e200ec1e680df07b609a400b807d0cd6175434c81451c6613dc04e80d5007a38b43db8753044a43fc89f8a4481ab0eac06a8c8f194e32bc1b6916e81bf078c06f801f053206fc09a820b00761b8420a40df884a037c0bf803a81e314c4078429986ae04d20bfc2bb05320a4209ac4250dc204d479f817e80e701cc19d43f180e620120e1c07303850c860398320871301cc1c4405580e601521f1c07310650f1e039866e878b01cc202432380e60c8a0f6c07303d90f0e0398652877f01cc26743a780e6196a1d1c07308f509460398250851b01cc146411b80e6046a1ccc07309d90dde039849886e701cc27c436b80e60fea126c0730499068e03981a2840f01cc103436980e60e9a08bc073022d0a560398294849301cc124421d80e608721b3c07310c90d96039891883fb)) (q (ReplayFast.packedGroup 6 0xb946518fa304da08d415b413d8b6a0bf443484db024f14a403b41238246304c08c8c1e824704740918c72822b33b4663811518c100fe82b803e824309bc07bc14f0159016e02d825481bf011c348860d1d5503363488ffe8093001c09086c901ae0124103800702421b2406b86228003158c0008d3509de01dc06f82ff019a09da06fc5930b222f4c5ea846709bd03562c781db099101fe0298371084d0126024807e8117120406f807680ff048404586cb052a01fa045c07f0c1604840d186cb01aa0f1c00380450b8a022c00582571d2a39c206ac07f0016428203fc121009201fc16580f7024d01fe0908049059604f403b8e8b01aa01fc233803b0292001a09ec1210092002c16541378aca2e12093c6930a3104860038147062903de050800681e30dfc282824281ab0b640a582ce80ff08340a58304809304fc003403580fe072406a807f039200d419d8049048e03660f08b530159012606c852500fe072401a833b009213cc77f813720da1ba4056404981b200d42df807f0dd61a6402440cb83aa074c1c0403581b20e742da80cb23ce38cc0e781d3006a15041f4843d18c5032e0f080ad01b214a42da82470a120bf4080866b027a1b9c67880cb0f9e044482c83d90cf503660f080d900fe07247858f8503da3b9c1e985bf1f5e012206cc0ad05fa01dc28d80f1048e01fc0e487070f9e19ec31d80f701b204b207bc1c90192034c5c1833a81e301dc03f81c90a02078405681010dce1c1c0db80d980f2077418e40bd83c202b205bc52500ed01fe10a807f016e286c0ec81dd015a294419782471dce2a9454f851d0ff215c42ce85a10e121d4c0fd40b780fe02dc05dc1d9015902de03f81dd016e01dc52890ad0f7a3d7c52c8214816f01fc0ee8a5103b202b40c78215016e3b5c1978246816f01fc0ee8a5103b202b410a853b1732293a03fc07f143625d410a82fb139e085203fc0b700fe25d40f080ad042a0be410a83ef1ef603ec0de83ff032e3c6420f8393081e10243b486a50e761bb411a40b780fe25d403a8f7b0216091c07d834114a101fe4bb821480b317340fa40358ad23b5c5b9403184d60924019402f89e2123c1a3402384c603c200fc0970061003e2cf879a800f001c18a8007001e05340da401983ea03dc164400f8176001c0a0800f003208bc0028007003e05342ea4019801e00143218645006a048429e8019005e008c1a6402f8a7a1754011c52b01b1006623282310a7a0d5c238800704b6014c00780050c86191401a81210226008c1f183650032067c017805900fe1a6437a8649048214ac13e867104fd00d6306800f006a14f4029869b20fe1924755852b236601be335834c806b003c1178005049a00cc1339237003f0a4414d8288801f1b243048287055e003c967843900ee110425b8609006a007c0378699042d01be192846d04a100d60078609082a1b3c29d85c6801f007c30480351d121124221800f0356049a01ac007006a0c540a68006806b00d4037801f000e182426080b703be06547198389016e18b444684d903061b72037c06f0b26182401a84c1016e02f43258417004902f600f860900de105405e4195a17a049e01280bd850e0f12037c609006a10f4257801f03e2084c10b86c9082a01bc05e85f1132101be003806f062903de08e811503f101be003825b03e239040e681b900dd02ee18a8006816f164417a4035803e1824003843f259e39c481e8fff0c560c9449086df01e5007e2628007259e0dd426184a902820f82003c01f000e00d402684c50c12112c2c280f7016e02ec967837506b21d9208dc47d00ed00d600f8035028606d2079c2c505a613ec05ac3630392292201ac1b5000e0eb400f40078236049c00f8035016a07ac03b800701e600140ca84bd0a3e15f405b926f1c9e111a0cac0f3259a007a093c00701e6007c25c92cc823703cc17780ac816b00d4079801f11120a3201ac0f3015a0bbc0c0801f08de0aea003c0f3015a007c08d8035259a127400391e7064d00d600f80f3015a046c05a8077006a15f41b5403581e600d4056801f023602d4093857d073100d6056811b003e00d406f40f381e6059e0e1800481e7050c00fc0f3003d04860f783fa81e707dc0ca8005024203cc36f816683ef065400282cb058e048423281f7048a149c2238fbd04d109160ca82c7000a04840a784a308a107de0ca82cb000a04847458e890b6e46cc00f852d0cd611420cac24506260b340fb90fd03ee01dc122832303d60b54235819483ef091416681210a560c4c305843f06420aea0cac1f70516065216ac2d905160b52166c245062606d429e82cd1ffe1a6c96782cd836a0914189860b078e130416682f58b321722166c121029e06d41228313039e077a122c1210906048423d84bb096e14ac03b84691266171c12282cd08d60bd2234c12108d211ec10484bb052911ee96790a10d9e0a52234c52d0dbe4b3a090c0ad0242173400f445f8d660822223c2bb0ce60a4a0f5c1e9088e0832090c45f0242080409181ea8243049c09081f888bf07a40fa812503ed114616086750575111e23582ce888b08041068467059d0a5618982950b8d10ee16591790625024e049807687630acc26643958a820f5a059c45300ed02b605981c9015a1b7c5478914815b02cc0e480ad12250e3e76b80768683) (ReplayFast.packedGroup 6 0x65629180ac827704ec0564143828602b20a6c14d015905060a080ac827304e40564147828e02b20a4c1490159061e18780ac820f041c056410b821602b2082c1050159060e1d9827a81030124040417f8d6e124a007c56b001d00e6340803882ef05148fd40d58b0e03520b9c42b055105c62d0865682db01242bb407d809201f20b4c049047d058e0a2835c82c30124967414f80920b0a0a5c0490bb10516024841a81531184054413f88c214ca09ec461088504c6230844880ef11fc03b412988f201da07ec51f00ed03d623b807681c710e403b40dd887a01da06cc52b00ed034e2938076812b025403b40cb88ea01da064c47300ed026e04d8076811b023403b4091812201da04cc09900ed031e22b8076815f115403b40a7861a07244b240a1853e07245104087853207244b3406d82620ada034c36f039225ba02cc36d03922852021c3d503922052017c0fd04c9002e021802f0392029c1bb849b001601643cc8f0b1f0a3ebc0c24059805e01b402181c9124a07741b7402f80da01642e5802e80b31734036402f80da0784056800b093601a402c808700ee146c0cb913903ae0f9400b91e3242600ba043c06d03c202b4005806900ee146c0cb82c109d609dc2b44069832e44e42928ed70a82163c4908e31021a032c1c190c080b301b40ee806d010e01dc0dc81bd03c201a40af80a703ca05e47d48051015e02b428d86df006a028402c80d30c8205ca02cc1c906520162057c5970b1a424a053c699093502860e482e9068608da034c06d010e07240de8069006a01dc0f080ad0a3607443c78743045601e407180590d56253417440878b2e02ba042c693041101b603482088087010c01a80698d26126a021c0430d760822032c0770a5e02b2021c0d9017a002c021806500ee14040cb84d50cd604042e68c0508420212032c19709aa19ac2da852903c202b417e8509020237346028cf1062a108420c81cf255201942b4837d07f21a140344043809616fc00581c90d7605c41e68faf16760a7a005c00b0086012e36f80348087010c05682fd0016029c0e4804b0336061c036808700ee01e428d81a11dce1fdc3fc87130e1210dc846837701c60ba2043c06d008602b4025808705fa029c77387f90ea63e741d282e8810f01b402180ad009616c400580a70142021c1fb8ee70fea3bf43a18cdf0ce20b7a050c6bb0b7e05c429480a10a52066c0e48ee70d4e0b8c3fa87f70ff200cc72187130f261c243a98145027a179c1bb84531c66479c66481d303aa043418080ff070502860e484031dce1a9c0bf406d80161aec2df81710d320bb2025c00b03ba002c35d85bf02e2012c33086990861012e02180ad0016029c0e4804b00ee01b42da852903ba0f5477387f90f261c243a984db06de38cc08680fb03a6089c0198ed70a820e0a036c00b008602b405381dd0141012e02180ad014e01b402580a182c210d2036c56d001616c402180ad014e07240258ee70d4e1fd43fc8e431dfa1e4c2a286bd16b610bc31d8f9706dd012e0ee800a80870784005401d84060b2a005c03d014e072477383f70fee1fe479687090e7e1d4c00583f10802086c188822705c209cc07d826d03b202b4063871f00da00742118e3302ee01da00ec0ad0392012c1c682b51f3a19ec8468077006a18ec0388ff9019a0602005c0a71dce1fe43a9873f0e121fd472183f70d46010c00581c9009601dc24d86990b4e1072005c0a703921a8c1fb8ee70fea1fe4384873f0ea6010c77e800b015a093c17e867b0c760074050849b000e080a050c0ad008a098412e807500e202847dc82c68143023c0c58071007a07240e3826d05ca03ec18b9207010e0ecc95a836104f2007c108401d814e072477386a307ee1fd43fc87090e7e1d4c0218efd001602b412782fd0cf618ec0e380a1062a0074117826d05ca0b8407d821904ce01d40c58097011e0c5c1f68087076609e42ef401d8542007410440a1830209b4170821904c5002e03b81c9007a002c0ec8319014200d43538a67069e0c3c076806d0472042c2448523079d0286024841b061e03b416540439c861d9c0e4803d0086076405083190192012c0b1852b08221072064cbcd016a028424b85af09f63fcc242844d05ae11f4187842f1c6e1284064863b0502033416540439c86072405682fd01ba012c1c68b531f3a4234036803500e23bfc938842f1f4e1a44349841d02da010a06ec0ad05fa072401e80dd016a0ee4080865d0e3213fc094863b04da032411782030935037601e81c90a3e318c621842f08720c644ad841c814f072421286df039210940f080ad05fa0724212803503ba0c34053836d01ba19ac54d8869075601dc29482c0814f02b40e48035084a077418682fd014e0eac14280d30a2a3e743e887d90ece1c2c252812d057e10bc03891a100ed029e0e48425027e0fd415b81bd07ca02b401a803d02e2082c0ee830d0d4e0bf41e885b50a42122405386991c66479c19f81d304ea1b4c0b483af0fd60c042a0821d046a0fa476480470349029e29080ad00ee029c28d807901ea03e46348c47037e083c3b082a30b1504fe05681c9006a109401e81710416077418686a705fa1b643fa87f91d0e1e4c384873f0ea63e741d5813d06da04fc03b851b00f2038a09fc1c90d32114c719833f01f6073c0e981d502d2))) (q (q (ReplayFast.packedGroup 6 0x4420f80390066011414e924d10ea0d2491b823c808b002c0368061007200cc20f801100120c2402486df00aa03f430f804505420832036c00b083e00240ca805480c300240058345083d00e600586910072107c00880090b76012436286df068a05ec03080ed01de0a84138926104d63dc409f80a280c30d140a280490596061c02280fd00ab19ac19e40458b76051409f802d200900e6005841f002200242dd81450092004c153829d0c1e01541028039015a065402286910262134454c848b066209a47de82231cfe0d240a98028808b052401cc04900220a7415380090b76051402284d1091200e434886df027e028c0304039828a004402482a70b760114268848b002601b401c833080db05140088049054e16ec02284d109121b7c09f404580920814307804500da01ce348813080db049c07a806ba00601d2022c4ab0092004415380550b763a8c0aa86c50b35004600880250b76051402291930e72134401984890c3e19ac1494045801600943078691002201241028131008a00242dd814500261b1436f813f0912134420f82a500c223141cd83f30a823dc4270827106910186005841f02f60bf41b04045828a01240768187058d00463488010807302bc08d4011801200440de8366802b054c0be401181fa00440a28013008a005401280fd249a05140578039058e12e408d80a302f5005636280fd028a004c00a8045866219ac31c4015804a02bc00a8053008a046a00ac0af01fa00940049163002a00e612d8678802b002c20f81450cd60d22004c6c50012012401c802500d601b400a84ad243a0544077868308c6004c19b83f3018e0ecc1418061023501b60248683007200942318009015a0514165807302b201b4859837903fe026c1334073828a16ec03584d10916163c00480130ad202bc198406d802605641bd90b280d700e401280090092037430680c900d648740c1815080d70124341802508c6004c1eb4039801216ec0a280130072015403580e109a201b48b180c901ea056c73b90b301420dc2035c03900aa183c00480fd015a1a0c00984ab09160bc4057866b0ad2046c30d806b00e6011412e80a480db0154362912880ab16ec0a2858f03b6134201cc6c5001203f40a28049054a0054256866b06a9005607780e90026164c0ad90b300da0fca004c5bb028a004c004859702b639dc85981c107760ed401280e122c60dc410f82828013002435980118d6200e2004c0550d2212ac3068683009204c400880531cee42cc0128369076600548958137032e0b7400440558d221b7c2dd814500aa143c14b84d1059612240df40558b760514024868f035a163c90e815109a203bc0c18054835b1a0c36f8ab1027e06b40a4800300e606c20dfc13f029906b60a2804901da053416541918ace06b403b418d80be044a092c4891f6610a426580470261048e0528076823f06340e6411d824a04640c88123023a047c636867118d5064617e8191023a047c625419185fa0642092c11919e619dc3388ce1024633d208fc119023e04941e18dce824b07fc0b2825f02460a8409286711af60b6c6d141259afa0b6c6d2412382ca0ae208cc1bf0246049408c811f195207fc0b2825f1922334433882db19a60a8c64e4125801606fc091851518ee049467081ff02ca09841188cd519e619c42ff8cf5051e0a8c66d41bf89ee231a091cc190232308a08ac123022906a60578076827b1a4409e4199896e1e1a0c7c00b0485061606387f300ed05ae30681310d32032a06fc00b051d035e005822c8197002c20f40b981724322062c1bf005d0286766819881330e4c41040878252037c03b406d86f60732017c08704121a4403681df005e07ac04c80a080db021c125806d11561ec478581df0392157c1fe86da8143021c125806d11561ed43898517005e15cc7ad81a905e601c40b580c5060d01b6043824b00da061428280a080db077c0e483fd0166032c043824b01ae021c0ef81c700da065c2b440d78b1e005c277851d0215032e27b80a1810e092c0178e290f7a3d7c3d88f0b03be0bec0e483ef0db20d44207809987261a4c183409189120692043c94b03bd00f60578568805f021c01781dd049500be043803d0b7e0b9c0e3806d005e3e7c0af87c3012100be017809183d61a4401a803d07fa3bca017c02f006a077c2b5840b137900be0ef8071019602ec28e856b0b3e170c048850b014205143de839f061604ac07d8099005e01843f986931165026604b81ff01ad00be05d818f005e0c5c1f28252812302ec051803306120264048856b0b3e14742e187bd073e3d7c065818f00e200bc01e82e7025604b40f2c2570e19032e2df81e500d902a63f985690152032a062c0c50d3207ae51281c9046d07960e381de818b077c05d808703ca092c36f803510de1ff47af8007018a1dac01941e59c5a1ec4785886f03c31a4c01a40c5830e03120efc00b05cd0416082802883b3183409841cd818e15a20e3c1cd0496071c05d41cd9136021a0e3c1c905a1070e0598128836f02bc09441ab816601da0d2c0b309dd044e08992ca8153044c05441a1822621e209fc113027d029608980a48223044c29840d982260442015c113005501d60898074815b036405640d381a602b204ac0950159023604680ac813f027c05640ed81da02b20cfc52d0159) (ReplayFast.packedGroup 6 0x10600080e901de01042f68459072a01f2020c00101de01042a0853b00fa05e42e0404180020ae40048f970042073c020885880fb000407783e880cf002400082b901d203bc01081f30266019c1d48f970a8206e442c8e7f008318bc1a6400180a60594010816700fa0ab403e802100a60c0c262814b000211141a9832b078601040598e6080830084094400180fa00840298303098a022c02084b3098e053c0b480010c5238941e0407d8042059c0108053016e01f418984a3022d02de0108088815f0774004402f82fe00ba00fc01f005d02b6180802e81530e841df409b8742026a052c21d005d027e19c802e813b0e8492e40999f5e00ba046c34b005d01ee32c802e80e73dec017406b863600ba032c1bd005d017e1ff802e80431734004401b8036008202ec61d01bd015617d818e80a702f4004405180060ec2004c2090d260022026c5870b1e132a014c279005d009e3f98112801f173401480f5000610bc029805d00ca00cc026806b00e6062c01381b102be003c2a78e4701fa0cbc02a4027831603d403d84051f3e099c10f80510192391c2b480fd00be15047de80b5004e04045c0407b80e6062c17580f509ee10bc1f581b102be2ae42078385019605d40228e4701fa017c05a826d02021c64084873d0e82155472186f32232151a039c0f5031e062c21781b102be003c2a7802480d701d402940658d92082202fc4b7097208ba02ec05300ba000c01480f50491017611881fe80a700a4001814d01ea00c2014c00300a6050c0a683690051014e02e81d900a2014c2e6806a80bb17340d080530b9a01d40c58e3500c9014e2e680750006011c0d7805f0b8218340ec854d1fe21e1c29d822f0956014c05f83dd00ba073c0ae8e91077a1812029c0470006173403a860d0f0e12ac02f8ff1045e07642a6804d027e14ec0d785c1008e062c0ff808f062e095c1db81b300a61a04155406580120822014c2cb0c1204f4014404d80060da4026405f8c120662029c60d00e501361658181009a02e2015c05d01b100a63c3804d087500161858069089e04041f78108800710bc308805300061ce4015807b006a017c01484f7000a1e1c0cf852100ca0c2c0468261013201e418f806881331e44157408d89ee1c5a032c01500c215d403c844f0339001601484f700be000c01580cb00f6049c05b8065006a01fc185808d000a190404c8434811b0acc38b407f81ae20ac0304029805201fc001802b006a01ec029808d0a36027403c818d0b1102765478014811b00a402f807b0b961844029800300561ce40ed81f101c6061412b8e97011a01dc2b48261032e036c6f8408d81662dcc1a6402980be01ec2e5861100a6000c01581db03e23ffc098817b1e7e48ac0c28e910d0200a2044c2c1057619dc149407f817a017a03dc1dd00bd006608e801880bf000c104802b80120332001c0030d323ffa001c003017a000c36f803500be0224101803301c6014c015802f03b601ec00a80250ade101c01c81971006071203dc6a9040600cc18488188007000c02fc05300be022404f820303b6062c054405f840649348014029805212340dd859a8057080c01581ff00bd00ae01581f100a605bc0ed80af00fe00a4101805f00f607c4029802903b61fca03dc07b023d01fe0e080e904f23ac4163402b80fe00ac02f80af0406076c03d808d00ea16d436e81bd1ee2166c25881211d9a0362046c12700e901ee019830900f607a203fc05f040607fa015c05f040607fc101805f005603d402980a500ba024401983090cd604746e6405f811a02bc0ed805f096a12ac0de859a80bf03b403f805f01ed01fe07680af0406014c30881f105660a7402f87cb039601fc196809d0b6a16dc09880c70006076c89d409d8f96072c196833503e2014c03f861103b60f2c22e913b017a000a046c0af00a607c4083808d06e60ccc082408d804e075407f407f86e648241ad405f829201fc02981f1011a017c1b8408d83e2076c02980af00fe16dc0468eb1028e0272046c1951ee212243f4837080ff03b405780530c22076c0f88131015a02341b8807f028e02745c18ab1041102be05780bd08bd02be06e861103e20c6c04480af0406014c0ed81850ad2064409140dd81121acc09382088113184402986990261008601080d88017002c04440db8016039a050c00b01b5026e00583fc80db002c1ed406180160dfa02ac00b148d01160058a4c807b002c4b94039801608ca012c00b12b10056005822480270e5401440118a3600b402d40098dbe05140248039001201d4076818700060b2a004c00b007200543478691083e00240a2804900262314012858f0b2e1224245848d066200f4022801100b60b2c28d8186808b16ec0a28049040a00a4098818902da15a41588b73045100f605181a8804b1a442dd81450092058c26480ef07e604c40c480a303610056024803d01de498400485bb028a1a443628271002a3dc42b48b7304520a941508024807b0024009817702da058c3a3817b0ec601442c7848b00520cc40168189007900e6005841f001216ec0a28013008a00e40bb816d1f661d1c3b1873900a200a40ab8054808b002c019841f00121b7c2dd8145007205b47d987390cd6016c078839101d500e68c98011801205140248025054208a491b80228013002c0a280490012)) (q (ReplayFast.packedGroup 6 0x4400482030016061c206800504420154040800f0152050c6e6400589ee001401b400f8012061c00e4007804e004c01e800b0036003c00380688037009c0058013007a22ac3d88387003601a40858f0b1f0a3b9c03980a6804f002c05d400f81a60012000c00f000100965b680008047226c0004011802200d2003c001105e001a010c35f0001007e20480008037121c0034019872e000200bc393000100561f78000800b00040028007002e143400a800d0401005e08581a50b1e005400b81a301ee0254216838e802f042c0d28491006206aa00ac139002a001c0a081470012061c01984d50a1a187c6658c6519de015c05080b10d6900560088035016600ea009c04b00232a3c000400d85f60002005c0050001000e31a80068003000400a818b000e000c005818f001a018400880b30a223e143fd8ee51cba401c0124011800e000c005818f0b42180a006c5f5000d000e001800101760052001c0070016063c28885a100060bf431a924b0f6e10943a9869100e619ec01280fb113e127c2f5400b80061aec02540038002000c00a4001800e066c0008075031e14442b990750f620e1c785800b001a3e14039400d800e00040c785110b42492c212400b800e03ec085904b00c1000600586df000200d2005c0bd002200342e685cb000e0bf46e681ff180a1b7c005803518d219040688f9d04be387403287d90046009c38581c325623d3a008c5cd001a001c13a806d0dbe00d401086410d4e300c2e580110db23f747c283e5007201940cb80ad0051004600385ad110d003600385150179001e00680070032004405d8012802300440158573000e00d400783930d26032a008c0070095003e17d83ef0105001e0068005017a02ec0159295002500164a5830b000e064c00281fe800f00140198391010a032a002c00f00ea062c0038005036200b40da4005800a01d40c5800711561ef41cf8f5f0a3a0c2c038808f035e025c095812d0b820792007c0750316010400340098092002401a400580ea00140cb800f000e010401585152516065c185806500be027c8c882dd0402059412f80a50c1a06d2007c03303fe003c0fe80ca801f0014015809901a20782002c405000a0e2c019400580ea062c20283eb00561454206830b000e0104007808f035e0014130805b01961a4c0b880351536033c05a801f021a124434c8011002e00bc3284005861636c45ea8005070a41842d480ca801f01d400381b102be00ac007804501563942007c6910411001e05181b1000e003c00d81a6801f00fc00780b30235006601a80190dbe00aa00cc0350d222e6400c4001800201fa020c001034100fe0008110807700040434037800203ca018c001111500ae00082d28053000420940278002463a011c00100f5008600090b080370004723401980020ba2009c0010869004600085bc801b000406b400b80e201e40d54009800205840814005800203940008049074e09640b9803a800300840298009000207fc044400383ba0822000c0af000608c400480230042014c00880410b6a001409a80770ac6031c000822f0b16030c06c80188003000c0048041004208c40088005026a002c03b85630ace069c0d485b50046014c257859b0002075400c400b8012008c0108053039e0062000c00100a616640eb801b0d020f22002c02100120104011800100a6146c0028b8323fa3d2c2148433039e07542b184590182002c0fa809d00f200ac1f3801480170234035400580a6146c00480230042125c005861d1ab2333c63480df00f2001400a400b80a6146c00480211c35000e0578041015e00242da800300c6004a001c0af0022009c12f823100460084005800d01261fcc001804c8017009c004802300a600a401885090232002c03481d303aa226c1c080588063008c00080211c3635646678d79007e00da014c0230002008402984970a36044c70d8d59199e3f3c30e80df05463682013c009016d004e01180010042014c2448135024a132c2208112802300240118001004201440444003800200840298003002205aa004c0090cd6004c01080230c9e2e0a009c0290b6a00840118489099600045c18027008e018c21984eb0476199c2f690af002500a60118b83004e00c427581d50b6a00840118489099600040238063011a004c01490ae8063008432740278042009c02781d50002008c5c180210b6a12242658003004e185c02180530a3601740f382a3021e031401880f900f207741f7801480bb16d401080270002008c24484cb0006014c021851b0c2e043c0278b830476075404d8030808700840d540318002008401185b50912132c0018053022a00ac27580768057008c0108053092e146c70b8cc71b3a01746aa40278002008c5c184330ccd008e000802100a6009c17e80230116000c018402380020024029802b01de008c335806303ba044a011c0090b6a00ac00080210046000c15e80d507be06dc7cb8e4e804700ac013800101d203bc0108023025e13ac09481e30085008e013802b0746008404886690c2e008a021c3a91a6a1f12020c07500a500ae0108089004f00240ee8009000203bc01080530056010472d928d0122013c2b1851b004e019c22d81f500f2010a033c1d10c5e0302020c00100420ae4037402b8002010403382b101d2014c0ff802b04cd) (ReplayFast.packedGroup 2 0x4c00280110d26001c2b9800300420002002c0070006008c2024003801a001c00280030f7a3d7c01280cb0d260042002c00900be01cc02a800b000a04e409d80151b8d0026004803301361ab4003801905ee007a004c009000e002c0c3800f0196005c02a8192801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28859 : (runProg 6 (evenMask 217) (s28859,get4 s28859 0) p28859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h63 h64 h78 h79 h80 h87 h92 h122 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u58 := (R u122 Z2946 122)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u122 Z3079 122) 124) 128)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have good : Claims4 f s28859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3980 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R Z5118 u78 78),Z908,Z908⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6618 u55 55),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),(R Z7772 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z163,Z4430,Z163,Z163⟩,⟨(R Z1091 u87 87),Z5403,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z6936 u92 92),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,(R u122 (R u113 Z2924 113) 122)⟩,⟨⟨(R u23 Z310 23),(R Z4753 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u56 Z1216 56),Z5670,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2055 56),Z7230,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3375⟩,⟨⟨Z512,Z4950,Z512,Z512⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z6158 u55 55),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 Z2310 45),(R Z7569 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4073,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z5140 u78 78),Z971,Z971⟩,⟨(R u128 Z1666 128),Z6742,(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R Z2652 u60 60)⟩,⟨⟨Z186,Z4496,Z186,Z186⟩,⟨Z1124,Z5464,Z1124,Z1124⟩,⟨Z1964,(R Z6973 u30 30),Z1964,Z1964⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z365,Z4803,Z365,Z365⟩,⟨Z1257,Z5715,Z1257,Z1257⟩,⟨Z2077,(R Z7287 u55 55),Z2077,Z2077⟩,Z3488⟩,⟨⟨(R Z586 u16 16),Z4996,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R Z6330 u116 116),Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R Z7620 u55 55),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4143 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R Z5166 u78 78),Z997,Z997⟩,⟨Z1775,Z6812,Z1775,Z1775⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z233 65),Z4558,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,Z5593,Z1142,Z1142⟩,⟨Z1986,(R (R Z7004 u30 30) u116 116),Z1986,Z1986⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 Z393 80),Z4860,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1305,Z5768,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7435 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3542⟩,⟨⟨(R u109 Z664 109),Z5024,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1514,Z6418,Z1514,Z1514⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7656 u30 30),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4184 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,Z5347,Z1027,Z1027⟩,⟨Z1837,Z6857,Z1837,Z1837⟩,Z2785⟩,⟨⟨Z271,Z4702,Z271,Z271⟩,⟨(R (R u23 Z1170 23) u55 55),Z5627,(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨Z2028,(R Z7115 u55 55),Z2028,Z2028⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z460,(R Z4906 u78 78),Z460,Z460⟩,⟨(R u122 Z1353 122),(R Z5994 u30 30),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7503 u30 30),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3591⟩,⟨⟨(R u80 (R u79 Z812 79) 80),(R Z5082 u78 78),(R u80 (R u79 Z812 79) 80),(R u80 (R u79 Z812 79) 80)⟩,⟨(R Z1570 u78 78),Z6510,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2508 113),(R (R Z7724 u55 55) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z923,(R Z5122 u78 78),Z923,Z923⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6690 u55 55),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z7778 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z167,Z4450,Z167,Z167⟩,⟨Z1096,Z5433,Z1096,Z1096⟩,⟨(R u109 Z1918 109),Z6947,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u124 (R u122 Z2975 122) 124)⟩,⟨⟨Z333,(R Z4758 u78 78),Z333,Z333⟩,⟨(R u56 Z1220 56),Z5682,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2059 56),(R (R Z7248 u30 30) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3395⟩,⟨⟨(R u107 Z542 107),Z4956,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1416,Z6190,Z1416,Z1416⟩,⟨(R u109 Z2315 109),(R (R Z7588 u30 30) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u87 87),(R Z5146 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2712 113)⟩,⟨⟨Z190,Z4520,Z190,Z190⟩,⟨Z1128,Z5468,Z1128,Z1128⟩,⟨Z1969,(R Z6979 u55 55),Z1969,Z1969⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z377 u16 16),Z4828,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1278,Z5738,Z1278,Z1278⟩,⟨Z2086,(R Z7406 u116 116),Z2086,Z2086⟩,Z3495⟩,⟨⟨(R Z590 u16 16),Z5004,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1491 u30 30),Z6358,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),Z7635,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4147 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R Z5173 u78 78),Z1001,Z1001⟩,⟨Z1781,(R Z6824 u116 116),Z1781,Z1781⟩,Z2759⟩,⟨⟨Z247,Z4568,Z247,Z247⟩,⟨Z1146,Z5603,Z1146,Z1146⟩,⟨Z1990,Z7016,Z1990,Z1990⟩,(R u128 (R u122 Z3195 122) 128)⟩,⟨⟨(R u80 Z397 80),Z4866,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1310,Z5777,Z1310,Z1310⟩,⟨(R Z2178 u58 58),(R Z7449 u92 92),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3559⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5034,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1518,Z6434,Z1518,Z1518⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7664 u55 55),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4318,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1040 u92 92) u116 116),Z5358,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1850,(R Z6871 u55 55),Z1850,Z1850⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z283,Z4736,Z283,Z283⟩,⟨(R (R u23 Z1174 23) u55 55),Z5638,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z2038,(R Z7139 u30 30),Z2038,Z2038⟩,Z3321⟩,⟨⟨Z472,(R Z4911 u78 78),Z472,Z472⟩,⟨Z1362,Z6054,Z1362,Z1362⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R Z7513 u30 30),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 Z1576 63),(R Z6542 u92 92),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2512 113),(R (R (R Z7736 u30 30) u92 92) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R Z5129 u78 78),Z931,Z931⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6722 u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7787 u30 30) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z4472,Z176,Z176⟩,⟨Z1102,Z5444,Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R Z6956 u55 55),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 (R u122 Z2984 122) 124)⟩,⟨⟨(R Z349 u87 87),(R Z4762 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1248 u87 87),Z5693,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u56 Z2063 56),(R Z7257 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3433⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4964,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1424,Z6210,Z1424,Z1424⟩,⟨(R u109 Z2323 109),(R Z7597 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z5151 u78 78),Z989,Z989⟩,⟨Z1742,Z6787,Z1742,Z1742⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z195 1),Z4531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,Z5486,Z1133,Z1133⟩,⟨Z1976,(R (R Z6992 u30 30) u92 92),Z1976,Z1976⟩,(R u109 Z3139 109)⟩,⟨⟨(R u80 Z381 80),Z4839,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1284,Z5754,Z1284,Z1284⟩,⟨(R Z2099 u120 120),Z7415,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3505⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5012,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1499,Z6374,Z1499,Z1499⟩,⟨(R u45 Z2339 45),(R Z7646 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R Z5185 u78 78),Z1005,Z1005⟩,⟨(R u43 Z1801 43),(R Z6842 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2777⟩,⟨⟨Z261,Z4584,Z261,Z261⟩,⟨(R u23 Z1151 23),Z5610,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1994,(R (R Z7028 u55 55) u116 116),Z1994,Z1994⟩,(R u128 Z3199 128)⟩,⟨⟨(R u1 Z414 1),Z4878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,Z5823,Z1338,Z1338⟩,⟨(R Z2203 u108 108),(R Z7457 u30 30),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3574⟩,⟨⟨(R u80 (R u79 Z753 79) 80),Z5045,(R u80 (R u79 Z753 79) 80),(R u80 (R u79 Z753 79) 80)⟩,⟨Z1552,Z6462,Z1552,Z1552⟩,⟨(R u49 Z2492 49),(R Z7682 u55 55),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3827⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨(R u23 Z1045 23),Z5373,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1862,(R Z6892 u30 30),Z1862,Z1862⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z294 u78 78),Z4741,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5657,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R Z2046 u111 111),(R Z7160 u55 55),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3328⟩,⟨⟨Z489,(R Z4915 u78 78),Z489,Z489⟩,⟨Z1383,Z6114,Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R Z7527 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5094 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1583 23),(R (R Z6558 u55 55) u92 92),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2516 113),(R (R Z7754 u92 92) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z5133 u78 78),Z936,Z936⟩,⟨(R u80 Z1659 80),(R Z6728 u55 55),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2617 113),(R Z7805 u55 55),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z4488,Z182,Z182⟩,⟨Z1111,Z5454,Z1111,Z1111⟩,⟨Z1947,Z6963,Z1947,Z1947⟩,(R u124 (R u122 Z2988 122) 124)⟩,⟨⟨Z357,Z4791,Z357,Z357⟩,⟨(R (R Z1252 u87 87) u120 120),Z5709,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2067,(R Z7261 u30 30),Z2067,Z2067⟩,Z3454⟩,⟨⟨(R u107 Z558 107),Z4985,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1434,Z6306,Z1434,Z1434⟩,⟨(R u109 Z2327 109),(R Z7601 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4138 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,(R Z5159 u78 78),Z993,Z993⟩,⟨Z1768,Z6800,Z1768,Z1768⟩,Z2731⟩,⟨⟨(R u65 Z226 65),Z4553,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,Z5501,Z1137,Z1137⟩,⟨Z1982,(R Z6997 u92 92),Z1982,Z1982⟩,(R Z3153 u127 127)⟩,⟨⟨(R u80 Z387 80),Z4849,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1293,Z5761,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7426,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3525⟩,⟨⟨(R u109 (R u79 Z657 79) 109),Z5016,(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1507,Z6402,Z1507,Z1507⟩,⟨(R u109 Z2361 109),(R Z7652 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4168 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,Z5317,Z1009,Z1009⟩,⟨(R u107 Z1827 107),(R Z6850 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2781 u120 120)⟩,⟨⟨Z267,Z4656,Z267,Z267⟩,⟨(R u23 Z1159 23),Z5619,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2018 u47 47),(R Z7097 u92 92),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4889,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u122 Z1343 122),Z5855,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u43 Z2214 43),(R Z7476 u55 55),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3581⟩,⟨⟨(R u80 (R u79 Z808 79) 80),(R Z5076 u78 78),(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,⟨(R Z1566 u78 78),(R Z6482 u55 55),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2502 49),(R Z7699 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3831⟩⟩,⟨⟨⟨Z159,Z4364,Z159,Z159⟩,⟨Z1076,Z5380,Z1076,Z1076⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6908 u30 30),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨(R Z299 u78 78),Z4745,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1209 23),Z5664,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2051,(R Z7206 u30 30),Z2051,Z2051⟩,Z3357⟩,⟨⟨(R Z507 u78 78),Z4940,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1400,(R Z6134 u30 30),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R Z7554 u55 55),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3633⟩,⟨⟨Z883,(R Z5100 u78 78),Z883,Z883⟩,⟨Z1599,(R (R Z6582 u30 30) u116 116),Z1599,Z1599⟩,⟨(R u113 Z2521 113),(R (R (R Z7760 u55 55) u92 92) u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4000,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z920,(R Z5119 u78 78),Z920,Z920⟩,⟨Z1625,Z6658,Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R (R Z7773 u30 30) u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z4432,Z164,Z164⟩,⟨Z1093,Z5410,Z1093,Z1093⟩,⟨Z1890,(R Z6937 u30 30),Z1890,Z1890⟩,(R u122 (R u113 Z2928 113) 122)⟩,⟨⟨(R Z322 u15 15),(R Z4755 u78 78),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R u56 Z1217 56),Z5675,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2056,Z7232,Z2056,Z2056⟩,Z3378⟩,⟨⟨(R u43 Z516 43),Z4953,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1412 u123 123),Z6174,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2311 45),Z7570,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,(R Z5141 u78 78),Z972,Z972⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z6745 u55 55),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,Z2681⟩,⟨⟨Z187,Z4508,Z187,Z187⟩,⟨Z1125,Z5465,Z1125,Z1125⟩,⟨Z1965,Z6974,Z1965,Z1965⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z366,Z4808,Z366,Z366⟩,⟨Z1258,Z5719,Z1258,Z1258⟩,⟨Z2079,Z7399,Z2079,Z2079⟩,Z3489⟩,⟨⟨(R Z587 u16 16),Z4997,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,Z6334,Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R (R Z7624 u55 55) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4144 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R Z5167 u78 78),Z998,Z998⟩,⟨Z1778,(R Z6819 u92 92),Z1778,Z1778⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z237 65),Z4560,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1143,Z5596,Z1143,Z1143⟩,⟨Z1987,(R Z7005 u30 30),Z1987,Z1987⟩,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u80 Z394 80),Z4861,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1306,Z5769,Z1306,Z1306⟩,⟨Z2155,(R (R Z7444 u30 30) u92 92),Z2155,Z2155⟩,Z3543⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5027,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1515,Z6422,Z1515,Z1515⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7657 u30 30) u55 55),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4254,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1037 u92 92) u116 116),Z5352,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1841,Z6863,Z1841,Z1841⟩,(R Z2786 u120 120)⟩,⟨⟨Z272,Z4704,Z272,Z272⟩,⟨(R (R u23 Z1171 23) u55 55),Z5630,(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨Z2029,(R Z7125 u55 55),Z2029,Z2029⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z466,(R Z4908 u78 78),Z466,Z466⟩,⟨(R Z1354 u92 92),Z6006,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2232 107),Z7504,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3595⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z5083 u78 78),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1571 u78 78),Z6518,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2509 113),(R Z7727 u55 55),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R Z5125 u78 78),Z924,Z924⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6713,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7782 u30 30) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z173,Z4452,Z173,Z173⟩,⟨Z1098,Z5435,Z1098,Z1098⟩,⟨(R u109 Z1924 109),(R Z6949 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u124 (R u122 Z2976 122) 124)⟩,⟨⟨(R u79 Z335 79),(R Z4759 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u56 Z1221 56),Z5685,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2060,(R Z7249 u92 92),Z2060,Z2060⟩,Z3397⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4958,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1418,(R Z6194 u92 92),Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R Z7590 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,⟨(R Z985 u87 87),(R Z5148 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2713 113)⟩,⟨⟨Z191,Z4524,Z191,Z191⟩,⟨Z1130,Z5471,Z1130,Z1130⟩,⟨Z1970,(R Z6982 u92 92),Z1970,Z1970⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R Z378 u16 16),Z4833,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z5741,Z1279,Z1279⟩,⟨Z2088,Z7411,Z2088,Z2088⟩,Z3496⟩,⟨⟨(R Z591 u16 16),Z5006,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1493,(R Z6362 u92 92),Z1493,Z1493⟩,⟨(R u45 Z2336 45),(R Z7640 u55 55),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4148 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R Z5176 u78 78),Z1002,Z1002⟩,⟨Z1782,(R Z6826 u55 55),Z1782,Z1782⟩,Z2768⟩,⟨⟨Z249,Z4570,Z249,Z249⟩,⟨Z1147,Z5606,Z1147,Z1147⟩,⟨Z1991,(R Z7022 u116 116),Z1991,Z1991⟩,(R u128 (R u122 Z3196 122) 128)⟩,⟨⟨Z398,Z4868,Z398,Z398⟩,⟨Z1315,Z5781,Z1315,Z1315⟩,⟨(R Z2180 u58 58),(R Z7453 u30 30),(R Z2180 u58 58),(R Z2180 u58 58)⟩,Z3560⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5036,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1546,(R Z6438 u55 55),Z1546,Z1546⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7674,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4329,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1041 u92 92) u116 116),Z5361,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1853,(R (R Z6875 u55 55) u116 116),Z1853,Z1853⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨Z286,Z4738,Z286,Z286⟩,⟨Z1201,Z5641,Z1201,Z1201⟩,⟨Z2041,(R Z7141 u30 30),Z2041,Z2041⟩,Z3324⟩,⟨⟨Z475,(R Z4912 u78 78),Z475,Z475⟩,⟨Z1365,(R Z6066 u30 30),Z1365,Z1365⟩,⟨(R u43 Z2243 43),(R (R Z7522 u30 30) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5091 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1577 23),(R Z6546 u92 92),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2513 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5130 u78 78),Z932,Z932⟩,⟨Z1653,Z6723,Z1653,Z1653⟩,⟨(R u49 Z2579 49),(R (R (R Z7788 u30 30) u55 55) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z177,Z4474,Z177,Z177⟩,⟨Z1105,Z5448,Z1105,Z1105⟩,⟨(R u109 Z1936 109),Z6959,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u124 (R u122 Z2985 122) 124)⟩,⟨⟨Z353,(R Z4763 u78 78),Z353,Z353⟩,⟨(R (R Z1249 u87 87) u120 120),Z5696,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2064,(R Z7258 u30 30),Z2064,Z2064⟩,Z3434⟩,⟨⟨(R u107 Z554 107),Z4981,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1425,(R Z6222 u55 55),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z7598 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R Z5152 u78 78),Z990,Z990⟩,⟨Z1754,(R Z6788 u116 116),Z1754,Z1754⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z200 1),Z4532,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,Z5492,Z1134,Z1134⟩,⟨Z1979,(R Z6993 u92 92),Z1979,Z1979⟩,(R u109 Z3141 109)⟩,⟨⟨Z382,Z4843,Z382,Z382⟩,⟨Z1286,Z5755,Z1286,Z1286⟩,⟨(R Z2100 u120 120),Z7419,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3517⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨Z1503,(R Z6382 u116 116),Z1503,Z1503⟩,⟨(R u109 Z2356 109),(R (R Z7647 u92 92) u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,Z5314,Z1006,Z1006⟩,⟨(R u107 Z1815 107),(R (R Z6843 u92 92) u116 116),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2778⟩,⟨⟨Z262,Z4632,Z262,Z262⟩,⟨(R u23 Z1153 23),Z5611,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1995,(R Z7031 u55 55),Z1995,Z1995⟩,(R u122 Z3202 122)⟩,⟨⟨(R u65 Z434 65),Z4881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1340 122),Z5826,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u43 Z2210 43),(R (R Z7458 u30 30) u55 55),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3575⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5049,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1554,Z6466,Z1554,Z1554⟩,⟨(R u49 Z2496 49),(R (R Z7688 u30 30) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3828⟩⟩,⟨⟨⟨Z150,Z4350,Z150,Z150⟩,⟨(R u23 Z1046 23),Z5374,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1864,Z6893,Z1864,Z1864⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z295 u78 78),Z4742,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1206 23),Z5658,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z2047 u111 111),(R (R Z7164 u55 55) u116 116),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3337⟩,⟨⟨Z500,(R Z4916 u78 78),Z500,Z500⟩,⟨Z1385,Z6118,Z1385,Z1385⟩,⟨(R u43 Z2249 43),(R Z7535 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5095 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1585 63),(R Z6570 u30 30),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2517 113),(R Z7755 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z941 23),(R Z5136 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u128 Z1660 128),Z6736,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R Z7834 u55 55) u116 116),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z183,Z4489,Z183,Z183⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨Z1956,Z6967,Z1956,Z1956⟩,(R u122 Z2991 122)⟩,⟨⟨Z359,Z4793,Z359,Z359⟩,⟨(R Z1253 u120 120),Z5710,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2068 56),(R (R Z7262 u30 30) u55 55),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3455⟩,⟨⟨Z565,Z4986,Z565,Z565⟩,⟨(R Z1435 u60 60),(R Z6310 u92 92),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7602 u30 30) u55 55),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4140 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,(R Z5160 u78 78),Z994,Z994⟩,⟨Z1769,(R Z6801 u116 116),Z1769,Z1769⟩,Z2734⟩,⟨⟨(R u65 Z227 65),Z4554,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,Z5587,Z1138,Z1138⟩,⟨Z1983,(R Z7001 u30 30),Z1983,Z1983⟩,Z3158⟩,⟨⟨(R u80 Z388 80),Z4854,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1301,Z5762,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7428,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3536⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z5019,(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1509,Z6406,Z1509,Z1509⟩,⟨(R u109 Z2363 109),(R Z7653 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4170 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z5321,Z1016,Z1016⟩,⟨(R u107 Z1828 107),(R (R Z6851 u30 30) u116 116),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2782 u120 120)⟩,⟨⟨Z268,Z4668,Z268,Z268⟩,⟨(R u23 Z1160 23),Z5620,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z7104 u55 55),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4892,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,Z5978,Z1350,Z1350⟩,⟨(R u43 Z2222 43),(R Z7491 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3582⟩,⟨⟨(R u80 (R u79 Z809 79) 80),(R Z5077 u78 78),(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,⟨Z1567,(R Z6494 u92 92),Z1567,Z1567⟩,⟨(R u49 Z2505 49),(R (R Z7700 u30 30) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3835⟩⟩,⟨⟨⟨Z160,Z4425,Z160,Z160⟩,⟨Z1077,Z5384,Z1077,Z1077⟩,⟨(R Z1885 u108 108),(R Z6914 u55 55),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩,⟨⟨Z300,Z4746,Z300,Z300⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5665,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u56 Z2052 56),(R Z7217 u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3359⟩,⟨⟨(R Z508 u78 78),Z4942,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1408 u92 92) u123 123),Z6138,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2301 45),(R (R Z7558 u55 55) u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3635⟩,⟨⟨Z904,(R Z5115 u78 78),Z904,Z904⟩,⟨(R u79 Z1601 79),(R Z6586 u30 30),(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u49 Z2523 49),(R (R Z7763 u55 55) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R Z5120 u78 78),Z921,Z921⟩,⟨Z1630,(R Z6662 u55 55),Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R Z7776 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z4444,Z165,Z165⟩,⟨(R Z1094 u87 87),Z5431,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),Z6938,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u79 Z328 79),(R Z4756 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1218,Z5678,Z1218,Z1218⟩,⟨(R u56 Z2057 56),(R Z7235 u55 55),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3382⟩,⟨⟨(R u43 Z521 43),Z4954,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1414,Z6178,Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u47 47),Z7574,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5142 u78 78),Z982,Z982⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z6755 u30 30),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u49 Z2688 49)⟩,⟨⟨Z188,Z4514,Z188,Z188⟩,⟨Z1126,Z5466,Z1126,Z1126⟩,⟨Z1966,Z6976,Z1966,Z1966⟩,Z3105⟩,⟨⟨Z369,Z4811,Z369,Z369⟩,⟨Z1275,Z5726,Z1275,Z1275⟩,⟨Z2080,(R Z7401 u92 92),Z2080,Z2080⟩,Z3491⟩,⟨⟨(R Z588 u16 16),Z5000,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1489 u30 30),(R Z6338 u55 55),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2333 45),(R Z7627 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4145 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z5170 u78 78),Z999,Z999⟩,⟨Z1779,(R Z6820 u30 30),Z1779,Z1779⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z239 65),Z4564,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,Z5598,Z1144,Z1144⟩,⟨Z1988,(R (R Z7006 u30 30) u55 55),Z1988,Z1988⟩,(R u128 (R u122 Z3185 122) 128)⟩,⟨⟨Z395,Z4862,Z395,Z395⟩,⟨Z1307,Z5772,Z1307,Z1307⟩,⟨(R Z2176 u58 58),(R Z7447 u92 92),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3553⟩,⟨⟨(R Z693 u16 16),Z5030,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1516,Z6426,Z1516,Z1516⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7660,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4266,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u116 116),Z5353,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1847,(R Z6869 u116 116),Z1847,Z1847⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z273,(R Z4733 u78 78),Z273,Z273⟩,⟨(R (R u23 Z1172 23) u55 55),Z5632,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z2032,(R Z7131 u92 92),Z2032,Z2032⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨Z469,(R Z4909 u78 78),Z469,Z469⟩,⟨Z1360,(R Z6010 u116 116),Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z7506,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3596⟩,⟨⟨(R u80 Z820 80),(R Z5086 u78 78),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1572,(R Z6522 u55 55),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5127 u78 78),Z926,Z926⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6719,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7783 u30 30),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z174,Z4464,Z174,Z174⟩,⟨Z1099,Z5438,Z1099,Z1099⟩,⟨(R u109 Z1925 109),(R Z6950 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u122 Z2979 122)⟩,⟨⟨(R u79 Z341 79),(R Z4760 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1238,Z5688,Z1238,Z1238⟩,⟨(R u56 Z2061 56),(R Z7253 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3399⟩,⟨⟨(R u107 Z547 107),Z4960,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R Z6198 u30 30),Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R (R Z7592 u92 92) u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5149 u78 78),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6781,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2714 113)⟩,⟨⟨Z192,Z4528,Z192,Z192⟩,⟨Z1131,Z5479,Z1131,Z1131⟩,⟨Z1973,(R Z6983 u30 30),Z1973,Z1973⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z379 u16 16),Z4836,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,Z5745,Z1281,Z1281⟩,⟨Z2090,(R Z7413 u92 92),Z2090,Z2090⟩,Z3498⟩,⟨⟨(R u80 Z596 80),Z5007,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1494,(R Z6366 u30 30),Z1494,Z1494⟩,⟨(R u45 Z2337 45),(R (R Z7643 u30 30) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z5178 u78 78),Z1003,Z1003⟩,⟨Z1784,Z6833,Z1784,Z1784⟩,Z2769⟩,⟨⟨Z251,Z4572,Z251,Z251⟩,⟨(R u23 Z1149 23),Z5608,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1992,Z7023,Z1992,Z1992⟩,(R u128 (R u122 Z3197 122) 128)⟩,⟨⟨(R u80 Z399 80),Z4870,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1321,Z5805,Z1321,Z1321⟩,⟨(R u122 Z2198 122),(R Z7455 u30 30),(R u122 Z2198 122),(R u122 Z2198 122)⟩,Z3566⟩,⟨⟨(R u80 (R u79 Z751 79) 80),Z5040,(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1547,(R Z6454 u92 92),Z1547,Z1547⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7675 u55 55),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4330,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z5363,Z1042,Z1042⟩,⟨Z1856,(R Z6878 u55 55),Z1856,Z1856⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z289,Z4739,Z289,Z289⟩,⟨(R u23 Z1203 23),Z5645,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2043 u111 111),Z7146,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3325⟩,⟨⟨Z478,(R Z4913 u78 78),Z478,Z478⟩,⟨Z1371,Z6102,Z1371,Z1371⟩,⟨(R u43 Z2244 43),(R Z7525 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5092 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1579 63),(R (R Z6550 u92 92) u116 116),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2514 113),(R (R (R Z7738 u30 30) u55 55) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4050 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,(R Z5131 u78 78),Z933,Z933⟩,⟨(R u80 Z1654 80),Z6725,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2613 113),(R (R Z7791 u30 30) u55 55),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z4476,Z180,Z180⟩,⟨Z1107,Z5449,Z1107,Z1107⟩,⟨Z1939,(R Z6961 u92 92),Z1939,Z1939⟩,(R u124 (R u122 Z2986 122) 124)⟩,⟨⟨Z354,(R Z4766 u78 78),Z354,Z354⟩,⟨(R (R Z1250 u87 87) u120 120),Z5700,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2065 56),(R Z7259 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3451⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4982,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1427,Z6294,Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z7599 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R Z5155 u78 78),Z991,Z991⟩,⟨Z1755,Z6794,Z1755,Z1755⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,Z5494,Z1135,Z1135⟩,⟨Z1980,(R Z6994 u92 92),Z1980,Z1980⟩,(R u109 Z3150 109)⟩,⟨⟨Z383,Z4844,Z383,Z383⟩,⟨Z1287,Z5756,Z1287,Z1287⟩,⟨(R Z2101 u120 120),(R Z7424 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3521⟩,⟨⟨(R u45 Z627 45),Z5014,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1504,Z6386,Z1504,Z1504⟩,⟨(R u109 Z2357 109),(R Z7648 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3760⟩⟩,⟨⟨⟨Z88,(R Z4164 u78 78),Z88,Z88⟩,⟨Z1007,Z5315,Z1007,Z1007⟩,⟨(R u107 Z1818 107),(R Z6844 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2779⟩,⟨⟨Z263,Z4644,Z263,Z263⟩,⟨(R u23 Z1154 23),Z5612,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1996,(R Z7079 u55 55),Z1996,Z1996⟩,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4884,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z5830,Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z7462,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3578⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5073 u78 78),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1556,Z6470,Z1556,Z1556⟩,⟨(R u49 Z2499 49),(R Z7693 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3829⟩⟩,⟨⟨⟨Z156,Z4352,Z156,Z156⟩,⟨(R u23 Z1057 23),Z5375,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1867,Z6895,Z1867,Z1867⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z297 u78 78),Z4743,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1207 23),Z5661,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2048 u111 111),(R Z7167 u55 55),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3351⟩,⟨⟨Z501,(R Z4919 u78 78),Z501,Z501⟩,⟨Z1397,Z6126,Z1397,Z1397⟩,⟨(R u43 Z2251 43),(R (R Z7536 u30 30) u55 55),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z6574 u30 30),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2518 113),(R (R Z7756 u55 55) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z5138 u78 78),Z960,Z960⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z6739 u30 30),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u56 Z2640 56),(R Z7837 u55 55),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z184,Z4491,Z184,Z184⟩,⟨Z1122,Z5459,Z1122,Z1122⟩,⟨Z1959,(R Z6968 u55 55),Z1959,Z1959⟩,(R u122 Z2997 122)⟩,⟨⟨Z360,Z4794,Z360,Z360⟩,⟨Z1254,Z5711,Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R Z7280 u55 55),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3456⟩,⟨⟨Z573,Z4989,Z573,Z573⟩,⟨(R Z1437 u60 60),(R Z6314 u30 30),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2329,Z7606,Z2329,Z2329⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4141 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,(R Z5163 u78 78),Z995,Z995⟩,⟨Z1770,(R Z6808 u92 92),Z1770,Z1770⟩,(R u56 Z2736 56)⟩,⟨⟨(R u65 Z231 65),Z4555,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z5588,Z1140,Z1140⟩,⟨Z1984,(R Z7002 u30 30),Z1984,Z1984⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z389,Z4857,Z389,Z389⟩,⟨Z1302,Z5763,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7429 u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3538⟩,⟨⟨(R u109 (R u79 Z660 79) 109),Z5022,(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,⟨Z1510,(R Z6410 u92 92),Z1510,Z1510⟩,⟨(R Z2381 u78 78),(R Z7654 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4172 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z5322,Z1018,Z1018⟩,⟨(R u107 Z1830 107),(R Z6852 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2783 u120 120)⟩,⟨⟨Z269,Z4674,Z269,Z269⟩,⟨(R u23 Z1162 23),Z5623,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R Z2021 u47 47) u55 55),(R Z7109 u30 30),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨Z455,Z4896,Z455,Z455⟩,⟨(R u122 Z1351 122),Z5982,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u43 Z2223 43),(R Z7492 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3585⟩,⟨⟨(R u80 (R u79 Z810 79) 80),(R Z5078 u78 78),(R u80 (R u79 Z810 79) 80),(R u80 (R u79 Z810 79) 80)⟩,⟨(R Z1568 u78 78),(R Z6498 u30 30),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u113 Z2506 113),(R Z7701 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3854⟩⟩,⟨⟨⟨Z161,Z4426,Z161,Z161⟩,⟨(R Z1089 u87 87),Z5385,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R Z1887 u108 108) u116 116),Z6933,(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩,⟨⟨(R u23 Z303 23),Z4749,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5666,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2053,(R Z7218 u30 30),Z2053,Z2053⟩,Z3372⟩,⟨⟨(R Z510 u78 78),Z4946,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1409 u92 92) u123 123),(R Z6150 u116 116),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u45 Z2306 45),(R Z7561 u55 55),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3639⟩,⟨⟨Z906,(R Z5116 u78 78),Z906,Z906⟩,⟨(R u79 Z1604 79),(R (R Z6590 u30 30) u55 55),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2525 49),(R Z7770 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5121 u78 78),Z922,Z922⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z6678 u55 55) u116 116),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z7777 u30 30) u116 116),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z166,Z4448,Z166,Z166⟩,⟨Z1095,Z5432,Z1095,Z1095⟩,⟨Z1913,Z6942,Z1913,Z1913⟩,(R u124 (R u122 Z2973 122) 124)⟩,⟨⟨(R u79 Z331 79),(R Z4757 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u56 Z1219 56),Z5681,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2058,(R Z7239 u30 30),Z2058,Z2058⟩,Z3392⟩,⟨⟨(R u43 Z522 43),Z4955,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1415,Z6182,Z1415,Z1415⟩,⟨(R u109 Z2314 109),(R Z7579 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u87 87),(R Z5143 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6757,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨Z189,Z4516,Z189,Z189⟩,⟨Z1127,Z5467,Z1127,Z1127⟩,⟨Z1967,Z6978,Z1967,Z1967⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z372,Z4827,Z372,Z372⟩,⟨Z1276,Z5732,Z1276,Z1276⟩,⟨Z2082,Z7405,Z2082,Z2082⟩,Z3493⟩,⟨⟨Z589,Z5002,Z589,Z589⟩,⟨(R Z1490 u30 30),Z6350,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2334 45),(R Z7634 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4146 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,(R Z5172 u78 78),Z1000,Z1000⟩,⟨Z1780,Z6823,Z1780,Z1780⟩,Z2754⟩,⟨⟨Z244,Z4566,Z244,Z244⟩,⟨Z1145,Z5602,Z1145,Z1145⟩,⟨Z1989,Z7010,Z1989,Z1989⟩,(R u128 Z3186 128)⟩,⟨⟨(R u80 Z396 80),Z4863,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1309,Z5774,Z1309,Z1309⟩,⟨Z2177,(R (R Z7448 u92 92) u116 116),Z2177,Z2177⟩,Z3557⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5031,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1517,(R Z6430 u116 116),Z1517,Z1517⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7661,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1039 u92 92) u116 116),Z5357,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1849,Z6870,Z1849,Z1849⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨Z277,Z4735,Z277,Z277⟩,⟨(R (R u23 Z1173 23) u55 55),Z5636,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z2035,(R (R Z7134 u55 55) u92 92),Z2035,Z2035⟩,Z3319⟩,⟨⟨Z471,(R Z4910 u78 78),Z471,Z471⟩,⟨Z1361,Z6050,Z1361,Z1361⟩,⟨(R u107 Z2239 107),(R Z7507 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3613⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R Z5089 u78 78),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨(R u23 Z1574 23),(R (R Z6534 u30 30) u92 92),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2511 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,(R Z5128 u78 78),Z930,Z930⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6721 u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R (R Z7784 u30 30) u55 55),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z175,Z4470,Z175,Z175⟩,⟨Z1101,Z5441,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z6955,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u124 (R u122 Z2983 122) 124)⟩,⟨⟨(R u79 Z344 79),(R Z4761 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1239,Z5691,Z1239,Z1239⟩,⟨Z2062,(R (R Z7254 u55 55) u92 92),Z2062,Z2062⟩,Z3432⟩,⟨⟨(R u107 Z548 107),Z4961,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,Z6202,Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R Z7593 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z988 u87 87),(R Z5150 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,(R Z6784 u30 30),Z1731,Z1731⟩,(R u113 Z2718 113)⟩,⟨⟨Z193,Z4529,Z193,Z193⟩,⟨Z1132,Z5483,Z1132,Z1132⟩,⟨Z1975,Z6988,Z1975,Z1975⟩,(R u109 Z3137 109)⟩,⟨⟨Z380,Z4838,Z380,Z380⟩,⟨Z1283,Z5753,Z1283,Z1283⟩,⟨Z2093,(R Z7414 u30 30),Z2093,Z2093⟩,Z3500⟩,⟨⟨(R u80 Z602 80),Z5010,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,⟨(R u45 Z2338 45),(R Z7644 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R Z5181 u78 78),Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R (R Z6839 u30 30) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2770⟩,⟨⟨Z258,Z4582,Z258,Z258⟩,⟨(R u23 Z1150 23),Z5609,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1993,(R Z7024 u55 55),Z1993,Z1993⟩,(R u128 Z3198 128)⟩,⟨⟨Z402,Z4876,Z402,Z402⟩,⟨(R (R Z1333 u30 30) u58 58),Z5818,(R (R Z1333 u30 30) u58 58),(R (R Z1333 u30 30) u58 58)⟩,⟨(R u122 Z2201 122),(R (R Z7456 u30 30) u116 116),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3572⟩,⟨⟨(R u80 (R u79 Z752 79) 80),Z5042,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1550,(R Z6458 u30 30),Z1550,Z1550⟩,⟨(R u49 Z2491 49),(R (R Z7679 u55 55) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3826⟩⟩,⟨⟨⟨Z139,Z4331,Z139,Z139⟩,⟨(R u23 Z1044 23),Z5368,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1859,Z6889,Z1859,Z1859⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z292,Z4740,Z292,Z292⟩,⟨(R u23 Z1204 23),Z5653,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R Z2044 u111 111),(R Z7158 u116 116),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3327⟩,⟨⟨Z488,(R Z4914 u78 78),Z488,Z488⟩,⟨Z1382,Z6110,Z1382,Z1382⟩,⟨(R u43 Z2246 43),(R (R Z7526 u92 92) u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z6554 u92 92),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u113 Z2515 113),(R Z7750 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z5132 u78 78),Z934,Z934⟩,⟨(R u128 Z1655 128),Z6727,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2614 113),(R Z7803 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z4484,Z181,Z181⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨Z1943,(R Z6962 u30 30),Z1943,Z1943⟩,(R u124 (R u122 Z2987 122) 124)⟩,⟨⟨Z356,Z4789,Z356,Z356⟩,⟨(R (R Z1251 u87 87) u120 120),Z5708,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2066 56),(R (R Z7260 u30 30) u116 116),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3452⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4983,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1430,Z6298,Z1430,Z1430⟩,⟨(R u109 Z2326 109),(R (R Z7600 u30 30) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R Z5158 u78 78),Z992,Z992⟩,⟨Z1756,(R Z6796 u92 92),Z1756,Z1756⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z225 65),Z4548,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1136,Z5497,Z1136,Z1136⟩,⟨Z1981,(R (R Z6996 u92 92) u116 116),Z1981,Z1981⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z384 80),Z4847,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1292,Z5759,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7425 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3522⟩,⟨⟨(R u45 Z628 45),Z5015,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1506,(R Z6390 u55 55),Z1506,Z1506⟩,⟨(R u109 Z2360 109),(R (R Z7649 u55 55) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4166 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5316,Z1008,Z1008⟩,⟨(R u107 Z1819 107),(R Z6849 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2780⟩,⟨⟨Z264,Z4652,Z264,Z264⟩,⟨(R u23 Z1156 23),Z5615,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z7092 u55 55),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4887,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 Z1342 122),Z5841,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2213 43),(R Z7474 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3579⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R Z5075 u78 78),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1563,(R Z6474 u116 116),Z1563,Z1563⟩,⟨(R u49 Z2500 49),(R Z7697 u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3830⟩⟩,⟨⟨⟨Z158,Z4362,Z158,Z158⟩,⟨Z1067,Z5377,Z1067,Z1067⟩,⟨Z1876,(R Z6898 u55 55),Z1876,Z1876⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z298 u78 78),Z4744,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5663,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2049,(R Z7193 u30 30),Z2049,Z2049⟩,Z3352⟩,⟨⟨(R Z506 u78 78),Z4937,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1398,(R Z6130 u92 92),Z1398,Z1398⟩,⟨(R u45 Z2299 45),(R Z7552 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u23 Z1590 23) 63),(R Z6578 u30 30),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2519 113),(R (R Z7759 u92 92) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z5139 u78 78),Z970,Z970⟩,⟨(R u80 Z1665 80),Z6740,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u56 Z2647 56),(R (R Z7843 u55 55) u116 116),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z185,Z4492,Z185,Z185⟩,⟨Z1123,Z5462,Z1123,Z1123⟩,⟨Z1962,(R Z6972 u92 92),Z1962,Z1962⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z363,Z4800,Z363,Z363⟩,⟨Z1255,Z5712,Z1255,Z1255⟩,⟨Z2076,(R (R Z7284 u55 55) u116 116),Z2076,Z2076⟩,Z3458⟩,⟨⟨Z579,Z4992,Z579,Z579⟩,⟨(R Z1439 u60 60),Z6318,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2330 45),(R Z7609 u55 55),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,(R Z5165 u78 78),Z996,Z996⟩,⟨Z1772,(R Z6809 u30 30),Z1772,Z1772⟩,(R u56 Z2745 56)⟩,⟨⟨(R u65 Z232 65),Z4556,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z5592,Z1141,Z1141⟩,⟨Z1985,(R Z7003 u30 30),Z1985,Z1985⟩,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u80 Z390 80),Z4859,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1304,Z5766,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3540⟩,⟨⟨(R u109 Z663 109),Z5023,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,(R Z6414 u30 30),Z1513,Z1513⟩,⟨Z2435,(R (R Z7655 u30 30) u116 116),Z2435,Z2435⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4182 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z5325,Z1021,Z1021⟩,⟨Z1833,(R (R Z6853 u30 30) u55 55),Z1833,Z1833⟩,(R Z2784 u120 120)⟩,⟨⟨Z270,Z4676,Z270,Z270⟩,⟨(R u23 Z1165 23),Z5626,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R (R Z2022 u47 47) u55 55),Z7112,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z459,(R Z4905 u78 78),Z459,Z459⟩,⟨(R u122 Z1352 122),(R Z5990 u92 92),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u43 Z2224 43),(R Z7502 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3589⟩,⟨⟨(R u80 (R u79 Z811 79) 80),(R Z5081 u78 78),(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1569 u78 78),Z6506,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2507 113),(R (R Z7702 u30 30) u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩⟩,⟨⟨⟨Z162,Z4427,Z162,Z162⟩,⟨(R Z1090 u87 87),Z5392,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1888 u108 108) u116 116),Z6934,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,(R Z2916 u58 58)⟩,⟨⟨(R u23 Z306 23),(R Z4752 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1215,Z5667,Z1215,Z1215⟩,⟨Z2054,(R Z7229 u30 30),Z2054,Z2054⟩,Z3373⟩,⟨⟨(R Z511 u78 78),Z4947,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1410 u92 92) u123 123),Z6154,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2309 45),(R Z7568 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3641⟩,⟨⟨Z907,(R Z5117 u78 78),Z907,Z907⟩,⟨(R u79 Z1610 79),Z6606,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2526 49),(R (R Z7771 u30 30) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28859 ok28859)
