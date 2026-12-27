import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35436 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964249595932) (lf 127555160834096) (lf 155655)) (node (lf 130304007577765) (lf 9297978760649094119464) (lf 130304007577765) (lf 130304007577765)) (node (lf 60478508884042) (lf 9372063014101892137072) (lf 60478508884042) (lf 60478508884042)) (node (lf 16846250155) (lf 13959807056) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 1144021519816441908) (lf 15839248492) (lf 13624254603)) (node (lf 64325255864371) (lf 9298077842039919706156) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 1062965522482430002) (lf 134705007206549) (lf 134705007206549)) (node (lf 508967238012370992) (lf 129752305074196) (lf 508967238012370992) (lf 508967238012370992))) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 12282159251) (lf 12282159251)) (node (lf 12886466742) (lf 7600923349557583544374) (lf 12886466742) (lf 12886466742)) (node (lf 1810525) (lf 765690011374141452) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 15973220462) (lf 17114783975) (lf 17114783975))) (node (node (lf 22542605918217) (lf 1080969471201902620) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9372026958916594040896) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 12617613324) (lf 15638241477) (lf 15638241477)) (node (lf 9408965512754617893054) (lf 1044938478783889446) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 139651063988252) (lf 1071961176865095730) (lf 1089541)) (node (lf 7449485351) (lf 9371873823335123632168) (lf 7449485351) (lf 7449485351)) (node (lf 53331750412365) (lf 14161133624) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 6493992585651732906004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94567463469188) (lf 918841539252813888) (lf 130857453863016) (lf 94567463469188)) (node (lf 134702859460757) (lf 9372026947921477763116) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023641) (lf 1062965523690389572) (lf 2023641) (lf 2023641)) (node (lf 1085498367650955440) (lf 11141382182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50579481198604) (lf 774711497837576220) (lf 50579481198604) (lf 50579481198604)) (node (lf 869299194305052832) (lf 9371864823832450269238) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16980353229) (lf 747685508469276684) (lf 16980353229) (lf 16980353229)) (node (lf 136905708437720) (lf 93469494558756) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 57727649128457) (lf 1117004865827602460) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 9150593976835685220424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 91270203686950) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 97867943788586) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 878300894926897196) (lf 134153170223160) (lf 11074117765)) (node (lf 62126769446957) (lf 7379508371979579588652) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510223433) (lf 129756533358700) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 792714902036152340) (lf 1957999) (lf 1957999))) (node (node (lf 3221323784) (lf 1144021520621748288) (lf 3221323784) (lf 3221323784)) (node (lf 1107989974220161190) (lf 9150449850652492824628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 765690011105705992) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 1071953479075741744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88253503491431971867082756) (lf 927836086473162780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714698912) (lf 855774098549407756) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68727664967788) (lf 104464610951204) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 1044931881915941000) (lf 1135030259721961500) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388872717) (lf 8855446073854818779212) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 11141234726) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 846774598292095024) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 1144021519279570988) (lf 13154877508) (lf 1122313)) (node (lf 1466419) (lf 7600923344060025405484) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670284) (lf 950356289538883622) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144046262788374734) (lf 936830091722686484) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46732801187861) (lf 1144026468625399884) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308769138242388008) (lf 8265096207105371308084) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1007691) (lf 801715504221143048) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618513108) (lf 129754989854828) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 8265069192104676802624) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 792710503989641228) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 114360215797796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26941055082509) (lf 9150359772062875484200) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 104465551179826) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3228021) (lf 11811618864) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1204357) (lf 113262784528412) (lf 134152230699056) (lf 1204357)) (node (lf 103915460010125) (lf 7600923341861002149928) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 950349690724188172) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 15838855276) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476885643) (lf 918841538581725238) (lf 129755526299716) (lf 11476885643)) (node (lf 31339638464533) (lf 9298086849239174463532) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 116012436029496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 801730904363253796) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805764233) (lf 1135030262339436640) (lf 10805764233) (lf 10805764233)) (node (lf 139650863194294) (lf 9150449851752004452406) (lf 139650863194294) (lf 139650863194294)) (node (lf 6510321693) (lf 936826797214531596) (lf 6510321693) (lf 6510321693)) (node (lf 2039929) (lf 846768000416923684) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128487) (lf 918844280247222300) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013061) (lf 7600977402648716738632) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1098982772079230988) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 878301994170105896) (lf 8781695112063214223410) (lf 4630585349)) (node (lf 7382368294) (lf 9371900844932887904296) (lf 7382368294) (lf 7382368294)) (node (lf 62127843434569) (lf 127557509955688) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 855774099086278676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 954868685058244672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675319574676) (lf 7527091336166825705524) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728663) (lf 15571083368) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 103365502828586) (lf 16846332147) (lf 16846332147))) (node (node (lf 15101075617) (lf 918826688060915740) (lf 15101075617) (lf 15101075617)) (node (lf 106115489988768) (lf 8855392018564662329398) (lf 106115489988768) (lf 106115489988768)) (node (lf 2089183) (lf 104464343203852) (lf 2089183) (lf 2089183)) (node (lf 2056315) (lf 855780697229885476) (lf 2056315) (lf 2056315))) (node (node (lf 128104447402149) (lf 1008919572671741980) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 9298276015816687157320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 12617777294) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 11408965674) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 864785697394393132) (lf 1071971067906097208) (lf 13221798021)) (node (lf 7583703081) (lf 8855247897879028072492) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 950356289404665892) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 8707655917696434176020) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 8265042163909842763828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1062927586512699400) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576181) (lf 936846589766008882) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413531813) (lf 1116987273641295900) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 8855337980866691924032) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 90169349013516) (lf 942183) (lf 942183)) (node (lf 68727262249052) (lf 1098968476816965668) (lf 68727262249052) (lf 68727262249052))) (node (node (lf 94569476931722) (lf 1144046255204073500) (lf 94569476931722) (lf 94569476931722)) (node (lf 3394561239868911419404) (lf 9150666036628746534988) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 136905372803301) (lf 1071950179332898858) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 8560090987698906873904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004103) (lf 878307492533633076) (lf 13960183888) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 9150449846254446313516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 679955) (lf 14966669354) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 1098981673104474132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 1117005970372755534) (lf 12147925139) (lf 12147925139)) (node (lf 8187691050) (lf 9371900851529957670964) (lf 8187691050) (lf 8187691050)) (node (lf 1810635) (lf 882808890184990728) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 129755124072556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811120682653817520134) (lf 918834384642424860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 9371873836529263165504) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 8707655913298387664908) (lf 1876069) (lf 1876069)) (node (lf 8523825270) (lf 134151425392676) (lf 8523825270) (lf 8523825270))) (node (node (lf 97318390292645) (lf 7084360464600666636328) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 9298239993616737894484) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 129751902421048) (lf 1925227) (lf 1925227)) (node (lf 3219847) (lf 882809992380973104) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 123158389325852) (lf 1098976173398360114) (lf 1204359)) (node (lf 6936768500368374268044) (lf 9150449844055423057960) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 122608298328076) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630956) (lf 765699907515662356) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1946263557) (lf 1008906383028650038) (lf 127557308317776) (lf 1946263557)) (node (lf 103915996995749) (lf 9298113870836938735660) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 1826872) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 936838893184614436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87970997764232) (lf 1144037463741677664) (lf 87970997764232) (lf 87970997764232)) (node (lf 532536) (lf 8265042165009354391606) (lf 532536) (lf 532536)) (node (lf 8389369933) (lf 9530605580) (lf 8389369933) (lf 8389369933)) (node (lf 545000433883349048) (lf 6494019616045590200356) (lf 545000433883349048) (lf 545000433883349048))) (node (node (lf 31339370061861) (lf 1080973869248479260) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 9298077857433082495048) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 855780697632538666) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 1008898686447255592) (lf 129754318340146) (lf 2483200005)) (node (lf 7583703085) (lf 9371954888128416448552) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 950367283447365652) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590573) (lf 6494019607249497178132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113259295359110) (lf 1008913531800387648) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772796967) (lf 9150404814656219037748) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 16376291444) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1098971778305130538) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 1116985074618007580) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8855446061760190873654) (lf 1614019) (lf 1614019)) (node (lf 6510313560) (lf 1062937482385784844) (lf 6510313560) (lf 6510313560)) (node (lf 17114833147) (lf 96768029491236) (lf 17114833147) (lf 17114833147))) (node (node (lf 97318121808009) (lf 1144027563506122780) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 8265069198701746569292) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 1310862) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 1098982774092496938) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 918841537910636588) (lf 15570108472) (lf 9597689991)) (node (lf 132504104607917) (lf 7527091331768779194412) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353743) (lf 122608298524708) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 801722101290909716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013707411) (lf 927853686511222860) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 7600977391653600460852) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 1062937482117349384) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028021) (lf 12751994936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125906229469349) (lf 864790088797028380) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 7600977398250670227520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 6567806579146423091212) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 1098981674178215972) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128654337392778) (lf 6641602578033813061672) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724082885) (lf 9372062994310682837068) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899561) (lf 104465416962096) (lf 136904835899561) (lf 136904835899561)) (node (lf 3228009) (lf 97868346441776) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13490266249) (lf 954870335466537012) (lf 1071986466303623276) (lf 13490266249)) (node (lf 819754100241744018) (lf 7822320301741961707564) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728659) (lf 116011094638640) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 12751896596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295670933) (lf 1008922875703066708) (lf 14295670933) (lf 14295670933)) (node (lf 139101174472877) (lf 9371954894725486215220) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056415) (lf 12751798280) (lf 2056415) (lf 2056415)) (node (lf 8121147447) (lf 13154648132) (lf 8121147447) (lf 8121147447))) (node (node (lf 819747502366670982) (lf 1116992771199516700) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 9298113881832055013440) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 8707664920497642422284) (lf 7047258149) (lf 7047258149)) (node (lf 140204578889967) (lf 8560081975002093977638) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 103915460059301) (lf 9297969753449839362088) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 9372081013107238862932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7181262891) (lf 130854501335150) (lf 7181262891) (lf 7181262891)) (node (lf 107213926793244) (lf 12752126000) (lf 107213926793244) (lf 107213926793244))))) (node (node (node (node (lf 1335435) (lf 136352529055772) (lf 12617924658) (lf 1335435)) (node (lf 8707709974640019669132) (lf 9150503887250951602216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 1098994316951322636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 1062937482922655764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 1135014320695902262) (lf 130855843250256) (lf 42334217805837)) (node (lf 134702322573477) (lf 9298167914032467279916) (lf 134702322573477) (lf 134702322573477)) (node (lf 531473140044840982) (lf 129757338910828) (lf 531473140044840982) (lf 531473140044840982)) (node (lf 1085498367919587536) (lf 765703206855852070) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118757994446984) (lf 1135043458626453624) (lf 118757994446984) (lf 118757994446984)) (node (lf 106115691421873) (lf 8265060179407863906358) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305037) (lf 855765302456254476) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 855777398694952996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57728185999397) (lf 927853678659469340) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 8855392028460266979400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 846774597889441834) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 1135014319756378152) (lf 134153036005432) (lf 10000343173)) (node (lf 532529) (lf 9298275998224501112872) (lf 532529) (lf 532529)) (node (lf 62128917192781) (lf 122606956314666) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 8707628896098669903892) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288440841) (lf 1116999922857476160) (lf 3288440841) (lf 3288440841)) (node (lf 105015642841255) (lf 7600923348458071916596) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 846753704886501384) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 103365905481776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1400995) (lf 819749693805658140) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 9150666024534118629430) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 6493992581253686394892) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 8707664933691781955620) (lf 17114816747) (lf 17114816747))) (node (node (lf 792726454291169416) (lf 1135023662652096540) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 11007016996) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211577) (lf 127554758180906) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 16375513144) (lf 11208351879)) (node (lf 131953275011240) (lf 9150404810258172526636) (lf 131953275011240) (lf 131953275011240)) (node (lf 132506252353737) (lf 1062965521542905892) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 9002812830075578630164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 1080976073842098252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 9298077846437966217268) (lf 66524816023605) (lf 66524816023605)) (node (lf 2040025) (lf 6567806576947399835656) (lf 2040025) (lf 2040025)) (node (lf 139104664461525) (lf 1310776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526040113757855906) (lf 954862082686615580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528711) (lf 9150503900445091135552) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 7674611223571009454092) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 12752027684) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 59926672416811) (lf 7527046293573482151976) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 9150593980134220103758) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789159081) (lf 1062946278613024816) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244397) (lf 1044931877552980016) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033517067) (lf 1080971125033140276) (lf 936856487383924804) (lf 5033517067)) (node (lf 1089971177395601554) (lf 9298059827641410191404) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 3394597273064513765396) (lf 14161412144) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 62129722499121) (lf 8781695095570539806740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 450583) (lf 1117009268907638868) (lf 450583) (lf 450583)) (node (lf 138551351550124) (lf 9372062981116543303732) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056395) (lf 134149546344456) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 15570567272) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981061849222) (lf 918839882200645660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 3837319128084159971336) (lf 9298167925027583557696) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 7852564549) (lf 1098955282677432332) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 103365233541158) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 130304812884139) (lf 7600878305864728363048) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 9298276029010826690656) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 134153170436212) (lf 15906726059) (lf 15906726059)) (node (lf 107214597963804) (lf 8781587024572645507120) (lf 107214597963804) (lf 107214597963804)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161125400604) (lf 8781713125362212110384) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 9371765736944066543656) (lf 103915728511117) (lf 103915728511117)) (node (lf 60478508884038) (lf 9372081028500401651824) (lf 60478508884038) (lf 60478508884038)) (node (lf 15772246187) (lf 1062977064938602600) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 864791194952532022) (lf 16376119412) (lf 10403045515)) (node (lf 29140480991253) (lf 9371864818334892130348) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 1062972119552196658) (lf 134704470204565) (lf 134704470204565)) (node (lf 508966138500743216) (lf 134150351650836) (lf 508966138500743216) (lf 508966138500743216))) (node (node (lf 12282159239) (lf 1117015863829921888) (lf 12282159239) (lf 12282159239)) (node (lf 139650863194294) (lf 7822284278442500816950) (lf 139650863194294) (lf 139650863194294)) (node (lf 6510321749) (lf 792711609138413580) (lf 6510321749) (lf 6510321749)) (node (lf 17114783927) (lf 16375873652) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112241189) (lf 1116998268757737500) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 9298276011418640646208) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 882809989965053964) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 12617826342) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 774711505823563816) (lf 1098982774629367858) (lf 872488965)) (node (lf 7449436199) (lf 8265096200508301541416) (lf 7449436199) (lf 7449436199)) (node (lf 62127843434573) (lf 14966439992) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 6567779561946705330196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112159649513604) (lf 927847087293972544) (lf 134155988795496) (lf 112159649513604)) (node (lf 134702322458773) (lf 9298276000423524368428) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 1098994320709419076) (lf 1777815) (lf 1777815)) (node (lf 1085497268139327664) (lf 792727003643379754) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6174253076) (lf 810740295393411100) (lf 6174253076) (lf 6174253076)) (node (lf 106115624304816) (lf 7822347328837284118582) (lf 106115624304816) (lf 106115624304816)) (node (lf 1135030266232471756) (lf 765699906978791436) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1121531563521933528) (lf 6567833613938326896676) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57728185999369) (lf 1135019264605519900) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 9298167929425630068808) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 93469226942506) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 104465013604394) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 819749701120606252) (lf 1556536) (lf 13221601413)) (node (lf 7583703085) (lf 7527082324569524437036) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 1310803) (lf 7583965257) (lf 7583965257)) (node (lf 7584211047) (lf 846773496901402644) (lf 7584211047) (lf 7584211047))) (node (node (lf 5368807432) (lf 918844286085726280) (lf 5368807432) (lf 5368807432)) (node (lf 1107989974220161174) (lf 9298023803242437673012) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 792711608869978120) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 11812470832) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414894044227608610) (lf 954857684640038940) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 7600959383852160712768) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 7674584201973245181964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 68727664967772) (lf 936838887815708708) (lf 68727664967772) (lf 68727664967772))) (node (node (lf 1400875) (lf 1144037459110920220) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9150593979034708475980) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 936842190511538218) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 855781797546836016) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899282953) (lf 819754099167117364) (lf 1044949475376562256) (lf 4899282953)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670280) (lf 122608298541094) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788341966) (lf 1062930883168108564) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182836931262867980292) (lf 954876383787122766) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 409642) (lf 8855392017465150701620) (lf 409642) (lf 409642)) (node (lf 67076383981642) (lf 855781794862481416) (lf 67076383981642) (lf 67076383981642)) (node (lf 9298276040563618513076) (lf 134153036365940) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691323431) (lf 1144013269854748700) (lf 3691323431) (lf 3691323431)) (node (lf 13893165191) (lf 8855365002464456196160) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 846773496364531724) (lf 1925283) (lf 1925283)) (node (lf 1139544861982818492) (lf 127554355527716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 59926672416805) (lf 9297933724652820332584) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 9298167936022699835476) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 882803393029505074) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309941) (lf 936852088397889584) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 116559171977244) (lf 104465550475314) (lf 1335429)) (node (lf 130304812884133) (lf 7822284270745919422504) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 1004392886252634124) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930605) (lf 15973073006) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 927848737836482614) (lf 134153572876356) (lf 13624500363)) (node (lf 64325255864357) (lf 9371873825534146887724) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 127558314950712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 90170691354660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805747849) (lf 1135030259721961539) (lf 10805747849) (lf 10805747849)) (node (lf 17047216310) (lf 9298023804341949300790) (lf 17047216310) (lf 17047216310)) (node (lf 6241820749) (lf 1044913188271620108) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 855775199671664676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174537) (lf 927851479636181020) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 8265060189303468556360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 12751831052) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 6567833617236861780010) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 864783498371137576) (lf 127555295051826) (lf 1409392645)) (node (lf 1450033) (lf 8855446054063609479208) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 130856850145390) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 7674584206371291693076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112161729912964) (lf 954868679756505152) (lf 112161729912964) (lf 112161729912964)) (node (lf 1098977826827436180) (lf 7822239241346715402292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 1099008065611399276) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 882798996190953514) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958561) (lf 954855485616750620) (lf 15033958561) (lf 15033958561)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 882793497290637324) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 8560081973902582349860) (lf 8523849851) (lf 8523849851))) (node (node (lf 97318121824393) (lf 1080977167783411740) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 9372062992111659581512) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 12751995022) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1062952877561839658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 864785690951942188) (lf 13959299128) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 9150395803058917769260) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595533) (lf 1004399484933111844) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 8781442893991406600212) (lf 8523735119) (lf 8523735119))) (node (node (lf 369322658711633939) (lf 1008916280780783688) (lf 369322658711633939) (lf 369322658711633939)) (node (lf 35737953558581) (lf 8855337974269622157364) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885013) (lf 1071934785767456776) (lf 16711885013) (lf 16711885013)) (node (lf 134706483601589) (lf 1062947379332612146) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95119098552453) (lf 1135001672419213340) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 747674507715854348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 11006312484) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128654404575394) (lf 1135043453861691420) (lf 128654404575394) (lf 128654404575394)) (node (lf 3984911095072614334476) (lf 9298239989218691383372) (lf 3984911095072614334476) (lf 3984911095072614334476)) (node (lf 132506789388489) (lf 801737500225060912) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162467) (lf 8707664940288851722288) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110512261111943) (lf 900818892459933748) (lf 1062977068025610344) (lf 110512261111943)) (node (lf 100617462112403) (lf 9298023798844391161900) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745107) (lf 1004400585250062384) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 12617678868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 1135020366734786638) (lf 14295408787) (lf 14295408787)) (node (lf 8187691050) (lf 8855446060660679245876) (lf 8187691050) (lf 8187691050)) (node (lf 2056413) (lf 936852085713534984) (lf 2056413) (lf 2056413)) (node (lf 9298276040562678857908) (lf 1556640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100616656707719) (lf 954863182198259740) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 8781442889593360089100) (lf 7315726437) (lf 7315726437)) (node (lf 8523825262) (lf 792724797640802342) (lf 8523825262) (lf 8523825262))) (node (node (lf 103915728511147) (lf 7527082322370501181480) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 9372026969911710318676) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 1163320) (lf 7449976939) (lf 7449976939)) (node (lf 113262784528419) (lf 1044939578966605872) (lf 113262784528419) (lf 113262784528419))))) (node (node (node (node (lf 1335431) (lf 131952334995484) (lf 11945836594) (lf 1335431)) (node (lf 8707709976289488486564) (lf 9298023796645367906344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 950367282910494732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 801728704534691860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3020136461) (lf 1008913531129298998) (lf 8781713142954398154832) (lf 3020136461)) (node (lf 103915996995733) (lf 9371900847131911159852) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 129756533588076) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 1062939682751217700) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972865490509791368) (lf 1117024662070427760) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 532528) (lf 8855337975369133785142) (lf 532528) (lf 532528)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (node (lf 545000433883217976) (lf 6567806592340562624548) (lf 545000433883217976) (lf 545000433883217976))) (node (node (lf 26940786647049) (lf 1117002666804314140) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668971721) (lf 9371864833728054919240) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 8560226075896518934540) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 8707655929791062081578) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 134152364916786) (lf 4630683653)) (node (lf 4362477609) (lf 9150666016837537234984) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 1062965520469164052) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 6567806583544469602324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13825597578) (lf 1080969474624847936) (lf 13825597578) (lf 13825597578)) (node (lf 531455546046693398) (lf 9297978767246163886132) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 1630359) (lf 16376389748) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 11409817642) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 1134999473395925020) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9150593966940080570422) (lf 1630403) (lf 1630403)) (node (lf 6510313552) (lf 1098966279404814348) (lf 6510313552) (lf 6510313552)) (node (lf 16980599027) (lf 801730897383931940) (lf 16980599027) (lf 16980599027))) (node (node (lf 128104984289445) (lf 1008922871206674460) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 8855365009061525962828) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 792723703900536868) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 12752076842) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 927848737165393964) (lf 1071986461069115448) (lf 11208302727)) (node (lf 132504104607913) (lf 7822239236948668891180) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085556937) (lf 950373881590972452) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 855781795667787796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 954875282128011340) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023607) (lf 8265060178308352278580) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843417) (lf 10738532360) (lf 1843417) (lf 1843417)) (node (lf 136905641205973) (lf 114359947362360) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99517413499013) (lf 900818886352863260) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 765688906225369100) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 12617809956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1417261) (lf 6715389554328785485864) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9372081008709192351820) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 882802293517877296) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309929) (lf 103365904629808) (lf 3309929) (lf 3309929)))) (node (node (node (lf 900812293645844612) (lf 1008905283517022260) (lf 15839232108) (lf 900812293645844612)) (node (lf 1089971177462849698) (lf 8265042159511796252716) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1744981) (lf 116011228856368) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 107762072190996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 1008922877850550356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139100905971885) (lf 9150666023434607001652) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826971) (lf 7674728314962298044424) (lf 1826971) (lf 1826971)) (node (lf 8523800631) (lf 13959954512) (lf 8523800631) (lf 8523800631))) (node (node (lf 1035927981128999074) (lf 1135007169977434140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874249) (lf 9371900858127027437632) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 97865930522636) (lf 7852630117) (lf 7852630117)) (node (lf 140204578889919) (lf 96768163708966) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 95119232770189) (lf 9371756729744811786280) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 9150666047623862812768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1540238) (lf 16040960235) (lf 16040960235)) (node (lf 98966985670684) (lf 7674728336952530599984) (lf 98966985670684) (lf 98966985670684))))) (node (node (node (node (lf 1597579) (lf 138549404860444) (lf 882809992515190834) (lf 1597579)) (node (lf 8707709976289488437388) (lf 9371864816135868874792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 14161117196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 1098966279941685268) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000834017453136196747268) (lf 900825489529700416) (lf 134154378182736) (lf 81000834017453136196747268)) (node (lf 134702322573461) (lf 9371954890327439704108) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 1728702) (lf 1777875) (lf 1777875)) (node (lf 1085498367919587504) (lf 103365234393126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118757994430600) (lf 1144050657881211000) (lf 118757994430600) (lf 118757994430600)) (node (lf 106115691421857) (lf 8855355989767643299894) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980386013) (lf 8707529812508821061644) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 7674611236765148987428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112224777) (lf 954875276826345500) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 9150539933640156676168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 855781797144182826) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 1144006675268616232) (lf 1540152) (lf 11074084997)) (node (lf 7583834161) (lf 9372080988917983051816) (lf 7583834161) (lf 7583834161)) (node (lf 6510223437) (lf 116010289201200) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368015970476) (lf 9002776801278559600660) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435924489) (lf 1135012670153392192) (lf 5435924489) (lf 5435924489)) (node (lf 135801968418983) (lf 7822284277342989189172) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 76974940848136) (lf 6510288981) (lf 6510288981)) (node (lf 66528305913909) (lf 104465417109552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466531) (lf 864785690750451740) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 9298239977124063477814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 6567779557548658819084) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1144052860663513322) (lf 9002812838871671652388) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1044931881915957412) (lf 1144030862041055260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 792724803412164646) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 1556668) (lf 13355835527)) (node (lf 131954281685164) (lf 9371765739143089799212) (lf 131954281685164) (lf 131954281685164)) (node (lf 8855446076609906966728) (lf 1062972118612672548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 97866467393556) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 1117004870861127756) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9371864822732938641460) (lf 66524279119913) (lf 66524279119913)) (node (lf 761931) (lf 846773496096096264) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 12752224416) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412490009117514285188) (lf 1008905279020367900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 9298077853035035983936) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703804) (lf 7674728330355460833316) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 24741897609229) (lf 7822194198753371848744) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 9298167932724164952142) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835670185) (lf 1071953477867782192) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309933) (lf 1062946276330897456) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9597722763) (lf 1116999922052169780) (lf 13154893892) (lf 9597722763)) (node (lf 1482805) (lf 9371846803936382615596) (lf 1482805) (lf 1482805)) (node (lf 4280059004650550607892) (lf 14966718512) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 62129454063665) (lf 127553281785876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237139) (lf 1135023667417153620) (lf 1237139) (lf 1237139)) (node (lf 138551150149804) (lf 9372080995515052818484) (lf 138551150149804) (lf 138551150149804)) (node (lf 1663131) (lf 87970460827660) (lf 1663131) (lf 1663131)) (node (lf 16712130743) (lf 1071986464424575084) (lf 16712130743) (lf 16712130743))) (node (node (lf 1384489) (lf 927847081589604380) (lf 1384489) (lf 1384489)) (node (lf 3837319128084159954952) (lf 9371954901322555981888) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 6778560549) (lf 9395699724) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 104464745168934) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 130303739125901) (lf 7822239234749645635624) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523139655) (lf 9372063005305799114848) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846282987) (lf 1556622) (lf 16846282987) (lf 16846282987)) (node (lf 105564055535644) (lf 114361021104176) (lf 105564055535644) (lf 105564055535644)))))) (node (node (node (node (node (lf 1106053) (lf 112163272884252) (lf 129754184122416) (lf 1106053)) (node (lf 130304812916909) (lf 7379562412976084877352) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967755) (lf 9372081032898448162936) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 1071984264193359976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 878307492667850806) (lf 114362363281476) (lf 11476787339)) (node (lf 64324987412517) (lf 8265069181109560524844) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 14161428530) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 765702107344224292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805764245) (lf 1117015865977405536) (lf 10805764245) (lf 10805764245)) (node (lf 139650863194294) (lf 8265006136212335362102) (lf 139650863194294) (lf 139650863194294)) (node (lf 6510321741) (lf 103363623616524) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061863) (lf 1135012667535654940) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614601) (lf 9372062987713613070400) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 936853185493598220) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1071961176059789350) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 878296496611885096) (lf 12752142386) (lf 1409359877)) (node (lf 3221569574) (lf 9150539916047970631720) (lf 3221569574) (lf 3221569574)) (node (lf 5436465229) (lf 14161510542) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823949) (lf 738671706507608084) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891447050372) (lf 927848738507571264) (lf 130857722298476) (lf 918828891447050372)) (node (lf 846776247694688404) (lf 9372062976718496792620) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728711) (lf 14161576004) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 801734202898137130) (lf 7852679219) (lf 7852679219))) (node (node (lf 6174253068) (lf 819747494782369820) (lf 6174253068) (lf 6174253068)) (node (lf 106115624304800) (lf 8855364996966898057270) (lf 106115624304800) (lf 106115624304800)) (node (lf 1843423) (lf 792721504743063564) (lf 1843423) (lf 1843423)) (node (lf 136905708339416) (lf 792723698129174564) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 97318121824421) (lf 1144026463994478620) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 96767761825840) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 1062942977796014122) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 878301994438541356) (lf 13153894456) (lf 11074183301)) (node (lf 4362477609) (lf 7822230229749414133804) (lf 4362477609) (lf 4362477609)) (node (lf 7584096337) (lf 1728672) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574799) (lf 855780696156143636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5369102348) (lf 918844288233209928) (lf 5369102348) (lf 5369102348)) (node (lf 1107986125593821334) (lf 9371810779537410097204) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 103363623583752) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 103366039699506) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 8707601870102859120652) (lf 843877) (lf 843877)) (node (lf 68727664902236) (lf 1044925280483213348) (lf 68727664902236) (lf 68727664902236))) (node (node (lf 368683) (lf 1117024657037197340) (lf 368683) (lf 368683)) (node (lf 59928551661581) (lf 9298167931624653324364) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 1044928581568626730) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 7231925414389403238448) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152082650513412) (lf 878301994975412276) (lf 1062963873886077008) (lf 9740205152082650513412)) (node (lf 3691405331) (lf 8265006130714777223212) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069898653896) (lf 14966636582) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144045712696983758) (lf 1098959680723943444) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645083369476) (lf 1008919579315667022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 999474) (lf 9150539922645040398388) (lf 999474) (lf 999474)) (node (lf 1827037) (lf 104462731902984) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618382004) (lf 1540256) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691307015) (lf 864791188308672540) (lf 3691307015) (lf 3691307015)) (node (lf 15503777927) (lf 9150512907644345892928) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 855780695619272716) (lf 1990851) (lf 1990851)) (node (lf 2089087) (lf 9003074047650059616292) (lf 2089087) (lf 2089087))) (node (node (lf 59926672416781) (lf 9371720700947792756776) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 9371954912317672259668) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 12751847480) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3252619) (lf 1062952877964492848) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 116561319460892) (lf 936846584397103154) (lf 1597573)) (node (lf 130303739076749) (lf 8265006128515753967656) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 950357387305697292) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 16375726196) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 954863187500105782) (lf 8707908152260916215888) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 8265096202707324796972) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 129757338239032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 103365100175396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942549) (lf 1135030264486920288) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1062927586781134860) (lf 8389369941) (lf 8389369941)) (node (lf 66528305946681) (lf 8560036937906308562980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 57728185999399) (lf 954873077803057180) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 8855355999663247949896) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 7674728317161321299980) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 792726996664057898) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 878307491728326696) (lf 8781713126461723738162) (lf 2483134469)) (node (lf 3288703017) (lf 9150593959243499175976) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192783) (lf 1728654) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 9002749779680795328532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597698182) (lf 954870336271843392) (lf 9597698182) (lf 9597698182)) (node (lf 1098981675319459988) (lf 8264961099116549947444) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2023647) (lf 15839420524) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 1044928582776586282) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 1008898681950502940) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9298113876334496874550) (lf 565315) (lf 565315)) (node (lf 53332488683600) (lf 936836692819181580) (lf 53332488683600) (lf 53332488683600)) (node (lf 1024123) (lf 8707655926492527198244) (lf 1024123) (lf 1024123))) (node (node (lf 128104984289447) (lf 1117005965339246620) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 9372081006510169096264) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 114359947870288) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 12617859114) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 878307491996762156) (lf 1062977062656868408) (lf 2617319431)) (node (lf 106114751766697) (lf 9371756731943835041836) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573321) (lf 122606552809508) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 9002803822876323872788) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 1080973874818842696) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 9150485879449511854132) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777877) (lf 9530572808) (lf 1777877) (lf 1777877)) (node (lf 139104933028069) (lf 11946688562) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125905692598437) (lf 1144008871808172060) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 9298059838636526469184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 1044938478649671716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1053936882281627786) (lf 1144050653250650140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 3984911093423145517068) (lf 9372026965513663807564) (lf 3984911093423145517068) (lf 3984911093423145517068)) (node (lf 132506789388457) (lf 96766553161776) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178857) (lf 8781451916583824146480) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11342520453) (lf 918841538447507508) (lf 1071984267280367720) (lf 11342520453)) (node (lf 133602945179827) (lf 9371810775139363586092) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 116010288349232) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 1062953975597072404) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147925125) (lf 1135020368882270286) (lf 12147925125) (lf 12147925125)) (node (lf 106115557138605) (lf 9150593965840568942644) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810587) (lf 1044938476770623496) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 936856485370658884) (lf 2023543) (lf 2023543))) (node (node (lf 127005875314855) (lf 1008906378532012060) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 8855392024062220468288) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 96766418878476) (lf 7852597349) (lf 7852597349)) (node (lf 8523792494) (lf 846773498109362214) (lf 8523792494) (lf 8523792494))) (node (node (lf 97318390292621) (lf 8264952085320225423400) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 9298276022413756923988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255283307) (lf 12752224398) (lf 8255283307) (lf 8255283307)) (node (lf 92369915805724) (lf 1062953977476120624) (lf 92369915805724) (lf 92369915805724))))) (node (node (node (node (lf 1597575) (lf 131954482479132) (lf 104466222563378) (lf 1597575)) (node (lf 8707655931444491223180) (lf 9371810772940340330536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 950373879980359692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 87970862792724) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5167620109) (lf 1116999922186387510) (lf 9003074071839315427408) (lf 5167620109)) (node (lf 134702859460787) (lf 8855446056262632734764) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 1728700) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 1098968479770247204) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118757994446996) (lf 1135039060579942512) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362534960) (lf 9150485880549023481910) (lf 4362534960) (lf 4362534960)) (node (lf 8389369885) (lf 6493920523659648335884) (lf 8389369885) (lf 8389369885)) (node (lf 545000433077911608) (lf 765702100364902436) (lf 545000433077911608) (lf 545000433077911608))) (node (node (lf 57727649128485) (lf 1135017065582231580) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013001) (lf 8265069196502723313736) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 8707800028486463782924) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 96768432144426) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 1080971124227833896) (lf 114361826410552) (lf 4630814725)) (node (lf 401449) (lf 9298239969427482083368) (lf 401449) (lf 401449)) (node (lf 62127843418185) (lf 14161182740) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 765693304271880212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13825597574) (lf 1080971125838446656) (lf 13825597574) (lf 13825597574)) (node (lf 531455546046595094) (lf 7379562419573154644020) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 2023575) (lf 639588122027458568) (lf 2023575) (lf 2023575)) (node (lf 68727597867109) (lf 801737501433020464) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1351843) (lf 1144006672784883740) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 6510280784) (lf 10738565132) (lf 6510280784) (lf 6510280784)) (node (lf 16980599019) (lf 855781796741529636) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104447385737) (lf 1080980466318344220) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 9298086866831360507980) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 103365100027940) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 8707800044979138199594) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 954857689941966892) (lf 1099008059235991608) (lf 13355786375)) (node (lf 105564995944616) (lf 8264961094718503436332) (lf 105564995944616) (lf 105564995944616)) (node (lf 132505178579145) (lf 1004417077119418404) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 7674647256766074994708) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 954875284275494988) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 8855355988668131672116) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 90169080578056) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205941) (lf 129753110380600) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125906229502117) (lf 918833285130780700) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 846770197829599244) (lf 1876131) (lf 1876131)) (node (lf 139104664395965) (lf 1062953976670814244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26941055131685) (lf 7084324435803647606824) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 8855392031758801862734) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803273) (lf 936845489046421552) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342697) (lf 104465416257584) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1138699) (lf 1008913530995081268) (lf 15973449838) (lf 1138699)) (node (lf 8929043885775664726162) (lf 8855337969871575646252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 122608298623024) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 114359142055956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 1080980469741125716) (lf 1237015) (lf 1237015)) (node (lf 105565801316524) (lf 9298239976024551850036) (lf 105565801316524) (lf 105565801316524)) (node (lf 1728715) (lf 114358336749576) (lf 1728715) (lf 1728715)) (node (lf 16712130803) (lf 1062977066146562152) (lf 16712130803) (lf 16712130803))) (node (node (lf 1035920284480454790) (lf 1144014369366392860) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 3837319128084159971396) (lf 8855446067257749012544) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 7315693637) (lf 1044912086343680012) (lf 7315693637) (lf 7315693637)) (node (lf 140204578824383) (lf 801731996895559718) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 130303739125925) (lf 7084369471799921393704) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 9298240000213807661152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 114361961136208) (lf 16846266603) (lf 16846266603)) (node (lf 107214463729692) (lf 8560226095687728234544) (lf 107214463729692) (lf 107214463729692))))) (node (node (node (node (lf 1597587) (lf 138551552344092) (lf 1044939579100823602) (lf 1597587)) (node (lf 3288686631) (lf 8855364989270316662824) (lf 3288686631) (lf 3288686631)) (node (lf 1712209) (lf 14966587534) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 10738630676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 900827140743299136) (lf 8781713156148537688168) (lf 112711552835723)) (node (lf 103915996881045) (lf 9150666019036560490540) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827033) (lf 1827006) (lf 1827033) (lf 1827033)) (node (lf 8892402629997261095088) (lf 104464746020902) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403070090) (lf 1144052854756982908) (lf 10403070090) (lf 10403070090)) (node (lf 106115691323553) (lf 9150503894947532996662) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 81373255860236) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 8707628904894762926116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31339370061833) (lf 1008918473160097820) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 9371900862525073948744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 134149814779916) (lf 16577847527) (lf 16577847527)) (node (lf 3178773) (lf 8707664936990316838954) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 1144021519011135528) (lf 129755123646520) (lf 13221568645)) (node (lf 925745) (lf 6715425585324827770924) (lf 925745) (lf 925745)) (node (lf 7583965261) (lf 122607358967856) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 93468420816916) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5436219405) (lf 1135014321366990912) (lf 5436219405) (lf 5436219405)) (node (lf 105015642742935) (lf 8265006135112823734324) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 87970460794888) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 1044931881311469616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 900814488306286620) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9372026953419035902006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 738667308461096972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2072701) (lf 97867541135396) (lf 2072701) (lf 2072701))) (node (node (lf 1044928033423917192) (lf 1080987063388209180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710789) (lf 9298113888429124780108) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803303) (lf 1044926382545371174) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 134151828045866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 1080971124496269356) (lf 936856487249707076) (lf 11208417415)) (node (lf 131954281685160) (lf 7379562415175108132908) (lf 131954281685160) (lf 131954281685160)) (node (lf 1008921229322191048) (lf 14161313828) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144046262788374758) (lf 103364025581588) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46731190509587) (lf 1135019267223158860) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023593) (lf 7822347327737772490804) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 855780695350837256) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 107764757299268) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526037914533249156) (lf 1080962874132037660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 9371864829330008408128) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 93467883945996) (lf 1892515) (lf 1892515)) (node (lf 1139548161054572732) (lf 107763145932836) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 59926403964965) (lf 8264916056523206393896) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 9298276019115222040654) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 11812323376) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342701) (lf 1071953475719856176) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10403029131) (lf 1135006073083625524) (lf 15570813032) (lf 10403029131)) (node (lf 31339638579237) (lf 8265060173910305767468) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 950367285460631602) (lf 134704738771141) (lf 134704738771141)) (node (lf 4169459615997977296944) (lf 8781713109969049321492) (lf 4169459615997977296944) (lf 4169459615997977296944))) (node (node (lf 1237127) (lf 1144030864524427348) (lf 1237127) (lf 1237127)) (node (lf 1135012671898681516) (lf 7379562420672666271798) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056347) (lf 738668413609869324) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 1099008062188847212) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786663461) (lf 954868679756480540) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 9150666030031676768320) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 936852085981970444) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 1044926379994841126) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 103915728511141) (lf 8264961092519480180776) (lf 103915728511141) (lf 103915728511141)) (node (lf 495439944778072134) (lf 9372081019704308629600) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 16040943819) (lf 1062957273729302596) (lf 16040943819) (lf 16040943819)) (node (lf 107215269134364) (lf 8707908134668730171440) (lf 107215269134364) (lf 107215269134364)))))) (node (node (node (node (node (lf 1138821) (lf 113260637044764) (lf 130853695766576) (lf 1138821)) (node (lf 130304007577741) (lf 7527136365566029725736) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 950340894631034892) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 1071986463216615532) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 900819991971561526) (lf 127556503011396) (lf 13624270987)) (node (lf 64324987412501) (lf 9150512896649229615148) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 14161510456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 792723705108496420) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659209) (lf 1135030259721961507) (lf 10134659209) (lf 10134659209)) (node (lf 17047224511) (lf 8855301946572114755638) (lf 17047224511) (lf 17047224511)) (node (lf 8389402717) (lf 104463135244300) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 747687701855387684) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26940786663433) (lf 1144019866924613660) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 9372081002112122585152) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 1062953975060201484) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 12752044070) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 819747502097350696) (lf 8707908135768241799218) (lf 2483101701)) (node (lf 7382368298) (lf 9298113868637915480104) (lf 7382368298) (lf 7382368298)) (node (lf 53331750412361) (lf 14966833294) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 846766899831537684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112161729912970) (lf 954868679756480547) (lf 134156257230956) (lf 112161729912970)) (node (lf 1098981675319574692) (lf 7084369478396991160372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023635) (lf 1062965524495695952) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 93469226237994) (lf 16577896691) (lf 16577896691))) (node (node (lf 50579481198604) (lf 864783491727163420) (lf 50579481198604) (lf 50579481198604)) (node (lf 106115624206496) (lf 8265096208204882935862) (lf 106115624206496) (lf 106115624206496)) (node (lf 1827023) (lf 103364831576076) (lf 1827023) (lf 1827023)) (node (lf 136905574121688) (lf 846773497975144484) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 92919941079177) (lf 954876376337989660) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 9298239987019668127816) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 97867273453618) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 1098971775351849002) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 864785690750451747) (lf 1062963868517138488) (lf 13221666949)) (node (lf 62126769446953) (lf 8264952087519248678956) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 1826976) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523751535) (lf 8560081965106489327636) (lf 8523751535) (lf 8523751535))) (node (node (lf 5369102344) (lf 954873083104755784) (lf 5369102344) (lf 5369102344)) (node (lf 1107989974220062870) (lf 7527172400960118521908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 1044913188003184648) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 104465551327282) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414894044026257412) (lf 1080958476085461020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 8265042170506912530496) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 9002749775282748817420) (lf 876647) (lf 876647)) (node (lf 563017031416119388) (lf 1062939679261130788) (lf 563017031416119388) (lf 563017031416119388))) (node (node (lf 876587) (lf 1135039055815114780) (lf 876587) (lf 876587)) (node (lf 3984911095072614334532) (lf 9371954907919625748556) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 128108608430249) (lf 1062942980078141482) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244363) (lf 7674647272159237783600) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11342520455) (lf 864790095440904244) (lf 1071971073140834384) (lf 11342520455)) (node (lf 7717969971) (lf 8855301941074556616748) (lf 7717969971) (lf 7717969971)) (node (lf 696403) (lf 14161362986) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 9932570644) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 1080977173353726030) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 999466) (lf 9298113875234985246772) (lf 999466) (lf 999466)) (node (lf 1810643) (lf 9127264264) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 107764891516996) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6912663591) (lf 900819985864507420) (lf 6912663591) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 9298086860234290741312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 8560081960708442816524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 69827176611950) (lf 129753378816036) (lf 69827176611950) (lf 69827176611950))) (node (node (lf 59926403915789) (lf 6715425583125804515368) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9150666041026793046100) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 114358739402808) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3187075) (lf 12617908272) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 123156241842204) (lf 1062947375842525234) (lf 1138823)) (node (lf 130304812884109) (lf 8855301938875533361192) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 116011228561420) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 738678309751390228) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 954870335600754742) (lf 8781695128555888640080) (lf 1155085)) (node (lf 64324987297813) (lf 9150539918246993887276) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 1728568) (lf 729171) (lf 729171)) (node (lf 132507191877809) (lf 104464611803172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563942537) (lf 1144037461594194016) (lf 14563942537) (lf 14563942537)) (node (lf 4362534960) (lf 7527172402059630149686) (lf 4362534960) (lf 4362534960)) (node (lf 6241820701) (lf 1071934786035892236) (lf 6241820701) (lf 6241820701)) (node (lf 545000433883349080) (lf 91270471270436) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 57727112241161) (lf 1008916274136809500) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 9150503904843137646664) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 8707745985290935238668) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 846773498377797674) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 918841537642201128) (lf 9003074055346641010738) (lf 4630618117)) (node (lf 401453) (lf 9298167911833444024360) (lf 401453) (lf 401453)) (node (lf 6510223439) (lf 1826958) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590605) (lf 90169885884436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113259295359110) (lf 1008911880586788928) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 15973736558) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 1062942981286101034) (lf 16846315699) (lf 16846315699))) (node (node (lf 319523) (lf 1080956277062172700) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9371900852629469298742) (lf 614467) (lf 614467)) (node (lf 53332488683600) (lf 1044923083876270092) (lf 53332488683600) (lf 53332488683600)) (node (lf 1040507) (lf 9002803831672416895012) (lf 1040507) (lf 1040507))) (node (node (lf 128104447402121) (lf 1135020364117164060) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 7822347340931912024140) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 127554087403624) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 1062953977073467434) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 900827139401121836) (lf 1071984262045827128) (lf 4764803079)) (node (lf 132503030833321) (lf 7084369473998944649260) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 116011228758052) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 96766955749396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 1135017068199903304) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 9298059832039456702516) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272265) (lf 765699906710355976) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 12617777208) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99517145063557) (lf 819754091852234780) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 6494019602851450667020) (lf 1925349) (lf 1925349)) (node (lf 139105067180221) (lf 1062952877159186468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1053936882281627786) (lf 1144052852273938460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 3984911095072614285324) (lf 9298276018015710412876) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 136904835899593) (lf 103365905334320) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211625) (lf 9002812845468741419056) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13490004101) (lf 927848737702264884) (lf 15570796648) (lf 13490004101)) (node (lf 133602945163411) (lf 7527172396562072010796) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 122607358115888) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 1098982772616101908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 1144027568137027662) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472885) (lf 9298167918430513791028) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827019) (lf 12617580552) (lf 1827019) (lf 1827019)) (node (lf 8523817079) (lf 1062957274937262148) (lf 8523817079) (lf 8523817079))) (node (node (lf 127005875298439) (lf 1080963973643681820) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 9150539929242110165056) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 855781795130916876) (lf 7047258181) (lf 7047258181)) (node (lf 69827176611950) (lf 855780697364103206) (lf 69827176611950) (lf 69827176611950))) (node (node (lf 130304007577771) (lf 9150395800859894513704) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 9372062998708729348180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 114361826918480) (lf 7315742763) (lf 7315742763)) (node (lf 107213658325020) (lf 1098982774495150128) (lf 107213658325020) (lf 107213658325020))))) (node (node (node (node (lf 1204363) (lf 136350381572124) (lf 1071960077353467954) (lf 1204363)) (node (lf 8707709976289488486540) (lf 8265060171711282511912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 1062965519932293132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623227781164) (lf 103364831641620) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5167751181) (lf 1135007172595253302) (lf 129756331606096) (lf 5167751181)) (node (lf 99517816152213) (lf 9150593961442522431532) (lf 99517816152213) (lf 99517816152213)) (node (lf 974919) (lf 1827004) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 11007164452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118757323341960) (lf 1144046259834699888) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362534960) (lf 9298059833138968330294) (lf 4362534960) (lf 4362534960)) (node (lf 15101305045) (lf 846758103201513484) (lf 15101305045) (lf 15101305045)) (node (lf 544999333566283832) (lf 846770199440212004) (lf 544999333566283832) (lf 544999333566283832))) (node (node (lf 31338833158153) (lf 1144024264971190300) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 8855365006862502707272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 114358605185036) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 801734195918815274) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 1134999476013858856) (lf 127555966140472) (lf 9463472261)) (node (lf 7583703081) (lf 9372026945722454507560) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 122606553661476) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 855777397621211156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113259295359110) (lf 1116998271643877440) (lf 113259295359110) (lf 113259295359110)) (node (lf 531454995955236886) (lf 7527136372163099492404) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 9076798002143725928598) (lf 720652915320127496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 96767761121328) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 810742494416699420) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 6272631652368769122316) (lf 123709890896033) (lf 123709890896033)) (node (lf 17114816755) (lf 7674647265562168016932) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104984289417) (lf 1117009263874179100) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634004080183119200394) (lf 8265096220299510841420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 1071946880798015524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 114360618450986) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134610055) (lf 954870334929666092) (lf 15838576696) (lf 10134610055)) (node (lf 1080969475564863656) (lf 8855256905078282829868) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353741) (lf 1044957720103157796) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 8707664924895688933396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 1008918479804039244) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 9150503893848021368884) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777865) (lf 91268592222216) (lf 1777865) (lf 1777865)) (node (lf 136905641074869) (lf 134151156957240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6641602578041397330052) (lf 927840484519739420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302198343) (lf 8855355995265201438784) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 855777397084340236) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 1098982773689843748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26941055131661) (lf 7379472340983537303592) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 8855446074954330406990) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 1044931880103510064) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195245) (lf 936845484885475376) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2885787659) (lf 1080962877555081268) (lf 16376103028) (lf 2885787659)) (node (lf 1089970077883973778) (lf 9150485875051465343020) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 4280059004650550607940) (lf 1044957720908464176) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 62129722695729) (lf 8707908119275567382548) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691175955) (lf 1080980471888609364) (lf 3691175955) (lf 3691175955)) (node (lf 138551351550132) (lf 9298276004821570879540) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (node (lf 17114800375) (lf 1071984265401319528) (lf 17114800375) (lf 17114800375))) (node (node (lf 8486322021408760414342) (lf 900825483422728220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 3246987285079943315464) (lf 9150593972437638709312) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 7315693605) (lf 1062926485121597452) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388927) (lf 97867675353126) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103915460059277) (lf 7527091329569755938856) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 9372026976508780085344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 127556100669544) (lf 15906726091) (lf 15906726091)) (node (lf 100066497314844) (lf 8707800048277673082928) (lf 100066497314844) (lf 100066497314844))))) (node (node (node (node (lf 7158066364012550996100) (lf 139648916504604) (lf 1062953977610338354) (lf 7158066364012550996100)) (node (lf 7449485355) (lf 9298086847040151207976) (lf 7449485355) (lf 7449485355)) (node (lf 44535523156041) (lf 116010289053744) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 6272631656766815633428) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835717) (lf 918839888039215168) (lf 129757942218856) (lf 112711552835717)) (node (lf 134702859460773) (lf 9298239971626505338924) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777863) (lf 950373883738456132) (lf 1777863) (lf 1777863)) (node (lf 1085498367919390896) (lf 1062940782262845478) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1946320908) (lf 1144052856904466556) (lf 1946320908) (lf 1946320908)) (node (lf 106115557105825) (lf 9298077847537477845046) (lf 106115557105825) (lf 106115557105825)) (node (lf 16980353237) (lf 738678309214519308) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437736) (lf 9002776810074652622884) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 57728186064937) (lf 1080976068271767580) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 8855446071655795523656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 103364026286100) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 9002812842170206535722) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 810742501865848876) (lf 130854635290680) (lf 10000375941)) (node (lf 3288703017) (lf 7084360466799689891884) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192777) (lf 116012436684880) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 6567833605142233874452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436219401) (lf 1144019869408149568) (lf 5436219401) (lf 5436219401)) (node (lf 855784546461073558) (lf 8855301945472603127860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901717) (lf 747675612596191240) (lf 8120901717) (lf 8120901717)) (node (lf 112434528969722038816768052) (lf 1062946279820984368) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078370853) (lf 918828887084204060) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 9298276005921082507318) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764448) (lf 846766899294666764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 563017031416119388) (lf 103365099323428) (lf 563017031416119388) (lf 563017031416119388))) (node (node (lf 1044931881915957384) (lf 1117015860944044060) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162629) (lf 9371900864724097204300) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 1062940781054885926) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 801737494453698608) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 1135014320024813612) (lf 1044942878306795588) (lf 13356032135)) (node (lf 1080969475564863656) (lf 7527136367765052981292) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080978823360118984) (lf 14966620196) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 104463537209364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46731190509573) (lf 1135019269370642508) (lf 46731190509573) (lf 46731190509573)) (node (lf 11511308765289750364200) (lf 9298086853637220974644) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 680011) (lf 96766150443016) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 127555966599272) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8412526040113556504708) (lf 1116991671687872540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 7822347334334842257472) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 6567833600744187363340) (lf 1990891) (lf 1990891)) (node (lf 1139548160517701820) (lf 8707800041680603316260) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 59926403964941) (lf 8855211866882985787432) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 8855446078252865290324) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 103366039552050) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3285391) (lf 1098975073886732336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 1135014320561684532) (lf 1099008064202113132) (lf 11476770955)) (node (lf 31339638579221) (lf 9150503889449974857772) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 950373882530496562) (lf 134704738771093) (lf 134704738771093)) (node (lf 508967238280806448) (lf 9003074038853966594068) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 1499287) (lf 1144030866671910996) (lf 1499287) (lf 1499287)) (node (lf 140200686117047) (lf 7527136373262611120182) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 747675612864626700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577880247) (lf 15839002732) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174565) (lf 1008911876090232860) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 9298239982621621616704) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1062952875548573708) (lf 16443580645) (lf 16443580645)) (node (lf 1148553160883421374) (lf 11140530214) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 97318390243469) (lf 9150404808059149271080) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985767317574) (lf 9298276037806919712880) (lf 43985767317574) (lf 43985767317574)) (node (lf 16040943787) (lf 1071971070053826640) (lf 16040943787) (lf 16040943787)) (node (lf 109962102112284) (lf 8781695110963702595632) (lf 109962102112284) (lf 109962102112284)))))))
set_option maxRecDepth 524288 in
private def p35436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12228f4c46b0911479e1a08484a3cb141c18985330cf21d128f1c57d0c6d0e961d283f4a3c318243a451df88d612128edc52122eb17cc3429174a3b3034413851d78a361d728e7c2390625468e2e491a2a37f190434051ad814e02546c04823a35a208c11c89d4a35b208c18989d4a34b40647a9827d2075278e2bf872493b7098c80c49d78d8a1b542b349d18dee14a436086cd0e62475a411c92109b227444ed86d70d9e208c4f149d1a39e4764359812913ba12ec41280e113a21b448d289e2904b119c23d4823a35a2794396873d0dee14a44eb8823104a27448ef877b09d61aa48ed89d3237e1c942bf86e8a3b70abc8ed51df85fe46e44e951dd8a0e46da8edc27b04e640561319014a3b3275c77251d78ef2475632686510acd474e26c8114a3a313648d051cf8a1e14544ed86cf13c546b649091ad0d661b3c4f191cd8a2a46328e2c525238946b68d689daa39713542ea8724a3931484314875ea36303848d851c78de61da24ebc9d713b61b3c36b82faa38b132c28b853ea387191c3b551c18a0e46328dfc6fb0d86132c17f87250ef61dfc2ca84fd233d46f639691b984c60b928d4c525235146d611d831293bf0d6c1d049d78d6646bc8da91b913ba24848de84d10a1e119c23d84bd13ae04a486891a90a8627644f18459014e277c31d80950c1234c28dec4d10a1e119c06d81290a7e045408885430a3212d44ec8725072e275c25e91bb867211da8dcc9210a1e119c35984bb08f603844e886d113c646de3968742a36b248428784670d6614944ee84bb08f612bc24e91af01b604548d9c31b193946c628791ab88ce46aa8d7c2f90da20bd28d6c50f0d6646344f186d113a2038409151ab897611ea8d4c4d1232d469639691a4a34f16543bc51a58a1e1d0a8d1c6f70a5216f42b387390c9a1de28d0c0ff0229467e23586d30bfa159a8cec6b30e85466e36086cd0acd466637d8720a32f146c29f5195896a1c828c9c061018d464607f87030585463e29486f70ef546363958742876b0ed427f463f8a4a18fa8c5c6f70dae46262658720828b00d40a251878a3a0d0424351858766434a8c1c07f220d46062d285a3096d45fe2ff865ca1c704dc2d290e2a2fb00fc054517b80fe02828bcc57d0bbd45de2bf85dea2eb15f431c41cf8bf201fc0fd81cea283166c8a051738ea6161431e5171811213fa055c5850eb9029e0538007015545be26a84b6a2db28fc51e82d113a145ae2fc81caa2c704ec8b151698b161b8a8b3c59b035a44aa879c49f094243ca8b2c5950cb9458e068829b221545863cf87df0f51457e28b8488a2bb13542ed8722a2b702140e65159865a0f1419f5157800a02b23e1c7c90f8545561ec83eb09fd454e2f78614a2a3165c2b3435f86be007a8a7c0770135453619684750679452e09d85570abe05e40088278a29304ec007801702f2156413c5147899212da8a2c57f0bc1450e023848301e5438e02f81768e4f011c871471f8e3e128439347d18fca1f428a0c05902f11e0e3c180028f0b1e14001513f8b1218da89ec60109fd1f863f0913b8fca1f621a9c33107d20d4a89cc32d0af211d419f5137826a011414e815ea26b0f941ea84fe8f671f9c3d9513389f20fca3adc75b09d61d8a898c05b096d44be1988352a25b017c25b47c18b2a17823c4c0c90f821e243cf80e4a25701640ba5109802203ca882c13522111f7609a91048f1b1e343ee47af8fce1eba894c1350092163c0ae51278666016c208859f06cd449631a91238bea17dc27f512182060b1a88fc1350b1a1aac0af800904e944762fc81cca2371ecc3f387b68f430cc4024858f069d1e2e19880490b1e0d421fbc0e507471e2c3d040018266063415883a3000209a21f8c3f709d20fc288cc09b222f1f6c3ccc7c90f3144563cb91138fca1efa888c1350092163c0ad510f8fb21e9e3f287a6a21b180c04581cea2171aac13b51098b1a1aac13b800902bd441e2ff81cca20b09c413980090aa2057a31fc517098e14f231dc63b0a9e18fa881c5810bb902d62c38758816702cc00780b4a2031aac14c86e6a1ff43fc8808b8d084a2e5a880c43d08622e2287fc443086e10ac5d950f9a1f20dc484550fd811613fa87dc6ab0afe1b8287ccce70e1633e287bc5670ca618e287ac0850bf20742879c5250a721de427c84128bcf0054002858b06a117962f3854d0bc943c6292846b098e12da877c52509a214fa876c52508920eac20a50d58a4e43521c7c38f06fe12da875c5ff0cbd43a66078c11096d439e30081cca1cb17f432d43a38b2605a21cec3a3093e0e72871c3310906162c1a945fd8bfa17ec27f50e189ae045a2ddc4d7023116e62dd85450b71437e2848120a1bb0e9c1e447738a5212dc3b984fea1b7133c292844d21a613a429d50d981e2045a86bc52706b60eac2238414a1ab0d6c20c50d386b614942268414a1a3149422985190a75433e1d583eca19b1abc13b46638bfe0742330c6630aae1982865c703060d432626c811882371cbc3b441118236128c08850c78112073a862c5ef0c21430e2bf85dca1830b6418850bf8c3e18bc2b350bd812a031285dc6210c62159a85cc263056542de25884a1216b01c41cf506b8cde19ac83550b38976140c29850b180fa020427f50af8ac6153c022815ea15b034413a50ab825a0512854c03f0145) (ReplayFast.packedGroup 6 0x1c0c29d8779083a1904063818b04511c56411850913b20b7416b928114950c5e6b38823062e2a1c26c84d309ae1c52543c83f1ace208c543824504be3fc47f383050df629c2524ca57252a2922543c83f1ace208c64382dd150e2a72643c3111acd0c5e18b84d9256a4aea18bcd67107e208c18b82d7190e485c95a90b31525321e5248a87848e0c4a53dc4bb2431290639a87330acd0c5e6b3883f10464ad45508247062d20fe53d84d914f6290441f85d50e62463c420d2ad060120fe4118d6714f6290454387310dee14a43bc82d70e421b4436086cd107e21048ea4a878e621bdc294918f14e22a1c18080ff190e12da543c7310dee14a43bc86550ca20ccc1b38013255d29c68d787209487188c9634a4194824afc53d85d524ee4ab45218a9b148e4aac52a4a438baa49dc28492b5149a048c06d80e123ee2a4a520ca7b1ace208c5208a7105a20b5c54385250a3614ec22b80a714860c148b6927f24ee091434b8d649487029c37d92950e4a0bd45218697048a02546b14a8794e6295437d92950e42291c3679271151a12f49464a719ace29ec411823304aa29c494a82f51fa529c64118233060649e2520c9d905ae486425d84c114e2485c5204a7b94f6135c4118d6714f62a1c95e8731094212743bc86550c82134c539885910b62a141ab926b14fa107c1fec3a707f949ae398852124d52a1e26b84b909a6486438ac71514e529ee6b3882314f64a6c54392bf25892a1e398850924364a9454389d905ae292c90b8a8f254f12ec95352c78c32159a94dd29b257f146c915529ba5362a5c95a8aa4a537486c92cc9dd153529ee53d85291ace208c95f851b0a76114422b925925354afe4118d67257e4b1692c8a96a4d718a48e4875905ea2a2e36486db23a929ee95f8a8b14ee277453d4a8b9046359c38a85250a3614ec2288457253627749358a8a8e2b2a5c54d85b1098a0b743778714a58714948cb52bd8e624af4962870325854b1629487790caa1304284921b0a5e109c54352c3a4b22964960c2d113b14afe93692bda43629da95dd21b15494ae639791c2a52b1bec949c6d10e41359e9498a671ace136441192b914ca149428d853b04924a5452e80630a4a136428d853b083a031a95cd29314ce4ade2849206a56b1424959c72f256314c4954c4930ed14a4e6b384d910464aa453285250a364a4c29d52af89b21bdc4e88720a553359c28484d924da29742ea9277147e4aa409152ad8df61c92955c72f23714aa606d80e123ee298a93bc6d10e3d49b62849204874b181c1d24d6794d2208c90d8a650a4a146c93b84d30a764a4453382491ace29849358a5d21a249b452f4d679046299c124825f089a11242f28a5f014e02546b352a7885e14ba952c5290caa1de43be870306014a8e16a86f10e294a862d8806306720dea94fc4cd242d11e62338478a53b02540924485890a479c1a18638a5372a1c53f824524d94a6619c9086a52f0d5c1bc5295a1a2113452f926d14c14a4e20e922b08ae297452f8063012a030a927c513249d4a46915845114ba49ac530528f899647da8edd1db0eb54a3635986cf151a4a2e2878824a5131c942cc84b6a50f038441252858dee1c82941c28702454a0629890b309722a3c90bc6dd242d441e09c9106a45b11ac28f922ca4ff0254528527d8346335223dc46701b611ea93dc6ed0de212dc07f8a4ea3e30d6c8f8527984aa3f5288ec139223949de28d85ad0b62299c9158a5ca4eb191c340527389ba048a938c0db01c22a348fbc46b23ed49be23384bf01c21aec287847aa3cf11ac8f3526d812a1094062518788d6461a935c5b1098a018c934c35708560de2933c4a32329499629086290eb1498e37c85bd0e3949862908758a4bf0d0c24251f78d9e47da92eccdd1ede0604794521788d6147c90b525b8a421d7a92cc2dd13b10ad60b182b493b308cc18a49d588d6485a411c82313b204a48e789d4a49303c492452578a0e14c292ac50724a7130c29852518d7248ca927c095024149361d584fea49703ac00f524988d6133415691110915491e3638566a48b03b400f52438e561da2160c0e10a1e1aec41242bf857e12d416052418e5a1ae43a15213a4261c3a91fc703245148f607f84cd022948a62949228a477036c09152398dde1da24f0c52513c148de20680b293c3134c29f49dd8dde046a490c4cd23d5208e41189e11242486c4ee52358d6e46da919c5070e8548c626b8114a377119c8dd522f8dfa1c042b3522d899a1222915c52508b2133c29d52298e621dea912c6dd0a3e1d7290fc2d30621276649089d9243e12e490c49d9924248944ee85250a7e14644ec9227814e025469a52259242208c90d89e0a447025469850b98de20b3c85c522185de0ca290fc4d313b94876378811aa437130c90cc5090a61485e07884888a5b130421f852ca42b42c400f5213892e0de2908c51908ae14ea907c5c90ace483630c87350eb1482e2c18158a4131cac8e35207888a14ca902c4c1088214ba901c509024547de28f8488a2bf098416149e588d6457a4e9cecf1dc60a2c7464823a3ee279441184d90e421bec8fd89d2a40313f43ae51ff8c12429a8fec6f90dea159a8fdc72f238d47e611c8ec2a3ef208c8fac6f723e7136439051f18caa104a8f7c7390e6e159a8f6c46f0e6e1ac28f5c46b0a3a)) (q (ReplayFast.packedGroup 6 0x146c29d5323807e0282990c3ad07d94c7e37f826d0d614c762708766a637159c98cc3b10c9e104a3ddc5eb0ad616d430987bb0f9d4c5e2ac86e084d704041355315810a441a989c6070cfd4c46325876ca61f0cdc1f8530d86b61052931d26314821d72985c35707fd4c2601e834ca4271adc2d592128fd308f4063410382061fa2983c4d10a754c163a784fe88f3142c19c8478a6071bbc9215301a4e61d0a97fc2f9055909ae13580d8a5fb162c1a746eb8c92100a372c6eb0aa21b9297dc4d10a854be61d383fea5ef15c485552f58b4205e2979c7a721554bc6398877ca5df1c0c3bd52ed899e14ea975c581069d4ba62ec839ca5cf169c2d5839d14b944860b59120a5cb01fc054437586ea1c3a971c517098e14ea970c0490b1e057a1bac49706e94b7e32a92dd8e621de293fd27f0ef14b6e2ed871ea5b3142435986cf23c229aa96bc4b10e494b56023834ea5a7191c3b647b78a961eda968c5190a754b3e39591c2a59b16041a547858f0a1e42950c35b073145662659158a50f145c29f51f1807200f424351ab8206467e02a84b6a2d70d1c8ef51598a2e14ea87bc04509154366303873e8fd3040400f47e78d86467a242c46b09091f962f990f68fbf136464347d78a1e4a1a3c4c2810f111f5625e92a08f97140c8d547c9889e47c20a2c57b02891f1e09c916a8f8b15d48ac41cb826e072a134c4cd21b104ce099826886770cb419d433d865a0cf219fc32d067d050e0968142828f04b40a3447788ce11da0a0c12d0281000e3f280028f0b1fa43c247bd8fd21ef23d2c7e90f491eee3f487d68f3f1eec3ea47938f761f123c3c7c90f251e0e3ef879e87531f9c1d4454b8fce1e0a1d4c7cb0a9505a63e383a880071e1c001412f825e05a2965d2c70abe0724964c01704ed479e264851d23cd497e28f925ea34f14a48d352ad89b24ab28ecc13b23b1465e2949196a27300cc89c5141826e45028adc13922b544ae09b912aa30704e48c150f5827243d2880c58d2201442e09d910aa20b0a64882511f8532447a873c13921cd433609d90cc8cc704e4331415f826a057a0aec13502b90d2e198834a86a30cc41a846b188de1ac2863c139218d036623880d882b304d40ac415b826a056a0abc13502ad05de09b817682f304dc0bc41c9827207222a0c5250a8114fe292853e8a7b149429e453b8a4a14ea0bac13702e905ce09b817282e304dc0b8448d88d61232243c46b090d122e235848a876f0cd41db434d86620d321a7c331069d105629384148a8714942a1436786660d9a0e8c13903a14b1e09c81ca839b04e40e644178a4e105a209c5270825106629384188837149c20d47818a521e023bcc5290ef11df6294877c84ef04ec13b4279827609e213ac13b04e909c609d827084e704ec13950ad827642b2962c0ff21911dee294877a8eff14a43bf526b899e49aa95ec731231d48fe17f923ea3db1bf48f641cf8272073a8b3c13722cd443609c910ca1a3133c86852af81f6044a950c43725414a9600380aea41f1c8438f92630dea483a94dc35d096d4a461d583f2a51b175438e525f88d61b6492f51a78e02469a93fc6d90d8e47526c9c619245d1d8e31186db0ec50c5e4118233062e179c532927f1b254a06293835b096d49fe265846b24fe28fc36b80f10e421c7c24584b50722438293fc27b05fa325c81d82cd149e1bec07f92ad096e17541c1835b14ce41a42168a609b27364c5325279851a0a3c79f4d9394ba13046c952178e421bec37b8a4f241229b28b6c5151049179e119831722da485c93c84d521a2179a93cca6b09aa46bc52f92718a2a4a722f3ca670466179c411526b8a4a1464229853ca493149426a84590a85485e1198a6b14c629946c6c4bb1b1944ee30987bfa2761efa8b6c31709b245b28fbc515024545b6531916d14ba0c5c1198a6b104647dc53392118492110c905c063018d2a7635e8a9ca3ef145403191af14be0ce421b84bd08ce0dec23b85a70d661c7a8d7c525242146762c185e0a2db299452e84bd1b2708cc5358d8d8a2a14c26b3c1631f05321e37b87210e4a1b148d145e784be09242f3431794d208cc18b84cd14c629ac543c6b70e2b14548db43178466208c18b8a6705f2097c1248fe68bcf299c5358a5f0c76029c30480951ad10c5e534823314d62a1c41183170e2a145c53186b70a32297c27485290bce14dc0538095190e47c4530842501663422643ca5f14c6213452e85b1067210dc6c98d8d0b020d2a54ec515250d179e52f8a631046150c22c80a714ba018c04a8339196e34cc695803d0bce01ca543ca69046629ac28a925314c929c625983a089131adc8ee431794d229b4377823314d6208c18b84b9099a135c5318a5d0d6e16c43874317846629ac5348a6d0e56145418b8a6514e2298c23585170246036c8ce848894e31cac524c51513b31adc3a1483f8a3211241f647158a4a4a4429d4317846629a45358a6d0e560be49289233147e1acc35b924914c5091e078923c846720fc6b38823046612e426c84d309ae179490c8a97152a0b742d6824704be3f6212bc135241508ce41f83170e2a1bdc12b8d67104629c411982471fcd08ce6b38823107e0c5c38a86f714e208cc4ec82d105ae29224ecc2571fa51c5618b87310a5220fc6b388230e2a321c16e82d1153a2a5c52c82470a36) (q (ReplayFast.packedGroup 6 0x2e46d253cd86b6113c1d053cb80e203fc2dd53c9a7460e629e3c6db0eb54f1604a83391b214f0e31490cea7831dbc320869aa77f1bec8e553bd8a4218a41f653bb8d6e1c4a9dcc4d50baa0e629dbc59b02f14ed611e8ff0a76713448cc53b18de64b4a985c51b09a24c2a9d7c04101414eb6042801ea75715f43ad513f8bf244fa9d4c4e90a754e9e2258416a74b1a4c38f53a3807a44ba9c8c33509fd4e262c686e0a6cb094c191534d8caa104a999c64908014c2e39886f7257a1de418d92850e4a1d7c36686c10b2a366297fc5d10e3d4b9e37d928505fe1c943bd877f0daa4a962ca91eea4f71dec3bf92850e4a1ce439b92178b2a15fc2b35213a3de1de28cac04102bd45b62e385d30acd41ee2c28d998be6159a65dc5db0e4929b617f91ef0ef529a6304893e94cf064c7f04a638f261eb2530c6590cae159a52fd1e923be1d640778a5d8b0e0d3a51fc7790c82100a49dc0950c1235fa425c367096d0c5e19c9088809f0c5c02784d30a7e146452f922712751e160708e6a8bcf0ce4695436b8d7a03847344233866e0fd2027c317009e4b8c20e823314be179c52e836b08a229b21b5c93b0466297c04a851314ce1e142f38a5d062e013c971841d06d6146c269928f090e46548f44847898a4e422f3c317127608cc52f80950a26013c971841d06d6146c269844d14c20e9c2f3878581b604822f3c513267e121a119c04f062e4b8c20e90d108ae112452e8a670dd62982027c31706d6146c49d84d314c6013c95f8a5d235e14ec52f80a708a2025419c8d91069a344400292a4809f298c02780db127603d62878122809f299c53184671276179c52f80a7012a347406f80dd147e29a425f804f14ba0ce42d58d91259a3662027c31706d6146c269853b127608cc0bd884b108e0da403890e1089a32ec07e80f51a22013c057806500ea1e1251fc31712760dac1198a6301c228fc52f8095014e134c3689277252a4a146ce85db0ba20c1423a834b20f5179e18b836b0a36134c29d841d08ce43442248a5d14c212f41ab85e714d216ac1bc806101eb0c5c269852501e9179e1ab83170a36134c29d841d26ca100a1b5c5e7062e0dac28b84d325c646bc915841d08a2297c52e8a6d94c229ae1d3930a8bcf0dac18b8a6714d629b497185e7083a11248688a6114ba19141ab840294d7299c18b836b0a2e134c97185e7083a434452e8a6b22da29a42d59195090e03c417e8a6520dd465653484c50b561acc19b8374a2db29ac18b836b25c6112486884d30dae1bdc17e8df327121c9408290f10b32016c1b34a6b862e0dac28b8a6b09a647a40788a3f05fa4a145348cf98d7241da532c57f2186293e2ac86e2909b162c1a545e794ce29ac999893a86d729ac1b586b30e2a24ea1b5ca6306d6036c2f38a69127629ac25f86b722d9179e535831709a6485a1b5ca6314d6213453486b706d60c5c49d84d3235e297c05380951b390dae49d8a6b14c612fc2f38a6706d601840388a5d0886484a1b5ca6b14c61adc25f8467062e134c292811726b612a493d8a4f19f229948ca845314ba0dac07a519594ce29ac52f863b23fd299635b84bf1276145423b4a4f94ce29ac35b84bf1276145423b870f066e4b9a426ca6b1276179c531884d26ae01c452e84bd153a28fc38f81b525fd213618b84d3232921261d783f4862f29944268849269a0c5c527937b14d2130c90c893aa6cf04ac0884a4f94ca29ac2838a4f240a2972527d36702560c5c9a684cd0bb201c408885bb01e212cc25a80ff147e0bf41cf8a4f09063b3c39182cf14d14e8635486e2a73f03f4039539d8c52188c1a7537b8a3e1b3c9bd539b80f602829c5c2cf0e250c5e532893b0a120c5c9c5539981fe04629c6c35b08250c5e532893b0a12299c18b938ca72f42fc9caca410eb10c5e9a684cd062e147c36791df127629942848a670682297c9c9c4390a654e462d58374a71f019c07e8112a5b710e496cc5050a5d0c5e533934d14ca29ac28392d912760c5c92a8a6925b64e362968a5ca5b713342ed92db0e4a120c85b52d994ca29ac28392d92717494c53452d9927629945338a6b269a4b6452e843f2712297c31d860908ca425a9c4c4cd0a3a47ac24386d30dae0d2451f82fd02be39ac81d82891ea54b6618b8a6514ce4d34266918725b64b6452f538780ce03f49ab53858caa1de26c9c6231b254e0e021834ca70313649bc937f896a04529bec5d724ed4dee26c920e87fb0d5c1fe537989b24dde2eb8724a6eb0d442c383f2a6e710cc297537180b205e29b7c70b1da94db628184bb0a5d4dae9ab84b50e49433e22590ce81eb4d6c08b80f5095249ec24c53698dee1c929b3c31712754d96320864514da4d8e39893618dee1de29afc06102214d7606d91f6a6b7127c2598116a6b317442b3535789b2045a375c3570dd54d562c7912ea6a701c48705351854a43ec156534f896a04629a6ca652166298a9a5c4bb0a614d261ad8460a68f17cc31c5287898e4a1a9a2c4cf08b2150a9a1c51921dd4d063598714a67f0cdc1e4533d8b2a197a99dc043069d4c36227930ca673175c38f533789f20fd299ac5db0ba20d3a993c6ef264d4cce52f863b014e4cbe304932ea663029c997c0951b354cb63bc864108014cae52084fe88f71acc23d47678e561d9a994d2d7073d4c9e3228766a64b) (ReplayFast.packedGroup 6 0x38ae7158e5505123cda715c27d04fe38aa5c4cb89051209fc79c4b899e8e0a0c807443988722e225cbc42308522e2a5c4c42d087e2e22219c42108662e5aa6ac5f30c69534e70e8e9705123b6273ace751ec20a2482554d18996147c36791dea99f194c1b08412a657148499554cd8722160401e8350a987136407891eb2986122a061c425018546ee25e91baa99715f42c2871ca993130429a54c7892214baa62cd631e4e079c7f25413a8264b1aa61c6fb01fe1c8c08b8efb807a16041c8834e9def17e42c481f50c713b0677d8ec10cee3bdaa60c1f3008202a2a5fc51f0a4244baa5ec3690bb952ee0058019014152e62c3858b0eb552de7f38f5303c236028abc07f22ae028aa5ac009014552ce32a845d0d4551f6a3e8f52a9630ab4068827894af52c452b8d5503ba34fa52bc1df14ad52c66bf8f4f03b63eaaa57c0f3022d52b604180aca957006c00680a8a953093419148439086416aa53c4490a7551f66c081db1f5948a609492c299c716340ac4ab1a756177a52bc1e71e2d28f6020815690874af491f82ef05e22ac44218a57147a5234a4a812929162aae0498509024928f651e904314ae210c558831f247e0bbca2782f12452129c25a84a10e621df495e85290252529c55594a91ade3e6c0f2949d0eae407a555ca4b12922a5c1668509104635bc05c94ab19c613040388a7694af210c558831f247e0bbca2782f12452129c25a84a10e621df42948129294e51f47f094ad1556521c6a981d503b234f452b8d769557075c0f081e51556295c7a554ad9af6402c1318937148e130c28494aaa8fb3fc4167947d126e291c2618509024a52ae05e852ea95307640eb948514ae35c2a53c0a70a4242c40508037294b00fc08b4faf83ca3ebaa3ec7310efa521ca4c4aaba90e3e9252bc5f30b1251f40af4a3d95620c7c7f84863a1624c8a421c2ef05e248fca278ab1063e218c42188459fa23f84140827f04fa402472793e91e6102d628f86d9016a477a421c2f11562210c117923f02522952421c86305e248a437e87310efa48fc11e8a3d098608bc49c88451086295a51ec2f1257a48fc1178a5890cb04d409c8f2090c72ac418f82f105de1cc43be923f10c62abc51e81c50462521c7ca4863a47e0bbc4a782f1147a218c4328ab1063e48a437e87310efa364c8ea948728f22aac28781c51f223ebc0f28124a9270714a494f659a8e3d940f28f2ea9473cc46a481e51ecd528677f81df1d652ac655882f10e621df4a4381c51d65527e13e8e96a93b44342ff949ba18e13faa4ccfb31fe207540ec81d71eb242049f08d8aa90f17fc9634e9d80ce007a558cab105e248fc91484a12586521c74e8a55243624e252bca5723aa51e41608a52a92f11142974e9d896a12841938ed905620b5474e882303560462a4ac2631495524e1168f10956348fc95e82ef290e48a425092c329160bc4558548d92be098c4b84ab1896a12841938119022a036c01c948d1562523ca48ced104fa3a3aa47c1b102ad5236131920312bd522e5768263166552267e88f3d03c640c2789cf1329123f2c0ea8f38a91307640ee8f229e77005c0794f139f3a3e2c0f18f129ca342c4a2180a09c473944a448f3b051a388aa44c28b05123962728d0111ca20a3c799502ba02640cc385902aa90b521469d81d51abd521e91f82ef289e3b32a42c1db03ae3c8aa41cd511f16078478954818b120562a3fc03f01e551f6005800d245d4dc62d09370a8f707147d654798a3e188c36c8758a8ef1004a3ac4db0a5d51ce3be877f0e0247ba9e6c5d9279951c621c852ea8df029c69a546d808651ae03d80a2a8d31acc8ee54678d66479aa32c07f0145518e351840d0d3551865308adea8bf01140248486a8bb156c2b0865ea87b112ca1e53d98de2130c9ec8530a4ff1d7c93f875ca8b71154a2cc6290d45137e1ab849909be0ffaa2bc6ab28ab1614371545384863492a28d0bb0ebd513e13986af0d5a1deaa26c6e30b16121aa25ca412741512600280a2a88f46040bc54458766007a8c3c4c9230d510e01f8043090d5106325876ea4ff1cc46c9927ea7c301049f0543f80f602c2a1ec65507561a8420985c10b9a12c4909543b9ff602e46cb54398b6a1e7c3d6543789f20fb2a1ac0850cc550ce25184b3073d50c635d8f02a85f157c373542d847a3f9aa15ca63067550a613986af0d561d72a13c0170399509629094238c661d7aa10c43b0a5d1e1e3c387d2a83f1034230541d80fe506e01b80a2a8330e9c2005417845e3f9aa0ac2132827086c03f81d0a82318ac3af540f8a264a72a06c23d0189502e37886ef12e94f5628c93d4a81318243968744a80f0ce435b908aa80b0ce477850b981f242e2a01c55f0c7146ee28591baa803141c92053ff8a1a1adc41253fd83924fb29fdc7a70f2d4fe63078744a7ef084487a821aa7eb1ae435b8ae0a7e718ac10d53eda7da4fd49f98f8ea7eb07540f08d54a7e7076c6b153ed9e4e4fb478b53f183aa078c7d553ef83ba3f929f6c1d71a7d4fae2ac86e6a7d301149f3c58d02bd4f963158212a7c71374298439387260e0c25b45998b32165c25b53ab8afe4eaa9f0c589041a057a9efc52906154f7600381cca7b711442a053d989ba1da29ebc24d04354f5622b8540a7a7133c29f53d195621adc55953cf8a2a049265eccfb197a)))) (q (q (ReplayFast.packedGroup 6 0x4602af3c4c713ca4bf4a9a55e58c1a090c04b8d68a09319b482455e381160742a01c5512805578688684fe943b287465755df826a04e410855dd8942128c16255db838206e42cd90c2a7af08f493a52eb82924f5a829c38b25d5411e7ed90530ce6411a2fbc5870bee18d2aecc58902b9575e2bf8a4f0bbd57561288328aba7153c2af86e2aba3571ca2a52ef85fe4bbaae7c54f0abe1b829a4c6f12691040615f82c7020209daae6d5cd042541367ed904d0ce2414aad2c1bb2b4a0702ae6c54f28254b960f692e4ab7b571cade55cb84fa395aae4c7030efd127624e84feab571aacad555c78aa2157c31a52d988424b62ae2c58902bd570e3038216ab8316340ae55bf8d6e3832adec5850dc156ee3598261055156e6398875ea28f149c1ad9146ab6f094419155b585fe0c8a9fcc72d27f156ce30e8566a96752cc34d55b1845e0312ad7c60f012e0f2a9a4c6ef16790e761cf934907394e2e378938aab5b014c03943bd8a2212fc35b8477077a5622ad5c58d0dc556a620b841b06b6119239fc6b70d722b8a1dec3bd0e7d569e2c29414ab4b014c0bc55a388764b62a17c54f285d568609a82a4ab3f0714173448589921212acec43d0c925062acdc005000e02b2accc4cf089a277a1e7c43d012e18341e745cd8b8217348f75597ab2e1ae435b8abaab2f2b0c35d8b70ab2b05240dc5593839a153c0af55918a5211ac28f873121614abe26680eb255d546e8bc857d2a35563e24d84a902294dfe250937eab1b04ec09b82c4ab17129c237827705893ebe0eb8fae98470e841cd8581225d30866118c21096d5626233850b09c5561e405880d003d1c5e3fc87f7003d1c4638884930e2d561637786450ed94ffe25f93feab070ab415286ab04f154e607e80690225536e35b918ca953133c226853ca813079ca6d53ef8a22502223cc4bd08f128862fc9538943b288450e44278872109a5cbc42d172d31de17694a888d30a3463b432f83aa4fba065c469019505a61978168aae714a4ab9558185de217aa99c58b2a65529e28c94a69e6f017479b54c180fe5302a47c03b291d55fe04281c88f93134494241458a521f22096c12d028955f60f787c68f8b00bc3e25535898e54d2914c4d324514fa615193e8aaf7146c983525f8992497aabcc0ff1e8555de25f8a9ca6174c2c8d454458832105c1b19444aaeb04a494346fd8e021bf48f791d50ef9451e235914684d303fc0388268870301541c08366aae711b419984d90dee12da42fc6d10eb5217642e885f11be183448a5571aae221c435b887eaae31aec35c88faaadf05d4162556d895a13faab5c6bd104955a625d93fe90bb55a4304860f10b955a646c860b10a120fe1988335107d559e263851723bd559642988610c8a2172ab1c2ed0651558628c853eaabf1bdc7a8555d866215942a984cd090e477c07886e2a11f1cec27f508da11a3fd4336908eaab7388c732827d1c59556632e841aaaaf06c40ad555589fa1d7aaa9d4330b755546a2e9360aa9f07540ee8fdaaa9b12f43eb554b8a5211b4199953b8e0654eaaa4c44b277b0cc419a93bcaa8f35846bb81d91aa5551619a83332699550e31582f30eb54ee619883332771550626c9294aa7f132c243553d89b211b419986fb2a7703fc25b553983de18e2a9bc149049a07027f9c0e101e93e2636891f49eb7228419c88ac8beb535431a85f50ef133ce7f98f89030e05f4679951f1eb54a8622792a0aa6b145c243553389060d429acc5c526b117ee2ca85fb0acd54c626886f724f51d2612195308e831d0426e8748aa63182c33f552f89a6465a1a9c0430b0e0d4aa96c1b302b554ae0bc81bc987307249638007187154a618e8306a9db0c34a765527827207342b0801e9873153c0ad4c37987230da61ec07f039130e661e81d5187154962c1804102b543a629284af093a04ac08a4c99895612b4257849d193243a2a91cc6f03ca3232a90c59b02e5547e2c181b52a3b00ec0ad5513835e544aa8dc5570c7132660f38c9884bf1a4c12f5519939627044e793d912e5545e1cb8072aa2b166c0bb55138b36014c0bb55118b4205ca135c0e904d5543e02c8170aa1b17ac309550b807201caa84c05302e9541e0298170aa0b014c63ac59b02e9318e27884e5282128862938529144128762938529146e192c50e4a218c922882615cc2b18c631d2510c6471441540e00f816f0589540695a8926a9ff140c95954fd926a24cca7dc72f0a0e4ac2a7cc3070585322e28a872d2561318e1108c271916318aa76c529060e53b461354f7835653d602994f38b4205d2a78c525025504be026812ea9df149c2948660a9db149c05954eb8ce253a62c885b4985f149c61754e78a520c1a617c0b3185d539633394d4a9c71c9439085bd13ad530e36b94c28f631e7c3d854e18b4244aa0a0c02d0281322e293808518af016405b4c4d98ae322c637819518993d4626c872498ef0a247a84c5798ae31dc0cc8c4a98af06440cf8c56a9bf009c85554dd8bf207bc8ad54db8aee535ca6cd10f0c2550e62c885712872535e01690aa8a8f0e343d045458a8a151c309546b8e5a145409282e703be1d1a806c64b0ed53d0e269812902293cde25a87790ef6168415e81789cc31aac13a4e2b9c5639847a18283201910ce01b946a884f10cc5c6842717653956144827f1e45) (ReplayFast.packedGroup 6 0x1b8ab94c29103e25c4c13b80172b255c9e0f881c8ae4b0654a6b4f459e4a3d140c48f069c4b38941438f48a98b5c94a6281e11afd5c960f381e31ac534fe7a78d3f29895c8e8c0884aae431cc48eb46018c024b1a42fc2f310bd5c7e282843b0a655c761d3842508015c6e28f87310eb13a0e741905905123da2b8cc46b08de1ba2b8bc5db263b01c4acc44978806100424b931cae2b10bcb7f57138012001c0f881cd0abe09dab88c0230ad60f14b87c37106755b06b608b4708862dd268bc0e11a2d5c3626c80ff258a474437d92ad2332458c0db950505895c2e37b9378ae1317e48ad5389a7120aa2b83d1f52abe1dec3bf86ab0afe17ea911c0a724455c1607f86fb2b194af618092bcae072744b3f57018b9e170c8f752a98e5e4aa429a4245848a482ab7fc53309b61002b57c5070a655ab600980190159578e28396aca2d71b4c265916a8bef12ecb5743d587aa17daa9cc4d72a71452e30195e2a2930ae48a4914b03a139462358e5094bf147c52f484584f6211226fc42b09bd0dd6262837486f712f41bd4a6d8e0629b2b7ec5c30e3951d62609474adf7125c3b75475888251d2b7cc3ad0c095bde36791e6ade7132cb7956f58d561ba2b79c6cf23315bc60598e00a5af127c96b4491885e5b9429a84db09220ffab77c08500b15bb611c8228add7058c6e056e9a40a2b2ab73c1ad04b951d61ab9474a52f018c94b54c988825322b72c42f0a655b8e1ae8398adc3163437456df842e57641084d3f83ca34fab6ec6f90e495b6e0598df2adb301140af56d78b861c92b6ac33506620fd26eac72b0e89342668480b91ba95b4e238846f04e95b4626591eaad9f005400d8333015a1052b66c5c90e3d5b2e2ce8706ad93172cb64543389ae50cc08b56c98b7e159ab63c62d07e60fc41d695e30432085c1279128a72311b49c856c5821606fa9c4d38905495b0e2228534ad8311042228b48ad7f0fd41f883ab08c55af67908f6703be3522a7cc0ff29f15aee2a985650dcd43e687c90a2ad7318a422a83ecad6f11bc37356b5a35601caad0c13b2b410e9619b83a4ad6701a487056b18c661d829c5c6bb27155abe2818476acb30eacb2c841aad5b1cb4b55c60b0e895aa62ec8398a74f0eac9d3524d8a4e49321a4c349090d5a9e3de87cea6270eac22396a507e6190498956a58756111c9c65475a8ea0ffab51c22f038a089aa3bc7790c8251dab50c70305fe1dfa9a6c3ab08964d32b4fc3ab0289142e35d850aad3b12a407e9214a4eb08dc93a436186c212dab4dd2b512ed47b68f691d4a69f12849a756998b5a4a8a15ac6f105aa0ad2b4bc73123912a2e398967f15161de2246d1e9091a13243d046fd8dfa1deab4ac587225d5a4e0689691808a03ca0a1c5770285430e8d3961921861d62a99c0472a655a3e1208312ad1b079c75f568b887e14d2b44c0ff0609458624392fd23d1051e8b08146ad0f334c74b81811d41012e26b80ef00955a1609d813705915a0e36e89e4ad031acc4f2478194c21e02b3fc73124c90dde1ab841f06ed1bae2c3858523bd0ad607c82b4885310a4375533f874e4cfab3ec5ab0b62283ab3dc5570c6d59e6303954703be07947c6567780a2007ab3ac2e3044a09840b082c4a77712fc9dd56738d6e142ab38c9b9132a0ce44d15375a6ea0fbab37c06d01da0442b36d26b175959ae2898099024959a693589a287ef03241fb5667852a53e2b32c553003d579e269851701e2579c8f881108f6b146422b853c87ef0fdc3da52358a1a48d2b31c0b31b611a063248680acc3024c092565f8c161d0202cc05901595976a2180a280970d148f8944328be012a9edd3db0caa114427484eb082612c43bc43fd883e0ff2b04c6e52c123c0ab2dc0db00c2044ab2cc4a509fd595e224853cacab036c94543478dca13e427593a1068e16141f6565389861c4ab28c51913c1593e20484b6a2d3121c8b491e8ac9b3b0c66981931d2d592e17b8ee4a86350c44b0564985b658c2b21c5ad0b562812285c50b0672590a9e6c071279958e6b1c93f515dd4a6e382929aac8f47c408b56458b0e0d2ab21c4c508ed590607f8116ac7f1cc4b1ec3010ef558ee07f9352ac7309ec9fa86bb17c558de36d86c90acd58d62679633889a14eab15c7a12c560d3ab18c5ad0e2158be30183b6ac23109486e52f98a221cb497c4a6b886e29aa4f2c4c713c91cfeb08873f15e958b6267835b089a0e6a1afc33306bd58ae2c38212ac131ae4b045615948258529e4c44d06b6133c9e49598ac53161c2be8398ac4f0184acc56258b562ad29edc65508a24f6c879853aac4729843bc5621a3aa1de2b0fc7030ef14be61d3842525f21254271561d93ba2b12b0dc6b3055158662be85dca7f314449fc56178e625042b0ac75f0eba1b1c85d561380825702527c54d149d584639f86bb17d1583e2a9855b0bbd423e2b28561066a423ab06c5990bb9582e0dc91410381582635b8ae8aab3156c1998561066a5562b03d5090231581616a8aacac0742e4593560180a202b2affc2c7057e1bfc13b55fd849a0ca29aac04926a94a662d59298abf70d341a587a1007a16040e055f98d0e1de2afbc235198557d62a785570bbd57ce022815cabe30114ae255ef82920ab2a58d4b1054d57b603d80acabd7034413b55e9a3f62ab29ebc5ab27ad05c60b8817300ba)) (q (ReplayFast.packedGroup 6 0x10bc29a4b3d8e664c7a061c09501852cee28b84c72c652ce636b96d09663146422483ee9653176cbf84b258a260254b084b1b8a3e13fa589c4d30a3614ec36794d1251e03bc8f9871f0df2414c2c083dd27292c1e36891f2877b473c1de4aaf86d20ce421b8d2d27063bb21dec3bd155d25be35c8714877b601459883bd163614645898b39160e48a459d97ff160e6014598922916761c544b743bd964a5fe45898b39167a2c1cc028b3124522cec39583b9155e579c1de4aafaff22cf45839805166248a459d8b13167225bc28a8aae964b2c1cc028b31025249ac58d97f9167a48a459d8b1316721cac592863f077b0ef45944b25960e601459897f916262ce49a48b3d24522cec395844d28822c92589d7f9167a2c1cc028b3124522cec395896f0a2a04a426991c516525d8c2a184670a322c6cc048b13089a2c94c06c3a709c5602e088937f072e3d42c04c96f300a2cc458397630a322c6c09491c5165248a459d8515097a0ce423c86b308ed11e623c91f2955f2abc35c918cabcf04a4af358078dae2752c02d7f9167a4ad44b7580380760442c00c0db249d5fee27384b6aff35fecbfc8b310252278428c8b1b24522cec938896eaff325bc28490b32ff22ca459c91f50d661b3c8db8b3aafff1acc35b89d516515ff63599284aff7473c58357f9898648644b7562389aa1bdc94287250daa1b14b809622afef160438e57f58a9a1654bdd57f381f6474abf8c4d507415fbe1ef946cafdb103433055f38b1a57cabf5c4b7070e0462b87c56f2e1d5fa628e834107d95f9e83a8fad04463e0a16fc28105bd536e28694daafcb1bec26c92ad0e4215fcb7a56d3ada642b435784feafc701c42dd40e981f603a48e957e1aae6230223cd37f01b611e2a4dd10d0bf2526abefc27d205d5f762378276aad7036cab557db836e0442b5ac0ff058e046408a950b80a6542ab4ec6f101f2131426f567b84922d5aacbc86911720b3c44255718d7a2eea43dd57110f51e068f78780aa773d6c44e5115a22a026a9f8c5292a75467e07e919ea0e341c4743524983be3c428b7c54d2cf541c675181db1a4941b6acb8b8316de1af45604055870a01541b3487b91f221ec35e89188e7f1cfc5ff8af30d7a2f9a835c0ff0601419e07d969ca0cb110c2d58ff49e9f4b1407f91d300721bec269852521de4de492484e72d69165e30094870ef10e3e2cb8599071e0d4426585e49e4f17842ef86fb22dd3c5e78b906b20c619a48324f17a0ce41b433a9070865f3c5c9f8832f1f1d3c5e7938f4f03b23c5abecc4cb0a3e5e62bebd03b1ea605fc7c157d58d1a5e7293cc0a70a4242c281cd0770e1641ba72ece5d24f240e2be9c1b304ad5f4617f8703232243343bd57cf8a520bfc38184b709ee1deabe6c43706f70ce41bd53c78c464f1abe5c64f27195f261ab842b08055f1e7a8857f23e95f1626c8cbaa2371a2cbce42df85be446c099456d804a15b41b88475067a5f0eb5385b6af8307f4a4757bf8aee079ca6b57a18a365e823b1c7310a365c843af87630d92364cb1057bd8df60b0ab2bc5192cad5aae28a96aaaf771ba439155fd825257f2bdcc72f05c95ede26c80ff0df614949d981292af25d8cbbe8f51258a458c27383930afe166416281af0bc156de17895b6af6b13acbb157b39b261a2496e5731864a5cc419457b18e5a567abd7c72d05c95eb682183191fc15eae1658310af5318ac42f57a78e2a036c13097a58d660aaabd0d7a12af55e8e02f8174af431cc437b95f913a21d62bcfc4d126d15e768d1873726c15e6e38a86b30f915e663ae871f0e42165c5205797a0e63d4cbcac1dd1f595e4e0e282631f415e4691792dcaf1f0b2c18a578d8952126c08b46258c4a159a8f8d1f122c15e2e2be871eaf13027404f801eaf0f1bdc3bf57858b3644aabc1ce171dc60a347675781877e0dbc19d577f87160d2abbec4d30a855dee0e981c8a1c7438c0bb805d096d5de63499178aecf0e44bb34da19b4a08846d0425f840a097abbbc00f000e01cabbac1f52a3d5dce336950caee319aca86576f806200d4739576d81920392099c6a5026515261588548aed751b4219839aaed33b9477583191d85484e32a922f24255d9e2c085e2aecb135c1af801f00d20e6abb1c12913c15d86a6383fea73f04549cf8110aebf07748a94e5b9cb60a2414190129cb7399c13e8e5a81c70324071575d85063b32badcf531cd60a0c80c575999de0dc4830575786ba0e7a14dc29b21595d561d8841aaea7004400b80b0aea319c433b90a4ae9f033c08e574d8a061414284899aae970bc43ad574984261d8439a81d0ae8f1ae4b24574589865d0e284852eaccb42e44ad45498f5e1ecc0978549026541f625f84c315c13e1e09a966502b906267f88f870312061c0be907d19e23d64ba0c03b2e7f160c0ae573d88e211ac07953058eae4c12b9dd0010e164022b9cd739200219bc7fd57398ce619c484854798d5609ca923c51f28f2491c3ac55f3854657caa62c08503a134fea628d3eae6f10dc67a49d5899a2752b9ac263059a3dd2b99c2cd02c6098c7ba5731ae1a0c2a642d6d3190914d62618534ad0347dc38a80db2d015136266851d289a47aa93dc2ff0e06132c93d56cd8df21bd42b3919b2d995cbe32a9362ae5b3fec82581911ec15cae209841706c602b2371c6e92a7e) (q (ReplayFast.packedGroup 6 0x3fc667d16305890a6e355829a996f03fcb0345bd8df216f43924a89853e338a3f1c6f90dea1f8a536c4b5216e01c439390e08fc71a8c83d86a08f9f00a4b8747cd847a42f23e2cfd506363ada3dec2ff2b92194453647b385fe0b1a3d7c4cb0e491e5637b84d52e021c923c8cf7d032a3daa3c7c2af02c60b3413181711ee91e2637b9787254a1dea2dcc6f72f3a3d420b8c5292a2205c427b93608b6f011c1a645a3a5422a222b6d4d10d9e147ca5c92628a9705cca8885a30efd15260b995110e024b72246c01b003a04749c8433d889e4e32196c51f0e6249fa098c45925c504be275936081cf192cb8e40658afa1a1431b404d8be61a2431c4025ae5602ca010d37f1ea100060e28ea700023aac2ba80e706d204bc74281d300423aa4012815702b200ec2c1955280433aa40bd80011d5615d40738369025e3a1430381d3004a013401097d32f8206947588ead199e3a6438585932ba616dc2b68d230f9e38440208788809b04bc74280011d5615d40738369004a05ec30381d330123a8cbff8041301e3ac48ca85831d5a19dc38585b90f9e1ef40268e11067a01c4667404d80664532012c48d053a00cc708400181ce0da40978e8503a6163c024911102be05ec13d8ea7004a333ca8f8787034e3ab47518e990ad619dc2c985b51d521f34c0782910f5e1ecc7588ea50d4a0002012cea7025e3a1402481d32222181c0128e99034a0cb2012c12f1d0a01240e9858f02be09ec888817b01ce0da402681311c220094032878f0a923a941488ea88a9303242a44131825e3a140e9858f0f89039e0978e8501ce333c098854b02f6069474c8ea70f221e5475547c5a26e3aa23cac04903a6163c0af879506a21e843d8c51d13a91e5613d80490b1e0d44239953305323844752802501925db42a4879c8f2304c40978e850a9606cc75681a51d32164c073856b02f6181c7548ccf06e200a419b8ea703a612340108eb102221c2c02294a10b6e348c3e787898f7a0cf2246c29d053e3844758848d2299152e0978e8503a6152c0228157053a3aa22a5c0e70221123614f8eb108ea0a4475287891d4d0cf60148371067a5c3c23983b901e6005c8be413183a604bc742860730125ffc020813081cf04bc742860703a600ec073832db01204c4bff40e7825e3a140e9803b0c0e523c3c381b10b1a163c7588eab065a039c6918291053a1f121d1c00f01410cb6bbb80a082634e6c6d1412f83ba3aca010c1d319c64fa42c693e7232a05ec010804900760e8cc0487b12fa606942468eaf1c323bbcc108ef51d3e04c403b832d0b260134032878f0f5e152c09780c9055e447c765448d83be3aac7568e9906e25c4402687930f2a01921d1c17b03a65ffc6988d2b196e5f4c0d285751a5e34841b88593009a01943c887950f7a1e7c19d860d0b69039e7708d2680471234011981903a60e8c77087b10076547c0d8948f0f0e603c888827b053a0a442b480e703be3ac475587c59c223a947538475005e1e243e240e79dde3bf470c8ecb1daa4dbc01780e68f6333440ef8cce8747008cc0c81d30b121e1c66940e788ea1a9406487890d7e0cfc3f180990746039a3c3c03b2aad15e601e8a5c8047008c246ceb303b63a5a12fcea903b63a32011d81903a612349aa93350e12008c7708edd0b124d7c02293e92be2056c771829702f606940d985791d8a3b3c74d87b11dbd008ea8d9335091a4d54c0c81d32942008c3c3871f0d265f4c0d9825f05de18ea3c3c5890ea60a7c31e855f0dd1008e0ef870926aa008c0e98eef2f860a7cbe98ce31dea60840bd81a50ade3a7c2c9804d0b6e1e1c03257c383be38649aa8eef302a3bf2a50c1d32941546e24693553032074c754935f29434fa489b829d0ad21624be147b18b260ac41b887b0a66b074ca508589091a4d5403093352a363b7489b8110aa37074cc0c94a12a3616249af8045303e44dcaf8815b1dc63b7c14b817b034a15e41b88ec51d9e3a6c15885930f6304bc3d885b6aa371a4c0d9951aaf87074cbe98023008a607c0ab817b034a574c0ef8ef51dde608474f85930b6e1f3c3de80970675574e7578ead1d563a64b8883710b265f0a246c48d2ba6528499ac58d03a63b9414f9334aba71634c0c81d30dae132c36781592fa60bec770863b04a64da439286fb06063b6a99ac7532ba618f2246d81903a6608c2468ee1266a60a6049809713414cd626598290916444402493350e3d60a62c4804502b6609e0d9871e891b1234c0c58219dea0dc4777448d83a602ecc10851f091a44dc2c79825899a477ac11d81903a6607c246851f01766086a50863b0d2a3bcac0fc1d3008a607cc108ee10b12056c0d98ecf1dbe1c2c7715821a26e160c2c4936eb03f074c0ef981f1d6244dc2c18ead0e163a9a9b7cefd26de3bd2770cee1303f077c754581d9e063be43858ed8b037606c69181d51a3d606e0f081d71d096066c098d351d86075c75958178abe18f2c0ac4750126025c4cd581383a6029ac08c2912199603e14f93e6b01360240f281df1d45602675781d71d7d5ffe6928d3103b2348abfcd111091558ce2848532892f191424b55e7899e11349d4938ca65313549944cbb89aa1bec65d4a6394c604b2a08c2f1282156be22187e8a72b1bec26c92ad228a1c829a4c703058d4c7e07c86f309bd414e1d395ae9ddb) (ReplayFast.packedGroup 6 0x20cc006855310ea0574679440389b21bec8e88cb719a246621ffc3ff10221454287888a87ff141c43742458482000c201852506620ffc45e94d10a3655ec3fe848d115a1074394873108ce143c46084e3048a0e9c45a88e311410ffe39686a511420e9c212851107fd1a9639688e3116a10c412297e1096a47cc9a087fc88071494a9e800d0036005491481292ec61464201888911be201405180af1b5236ac67d91bd0632024c436956310a1100e00181292ec6100c28c9229001a006c00a80a3015e125474d881c892b0e9c396958888075d8c2809575001a007400d8015253a561a122c6452df6100a120c495048a0904292830d00360054a9e88990a361234057873111a112561228241000612541d387e123f61a923f0d40f1039125624a88df11c60c4c1258914892b149428d848d23f61cc44708809236a23644728917092a12f498f46a58a4a146c24687290e625624452432b8dee58f2122c24100064be4396801d0036047412291b50e5a1cf42928331066a11b440a88d90a2a146484793cf0f92023c35990d907e90916292953d11c62334462842b0fc22384b858245105d0906352881111ce2404120832b112509062b2801d055e47ecbd5831104f20c4c488887505a209047c4883310b624340a491f70e2a036cbd248e78d4a0c3400d8015025602bc6d58c1d2a7a224c182970b258220ca3f0d1c711111afe397872d123d1a9600188e70e12141c39683110626479417282e70e8a46dc85985330d4a0a042f781d90ae6108435f87e10c25239e473886f8a12140c43748e7adca000a472c33111ee534448a48cd88b24ee224ac8e321a223321ffc4e3092a0ffa471c4d1235d23461828dfa914b0cc447f94d1123d222e198890d29a223ca437c331001a007400d80152b0e534440e480988ae4ef23f5c6ef25a5000e00188a50fd646d447347eb8fd6239426991af11a11fae404888b0fd623a400188a506625eac43790b311c6214e36b8e2c90131fac4748003114a0caea76953c848f133424341658a2e5572001c00311d20cac437816511da202412380f11bd9091e0b288ed1012091c00188e924aa2394195886f003a159413c83312a6a4e2447182ed0d6e51ac42948ef8e6212320b2c165245223920b2c2471116000c4748165243a23ba0b2c32b10de0bbc398922502c9396617692ea848f091c472832b10de3964476929f02c9396612388e5065621bc00188e9066212248ee88e30d6638b62668ec6848f0cac437800311d204a49148809048e23b46f6ca8711c50cae19588e31bda55d44724ded800623a43f5d21b10110cae00e856504f609dc00188e908e61aecb5d832b11160b3c13190108657000c47484bf003a159413d8277065623b4286956b1012000c47480e12ad255e447245f19c46556c13f82831e910cae001827b08e65aec47486bb001a00742a9880901e6038472c8e651cd209f4178815f1c5905a60da97408007000c931800d0aca00742a9816911ca03cc9148f430dd2499a0b4d26302cb42cc471400380060594476816911ca1494a9e4169a9f623bc294953c82cb000c404926311c6143c368923f276623bc95988e48007202493188e30a1e159400e8279000623b417786d124760aa2001c88b1012498c471872d0a1e119c3f5832b001a007400d855b002a02bc27191f7281e4f3c173807901b6037c06e80930be2214c0b482ed0006560c9528149223e37b46d4816502ee02f418e8f6ca54b13647a18129096a044497d83290e4a602c0db939ea4c70cc426592630dae3b1a93fc68d0cbd498eaba88e50662534447684cb08da0ccc931888b29f64fc4477526390de0cc4a6891bd11d9489e06d91d0a29b12f454e48d191a2503c404511f91c64db4472510f89ee13c425b4f9189ca139c2cc46118bd615dc308910f29bd355e6ab81e103b63e426abcd6503aa355a888c4ed2aa9430ea2f973ea17b147c8ef50b78c4e56ca7bec045053a055a538c5bb09ae29c27bac1f10522564a7b9d1b901c249ca7b5c07b289250fa6a9cd611a7a07546a9437786720dda2b6c56d1dfb0cc4a684eef84c63b32770c5d70d3515b6265856c9dbf2e247314edd9046154c0ad81631e1e3b560c88f729d9706e49db81c08f9b10f43e64eb18d9e1d722f3c5b70bcd2cf639890c29547134494a4a9f82fe3f6254cc6c916792a462d1922914dd2a062688a798df64dda4a5c00702bd168e2d18eb121662a622d1ceb115322a444a585a32e3e2a022d1cecb14f20d047588a990a123b2c53c84cd243614cc9038aa3085e168c54f4ecb9d62532454c4ec781e2122a758ca6f0252134c75845a38baa168a75bc0f11671125e21884969d63252c29f8519244e2a02756c6d713c91ed63da977d089a598a755d4911d8d29d6226977c8f6b1ed4537d1cf009d1ed62698a6f0f6a29d2537c667245229e44f0851914de18ec3048a6f266224f2754c519089215023dac93d0f6a489c5374ea788a2150a752c0a71a553866268922b08b217548e585170e3e12c470c45b78b6e4c240884e9f8a325d8a74dc09519f53a66a2f93e69d0b04dc09a81ba9c330e64bf8858b27453846896972299e70b3413197351e6605f47df485780c6169cbe6484f9046005442b8851109e545421d833919e5368e1d683f49a5f0b14691c1af2a09348629093c299a3))))) (q (q (q (ReplayFast.packedGroup 6 0x4b72122c093018902de379876e80cb1474a9f4003900202dc1228065000648a448288190a12220495388f891030cc428f84cd090e214606d92029003019405b800310322004482824500ca02dc40c800d00360054bb181290a32236c05780a31d35200648c85152dc902de0018801016e22044288814914b135c198833307320e6c038960e911714a44774881a43602de05b8801048a01942b28553111648a40b2886f1101222e1228065111648a40b2922911f65d8c28c93ef11a9222e1228003111648a4bb185192b3a237a445c4730aca01942a9824524521b84436c6b710d92206370886d82523c0a41ac6b711e502de40089010006158400d855b002a197c05b86491c152006400886d106a235c032801b002a02bc440888993ba2442440c5650aa6090439d890d11e61b84adf486d9dda000a41ac801000620d426192d8906b503c4084801848a003400d812927aa4d14051886d048a04a4aba922900ca006c00a80af1d3620d4400486d848a55d49148805118a235446f84c50d6e5954122957511aa20142b280650aa648a4370812909a6003400e957904f249bc43682ab02224e7c0da981c90df23dc35b891490c31304b454851885a14d2427cf671b36076c7dd4835903a206419885650aa620343709406905f1cbc34847f189a64c923f0cfad1fce07648394245a39e091239dc51d2ab91afe2368333099a4fc2122c245105a019445c8003092222c435f89dd11811afe26988b908da0ccc9f88523110a22f40b286f105aa4eec45646a58d6e22b2348c6ef2881196ea9a93e92acd0916032865b0d22091445c87fd0a4622f40b2872d149222b2122c65b000622d42188065117209144584691800622d403288b92b0a230232dc065000622e43fe865b116210bcba2465b8cb622743fe83310be2228434898012a691a464508f5b1649196e1988333099e1164b5445f18662003419a801b0a3246bc8688457098e4dd41f6862d0141148e29487310a361232122c4c30a5e14243fe42418e6214a4290848c82ef12ec9b9412f8be2388c14082851c4901963f08065048a0ffc00191fb2dca2442032c24502ee005400d80af07fe090426c80032abe1bdcab98065025e5c2c2ea825106520414006801500e6148c41988cb00c657da291c331085e48149b694c7147e1cec464412f802a156c3f082af02ee05e42b0865f0ac2006c0e897e680cb557c0bb801d0aca1f841578279048a0cc400685610036156c2a98015039a028403294d11f124d8c398815f02f251748e4970b0baa1a3434586a527da213a032c00d003602842b081cd2abe05dc122800300ca04bc320852314ae5c5442d45238dee00342b0855b0aa6056c9bc865e825f0904aaf800d003602840328561039a05dc00a80af003a15943f082af04f209142ad936109d605e4b6a8835001a006c050936109d65b5437b877f2abe154cb8585d502b6117434f831d10c2036c52b87f1249e2142032c331066a15842a986370c7a1a44032812f07dd05de00d801d023a005405782410aca1f841578279001a15842ad855302ee148caaf86bf014220bc32d817905f60a84430955109d618dc198833507ea20d2430c4d92e1617549cf483590ba36fc6f482b1206120be00681770d7e603c00d80a10a4655cc120955f002a02bc3f0856106360c7c0849787108601942b0801b039a00742b282af04f2005476588a48d7f148cab986f7048205dc26c83310aca154c17882ed0dd21afc18d81050ef61cee27584868d7f0904291955f002a006c05787e1048a000c2b0855b0d7e5e1c93f83268d7f0bb418c80150ab60abc0bc86bf10ea10bc6d096fe8d7f00742b282af04f2098c6d3452382ee006c00e811d048a09043f082af0cb61afc18585650ac2006c00e811d0cb61cec198800d0aa60054193882f01420bec42982a123a64dfc08884af1ea206dc03993910baa602c291863707e120be00e8565055e09e40fe82ed1d5620d235fc6bf06360c7c437800d0ac2006c0e680a1301e20243f8885b256a2182404cd571e523c640eb8d408cb70cc4006833508da0074a6886d10eaa1d3407984ff095e46cc8e94177848200742b287e1055e09e41228003066200342a9926702ee534417882ef02be03cc8e9831b1eb2396c4174177a3ea1f84157830b048247d4933871f0fc2005400d80af003a1594157827909b2000c2b0855b02ee0c7c08c88092a2606dc32d8de104c6222c12c82ed0c9221e20bbc24123ea1afc3f0817710df0bb48dc88359102482443f417788da47d48f984ad0036007408e908f0e3e1f8400a80af0aca0abc13c8245066200342b0855b039a028417d88530a4620d42eb81770cca3784445886f1112087c7d148a5855e156c00a8177001a154c0ad8de51dba3c4c444c00d0aa6056c157855b002a05dc1588edd1aae3c2a437cf6f05623f5241ac00d003602842b081cd0fc2005400e8565055e09e412280030662156c2a9865b0c6e21bc1f881791116118c32488890bb60e5c0ad925d1069222e7c282b1207d22262a985610c6e006c0e680032aca19247d78815279e2452437c5610ab6196c8108fc31f36407c0ec9564905f124443a480989b2003400a85d70baa01cc08c42418482000c122849111611f8600182450fc2124444947e1985e54f2247c505074e4b6424784e28d4b) (ReplayFast.packedGroup 6 0x2bda998d7872661123e398896110fa21fc8e78ac309d6123c18d9309159e4f4c3ca9348a663486c57b5309a4da5d8c577448f8e624cd457a87752662123c567926d15de4f6c56f80b308564c246f7448f8e6221f443f87370e7213e439484eb24560cf4b648aef15be1a84247845515b14cd6398887d10fe1f3456c933106524cd4567879521a24d2657b921b15dd4cd6094926d15dd4cc639887292b3e168c17f8ab310fa21fc275831d049a27c415a8af721de1e54577926d159d4c2622b92eba81e2b6296cc4d3235d0fde180905a8267032401583f702654b0637b84d113c61f22953c27f1cd54a963729076a4ff4a0c38a527b8e0603fcb4285292a7a54c4095526381fe57ac161525d8e6e4744af59190a2d313348b4521da6e23e0a371d1290b1a1b8a90bc0452e7d46ce26c91a326d145ae10893ed0b453e666ef94c51f31456e131872905c9329e3ba919099431cdc39c84f70a5203fc26c92ad0f2a16e49ac8599272931b623897dc98c33184636817f1891327e6508c9f194d07e60fc87c6a2a31604bbf513f82b6001c88e511f89ea11ac27393550f160e2c1f950f983a6521a879c00f0cc511b6237846d242d43660dd8791104532861e08ca0a0f711bc236907aa197069ca84508f88de11ac253849b0b1a0a7c3e9c7250dcd16d63e187db0fa615142da5071ad4e16d2829c46b08e25a4281fc03d2d29164e2b881830b2616d2810c68b283d404635e86b9151d3f9652586b714893e3e2f9865e9f0b1c2c4f74f75807e5cf2795c7531e553dc60db825c9edb11bc238829304ed3d6e01b846d08e201ecb3b449d89361272689c1d303b2355489b8d129e933f946b181df1f1d3c76b3c954703ae3e926add6791fb535166a281e103ca075c78e4d459a6e35140ea8d5a9a6f07640f18d3698b307840f28c589e8b0a2cbef4f43a39e2d7264fc3c5193d3cae2c2971899430f0c650405980f6016277ad1cf16ed277e22084451719102e00a801b01590ece18e8edd063a0c0418e80b3076604ac269840b246e03fc8878e2687670ecca944841ac4e03021d9d1cf0766566c0598527063a04ac3f88ef527b64b8c269825b04ba529c29d884113be0d3427484eb1e2a1de420893f1096e4dc408481bd029241b43728f2b21f2260c5be87cd16b13cae5a08b490f9a25da4efc4d700e2277a5c5c43d088a2e2a78ac4b10eee104a786c5ab08864242785c4e908253c1e7838d91210a0f0c8444f079e0e425c1e08d9a9e0f0efc1e28d969cbb02140564e278602587c18344699cba11a4713828b1cd13c165a6833916e10ece059831d076604ac9ed83069ddb272c35e89b6881f1fc409544078022005c05643b3863a0c04183812b0766126c78243b381660c74acd916704ba06dc77683b302563b74180852720d6134c16284b72c82034402d8293219a52b4079851709fd0ece18e8307016613a427a84fb0766103c056812b00ae016c87984068ee75afc23244078ee6101c29d4ef589ee129c273831d0256134c77a87789ddb0c7409584d304ba06cc0db825b22ce02cc180830720d6590438182c522c61f247768f0589ce13dcb0f8ef5a46e14ea776c7030a4e4fc4940859900b65864056807b010a086276ed0cb06013b1e37f91509d830db44794d539aa63b0479281d71e293b060f081db1f193af6c0d907086970d2c42697f6848b29849b1424384860912755c239047a22d262bc07b081a315a751c68f283d2a2e6ab8a8a91e700d447948d98a22236274dc0852c01399607f93488b2f1c0c2cb4e2d9aae5c0a712c5752f01388e37b97c69c1715dcbaf4ded83c25c920bbc50502ed33462388cd0867f15ec19f4de983ea44fa6f3cde11ee937961d897ca9bc30a44b894a9f866a2a7a6d4d5590005022e045962e9b4f14748b54da1aa8a000a41fc83f0005355eaa480029a3f44ac2ab915a99f712fc4124a5f899a297a679c5272cb13346254958a996f12fc9c54bc58a425ae254fd6cf00050cfe01a833e95133694abf8ea294934f7c0bc805d2259245e37c859b1ea11ebe2a685590df217143d786e8922b3b64761819d122a544c66949159d863b640c28ea091ff0bbc4b1922915e2486c57c88ff21662ba247fc851251d23ee01b917a91f32a24bfc48f38af650ac09648ef8aee42aa476c29501ae442a474c1e303ca347a1a4c51d0691118e22f956108c5239e7a381e51a791e463c888e71e8a06140c68f2a8f2323a43c8819103323dc2474cf071e0a067c78648e782fa060c54f48e599ce06047a548e18a420bea0acc15902ae153c9ee48df8d7255c246dc57729bd2366212905291a33b04468866d0ce23bd2468cebf0cd23af2466cd97212e079c7b043799246058c4a7426f86d20d9a02ac9c104de2fd41bc8ba309ae0bfc38180ff05862424486970717f24d2413d96a12fa25f3c2d08011002e03441ad935b2c762f6c0578055145e10c416d8de686f30bfc38180ff05862424486970717f227041378bf50b56110c262827b0a523fcc5f1846b099a12dc1aa837900c2045c07597d084df04ac13d8909121a3fcc5f184cd281e2f141378bf923ea49ecb859479166a232e3c78a2e84df09ec38490b9166a0bfc8c897d104de57aca2640df8a1e024406f8120906b20d4486488182924d42400d091212e19a484c4421874e1084bb044a18942)) (q (ReplayFast.packedGroup 6 0x21e492a8af30f2a5ba22fdc5150e5241d47f3866d0e890dae39b82730e7250b444c83bc868f329c1b5844506d60d1c39f85fb2e0a328239fc7370e6213ac39f9169237a57ac8c883bc86d70d1c27597630e6e1cc467c935d06d645a48618bf299f313acbb185fb2e0a3bb21b5c34709d65d8c39b873126ba405c8b486e506d633e45f04347994e107427597630e623e642fd90cd15da2bac80b843d08862b4c564834723ce4fd483b50cd888a495457945fb8e6e1cc427591f51c4617ec9b786e89f3321dc2228872994f13acbb187370e6243348fa8e230dd24dbc2fd97051f32329c43950cda0b613acbb187370e62329c80b8bf315d64d748b490c3a4de2f7a80bc31f27691cfe39f91dca02b46f4599500b97e642e41de4f99994e3bb68de8890994f145429949e38982495a371d5f30dc51dc63b8813713c60152650d1bd0779278e28a872924fe0b923b8c77106021cc417b905a8ee3473c4f1886710d21dc46538ca09bf312ec54e4b2d82da0b1a538c0ff1c220b224f1c73105ee04dc02a8515239e1cdc275935f13b741b495247f7a4e22d5a3bfd40f156d0b0619980030816195420d41378e6e04dc139877f165a015439c82c123ea557c26c86b323ba2044407896d26b21e3c49642c1a37a0b0209bc9db05fe04dc3f9477f826e276c3bf894f05fe1fce9a496a08eff276c09b87f30fea2cb44ad877f12be130c3fb895d13c6248c15a895e93c7015428387310b9a094c4f187750a5e1a823fbcb2d12b601543bf895f0986141c3fa87f3026e1cdc39c8df90fee254c8b6807114e214be20e852e9bf31dfc4af89230b5a2cb44ad84c313b604dc3fb895309ae37e4951894e9bf31cdc17f80ff232257ac08a47f7965a256c02a85070a591dfe02a8b2d12b6141c3fa87f30e6e557cb8091a312a614b44ae41378e6e1ce409b87f30fea1dfcaaf970123464d644a9895d2422248a3bfc137165a256c02a925512bd04de59689db00aa46f46fc82c105fe04da160c971280225b209bc70313b603fc16190cd003a00443988055237a37e4275873724c645a43728e65026e2cb439c877f0582168417d85670fee05340ba4e698b9a05d23fbc7f7137e1ae474147f7a8023bb47414137826e39943fb4df98e6e1cc427591f52abe15fc374936f1bf217ecb8287f69bf313ac4ed91f50e6e1cc4aaf857f0dd24dbc26c873905fe0c6c3fb9359124a430ca9097d6965b5ed44edd1cf12a201544ed89830d721cc417b873709d62cb4af5916925492cb639891cf00aa0bdc4ed8b2d12a2260c35c84cd25492cb68e789510e621ce439b8055165a098c4b284f727e203fc38187fd0ff60bdc29482c52302017c2b381752f62013c0a691a4965b0bdc80c49dba39e1ff43fd89db0ee31bdc39b87310a5209ccbf287711941276e8e789510e620bdc59687752322276a596d1cf12a21ff43fd873105ee32844edc9db12c92266131889893c70c94193824d05f527864f19198891f1bac44b869a80ab1cc402a881b103a473c4c2848f0e6e1ce44f082ff04e625cc85c89cb2abe13649ac878f126527863988055103a206c2fd848f13c2272c85c89728bf71cdcbc3955f1c4617ea4f0c73100aa473c4c284eb1036207424787370e065f4493191912e0e272c8b486e513721aec465c4071bf10b06b5085a1064611a40d2817480ab015424791cf0e6e1cc427582c111962cb473495eb13c12cb639888bd11761ca465091b91615278639882c1239e123c02a88cb16f213ac4f084d30e6e13dc2948b831cd242e40828b0b0e060b14a078b5b21a2529c70848cb8e6e1ce439884eb2d425d8c1399335166a2434484955f09b24d644654899a02e3f0410f8f98912f16042bf91de8583015424787370e6213ac16088972f0e226438180ff058657ac8b487312662486244cc8972f0e1cdc39884eb1659225e39b873109d60bfc596955f22b6225c44c93510b722c5cc0284c1087e5d0a596d2031fe6036c8b48bed21722cb2160c055091e473c39b87310e5213ac45d88bd23722c2c6508b8309860b0480a8b708ee313f427584cb23121c942ca87e680ab1dc49848775091e1cdc39884fd09d614a402a91f52abe388c2ca86e924ba4dbc3f38909026a402cb828896a0170abc13982632016480c9b9c2891e694dbe1989573020a54fa92ed55f0b2a388c26c8775091e1cdc398925d064e0c94139868d05f609342f0935126de5c043c78838a6df1cc43c78836a6a31cc444b88992e0101563ba87712612123c39b873109d601549a493350a124d4459f84c305822cb49afd23b22d14d4624793090eea1dc402a93490e6e09cc7775335a66a2fe29a4ce652fa2464419380d124f753dc08840558e6249ec5fc8055266b42e459a527b8eea1cc493d920301c22fb485c8b2d2fa2101c6fd5331898612ec5f6527b8e6e1cc4275901590a245a23b8c48f239e1cc49848b7905ee1dd439b90150ee249ec92e47718e621cdc3ba90150ee213ac5c184c305822dc49319168a6131dc43ba848f239e1cdc39884eb2f6a0bdc4f0901524f6498c734d16916e20384734501584e640545854e698dca0bdc8368e68891f1cc42478acf239e2b0c4b084eb261121fe0048072891f1cc48e78ac309d65d8c398896115de123c43e887f0e6e13e499886412e2a2b7c0a28a6115ea11143988e232e8a) (q (ReplayFast.packedGroup 6 0x286e47684fe94330bbc908896305e2253418d831f0d9e26ec3e58101126a04fc671949282031b0437d810101fe4d5c0d792ac940338e471881e31c3d1f2e18f9211063611cc17882ef14321f2c500894c943348a408280db06364844bde87cb138645a44e64a0181a257ac079855f000e00fc02281cd10111f2e7f9831f06363fc450087cb05cb1cbc73882e504fe410a500ca0120851f2e08580db24520c6c17887cb128a327464d908319e21d543a6875327d202e4501c86313f12806397828105c927ee11580bf1a1127e66c381e31a8127de11594a303c607846cd49f38a9a4c5a069c01101a6212a4f8ceff063e40124f7c3bb05da0c924f5c2ff1cc9128625092c293cf045407d958293a7036cadd4923888a5aba47cd1812a1120f600b94b4906f0384927482d907620b44e99163106d20b6416883b9d9e3b1413e828104fe3b8c74695f31c2d20e677583191dc913f627e84ed284520de7678e8d0512385a419c5212d6120c67488ed304fa3b22416c82d2f06442c004907c905b0114af5855102b920a62228534904f039441b89f08bef1af4781457380aa4bba1ddc6f700aa1dea1b5c0fd2d650aae28e84cb23bd0396155873d01ca0dac4968a2d1246487c5068a87144603c438a86b32f5e0984266882c86d7039492a85071262480c85980db07760dac09243bba4aa28921b5d2550a0e1cb438a85312d5e1d1435984b9078647ac50c42ab8e7a039449289fd13fe248c8ee84890d6627ec4ea851d24e227da072c0e5124a27f441488271916280c15589e700aa37e49b089fb23ea388c36191d514c20ef44fc842d2c650aae6458a03231642cc4fd40e58ae61cf4072836b05561cb48dc92a485570aac9048a308557136439685152406482406d883d10764f3cbd7808f04c220c451b85bd106628a4233936d09c610741dd8a1b05561acc4eb85f70c364c3a155c71f24ce0aa415585c926ae0bb4a8e483390a61b5c59c871f24ce3bec9ab4831a1664fbc5148b39143520b615482ab05da23e22b9c92d0ae6141c3f7d1f50f471acc8db4573a41224d2072c83913d627cc4f782f903a61fbc0728831106628349048a31236a1f7c51540e5a41200ac416882b142a03943ef8a0e81cb14549f78861216646dc5038a0528ce282a015d2032f5e03249e7802b0e5a0b9c28a91e52d5e42cc8db8745078603942b985ef0c261e343d149f393d624944fe8829104e27d428a92b30626280c3ef823b077927be4f589ed0fdf1fbc3f6892d124e1cb428392b3126a1f7c8f2892e93db5ebc13085150246036cb0d91b693d720e44f6850725660cac4f94839a37a09ec49289fd0a2a4acc501832b80aa0caa41bc933145e28048dc84e10e521cbc9018a3b01c2289c41c88372abe47d42bf86c326c229848d18641143e28d4216840092471c2449189ef2519248e951892313ce487c4f497630a32503c4f552a5a41227ca951d2a5217225bc492528da51a27b24f7c9ef25465004952d0b914014a8e92a89f0a51b42e44fe4a398a3a21224f7c9ef13fe46f451c476f882619043b746ad84e651e435691f2853b011494380f3053a0ca24e8c9d123653e4e26894a69ad335147968f9303b635a293fce1105891efe2ba8fb50f7e1852931cd731e7a076c7d0525d84fa0a047b452518632210a908c31b1085431e86395e0a3d36024bff462f8c5e0fd2797d1e924223f3c13e8f2ea4230a2c1408f22a3d33f7c79282851f7d46ce26a86f7251945a635d87caa2b7129c2fe91fca19b145498050c3aace4b544f250ab88a24bea058c051081a02c283ec2992b81405e334950c9f6b15d4017833a8f7719a43dd4f9985623f0a058c08501613d7e2b8819b21553bb65cf833917bd1ac636086b09cd314841f94cf988be118c1ed83d10939329e2658350994300046988eaf03b63a4a579c58303661782465c4b700ae02b244cc75f0a42028a443cfb51b2a076c7af48798352538243bc589041644da435c43319dd1ef636f91e88ee343fc77943479d860c6c7f34233af5a04de7ac827d204901563b884f9068e015438182ff01fe5a1416087bc80ab21ac1198347026e015428a87370e6213e439484eb237249446fc82c110ee4d7c59548778e5246e439b86f72abe472c8d1926d110d21ae02a8137068e08cc43585150e6e1cc427c872909d6495490180db279e45a40478ae508ce4db4271841d07762b5c1f9862d2f62292a3dec771068e1cc427b85290e060bfc07f96a12fa21ef43f98e652322194432a801101a239a40ba825326ca58ec17d8e11029a043c0e0486b8e6e13e437b955f23960b048d1926d10d508ce1a384eb0ee25d8c39b887710e621d48d9813700aa145491d877109d65d8c43b8aed068e04dc02a85150e6e1cc427c916915c241f49fa93cf2f62023c04a8a4715a611dc316823290ef1dc41a384eb2ec604dc02a87370e62226406d80e110f245a4372887717c20bfcbe886b9119521e627597630e6e13e437b955f09b24de443c82c1234604ec3c78830913304dc8fb805490f313acbb1873709f2557c16091a32e0a224243bd60317c11e569208be08e7f036c0888e5b02d217ee7a5827f1e790dae9a091f4868f015409b8771068e3bac02a81370ee20d1c3ba872905ce5da410f8f00868f13acbb18515068e0bfc3ba831b063a0dac2fd8aeb10ee) (ReplayFast.packedGroup 6 0xabc09e82ef05e248443ee88092452280c5558af0940747ec0804809a3f629323eec101055e0bc417788090fba484418d8a2525563952172c4cd04af147c9708e992179040617782f1101204046b493e9063638a450141018202280c18d82e482030bc439e8c4f15220bbc40492110636040454d8a5b04ae4aea68cc1e51f15345668a8e351f4e0a1c7cb4d159a2a38ec13f8f9e9a2b0a341408e32989f28945014c2b851a35ea607cc0f03ae077c7244c0f9a2a076468d4a2590120c7c18d82f105de252c68c8c2b144a303c62790431b1209fc70f8d6e9a33252c18f831b220a35a46c48e371a32356a71bce37208536264a590431b1238de7d8828d1c6d362668c8c4e9ad344dc2a895ea9ab7075c0ef8e4510ee3fb268ccd1903ae3f541468fee9a33410c1468fef1b1207649f0907e9857410c7cd828104fe30ac7d8494ba58e07242a7894a99b33c746ad4c0fa7d221dc66c81d9181d313e7228d1903b24f847364c119d32477a607d01f207a0a0483f4a2583ae077c66c87531fd9280e17782f12422280c251c22f063e0c6c7f842578946095c15f91051449128e37d871f0e4a441425197bc944b1bec93382c694071cf45124809a4220bc4177873d14062024512ca9113f33b8c5264809944a27e462781e1101127e618f831b05e20bbc61e949890130c7c18d82f11012303c4fc8c111ca5353e0ea81d91ecd351e0ea81e11ab92896177831b063e2894a4c4d399da63cc2641c5f30d0a4592512ca250e9e1d5c18f82f11d91289618f9005063e320c7488a24991b35a464681e72491323669c81dd1a9d320e641831f1e623e540ee89f099070bc461e4c5b8c52029a501c31b2086316c18d8c83051239c48b18a0299070c6c7ac4c6b9a8e075c78f4c5b863640947ac827d2085302e62d8c6b18152e260f18b892b963b7a2fdce5b0bf638ba637c1e31ae209f46bb4c6b98d6078c641827d191931ae637827d18d5316ea918e8d18b607946254e8d84fa079c6414e6f8e664b248734e559d1a296a710c0710bb607026a0c4d90d66466266eccdd1a8239041418fbe9a830a2413e8e3e99bb3c9472a8e2098a3005c66e4c4f86363144627831f05e235044048e531cdd3b8e49b92b5148d3b4e7ca81db1ad93b2663c8c7b29353b168028e9183ce35b2741c50f024927e64fc8d649ccf001c79d4e6580fe45f272fcd491e62075c7904e538eae361e3a7949a9407410c5019082943731b450d4cdd8012028264ec1e51e8d31ce7418c7305160a347174c739cce0a3c7a54a0385163d623e5d2c9039904f63e582ef28f2286417787cb04e2002400b82f1027a1f748ec947902020c7c18d8c73140639944af4a03993a0b3c5018948993b410472f828f1e8131ce17787cb04e2002400b82f1027a1f7418f831b1272280e05088088f97394c3a9874d0eaa040439787cb063e0c6c17882ef20863a4464e8fed1f86280c4a78e651f3252347b78c731e5207741734c7399c64b8412b81a71fd23fac9948cdd06e2254a501cc7314064fa46c34e91927224dc746c2632049327672987530e9a1d5418f831b05e20bbc64d9499193a420486381e503c6153c6c591951eb139be0f081e51ea9394e08091fb1ca5399691493d912b5394e17787cb0636253c714d08320860a048124cd999b23f526c3ce4504fe3f0a512c31f1e61280e6c38a251e5231447aa81e51405289613e8fc303c6407a3e5c31b0f961d343aa8101063e0bc41778df913ba289270fc58d2329287e88692c7039250bc0448a1e9c2f45c40e44df981fe5ef26c3cd8726e6394a6c3c27d04fe38a2512c94912be07145128f9b1f4609f413f8f1918574fa471b47cb863e0c6c1788c2b1b0e1f2c4a4822f1fa91f2e177831b1856361c4af831f0f9633667f782811f851f2e177831b1856361c4af82f112921f2c811827d04fe3d5c73795f1215e41fc0ec92c71f611f2e177831b1856361c4af82f112920afc140828b051a394c79a87cb25c244dcaf890af1efa26dc80d858324be407c0d3901d13260764963837119b1361e4ee810099e321147d481d503b2075c7a5905727c235ea12bc1a904ad30ae93397bc946f00ec0ab4a27a87633d250cc6ad140313648cc410185e20404908894d063e071411fc22f1f29040617782f12596040209ec27304e2157ca13410182020bbc908831f05e207244a68007027a057c2a792c6827b258c1178f2e82030bbc908896305e2253418f831b0eaa1d343a98101047e28640f181d5144a04f47d2828904fa28048b18f129433258c4a6813d063e0c6c50c8a251e2609f47ea4a25a21a0724abf92c7290e0224a178c2b143f11ac27f4a19863e458c8858017039228641448e3103ba392250cd54f1f1908fe90887530e9a1d54177896305e2253418f823f22c6441488580170012286450f8f2d221a3c440ef80a11a7128661789211045e253211fc31b063e253411f822f1e52258c4a693e927ce001c02081c91ab6071413f8e30847f258c4a6823f20620794422423f929a52249f380411ae504063a982ef2422258c178894d063e0c6c366810112ea51e41318a19144a07940f1823f232a35ba512c2631f852866131901e847f098c79a4101a4221b3c4dd874d0eaa0bbc4b182f1129a0c7c18d87cb020224d4671813f1432443411f8a1f9e4a31247108c4b1caa)))) (q (q (ReplayFast.packedGroup 6 0x8a61628bb9002205d20b3c72d047a5ebc8dc82672eda1e741d4864302ce08a2074c2f71acd00ae01588d304f20ba40748312805700ac13c8f3885d303a4463402b91a609e40748f4105d200ac0e982f911925eac46a89ed17752356b478ae291932dc45b685b98e5a5aaa015cf410b7209ec463802b1775231e284920716d916e62dc97ab00562b9a2dccabb237a2dc2174c0e905d24af44638313a4360c4c1258be686231c0c07f852909b25c14a9e92ad1c5a16e494291cb190e172432a97192fca49fa074c0e905d214ac18888c70a120c4c09280bd2c65231e90d8b6e862314a426c97052a7a38b4643812b2c9503a6174852b1e8203a4463831111920be490d89ed17d92326b3f96972c7e0a84095937e918f1bdcb1f82f9176d03a67a082e90a56074c074831104f6231c464921b00562fb2464cb7124aa2dba463c2f32d2d0c465de831081d314a426c86f72e1658f4b1f812b09ee4a149b485bd21c603a2188cabb21722dba174c99b0a560ba409588c711aa0c4447a89dd05ba28a49e588c891eb4ad45f748d5a56a2dca464d21b24da2e6a463c52b0256215637d84d923964de418396b485d314ac182812b1dd509e646988fd04f20ba4591885485d309e41748855a4362352312ce871f590ba613c850905d214c429984c110aa111431288f511ee588c5cc4855888a601457191bd17d10ba6aaf91f50dee1364290888b0e623d149b186c1234e521c17481012b7242fca3d885485d3210c6228eb314923a8410e976884f309e4174870305fe1dec02a8f3524362d4a446c29324f50ba613c888f118e142490d8bed111a094417682e8918f486c5958bed237a2b92447c5290a4218a479e967f2d2e1cc47a28a1f020249446208a8f14a642e4522488d97da5ec454742798a56136437b91f52abe2c8cb8591cb02e23d1c074827924da232446387de84f35c2c591955f0dee1364295805507761ab44139361270a0c6c56e868b085e41a2074d70b1d423b6448a80e90d8a09e476682b1111a223c8d1491580aa209c9b0868d122923f646988fd256a486c5f748fd91fa266a549c2f11dc9266e28492b5240e2faa47ec8fd1eaa142495a8bf1173a2cbc8dc82e715d2070cb308a9304a20bb44cd4b9da77e49b45ce4bd5a99a1a8a47ed2b51e76355c29084d90b7a23f4574920f1ad21b3439a83ad13a64724623840314363bbc5974b2389b25c14aa58bd495bb2c8c3c78adc9e8f38b493688c6944b071451249d39aae040452091c888074ab42eb84d90b7a100a174c72d23ee1d0c4e98f4705d13d56397872d17e13cd61288f349e930944ab14f478386266a7a2c52105e218ccadc46fdacfe1b6c3988d5715163b7437e4f41a39e2c0a79ec2ef2d2d3cee31495809e7314ac901812b244d3cd617683229e6701549b04bd585fe136497383ba8c4b11142178bd48c37186c3124f2d80da06e25dcc4d90b7a4de45dc4f1183ba4012594c45500e22ca25dfc6d1241d2ef6bd5921b15c92eee284920717d12ee60ba9509000a52ba5dbc12b1dc92ebea5b81cf28f52d4e2849661151d266e0928745011e570a46ad2b717cd1f8e3f1871e91a72d4c5db88d3177e4ad44cd48d391aa2eec8fa86b316a62edc46991dd177923564698bbd16a649545db48d396a62edc46a88d317722eec9b191f51c4619043608245175d2ee65a98bb709863c425a9d1cf16a604a47968bb908a2598a5dcd1cf16a604a45dc8839047a3b0a796d1cf16a604a4bbe4f29814e3c960498d809e4709547f34bafae2a2eba099d7af0a2a1c548fb93cf250604ca532c517098e299444b90c294c7131cae886eb21850cfe531833e9e3f0104b9f4f1da0223f9278cd19b0eb53c46ba685309dc706143c84e419c823f7c1438fbe9dbf02a4a3f4ed5a3da5e42383c6a70e0d3b4e7698d3b03c63d12769c27d05023d9275fcebf20263cf414590329a7734ec79181e51e713b2695390189d8f3a5c766947923b23c0c1478e1c9d7f49747a5828520b1354ea42948298d7354c797827d050231aa757d5c527ce1d6a71ad73b1fc1299e27484ed011906767f38e351f5906160c28a672a2606747f0817d1efd06760bf8ed4830b3d2c798819d030a3354a898f0e99bf299c7a58f31033a3352533ca6719ce064466f4a67832e299a74cc333066a104c0014e9580fe073c873875e9d2747ec54d4e8d88264c548868414926f0bbc3ee89369d0f1f1c300875e9ce31a7c2ca86a29cdb147c39986c70eb9395669f8c3d065d394e2e08a409c8716340ae81a9026a5aeca17910102063b1c1624e3b9fa6390c13f8fc09c6f50d434f4e3583ae3602719c4f9299e29026aacf491aaa38cc0eb8d7e9c673eac6aac1e503b23552054c017001202a2714c28d1d292c6e2358b1a9b133e540f18fba9adf3c846a78f309ad313642de919b2d9a47ca47fc72f2b3d1f7647f872f0fba356e0e182e691ff23fc501d25114053516008800501e534c626c919901fe47448b197bc9a4b075403f88089a3701fca934c8d9f7e3ccc0f1900e988300048f481d5188249e49d74c4fabfe0b1c068937e94b7399cba74a4da3fa1c820eac001144a075475f4a2580023aba0eac1d51d25280e08082f105de1f743e3894b11d330f4404c80911d23a4c0f08d3090133a1cb468d248fbb07140808eb2827b351464641018202) (ReplayFast.packedGroup 6 0x3cf626c86d701e23adc429811126fe3cf2369c4cb0da6172438e4f8ba252122a7bed5eb29f10d2607783489ecb2ab49048af09eb308ecbc74f558dae499c7aa415582aa08527abd27115b53d5636b80f110a63adc9ab8efb0e3d3d2635991ea9e8f19549b04f3d9df61c8a475d71f0055233e46783fd11d53cee97090f690bf18cc42f4f39a6ba461a79ac13928f53c7e26586cf25093bbe06d86b32da10dde25e83769d0f0ce48304e33a36a0ef26fbc4ed240137962278de5299e58da23dc47b054d359e26b93cc84532a04bf284d90b7a03fc37d82289a8304ac8e84d2fa3fa538a620c6f90dea42da5f8c4bd252d2ca625885d7165229b25f7c4bb24ad2fb62ea92a097d31bcc3b64be797760b125f2c521272d2f8e2cf90e497c3176c53697c497bf10c41214bbd835e0b1223dc47b05492eee25b91812f452ee695c8bfc973b4aac5774b9b84c253e25cccd4123812d4e6a083bc965f1c848a2872496571bcc07c8498922f245ca844b278df603fcbf282c2913318ac1798149049e4f949f9941500fe22642ab800502f23cb2574c43b26d92b9e28c844925212b9696e8621245d0f2e21283ca951f00dcbbb80a29407503c55443e187a60f8427f49ed84263c7c10b484b802203ec42549b78426584c10b49b382564e7a160c335058125aea65851b0d9a1d624acd1ef26c122ae53080b2914f0184ad7488d9c9e47647e847f381ca28ba35ac63324c10c4e1d3932c86231b443e441c78292059ebd797a723ed024613c8091239e2db2048c279012204ce8e78b6e81d3134ca534091a39e09e404887eb16e50246048827901d2134c3f993250a361cc422994a7168a2cf45af80b30b56192442a8e050eee37da074c27916d603a426192da812309e45b885151156229c39693cf0246024417387150266071c35a816685d31414261942084f3280c13c9229111a26ca13cca0305d22a3c1888279137625ac90489b886232a3c50182e913720c4c201812913650ba650189b9136e0ba44b590b912b22a3c5728a030622234c7a489ec85d3280c1748a8f140626e418888d313a627b2572ca030622234c094971f13652a3e50189b5151e26e2571c12915c320e41944add82520c92547c31127de234a546c6ff05852a2e2d6927494a700e48848072948b01c47654a2982923964511d4650425287e07e811894070c44a0788d2911b0c44b8f88d28fe71f3446947b381fe1c0c17f87b3232257243f98327111a0c924f6d3f912850f2e04a8513074e0f2a4e9c2510ae60bb4ada499b8dee24aea6585f4922b029c6c048f1ab52118246ac0f90de2137a464c5d904a6516a447c71f0dea1ba242ac357085628fa3cec44b1a4252e471947958e565aaa3c7c5950e490c4674f83108b73024c69a4311862216e41dc80e913662f7c5f2878f0f2a0ca41288a8d038a024c7d68c3d1b011e5647891fb164e046c37686ef17c2136409985bd13c2274c5f1478f877203a44d9831117ca1e3c2dc8bdf0f2a2f8420191fb164d1e561dc80e9062224523c7c10113ba2f8c5f091fb09b22c9c9a0919886233a7c3c783b901d216e45ef888f17c626ccbd88a8d0f2a0c4442a8b268f2b2f8cbd88a8d17c20944ada88c9164d1e3e2dc83b901d22f7c44787950f3a2a341768ae111aa100cb8584d9164e1ab43c78a2291ab2f8437296391e05223e1dc80e911e238b491f888e8f3b0ee407497b117c51e56080831b17c65ec454682ed00aa2b843bd91bd0e062c9a2dcce9f0b720ee407489b30f2a2c9c3ce8a8d05da235442a8be091ab2c9c85c8ae08f3b0ee40748795164e47ec5f285b914060ee407488d513651e561dc80e90f3a1e5247ac2c51a464ab23cac3b901d226cc2dc88f5151a0bc45f1851505da1e5457048f5877203a447a879d17c123d61dc80e9122a0ee407488f5136524564ee8be48b733a7c2dc48fdaaf2203606d811e8c4b3f9c18e905a8b7320341dc80e9151a26cc0e285b917c6148431248f7acc21374acf48f5a47e23562dc8be2918f521c3009360901b3a7c40646818b5608f4340480d877203a44d9880d118e2c9c5f088c9a3f642e45f28ae11e8a27b45f148c7877203a44068b27136621568fd8be51e8a47d49a08be2901b0ee407492b917ca0bfc82d479d96464ae45f2464388864f5a174c2e913750ea681d8e6b1d920a34885907685a703fc26c92c50df647447a8872122c634ba074c8d3005603a48e7897c81d303a44da82d3105226da169c0e9136a0b4c1d4896b124626e47a28f8926c6250ca4389590d5a5e4a1d4c0e9136a0ea48da897c875303a44da82d3247e248c4dc42d381d226d44dd8267ad86124c08d40e985a603a418889b70986099c4be87031016495c4dc8a8b21822562169c9bb05a60ba64ee89b685a726ec074826729f64aa44dc841d081e2152074c26712fa25ac17480e9136e130c16986f1075249544dc43a9acfe1acc38940e992d6202c40684d91c5a5c2c3ef892b02e203a2174c96b23f626ea133c2e904ce26e428383a913765a8432a96e5134d0ea613394fb13710c4e2838b23256626ea174c2671372141c1749253136d0ba64b58267137209e490489ba84f325ac405880d23ea557cb8587df28f25484495973312b1099e4058267247e26ec4ee89b709b2100c37d85bd13c2274a133c80b12d647ec4dd8e2d111d)) (q (ReplayFast.packedGroup 6 0x34cc628947e891f04048d440f5a39e22fc247809301ea2acc7418b72824f0384093448fa39e2b140e98b85012603d417a90b9161a03fc8e784d3170a489c5c0926f16e6145c23588c1117e149444b8b4f24be4a6c52091091b0103d68e78fe9170d032607a811b091e032452388f50f463fcc2d196f304f123d607a920f0193123c08d80f5140603fc26c9705173a1bec06482f12de609e44f08c95192e54f49448a41284a3fcca078ad281931bec47a80c90e5e0b7c20191c317e90b7e3128235238628bc9bc8bf4819323d4064935d23a1032615787090c4a40ecbdc91f7046a032416f91cc91eb03fc37d8a011dfa4744962916311e93bf618d915f2f712e7657887a317fa5bcc7ab4a03891e046c07a8efd173a280c81d86ad203257a414090770d9e3d5e7f982789407280c77e4b9d81ea046c2478efd05e2280a589c185104d280e5ce8a0316253bf65788b3704c63bf45fe82f10d5a406277ecb37237a2bc25cdc23d1735123e07a848f1536277454b4d5ba81e29f2247c11b01ea123c13c8d5b1fe62bb26add26f13ba2bc2247c11b01ea123c5788bc793ba2bb2247c48f1dfa2f1c39782f12f7240ec13f811f281e023c5e186331eae09346ad82169eaf20b45168f43846a189277ec48f178e280c5fc4bc793ba123e5fd896f05e2133477e824d1736093428f82f11222243c235823d17ee18aca08940f2222325c6f9875b09f2123c5e380b3081a1b64a67932a9dfb2c0c518496f97f625bc5fe4087810e2c6a5cdc6251d712c4e7b28aee96070b6c81d411b81ea473c55e8b9b1626046c94780db239e2dec77e8b0316093bf693991c6973703d48e78b7b167f473c4ee8b7696273fcc5b54a03a3ee5ee414391cc8237473c55e8b7902362ddc5bd920925062c1208dd1cf23322dea07ac0f52452046a114cfd32dbd046e1148a0302362c0e37d8b9a823708a495c91cf1606503c08d86ef16b12c0e8e7845713ba2df257cc46b1fbd280e11491cf14062be48fd8aa695f3473c8f28ab325563fcc5814ab39dfa2c4a501d1cf140658745604a03845227748e791de8453473c56288bf118208a47a191cf140643445a74a03a39e2e1422b8b8109a6529c3408b6884532c4c7f98b7281eb08a457c80f50252471426991d5268641649759209140503d6aba8ab32af2036c07a8278956709e47ab8ab324de2cfa7abcff324124f4438a4ab3a3f62aca57cc22924022bec0948af926863d5a57ccaf902522becaba9608a403416411451d581fe1bec9cc97e511e9416674f957524f508a68e79059158a47548e78ac324122a9cb408229259e2afa8ead1cf158a2b0c9818ac0a0b34754900905925064972946cff316e149768e7925d25722dfa92ec4d124b94a0e50086b3239949fe8e78ff316d9416682c91cf09a649745bf927f0f9a2d6a93fcb7f1706134ca5390d116ce1a045a6525da39e46bc92e5059a39e5a048369058a4f7503c93acff311a5480629291cf170e134c07f92010df64ab4500857f2e324a249388b5d05ee529c86891f71096036c1d4520189a6473c5c38b85244e2e049388b5d294e43449008b68a44f46bc7a1d40f1e85475693d91d509a249d491351d5a4f647548e7919923f62c2293dd1cf170e46f45865227a39e489c5bf940f092e2d6ca538b66a4eb238c924d1cf24924976a078b5aa493473c904940f15fd49161679042a44f473c90483bd09a6125c9388b01294e2bfa911d40f16b9487e11e8624a43b3e0c10e82211be63eb4908d43520e92cfe9558b3ea41f394c54d489788d614941b485ab112e41ba900c681169d3c7617d85a323da1b9478e9076a3db473caba804e8d771af435d8c04a3cb473c44192ab10cd47568e791d51585477e9558b08a3ab4aac58547a38df614543d191f2a37304a420197b6a34755d413c51998d7247328bec095140d2cb63828b2ca2cb41d490e8df2a28b1acc35b89d501213a76095923c973b2e7459a4e53a3f629520b5c14905e618ac127821b27ca01fc0a48e9d057205ac92282a4891f147c34d848f1ca544de6c08c3d28f54426053851d1ca143de52e821a9d3b052474e9594a1c71acc49050c784563cb60a481ba9d3b3cb474e50af8a1e144c469508388a21fc222bc4570fe141fe204865ea0fb42149c18d96a0cf0c1c82d468188621a0282cc6e505ee41da30dc61b07d9410622c92e8a07b5a7442a8703077940ce26394a70005408e27d938ca02f4cfca9a4fb59d325112732c56b202d18be290862e9a6f079469b49e18df627820fbc1f71cc924de17889369ebf009c7af4e25878a3ed2358c6f50d610a6614c95aa9c33238c70c4029805238926f6c5711bd925f613c897c869313341a4501f8ca2193432a80030acd40769b1864d0ca25cbc001919aa0370ee49114aaf88e62aba809c4d72fd50e3e2a6838ea0231b3cbec4feb895e419a0c4c17b03111eee2c887ba9fd31454b304fe580fe59727e0c7051f813f7e858965c9fa7517c1084fc189621bfc98d4897912e58327dfd2e10cb53ec6149829513c93eae06d96829f4f1b743ad4fa59f460d9a325c64b2f913e8e007811c9f3f18a422a8f9b2fd10d86293870506c13e6e1d791870682115407597649f335ecc34a8da08da71bdc36986d70d861bdc02a96209f2f5f1422f4b9b97365ee27c6d4d106624dea719d1fb1c65) (q (ReplayFast.packedGroup 6 0x49768c19074a44f074ca3d97091be546967f3852b1be6469483a821f039e3eb2910c1992075487e74180a4a41f00dca8b49df8876277a89ecf53227a33ba900c66929d11a5e33386970d1e41bc83a837129d140967a98cef2402418489e80430aee33bc46d87ad0f1a10ec22292e5204a184a900cf5319de0dbc1df913d11e5479610e8df31f06069ca70519d8876026a712cfad1be6469447a47dbaeea46747d640b186d23cec2ba8e2503ca1f0c05e8e650fb641a403b8df301623eb28efc58904021e1a8e2cded032a1eb43cf94eb1be641d48d2c687283d0af664a8c9704463e0c0d5912b2a1e416c15e9180a22b3a8c6f94e65805e445419d40b1872e02c48378e6520e9467610e8f832333166c0d4912b1be545966f9915f9dca0ecc82d513d832e40ea89bcf53025a064481d50f39b023f9c1fb852b017a119483450e787ee14ac22e8df300760144a3181b500e541fe0d394f4a0cf16540da919ca0b3360405c8fe6a04b17bc7d64fdf80ee2e927e9c58726753efe1e183c120e615e48304f658d2641ba7abc8f51f593cee1e183c520d23ca61c690609dfb0c7441c4edd816237ca743c4331be53a0e03d8df29ca310348754c11a1e64bd25efc2211f052e5e28d95b8972b2e5c5ca843517610fde1fb8bdf1ca230448334e5197be2eda699c21f1f592f7e772812907ee2f7c6998ee5138647ec312896d0df608d49bc892c9a673b940948d3290d702f405f886a9a672f7c64ecb9d137d2f7e1fb8c1107ee2f7c16086f7133a203c82d82ff193a5f1499c898f0da609e44268e86993b25b449681631f06543c6f94bdf87ee2f7c608d3db2db52f7e1fb8bdf247e26fc608896d04a218ac6f996651fce566c11a8a2912592f7e1fb89c1133a2f7cada825118212f7e39693f9128a09447f38b5305cd2f1e4d28339132d2e6e772862516a7087410f91648beb17e48a5917103a10fde5cd9067173617d43988bc709a6146c992875f192a0fdcb0f93f10b3e2d4a5e3cbb7173717d49148b9b178e2f7c4de4c11928a267405380971b012f7e90f9730978f2e6c2fa9229137e48a45cec9dd13852e6e2fa9229192a210c398923f17361bdc8fa86d109b2557ca3c91a7207640645248f83056225b25cdc843245226f44df8b9b17392e96abe8fac97370c745cd4b9da45248fc4b68839244259922fac5f515c62e722fac5f5173b27044ce93ef137917d677285f5239e26022fac5f51257473c4c245f595f6419c30490731256134c21e90690a6e17d482d4b538be641fa2fac60920e63b742fa85850dd641dc5a9824b1fce0ecc6f94b5393061adc4be4afba39e25e2495c6f709a224aa534c98527de260251bc5111ba92866b3d8a0690d737cc4358d808c1b18344a3899f0c1e271a306ca19152218344d14a198c1629a2501d14b227923d610f9074917f00047744873a39e144c28a8b5a8f2b074c3b090e7065d0bf60e9825a824f078464e411b946e055c022811081eb13347a98ce31e76055a064c551302d030608d82fd0192074c06080f5024e1f7443a8873012636040538afb1d0609e207ac2fd01ea2f1c093c0c102361e5409382790a3e22fa093c50f024d22fe06481d313b61334064811b01821e5445f81d3226d22fe08088f514063a5a3cac09301910b7e3128ee481830b7c17e80f50192286426c88bf0f2a2cd407f80c085bf032408d8a1901ea0bf40e988bf0f2a2cd437d82fb0e5e0b7a50cc0f505fa22fc4ee8bf893b713343d1d2e118210306049822f0182596c08f42fd81ea03243d182fc92df02643068d9a91fb18ec56a860f20351e8e09487a311fa04a426985190a7a107412148fd89a646bc049879511fa0ef248ac5b71b21238e13e8d5e85fb03d406481d305fa24544b7957b083a074c8e788e308a611244ed8a19157e2f7c55c4a198486473c5a48b6d0f2a2d4caa649dba39e3efc55986cf02763afc4334915922a074c4b7c0a701260bd46c0491585fa245422b80910a1e598248ac2fd08ae473c48a8abf1582473c26394a72b0a2ae248ac2fd01261aec0e98fbf098e14946c08c5122121ccc4b74795a38e1374b3042fd83a60bf44ed879503a6473c48a8a188f2b276c4718b9d239e2e9455f879515852e968e78ba52519311e068947e974b1cacb55927e973b5a0492e49db83a60bf479481d305fa473c4ed84d325a2074c17e8fbf06923d4c0498d8107c60284839807f2f29286605380930c7635fc50c860b0c1a2d6a50ccb7f0c1e2d5a48ac1d311c63ca23c2cab706722ad235dc1d305e903d606480f50d7624543c28af105a61ab459b82630616409212bc4d90d9e095c50c8ebe8f0b473c5bd8911121e2bc406481d30202024c6c080a718a22bec13c947f0f092bee6d3901094070a2c76c491597fa22fe7f480c8901b074c17d46bb95e203245fd86bb117e473c5bd809324de09e4266880d11eb147c0e98c471dca34d4781874d1ca122fe35d91cf16f603240e98101012622fc48a480d8d66203491648bf8192473c5bd8bfb0d76074c578926f04f2133412b88bf020223d48c391e701d61b1c4b7c277234923d65fb8ba50886090a45fc1010c523d4c83981e30c491aee4b78af081eb03d409486bb26861e8a44bc60f1b351e8e0e9809328dd1aee91486bb1fd22bea35dd2292aea1b9413c812901c21aec0e980931c36) (ReplayFast.packedGroup 6 0x5f4834803500520ee40cf40b1806a009c7f390750162074c5d7803b0b12419a058cfe720ea34cc0be907501620e14350803520d23f9c33981f5128d0e1601a80270fb63f9a058c17d20d200d47f3802907723d4c058906f032a067e05e8d8107d23b0483040b19be63f9c83a8bdf0162009a0bec17d004e3f9c0cf8384867f48dc6f9419f806a05f42c4802700763f9c10f8fad03ea419a0bec03500520f8ca5b8d8107ba418401780271fce0ee489b87ab0f32026c6f980771d3502c60d79784806b3f9c0589069067e3f9c01a802707823f9c01a802720ea05f40e987e117be069c68f8df282fb41cc83a817d1fce41bc0138035005237cc5ef805120ea00ec1dc81a700e60da40cf40b19fce00d401380b1070b41d483f83851f0502c68398029004e00d40be838f1b0202c47f38bdf0076014c0d380728163009c7f380b11e510e3e1dc838f1fce0f0683f8f83043a3eb40f99182871f41bc7f3907517be00ec8398fe700a6069c0398369033e074c47d87e0833f1eec0cf903a82fb00d409a80270052160ca8f81b502fa085c1c78595072a17fc1f88331299a5d9c2b386c3099629321c7c17d006a009c0b481b50b0600ec0148c95192e0f0434f83f1299a0e442f085e5071e041c59c43c1804e00d40da803b072e37cc0288072872b0e5c435417d9fce00d4013951f03e63eb40da950524f500d67f3803520d205f419fc0bd1b0105f67a98fe7015600d4351907320d219e40f1817d067e084c4a3433f8bfe50548c1417d9fce41bc0ca90690cf2078c2bb8029077241d4bb887bb0b221f641b4836d0f4e1f4483088ef0b6640ec01890392a6639aa055cfe70156487201ad0731fce3d4c0f18029077200d46c0821b005a05f47c180ab20de19dc0ca8ded28121eac2f585ef0f3241d47d6809b00ea441a0bec02d1fce078c2bb802700520ee40be40ab9a46009a01ad0731fce3d4c0f18577004e00a41dc83df20c200d4055906f0cee0654477833f0f5a1e343cf85450c2e184c2d9850d0bda2762055cf53006a41cc7f381e30aee02ac7c1817d82fa23bc3d6878d2ee641d41c2cedd070902ae02981af241d009e0138cef1fce064c01483e31d0d009e6778fe71d0e41cc0138fe70156074c3f08cef032600a41ef925d20c215d4677802907720e5483781a12eb21f3cb539200872b54940d48bde81573f9c67780ab032702fc83440aba0e6009c6778fe700520ee41ef90610aea064c055906f0cee0684bac85b50f9d02ae7f39073015641d4a9281a91f06460c1c2c21d1f59064e01483df20c215d40138cef1fce0ee40f98fad0bde064c837867722761f3a0c9c02703e63eb40148fe719de02ac83a8fe7004e1ea46f940ab87be41842ba83b92ee61f6488982210f9e3e0c8cc906e804f33bc7f38029004e3a1c7f38f5303260ee41f183e920d241841b7922711e5009e6778fe71d0e00a41dc8fe720e63d4c2bb81e319de009c0c988ef0f5a1e3405590690cf2184c2f485ef28263eb2055c02907723f9c8398f530aee078c6778027032623bc3d6878d2ee641d40558df31fce4c5462b82bda4f63eb2055c02907723f9c8398f530aee078c013819311de1eb43c6977320ea1eac3e183df20c21f3c83785950156084c7288df28157199c34586130bd641d2014c0291d061a5c8ef869700523cec6c08f530156076c5d240ab857a02ac83483f7087624fa15ec0ab20d20af41b48f5300523a0c34b8f3b1b0200b47ef83f703a646743cb87a7070a418477d906f0ae24884a6b43858af60f0473242bd80523a0c34b8f3b1b020fdc2bc8fbf20c2262421f836d1eca267a055c69700521a547a98e250c763a0c1fb852b08ca0e348308f3b1b0202ac0ed80971f5a28842c2925f20ee234c7728475021639aa055ce251d060fdc295869700521a542328395070a118420e822b0c0e251c05586410cfd02ae31d9075057a106cbaa84e909f202ac31c42bda9ba0af47d64e259d060fdc295869700521a54232839503de3eb488a9075057a37ca34bcfe70d2e3a0c812803b005216247f38e2524e6056c82c90749c4b40940148fe707ee14ac0fa8e24a0cf056c82cc1a717bd40967f386971ea63f9c741802907ee14ac90f8d81204a0da41cb906f0ae24712812c3f71d0600a490f8fe721e61a1c83a8df3043e3a6e74d8fac9d0745947414f3b840e029a741ccef1fce3a0c743c0b91b013a0e7f3802907ee469434b48f587161e82014cdf322be00a2435c68b20cd00a67f380290d2f21ac83440298d2e33bc7f380291b0241cc1fb852b11ea086c2a390610162439c23248f58d2e33bc0148d8120e63f9c0f283f70a5624fc1e28f3b1be64184232845d1df6518a34bd059005300a483983f71d0e164e05381ff03a614ac677902520d244f46f980a703a607fc7a988db0f5a1e7c2bb81ed1f5a51b4751906120ea1a5c11184651f060da48b3920120dd00a674380290082164a43ccdf329c21e0a3d4c87924f51e0e47a8fe68b273a0c051402999de41cc7f38f5303c6064c46d87ad0f3e1eac3e183f70a56029c109807f014600fc0218e6b20c200a4834878320ea1ea483786772eb2164c7c18c571be51ea68108df28f0733bc0f1819311b61ea43c182211f06009c81d828901c6416c8a49018a4f708747c1521f9fce00dc90f852b03f63892939c687268d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ae8688e9f09a646bca538d01239e10a4675485f90be349eb30804e9a07280437d80ff2ccd34068e78b8117bf2d243258b6291b303fc162472989a6529c8d78e9f21a2473c4bb8981085225ea1e0d7052c820f04a998da28d0334045ef86810e6223648e787090a32134ca5391af1d3e43442928729157242e49378b01012203fc381961f08d643c42cf865f10960d9c7d185fc8e53434428c8e9f09a646bca53853b083a473c39887290852473c55a90b924de2bf45a280ff0e0628fc1aa90f09a031a0446c91cf0e12134c8d78e9f1a05336e07c86f109311ca65a4903d16c51a0674f82f70e5223648e7851909a6529c8d78e9f21a21a046808b668d031a0466d4d05ac8201849344cdba39e34045a6472991b22f7c8e787090a32134ca5391af1d3e43442928b4916c62dfc26285152d3a0ef407f870310aa0bdc27b8729149a4f3c7088747011e0b143038b391f620cdc23b809097bf236429580c119b6236486885191d3e134c8d794a7239e1c245ef8d0385e6013c08fc093023d2f7e8e78bdf1a03293438a4bdf97be2e1a675c497169d336e2698e9f235e473c4ee8b8091b3473c74f84d321a225dc8d78981294e2362662d1cf170532d68e78b6698af473c5bf4c1189a21c925efcb4d16ce1914be4439d8a1a0e725cacb0924122e125a9c431018d2c868fd8964913f473c44f4ae5a3f6125c8da8b00954310f42218b4090f3134c9cc411f824a047c2878878949b1c248a24a378e121c5446fc6b72d02024246cc68112f521e67d580908fb725244d088d913591e0e8de8b208eeb182451b45cd91be2b5a1cec51111a50dce05e8cb483eb02ec68141cf969610dc5ac41a19a1e02ec6ff41939a0202ec6e14035976e009e6f68879006a3f9c67780270d0e064a01acfe719de1f6c83781a10f06009c6f9877520ea19c401a906906e6087c7d6970903ea073c0e98f532872360201ac0270f0637cc3ba90751fce33bc3ed906f034202e46c080352fde173426b839c8eeb1dd419147db8f061f6c43cd0751be63f9c01390f51a651f6e7f380270646320c17f8c1116a63eb23c1cded1be63e0c7f38027043a43d47d647758be6168432e82ff26e10dc63ed837083eb07d4b8445cd87c611922c9d1cf16f9109e2138b9f1782107c5eb411d98a2047221fd5a113ad10e629487751b6909c606a82708783466c5264371a0c633ac1b8905c874710e45ca433f9a0a0cfc6e742218afa08821c7c1f50afa175c89f433f817a37ba12fc43f19b6358c05d8fe2844348bc2e641a99b264b720d2c5852f1502c612f8d2680bb18c457240278442009cb778df280b3079c6c0405383a60952013d073192e325411080270cce01640298fe70cee41bc0d4805c80b3009c3338fad239e41cc1108f5303ba014c7f382130cf219dc336804f20d241bc83a83231be6450417f97ec80a7009c839822100a606b483786690cea41d419f906880a708ac5ef80270cce0972013c221071e009c0d281a71fce33bc6f980591d0d009e1c780b120e63eb42f7802704423d4c0ee83a31fce084c2c98a950a12087c83a83c10382014c19192f505fe4acc55043c1804e3eb40bd907303ba17bc0d78cef078237cc04a80591b01164e11090731f5a17bc058838f1ea607741d18fe70f06164c6628df28b2706bc345819319dd0e8e0bd80270356093467783c1077246b21c7c38f1f5a21e4110405d8b060174a90419fa0e63eb40e981df033e36021c7cded01633eb48e78221071e02c40d281a71fce1f84677804f042e37cc3c18c57032502c61c790731f5a17bc8e782211ea607740278219042606b40d5824f20de33bc5ba80b10b250e3e110817d22ca3d5c7f3405f871e373a02ec59b18ea017c02e42bd800a0e8a110cf831c4a3f9c1108e25057a3f9a712cbb71bdb08ac16f4ced8d1633b26efc341220517362e687789b6b13fc04486629b3f1de4b7c922e9a47006c3314d1f8e625092676c5951ca1088611092111be533a601d95c0998b518c0594cb983a602825efc62510712e963c3951f0b1a1c7a5c5c4eb22652ce627593369443117434c48fba39e283a477d1cf16e9017602e8f2690d7160c3e047d188862e2a3e7c7cf0fa240dc0bf8f4c8fb71f6c82f837319d11f6e1b6836f19d91f463e7818d03063cfa3e7cf811e1206647bc47c38bfe4cf23d4c7a912651eee28c90ce8f3f00343cf47a982c625ca3cfc01b1aae028a3cbc10f021212da1c2c23d0709178e3619188887f178c21f4697aa4a055c0ad86d50e3d185e11a8239141d17b62ac97f4837314a40dc8ecb1e6e44b22f5c1d3258d17a63d7871e8bc702fc05c8d7c8b6b16542c185e2850736d46ef82831b3d0e3e1c78cc48b6706ec2d095a48b230394499456f808201241fa4057815e015c898456b894e13dc3bc4545a6aa0e2c971443f997202f467a43f780e613648cf405780ae02ba1e0c57729b2236a1a7c369069d0e3e05f8dee870b08e44c040ab8c26445c055407580ea198a0cfc041273637ca0bed4e11be502c62b583b91ebe1eac3d687c30f1a1f3c30990610cea0f7c83440ab80ee077c04d40358b2233bc1dc83e307d241a483097590cde15bc83887ce805300a49fd94d6805300b48a74027a2ca3f9c01480b1006a009c05581f5262a37ca055d1e51f5900a601a8baf1ea63f9c055906f032a) (ReplayFast.packedGroup 6 0x16e48dd89968b730c5c16883c7139e207c943827908f2258c35e83a5134a144426d91e1139111e61688401103e4a1c13c8317078e0e9426882ed08f2265c4268bc7139e26944a6860f0a22029c04b85b91b1e26c4753863a88f3100440f92fb09a2217a18bc86d08f20c5c04a85f705a214ac40f928704f20ce406084010e920b4223cc3170a56030418b82d10802207c94383a5215e11e417680a7122a5edc9048d350126294248ad661152121b618b940f103e11e418b85f7078e0b441d2852b171a2e4439580c12d560bb43da4749874a0bb442680a71b21123e943840105a20e94176884d1d4911e623c940f062d11e618b83c708020b441d28479103e4a1c8558279097a1d242478a9d15a23d3c98f8aa88e930c5c23c82d10802207c9438279097a0f1c1d282ed091e3d3c9048fe914a1123e8558bb5263e3d3c58f44798bee0f1c20082d1074a2e440948f4f24122c3a1e3c2d1091e100218bc5f708020b44268881f250e46a413c83c710da0c5c23c91d52412259a18bc3c70e920c5a436c3c705a2100440f928704f246a42fb847913290f1e20082d1103e43bc280928704f246a41d289a3078e255435e918c878f0e9420082d10e92207c877850123520bb41e3474985a2100440f928704f217dc1d2874910da11e623c88978d6646ea436c3a508020b442fb881f250e09e43a4886d0e5642ac23390ef0a0260344c5486da15646a43bac99514d626ba3a4d0ab131226647a784bd263e25a218bc2d10802207c9438279235217dc1d282ed109a029c18b45f7903e17dc20092fb09a214ac42f80c08bef17dc39587490a22207c3ba82d1250e09e42338a7509b660344d5485fb0160a8438f8721072e4d3a3a4c5f709b6100416883a5133e55d40948279073a4bec53a841d133219143a4918d127e1af417689548bef136c20082d1074a17dc40f92fb235229d420e89c7135e1914a0c481f82520b422fbd2291345136e70c8400878f1cbc1e343178c76183418b89950bee24f21e3c9a30c1a1d12168c40105a20f1ca0791cf074a227c55990af11a6136c7f98ab689b7473c20fc2f31a4d0f1e16891cf078e0e9491143c785a214ac06082d1078e0e9492443c78802134437d87250e420a5415080ff2c820b140d789168707146c2928c9b1b163fc40f281d72102361c7d9430f874e107c1e343058c76183477f42d1880221b4abd873d0bce0e9442f84db130e207c4e4824b156626ec1c18975060a5e3c4b182f324ee0c3c0538a9122a20b4404b89351b06176c5e3438389b6207c4368401156626ec4c3957b0bce13449568a010df64a5407f85a70d820e0c4cb97cd00c23df408b438392c603fc37d92ad09a2149465d83830b860e4c49a8cd105ae44ac61044db912e1fec200886d0bce2acc4be8afb1642280448a86b309b52bee5518b20912f217c200886d0bce225c7198a01122a1acc36791b5132246ec4da4915aaf614949568a010df603fc1c5839707261d4c8708f75194a32b41e28c1a912f1004436873d0bce0e9455182f3014e2a4404b83051b1521b642f85e710da273c9f789c890db217c2f3892b239e1dd44c0485f8bce10041d291cf10be114470c92e312ee25f421b8339210a213642692cd0e3d217e4bd84252de2116453589768fb710dc212898a8bef025c44b45e7874a2bea2dcc41f21b9100642f95750bce503c42f85e70b72100429580c1074a0bb453f9829279d179e2dc873d0802217c09482790bce257c37285f68bcf04a42698543074a0bb405389493052179c22887da8bcf1cf45af45b98802217c1d285b92452503c5e745b9a452272a200c52b10da03041d2885f05da029c4368279122a1adc09492290b72025420087b506d2179a2dcc0a702524c0c2dc8a8290db217c9148b010dca09e4436891496030e9442f97630a0209e448a8b010d6e48a48c68b6696031adc8c689a4922b217c48a852b018204a41d282ed1601245642f812904f248a448a86e52861245691483a513460bb40538a91012e04a49148b5f268a59c448a4b6790be0e9417689cf014e253435b8401874a025c2004b5f8c7618346cd4b01814e16e4548485f874a217c8e7898315cb503c5ac485f874a473c4ee8b5d281e261a394c10b23e11a06469926f156d136e8dd89768803183c6ce8d9b2b9e45ca1e0c0b521850e9642f91cf0d02134ca538e9f08022d941e092bd0a321ca48e78e9f09a6529c20090d116861a045b2885f05ee2d9cc0385150e5a4f3c5af87c9011e119c25e86b309c611dc1d287468783473c74f84d3294e100442f868116ca1bdc45190d11686146457280030a7610749568a0101fe15fc11e95af2cea03140308063038a023c08b8a09009e0a848b185c500aa0bdc35890bb07811006572842910be2c0428c84d30a76107457287291d3e100495e8729239e434474f885f16025e6c5a6440189a603fc32487e900c2045c20080db09b6048a580cae5239e1a0474f90d108522d2a572c85f239e1a0426994a70006146429d841d235e3a7c8688b7d11662d245b18ae50e6e1ce402a979f300e169c9ac8b6d17e2283a572d1cf16fa2d245b186f710a9217e39491cf0d02134ca5391af1d3e43446808ceb16d22d945a188a315ca2acc5af850f1a662c04955885f157134ce8e78a012a821accaa68ab895cb2da417b8d0315c9)) (q (ReplayFast.packedGroup 6 0x1bc57f830119b6138c1fd8df483530abc91481a910190abe0d486ba828f04a40a341a9806259ac0188fe9035108b60e982f883530e940d482ef11ba0a441168bce85230b449ed800309a2321a116c1a9074a0bbc16893db176a04a49a287b317225a7458f41a985a24f6c00191cf074a227c5ad8b512f421cc495f8b5907822d0426288d306ae119c0d486db0d92407cb0f8cdb15fd06a61d291cf05a24f6c001889f0e62146c0e98759241a188c7cc8d93035245d476a9621290e0a4454c81c50b663e541168a0682cb234c35b85cc82ab389c97840e38a9a4faa018c2d102aa0594071834b0062015497783a506260abc26886f707764d844cd831b06324a1c97d92c10f921c9413c92370dd251e48d391510abe197c53a832b06be0c541c183770c1208f46ec4377ace20dda1c1c99104c60ce46f1437784c608f47e2431592ba258418a895286bf25544cf8263047a372a195c97312d20ef44b383158c120ce46fe431385a205540b280e3069600c402a92ef055e134437b83bb26c20c6c97d868b0e490abe4e58293a91a5eba071c3a505a200c402a81650526055439e8a9101c60c4c15783150656260a18ac2af0656257c7ac89c486270e94168803100aa059414981550e7a2a4407187f1083a149428d848d062a0d7c4c187fb12ca134437b896b14020c4c360824512f50d7e1d282d100620594149815500aa1cf454880e3062a1fc4292851b091a0d7c26886f707764d844b58301070a48dc8359705255a2804360824508be5f141c9825d183d0d7e20e80550a4a25c4381961f0c820c4c26980ff135a1024b7684b702c2334218ac5250a36015424687f1100625544bc899f12d22684125870309a225ac50083150d820b5c1228f971251038e95f80e306be0ddc535899286ef146c315875926c255ec80e868f0032002c09a8139014608521afd3db0006200cbd089a0852700c417b416582aa0594149834b8e7a0bc4548429380620b4402a816525de0e9417d834b06be42e41d282d100620154977829312ba4fbc4b0435f85261c244b9894f077a1ae4ba38609124a093411e90052ba240221a5c3a500620b440b2805525de0a4c9ed834b217225844ab85110e5a0e9c271846723450d2e02a93db01664bbc3848973129e1ae4aba86e51c190a4e4aa90b912d1059601882f70a361c241688055074a05948e789791302254421e87f121722594381961f246e0c4c4bd963508122cf44bb85ab185236bc29c93f082cb1c2402a93db257e05944bd89770b72083e381885482cb05943f892bf27b6083c059830125e21a3c11c8dd0841f1f6c38190c100aa0c4c4ab4165a57e4f6c02a89551332262485c88550e0625a20aac1d30062055491482fa82ab074c01882f481c74f6c00189ad100e5e82018c2d1006254bc1d280e302aa0bb4018830482ab038c1e391cf14d1051e16890ef2f3e4bec275868b26c1038e16893db2cc600c601882f30e7a2a4417783a5014e038c0a3825b06020e0a0a3c2d105de0bcc39e8a910e62146c2cb838504b6100416887312c3e165c39e8a91074a4d1c2c48d3881c700c417983a5014e0bbc3f8873d15220b449ed80e3060202cc9788d07290e1a3c3438faf1ba1038e17982d10e621c0c2cb848f2c3d00c60948155041e0f1c13d82d1074a134c0b286f72f3e462c1a5899b23e64b0435986c5052a0a7c15082f903a60a4c01893610ef61f04180906b177a5902018c73906be182474090311ece422401880e30af6051a1afc5a7102620544da899126b25f34031892e852726548dd89b882cb134c0aa82d1074a0a4c1af851701e22754394816522c21ef4365964100162984180947286bf24ac0aa83c7239e25dc4c1967312f90a4e1078155074a117c87f96f082ab04a4267820f078e0b441d2852502aa1bdcbcf918b2f8a266c2e791f3053e0a841b58293070a097463a835f2c6a436c1ad844d09ce566c3cb8c2286bf02cc6ec8dcd1b7636cc304817f125d0a4e16886f723e60a54bcf881b103a1e2463a830120d60b120aac4cf041e0b441d28525052658d486d95e706b6113432b84e709d2145cacd976b2d5a308c452960100e21e5c042825d1e2a48bcb148155070a0e943068fec8527083c1e391cf130256744bd420f85a24f6c00183c709b6083c268979f2316321c2eb87ff1016201c3f6806306ed083e09482d127b602cc26d83c70eea0d7c07f82d10e06134c1e38525041e30b46f58e11058a0a547d882931c1a1adc385870d134e34144c645b9930625944bb969d12f5136e16893db016604a417c806f06bf0c046fd420fa5f226b2037d22b09da13ac2738459099e0b449ed80030a4a1c0c07f961f27e209acac6864d00de0d7c26d85b914ce083c10186a28b7307ac0fc86a289b756342ec96c904da2f9a037c0ff01da01bc08b448f8e7a0bcc54882d10e62146cafc868f080310043ac44799d42087476143c1898e1b741e04401853e04f21e3c3a50bce0bb417789a32f6224fa18bc8c3118a446c5c642d18a560f1c06083c7103e0b44943827908020c5c19c8369012a123a18bc2d105da0e941e3881f250e42bc18b9661150510061e3852b0182207c16882ed0f6a1004a0783c68803100440f92fb083a0f1c18b83a51726136c1218bcc878f0b4440f928704f20c5c1e389cf08f2258c35e83a5134a) (q (ReplayFast.packedGroup 6 0x4ad44b242379eaa08968598b7283534ad44a4414382860ef492a92b712e1050e0728143035247ec92a8c0083530bb48fd872d02ce4fbcaf182251505059e95b89cc828703948fd9255170904c636a92fe81cb473c01880e505da04c48fa814305421acc0d4816705821f7c407946b1211059e01891f50d6606a4711955f02ce00c4bd88909121a2fd43c48231038a0c6c54441a98b461c544a24167863e5f6c12c414381ca04c40a0cf55025b42cc13c40e585a200c4072812d16ee22bc45887de825b0394018812d09b25c2c37b91f323960a844d9800b001a1f7a096c2d11706260c28381252406036c39692190e2a14cc859874509721acc5b783c323d62d62072c03102820394168812d16ed05060a180e5025b1c0c01883131a81039601880e516f225fc1688b770dee04b417c8031160a13645068b7502ce0a7c0fe872302c608dc18095211edd03960a1803102563cf40728b7f088a0502072c12d006204ac072830104ba3aec11b861682870b445c18b7d1306480c859871501b62dbc35984cd23d64fbc5ac4141a6da2dc2096c301035205ec168803104f60be409581d302923cf47688e8f05c21ee43d28141025a050c6948ee706a63ba20d4c2d103522e0c027814902ce260a189c2a123e5075618d831903a90b468e780310e1204c41688b7900621cb44bf8515279e048c04a80db16aa276438a90e316d50b468e787090262495490d8984855f473c5bc42218c3a088214ed1cf12fd06a60e982f902630bb409885a303522524176803124aa2512112d23300df1acc35b806e835300c417681a9152e5c7c53f8107a166041c38a41a9a4360bb401881818e2a1acc35b827913aa14746ad416581e22a1c13c4131af6204c44e5803115562fe2098d7b111ee04c40b28973038a08bc11282e30f520ac412987c482cb5a8432096a2826323dcbd889c7006220a44e0411f81b603c49ff8278820f1acc037c7b104f100c6168811f026213440188101232d00c608f82d102621bdc268806f00620e94292816500aa0eec977936106360c6494390ef25f61f2439292c104f2139c20e94790b4e469c374855f0cbe113420487c1096e041c088806102d206041bd87cd106e2b2a0c0c18103522f2a121c23d19b906a60c08ad5229a0c5a0c0c5fb2b5e2b1a083c0fb25de041c14e81b882cb04c41d284d100de0b4408f928505425d8c094977d301613ac22f9361081a36c20a3d1bd162904c6168811f074a1494098851b0e620bc40809251069614fc250849b293a6062098c1470262047c09482d10f660e940b28ad7179e46f458e41658262047c09480312aea09e41d286e502ca49bc56c416582ca3c0a098c11f0252134c2a180312aea09e403783a505da18ec0538131089a16dc0c081a9278a1ed20d4c96f0132406c695860f06722e9a0c0c11f05da00c41d2818114fe60a49e78bce8303047c176806f00620e940d481812f622f2a0d4ca3715210606168811f2ec613ac1d2803105da029c037863b0252060418c82590ef61df49a7948703623282098c3a50062047c176806f0252134c2a1841d0352503c09841a98062503c08f812905da01bc1d284d30a86117c1b487b5006255d413c81a917961adca3541a9823e04a4176806f074a134c2a1845f06d21ed4018976309d60b440c083190ef64d3c9bf8397054260720c0c093014e514a098cbc9048629fa08fc13103520b4478f811f074a00c4a078180826300c4a0783a505a200c4037811f00aa06a40988313055e473c5ac90b915fd0c4e23584d3264a10748e787032c3e4fc41aa840908be0df4a9a80db249e28fc5a842af8062047c1d291cf0efd04c6189813085232afcb128ac08353047c17b4181a39e49d455b411f823e01bc01882d1074a04c4bcf87c9053e0a84a0787c90d8a4b0437b84d3239e2d5c450889f03022d0455081a914c225642e28a071432482a0d4cb4108be2d4429d84eb10a906064508b570dee5f142e1836b140e28644eb89590cae097463a8b5101662d4c6dd81811b6504c68e78ae4823f01bc0188709023e024494f806f00621c2408f80910a2e275435981310e2a1f3462b413180de00c4384811f0122145c1d289d50d66473c38a8b5a823f00c4384806f02621cf4179811f152104c60988147a81e00c2098c031239e0e945438b5a80df00c41d281a900de04c41a581472aea04a413c93450522503c56b8bcf229a2e3a148c13102524d14018957504f20b44037805525de4f6c1d2940f097e49bc5688aa911aa2b1a0a3c147026300c4a07813100de0b449ed8003239e0e9444f8290826301bc1688031074a503c02a93db239e2d44157813116822154b4e870315fd0c4ea0782afa39e1a02148cb592f420bda037c06f028e06a403782ed00620e94148940f14fd0a4603791a3035201bc1768a9100621adc38a8a9080df06a416893db239e0e9402782f300de462c148889f1176228c24a88a880df0e9401891cf15ca00c4a0782d109a6473c9ed83a516a201bc46992870a2e03c409887291682590426288d515fd01be01891cf074a0b449ed8b510352013c1798b5b09a6149425f86b72516036c0378b4111aa10ac57f870301fe5904682885500c2169c2d884f7018e281c70890c680df12fc2338031239e0e9416893db16a206a402782f316b61cb443984590166) (ReplayFast.packedGroup 6 0xd9a1c1c3830f72041c8c5805526c2190437b80f708420b049c287c12396233c46e4421870603dc284940f240e2f2a1c1c1070f72132cbfe8714828f458c88587bd022d041e07b8107256a5c7c5e9410781ee1ee495a971f028e3d540834147ae3e4ad40a393bf13c62e4a0a3d71f256a4adc5e641078f062b6a07bc10701ee051c210857b00aa4bbc1c18af724da130c56797432d3e10bc56f43838f72142409180db230e169485c83828af7051c07b92b524363012210c7b9028e03dc28484212476461a1c1d26d162d0a7e744827f1d15051e3dc84cb01ee14ac95a829f028e247c48e85bd070649b45d6429f8f72369c07b81070a3a1424295829f0a52015459183bb2abe4d8424696e50d5a15ec3c0812301b60e942fd831b02d200d23c0c87d28c10a7e95a829e81ef1e0464581070f723ce492b84c3098203dc2b98baa8f031ee48fb8eef0e29041e08387b901e2461c75b921b0b4b49b45d44421a4362ffc4308ba886cf14a421082ff0e064fc44f59641235616943c083668f831b4c8fa434985fe0eea0a3d18b00aa3ccc977834923ea557cb8595c10d1a2c4a07bc1471599032e07b80ca86d70524126836b14891efe26c93bf0df6280407f8a79022e245c162910b0f7b004443f47a5889e1e923dcca7b04f11edeae786e12202569a3d7c7af063a5c323d7c0ff0df637e416387af0f63458c50047af81fe245c9ab47a985fe27ba3d2d1cb0baa1f8a3cec13b026a0d7a3bfd5f319d204423bec28b1c1d053e038953681db03b40a74775af8a2ca499c42e18f6e0b8230dc0f108410e0e22a851d0682479c1c186c30c351d8e07886d710a63adc3d082ac8e93590cb3e8b48854f04ec09a82a68e8b288c10d473f803a0cc4a6880f28e53527c766470d85f63b9237eced91d9a0ac475046e98cd23fe2372c55913e6179a36ed47b1d2a52da06ec6530c9e3c62065c0dd01951b6e8e7924f11411af63d090f686070c0c82d46bb8e624d8c3ae91db0e3d1ac61368a8c8d2f5444a90869a8d1740e481d414f829e0ab2311c6b30c451a0635980db0c4709841544617899a1ca208ec07d0239183602086968bd317142f44383866a0e0a2fbc03120dd0dee6ab837a86af0d5c8e440d389e6034a179c1e505e5179e03794b08bc701bcac145cf80de1d8a213c03120750e8e1d184268b9b01bc06045458a8a1e822e1c06f2bdd16e60188adc8b6f01bcada459780625752172d29f05c915ee37a85e28a7301bc47044db80de09da25dc06f278d12e60379224855301bc15442ad80de0ab2153c06f054d0a9603782a485f701bc17d42f580de0bd217bc06f05ed128e1f48fd289431ccc358449580de3caa247c06f1ee9122603797c088f700c4b90442180de568220fc06f192d10364118253009d10260378a288803074c67843a984f60ea21fdc27b1d8d0f1e1158ed28787145c53143c1a342279a1d2c27b0e7d0e4e037888087070d247cd437b86923e7a1bbc50508410d7e037847a86af355c3ce435388e2212a14ac2951435034e23880d2862b12b48ad42f39a2634da177c3b9155d0bb61e287be85a309ec41642af80623f9a14ec7af149d05568c9960a82873b94037c06f05de00c40a1829d0286473c03782ef00624a7c5b5850f083d050e8e782af00de050c94f897d09760bbc3fd81550dfa568c4bc415580de0bbc179804f028608bc157898713ba260c583937d02aa1bec12a8979014e0c0c04b8d64855f01bc0a1929f12fa140c25d82ef292e26020b3c0ff2b1905560378d570c52148494f82f309b21b4493b8bbf24ca17542e4800b29760d4459c414380de4a7c85988ea81cb1cc40aa406f8062059c03782af00de00c4072816702862ff20b3d1cf01ca059c0378b8705da168c55589ce82cf473c03782d100de050e17688ff0b4505064ee89ca80df473c037803101ca05045bd89c305da3fa454d406f80de05040a18031167d01be1768143028200c40b38945152e4f3c04a91cd00de29f20b3c143028200c44ee8fe9137d050e0728143060e059c01881412412089211bd1cf116108968e78b0482870bb40a18225028200c4bd88e52844b08942014141a39e05040728237062a1cb41a984cd01e25c7c9198f4916b90d4e5c2848916e50c568e782370282039418a8b731d6e5c7c5ae431581ca050411b8d8d130d08de8e78141191608dc0a08c8b1642530c5f7897c846f4c0c4c1414185f2039417694fb2e3e08dc0a08aa485f3074c18a82f882e705cc771434b839232821a3c1d31d7a4474404432ba94627dc74889f0862b128c18a431783a60c4c3e389f71d8a528a18ac315063208bc1a3431590720c9a189cd391a8e397a132cd5d03ce3c820a1c031028609945fa80e517710996072803102860c4c132872d01ca00c40a1831317ee0bb454d96ab138509968e78b7a81970994065431382860c5418b8031239e0c4a18bc143062a00c407291cf2412340c5824315a572050c01882ed152a3fa44de4313a6062dda168d2b513090a868e78b868287050c07282a102864ae495a89c68543273c14fd2b71805089618d816794020a546fc4143a9f6059c0a180e513920894a6190b317d508960728167243630020b3d1cf0286059ca618225298604b2112c0e50449059e072925502cd08de541806f23b9050e8e781430282050c072823723f6)))) (q (q (ReplayFast.packedGroup 6 0x594063824d0a52274c149806f0292202cb8582c1029e14344c7896d137e5a744d4943d0caa26742b5967304f203c426685e30022002407d944708120884796450d8a0e49549028992829f17640a7429382ca274c063970b0fda49541494407901a25b20b2c165080e26f496789c2880f141c49192b313910f0692a89bc872f141c2619496864311143f44165818e059417f81710e0644841269191064226f44df823d1ba2101caf6839700de05249fb439792b6442c35c8fee8643059417f80c702e20c841cb89c528022572190c2ff232203fc0b8824d00de09a435882790f6e0c844514397888a14d44514321aad2036c2e1417198ee0eea0b2c17102ca031c37b97c52abe388c2d385c50642204440789bd131e256411e8443237d0c86a6496af088a26420b2c0c7049a228c92a89bd0fda05240b280f10b860dac4c788a72bb5059613c850d02c905f607883c082cb052412682790dca1adcad287a50725031e063812902ca05f44998367145d05f606381290a960c840be89d30b224efc41b806f072e009a2c8c54b064205f44e9816506ce16e4516454b818e04a40b2832102fa274c1bc417d818e04a42a5816502fa0d9c51592cf146105f619089eb0ae65a84037817c8a970594497892312590e5e46e8df28643031c09481650b210626037831b07750596063877f00620c6c0378321077620dc18f84d902ca16f4192817304161a5c0c4432589b203fc6fc8a01277e051a0b2c165100e26f20b2c4d90776059407f8df914022c9c95689e10d5609dcaf581470012045c8c3815d072e1f8cb964321818e1dfc18d806f064220dc0378031118a235446789608643031c3bf803100de0c7c18d832113a60c92190c321106e23143ff88c303090c862b9944f06420d9c2a582491059152e7f08fd110fe522a192c54b03110c862b983210fda0c943f847a98df21354b6b47a581b633ea3bfcf43018d05fe0bf8cd48bc320844e784911362532492a89970f4a23120b2c1650e5e4acc28391c712e505960b289ce87ef3d8c828819719ed0c9641489c686431f0492a888082a700c4192411f8b9a0c82063c11f018e20e445281530f52474406d837906ce47dc5174379a9fa24b20a9c0c7023e2b840378826818f047c06391b9018e00c408f8325061643bc018832909b208ac97d841d09d64d0c2cb92c1250a557c9b0899b234e178453a980b21d657cc10c808f0189031e063811f02a61ea41b380c1046a0de2063c11f02a64b1403087a908060fdc0c282350a0e4acc4e48445018d0fde4de92b913850de661787af1876474496280390df603fc26c8bbb17ce0fdc80982970f2106164e78267138d054e0a98ee506ce1734772806f023e136494289ef2abe1dfc18c818482a7054c4e08973046a0de40378961059a5eb21bcc11f2baa271c22282d126da258479e827882a7054c0b8825106160c9a0b8c7f30f65054e08f84d9250a27bc0b8815300de0c643bf8ee282a7047c26c8171250a0b44750885f1b620de409a81532be602cc2059623273d1fce39592cf238e0ef23d9c9c302cb248c4e4411f823e20e40b2893106ce28b401885971d7208f45194165823e20e43f9832705fe16e429585972af221b40b28a3b257228d22dcc86d06ce28bc9818a30823f1fcc3d9859709a655e406d811f0b720bfc43c91f7180a2ffc4049657092e2f7243cc9cd2572271208fc7f30f6621e403085970b720bfc4758279023e2a1c470411f8b720bfcabc811f139e21f44e3411fa606047a475d2870f65047e018811f1606258a470c9dd18061f345e995af2cd921f65458643087a59a44ca47b38fe603fc43e87b305fe23141b38bf917f6145411a8123259e036c5f98111022a094426b8da511bb5ddcb0048c5937e272ca7d89cc8f6721f43f988c506ce1ecc2e68324918b1fcc4df89cb0a0e1ecc95989cc90fb1fcc43e88c506ce0bfc2e68ee4918b0bfc46e82ff118921f6470887d06ce23aa47bc9dd17f923ae2e68eda91c321f446288dd93ba273a46ac8c312b6233e16d90429187141c46148c5a4aa4c0c4e148c3a8024acc4b1487d8f661fca0b2c16501811fce43e8839114a16463f983670b21229601883289147272c4df88819246271243ec83910f921fe16d960490fb08d4761486d92664c0c49a48619bd637040bf8db890bf3a8474b817f1db121368c2941a9097188485d91fd2df920de1b380c0905b402c575481f8f720302409d2b5018120368fd89c28beb0bc4315880b203a5d2a114cf450e6214a4178846b0a3e133457c95b90bea08a2405c019001604d409c95df014618b4109480997fe1f345e7480784923fc23ffc9bf1382256c35c817b137a09242d690092bae40023f8d48d138a09247e847ed92da256c85c89be8fc710ec222899e8d7b011c35e47db8f9a2fca3e2c4cf18451f063c089be8f075c544d64781856a25b236bc40b1b5115ee07884cd0dae1d8c1549353096a4572154c2ad0af60aa22d2d207180115ee14b97f8884329449048a8286cf486c07bc2e7070603dcb8f8bce85cf0b9c1c180f724aa0d9c21091bd2e3e2c72210d71f15ad0d9e90d8c8b0ae65c7c5e842e786ce01bc3968b9b05cd0d9e1c180f72e3e322c3dc826924362f42134c0f1099a590407f846b0a521afc38182ff13d646ac358918102ea432c13482ad0dbe) (ReplayFast.packedGroup 6 0x5564ee8009002248fc06f921b05e2244448780c102aa18acadb911104d605ac518823505bd05560048011247e0bc45fb823d05bd037e0048011247e0bc406f80cb137e205c07cc4912e3e26b41ab89a081bf2e7400482f10986037c128862b10161d6c35980f90dde1c3c2d3869b0c821db207cc4912b4626c41ab89a481bf277441489c8819726fc4e689c52e3e08f4323844513421e0c29080c52992023c98989928023059400492290022032c59989dd166d032e0088165001248a406f82430195037e0aa801102ca002491480f9253e0c2c92280de81f31bc40aa801102ca0024914827924de0c2c06f95b718ee0ad40e392d31461037e4098af0819706bc5f9401182aa059413380092452210c3988f45063a032c13c80111666224458c87cd012a0ef4315926f2e962ab444c84bb0d9227f480f82350d3e107406240cb8012210c18e8f450e6214a41788228802303e40aa816504ce00249148843063a3d1439882f104f242bc008862b2c2e202c160974b09ce13a435980df17863dcc8dd8aed174222646f28549019628b206fc4670a521bc425f84990e1e11dc41283550b4e0cdc06d94b30d3650cc3bb8796802305540b2800924523d1400887db178500461338279001248a4421831d1e8a0bc4937801102fa2f0415a8095249e28ac06d836b08ca037c776907c82fb12fcb4c87cd142e08f40a48ddd27ee10ccb05401195d61f34008415582ca002491489bf001248a44b6880d001248a44b68781125a09343988f452cca267444c8149137a08f421e81551bb90596004922902fa0594121c30b2b6d05f6133800905e214a442187311e8a0c740be87b9045311ac28f929f099a39b405a875f111608a457c86212bbe48bc2b3805d234e101a0bed0b32e3e09e44d0880510060cb4121416582ca0ef40e1921b0a124acc2d24165a56e05f40b2897082fb20a40be426795260022130c9c504ce2732121c4c324321f8c29a41c7a3f62fda0e1c9c9137a4f644e241af82fa4adc9d88bfa82fb4ec44e64165905225b20b0c9df01bd054eb56840b1155053e15d8bba82630bfc0a9411f8d660aaa06fc7d1173e10dc5e040cb81665baa063cddd199a02e468840b79efe335c0cb8f0e80f346ec5d0401196322b4c65b88d28013031c126811f002200240a780c7035e052405b824d06ce1bec0378b231c424de45fe8ba317ea110c11e8647018a089c04781c322d500460048709029e031c0d7814904f602dc126817b061a388426c876304f21ee4233850f023e2cd45d18907121612f409881b901f2032c06f835f04c200445fe872f0de62cac27182eb05660d6403c82e08023243448486f723ea47bc42a895913ae195c5ed400982ca00240a780c7035e02dc1b38bf918ee0bfc47b4009829e031c0d78149185e02dc126956306ce24244868bf9166a1bc407c817d08d6133407885c3054a178c36f86cb04c2004400480fb056e4d4c0b08ba31e5a131426f85992c1a2f6c2b390b70c9e396420495ed274d05f63788149049a09e428784bf06be098415b81611e5a56540858392829f031c126811f016e27040a781af018e05241268e210ec6265413c844126d9053e05b80c71396053c0be824d01fe04a4bf183270b2e265417f89c70c86273a0bec14f018e06bc0a4806f049a04a40be85972cde1b94121926b038d053e05b89c10a1a053c05b89d30281053e05b89cb1382130c40e881b035e031c12695192b46268c240814f287a2654a3a89ae890314344e041af82ca06bc05b80c70a9612041b389cf04ce271c0a084d914f105060a089ce8a9715cc0d7450d86ce271c41489ca835f02dc0d7850d06ce2bbc59a92ab17f9143628681af016e031c1268973139e270439786f3103a206c13389c726f2175c62093c0835f02dc063824d00aa1434b8593610d5a152c1b38bf515de2cd40d78263047a062475a454b938e25cc4e08961088a098c11e8dcb246e3f1a286c0b70a1a0d9c99a8aee8a1b25cc4e590b912c1120606089c0865315642e286f92f750ac650181d082fb131c018812902f9090e0638149049a1024ae395bd0bcd02de0b280b6823f00c408f41c7ab4a1774b0c95cc83731714b6e4171911e1c92033c067143d036607580d882cb00c4afe80c6823f04a419440b782ca143405b80c71646071c41b40b7818e02dc0e38164816f05941b3850d018e093408f85d70bd256942eb824d2e164de40d786ed04161a6c3208171237a2bc439680b682e31d9c59b411f82ca0d9c28680c7049a06bc0dc811f02e20c2c9ef8135029608242f4805523ea557c9b081690222432407e80fb01e61204246801f0fce020c65e41b986ce06240604171818e14341268e2102ca0d9c26c811f06161ab402a86f723ea388cb8c81b900c205c41de95af162105c628a812301b605c48de8aea82e3090cad78ac8823f09340b8811e835f0304aaf83292076009c35681af021606d480c8f830bf60ac4556450d82ca14340e380c68a1b059441b857302ca0d9c28a850d099a1644938854a8b2314548de92411665152e38a8ad30d6648ec8f5450d84f2143457693f50e291436abb9014880f16842cf8797037d088692988c482cb08840b280c70a1a175c2a592ad080d152e28680c702ca4ce4359824d0bae3a1411091c10bc114361108c9d04420a4e92a88c48443)) (q (ReplayFast.packedGroup 6 0x4e7a11fd229037a133407f8705030a0b1cb5a95ad044f04040134221863a57ac9cf41bd81161c142ac80ff253e05b459682c5037a0c74af5923c837b03fc94f85590e0a05b416281bd2bd63a720dec08b0e0a03fc0b682c50ab24a7c87881bd036257ac9ad41bd8a9a133423580ff06c20884045824f044e1c14878859f0a4a16640b682c5165a15742ad85590aae4a7c28f81bd047e09dc00b830703a21cc46cf423f88be185c31f4227899a18cc22f932484431c1407f816d058a133423583610ab24a7c17a82212ea609da110c08b04b6170438280ff02da0b1494f92cb02f613340c2851f0442121c8b0939d044e13c48e44227899a11ac25b859f0a3e1334243825b05ca1a641ef8a57239e1032110c08b04b605b417285c1037a042c6d8421fae72401c850867b2131022e045870501fe133494f851f08d6087c8c085a102da166c03c8c4d04421c8c6488cb318be32a41458f8484431d4c34d8a1c843f022c38280ff058e156494f82c52bd648f418d80d780623a72045c7050ab2155c0c280ff099a4a7c235808b05ca035c1628c972536166425b90d906ca1f2c2ae855b099a147c23593ed065e128cc1284870e9603ac90a40d7992e4602045c08b0a3e035c278875e81af022c2ab941508d6133407f87052302156494f851f00f22cb4162821f2bd603fc23584cd0e0a12dc1b2929b001215742ad81850a3e121c8b083d72f12035c27f8731060d087e26680ff08d6460438282c5011615642ab929f042e07ee96481d083f307e47fa8ffd0cd63ffa0fcc1f90cea19bc80141f98dd23fda0ead08d0ce619e484e41a98ce219ec849408b899a11ac07f8361030a4a7c28f862b0c66022c03c8ef702da06a494d859922c25b1422f8770835331ec634821d18c9022e319818501fe133428f846b011607ec0ea9825035258aa0eac08b0c6618ac0c280ff099a147c235874b03aa42c494d90a922c107560fd8c7b18d253bc10f8cae811718cc108808b0c6603fc266851f08d648b4c1286bd03534a6c278875c8117061428f874b192e133423580ff06c2022c382855d0ab64a6c25b84ff22c20d94044924a830b147c07f8220828f13c428f875e82830d1c69281f91d7904fe004831911d2075207cc00918b503d63be8e148197032c555813e819704fc07a923f01960714117822709225c7ca64864113622694b5289968197277407a923f0a5603e413080ca81f304fc0e280f90012094c11f957f290e1f1c61e869b062e547c063413f8012051c00480f5247e1ee4b7992bb01ea1ee4b798009247e27740c240f981ea48fc09f8141052603e40d484c30a620024280850304f20b946f686dc852703d4130d6f3025903e640b80f904c106a60048141028f03d491f894d2566140c4a196f3028d06160d48aa482831ee426680f5253e002428f89db01fe04fc91f852b028206144fc8efd0db9099e18e9768830b1ee428f846b001214ac168831d0dba0bac4114141827e37b4191413f81ea48fc0a0806f0012040408d82d3001204fc4a6814793ba252209fc93702023b6474b813f04fa5ee449a414181ea1ee40808851247903d61b3814701ea061400482fb0a56050417f9365090105061b3814701ea05040c2c1470df62c8c9bc818481eb04b40a3836701ea051c13494c3028103d600485a312c224cc09f82fb01e909461458f02844313341334147825a051c15d822104a21cf429582a904a616dc14942a98442002407f84cd01e20c9408b82a90dbe5472192c22101e251a415642218e7a0d9c2b981470a0e1cf4295822086171a8c34d9237018d0bc60ef8f9485d7009c64b88f92fad0b8669f917b065d0afe330860485770aec1348572857709440a3873d0a5623141cb83c0856f3a5c77f81e71a6909367b490a703ce36720a3c251049a14aca6186fb099629e48c4800919c603fc2b993bf0e7a0c941bc81470f7e100c18e8cdf0567542c162426bae3e2a0a126c73d29860d241b3824c84cf03bcb2342518e7a0d9a126c24d17322722126c251049a1accb2f424d84a2182c37d85070e7a0024126852d132e45748f382590c76029caf289a484a30024967894c849b141c6ea424381fe313c15f4229843a3dfa0e3d29f0f7106be28e982482d71be43c741538a3e5852008c8210f722442004c01124520022008c01102d61bec00496f302a61364aa080ff140206bc9df93790f7e16f40a38d452add06be008800909b22784956970501fe0bc436b817d284a071c26c80ff2e0a4ab44f0817d14021b04aa082f10f5232ec85d81af0ebd071e232816120d106be27384d90df603fc27284b7255a3e445f393952bd60e1c870417d89ee13c42cc8a4082d7099c0b5831d00120bc482d416b82a60024178830b0645054e004801104ce0bc491f88430e623d149b186f7063a2c1c35691f31ea2388c2fa84a1234e05ac0be875102a6119423097c5048a348c4db4153a6c6054c39891a70dee2c1c54f824521d626dcbe290ff1c0105f639882f10ebe222c85d416b8032002c05195de82cb03ec7304011801248a4008415588863fea06fca4128a101e6266912928be5704c1240118012004491f82f101be05540b28bfb12060304397929f238609e45f9900d0ed60944315954317b219041ab86b30d3e2f0c227807882cb002413382f10a1258cc31280bd0249) (q (ReplayFast.packedGroup 6 0x22c208fc0030dae112c54f41079d560024117804e81ef0f8c96840ed8432295c02740c78e623ac2032d3550559013e07681070442473c02780c700ca216408f85cd018204c42d18515153608fc07b8a54826349dc09894cd004d04c619894b92021041e11091cf009e031c09887b9099611ac0328331020e1b3c28f818100de4a4cac094b91bee0a9c256912323f9060611091cf009e1ee40638131020e03b412b89f882631ee478f838280cb031c11091cf009e019408f87b929a20e0a08fc11f0442031c09885a32316061428787ee826301bc36886ba823f03b406391cf009e1bdc02a8a470ae60eec9b08a55290e098c64284d92abe1ab40b590191f42292417d818924a23ddc1d2821d1119019611091cf009e01943dc80c101da08848e7804f00ca1ee454d81850a1e394c07bc0c709b2088437d92930b4647dc06d97b90c4646da032c0c70af604c4032811f04d5019606394d10b46019415586b301ed047e06394d10b4604c48e7804f01965c7c8e0811f084103de06d90cd044103b601881a8818f088406380ed018206040638f1d01da031c8e7804f01ee291c85c8a96830303b406391cf009e1cf45488a97148e060491f90b914a9060607680c70263030411040f78ae62952076c221243608848e7804f01ee08848e7804f019629640638a4b0f720b94076903b020252541fd40ed8442473c02780cb2432130453b87b914b2031c52582e50a560b344118071149629648e7804f292a089c1fd40c78442473c02781bd018e2a5c3dc929f239e0d9c02740c7837a04c411091cf009e031c0e38a54818f06f411091cf009e071c749822100de06f48e7804f038e092c0c0818504aa168c25f86f101da031c539825b152a16ac387425b94e608848e7818502f61034b4b95fb014e4f1453e40c78442473c02781c7030205ec037807104b62a5420696970bb2031c053830a84b7135c8e7804f038e01bc13095b90a42096a130c185097e143c130833708ed0986398885910b601bc1308a852b3a29f4290861f0eba58dc8d3975684c30d6c1cd844704b71f3453e40ed837a08848e7804f04aa168c39881c7049606040c2850f00de1acc076875b0eba148453e969504b6031c3e68a94818f01c48e7804f02f6103407c8d670166031a12dc7310d661d742908a7d0eb6181c42c885b14e60ce4822830f0e162a1484393ab234e586430c921284ab06f40c092350309060611091cf009e071c94f81810b45071e0e383668497208c16a806f207508fe9048a9a837b01bc0d4d1cf037a3b92098c24b239e013c094822104962a448e7804f026208fc5488a87035108fe55291f7047e5ee2125c221239e013c0658a970496277454d884304d2168c543818484970bfc92c423f8d021c52110c221127a092ca648944844309544a484d504aa2524125894504425c7c859823f127e0614222834117da251a12ac24b128a095412d8939019604aa12dc25504962514261812b2b4624fc15a94c92d86495c411893d128e23242d14255849625146218255127227744a684c304425b0c66d894706aa4d34ad1893e84ab092c4a280cb14dd092e125825b129206f43da81a915220884b39825484b7092c0de82211f261344548873d1d4e0c1212acea9127d092e186822104aa25349ed825b128e092c157425584c225243b2830d006208e4149894704aa0c0a149d2cf1521098654894db035109560188a811e4508fe9b696af299214d4b8f81850b4624f44a496f7127d088611080b3239e013c0948db0844325042488944837b04a402741a9a3da061613c8a6e82df08ac0d481d482cf1c0c0b340b58e0603fcac680b482db473c5aa40e5957a0b6c50640b58d7e022c0728731247e147c23584cd27e21c0c29492dd02de17f432b80b506a63e9205ac7310e064b7435f846b099a4fc4045923f01ca05bc32b96f3016a05b40c291b512fe260c4bd84c3085a51da0c2c7310a3e1c0c96e86bf08d613349f8808b247e03940b785f30eb21acc32b96f3016a05b40c2929f239e06f455e8b772c9228320dec51f099a480c06d848707020df42078110830b1c0c35f84cd011648fc05a812b279505be32f835b02dd02d6398851f00621d7c73680b51b324b720b6c70325ba48fc35f808b0e0603fcac6873108d613349f8816d06b6195c0b7c4cd016a159c73686c705ea1ad452f416d8d7e022c38180ff2b1a03948e7923f0c821cc428f865f0be61d7c018816c81cb1cc491f80e5065a193417a862b248d05b6477971516c5051e8e788b281b310c42158b48811b473c415408b81b2022c382855901fe4a7c0a38009011a05bcaf582c502da09620b7c0092c760962046c0d9028e002423584cd01fe4a6c27984ef01160d842ae8557030a4a7c1bd92c70166029c046816f247a0c74613416f8e0a15742ad855901fe03acaf59502828f036423584cd01fe4a6c1b08529060e02cc61340d9811613342ac8185253e147c0de822101b257ac13b91610f7a4abc095845704b9036611081bd0116133423580ff06c21c142ae855b030a08fc53882c909de13cc0b780b301b2095400f8147040607ac0464147837a022c11080ff0e0a08fc12a825d0c5611ac2668361028e29c211fc2210e0a03fc266846b058a539c8c04221837a022c3828559030a03fc266929f047e0c7411093990566) (ReplayFast.packedGroup 6 0x361dc80970c1e18ec0538d7e8007003400180992452204406587f9014a147c445882127b2047a006c0a50132147c19884cd090e036c001800d0012013c04990de801b047c05280990a3e000c44592291111000e0018107239e0264052851f023e0044198929f304a1afc35988852b2e1bc4006952f2ca608da001c0030dad00360528331025654d481980db0db5000e0068099002a1d3400180a50a3e095200ac0a50132147c1989824801b00342b0801b03a10036006801b0132355c05180a5003a0054026862b01da06a41278fa71f0d0136006801b0132355c051804f014201340ce40a1801a006c04c8d570146029417280ec8133026405091cf1179028604c811f0142495411b40a182ee473c04c800d0036028405185530ac218d445e88a1116a4cbc3fe4143898e529a050c0110e76029204cc0a1028a002402785610aa618f4a558143121a204446b860f0132366a0a1c0a5066200c432d81c681430024006801b0142050a0a2c11f0986051490c881c828b00242b0855306ce05140a1863d100a141c08f84c30a5e09020a1c0a500060cc419a85610aa6050a0a2c0a500221ceca5541438a3a085a098c009009e092c18f82b6823f004408f8919103209a409882e7120904c61348009023e0294198800d0ac2006c2a980310cb602840c48130823f004408f8905245209a208fc0a50a3e004440c8269019614244458895123614cc5f4841d0c823a62026c553009a08c2052d1cf0302050c45e8009009e02940188003001a0cd42b083330aa6047c22885f11d1a18f4a5581a914ae094c0ad411f8286060445e8009014a15842a98637107e217408f4143828a08fc0e68009009e050c30585610aa60604126423f828a004435288b8839b02940bbc00308a22a7a0a2c0a500621594008855303020732052c18100060cd4052826104ce473c45688a102ee22741358145047d09ae0c080a5239e22f400888b9115a1adc13388a10aca154c37085610c6a47fc45a42698022473c45c42678772099c1348261014a060400891cf005622f435b88b884d30604008800d003a006c00a881d10321adcac34267802202940c085650aa61b8417b907684c3029411b42318d2a3a62052c231102208c4004804f04c20294133860b1029099e00485610aa60604052824d8c6e047a0a1c181002221bc489411f8aca00442a981810dc2429c43d806f20e5029613082310012013c2b280110aa606043708003001a158400e833300360054134934d1b42029431e9527023e094c0ad814304ce0932134c0cb104248243fc426780de21ea130c23103022072120c3311e0d08c63dc8011120a09e4118806f24de21d2118c1810f72004448288350aca154c0e6c6e120ed060600882310482473c0c089050f7222e20c0c2410462060490d823683030734004800d0ac2006c05081810dad090611881cd001a007400d80151042561ca7f88108463073436b90830005073629181cd001a007400d80152b0e42cc40841cd8ac2154c0e68009009e222c1208843258e0b043dc86392956146c08f89010462099a0e6d1cf0e620734450852100060956293848c839b473c45681cd116a143c00888b9097e000c12a825b28e208da12dc51b2c69095645a801111720cc42ad85530bba4a6444e41cda39e000c19883351aae0514450879f278a22720c0c1cd00060cd4199818084970024195804e847f23043fe8c8b11790886bd4804e83032a7c20581810835061618f8ca083031a1c347811e8287006c9fe8695038d04c631e81c6823f0024027800d0aa606a409e806f02bd00460c080110262047c00484d9000615842ad85530062595c45290ab235218f453a81c7174a2bcc9a78f50823f00440a1813106620884a6882790012013c00881810006149ca9e800d0aca00742a982750e7e057c0c2937f02223d44a89823f0f72207c08f8755111508fe006801d0036005437e8716844f002417d422182620024008870c843301547a34131a39e088410c80110302136400185272a7a15842a987fd117a04c401896572156228445a8635127504c63fe8515110a09ec0019209118201547a3813084430864008818109b20cc48e787fd10d2214c4568221117a000c19885610aa6595c85588a1116a18d404a843d0c1236546c7844d2a7508868598236843300448d4833129a208dc8e790b31159041e8e787fc802306040068561003a006c2a98015020e0024a93821900220becaaf82c123c6071ca9681a88433041c0948009009e060408082191e4a204210cc33129a204b208fc81110ea024c68b4011820e04a40c08011023e0862008c3ff0006149ca9e833110a609e4008934b1126482448642198aa600242b0863d009e00340af81c7063e0caa083c1070255085eb6a83ef089618da0e3c5610036073407641078302136400185272a7a0cd42b083330036156c2a98015006206240568a9f0836434c22885370cba041cab986f726de04147a88b2f038e3e2431a821715e605240e681a8842f00742f141c78006149ca9e800d003a006c00a81c70e2e1ff4bc787f4838f473c4348ff3115906f626c936a8353355410b804e8313000c1988335166106160978871216621d20c0c181001a006c08f80a28303000c00683330036005416080ad0142028c00490ed07fe473c098c8b5240e))))) (q (q (q (ReplayFast.packedGroup 6 0x1874027424f849e013a193c62d009d0c660e9863c8437086c0274215842a013a17ac631009d05360a6804e85c7189c02742118422013a16fc1d305e9050609f8141001a134c05390d1294e2f7a133c833009d072e319804e8283003409f80a704ce315c0a081cb13ba164a0e5c1470062072a0a0c00d239e0502133d1cf04cd0af6bfd853a84cf00343fb898083971b440084145a5c6145c2638031251e1b3ca688e6d038a05143ad80470e6a0f7452e83310909037e06f804e838b00c4a5c86d92acd05060608980814f473c5c0400d827e029c4e49229138e00240278031001a267c28c872b09a604a48779657138a1a444d540a7827e00240278093001200c46c08e9f014d04fe4778009009e04fc037822f05be23ba09fc8ef0012013c08f813f17ee15cc1de8263038a0b8a09fc72f11de0024acf804e82630c54391411b893e12cc2588be681eb01bc08080f901ea00240279481147a05648f440f58202002402783270fba01bc0a0813f039a314408e8c3d0e9e1d4c3ab83d9057a30dc07a8c6d10c503e60e5811b01f2002402787dd02623afa0e5c11b0202002402787dd00de0ccc35581cb23b203d20e5c3330d56157c2ac811b01f20c640808009009e01bc01880cb048634c40e582672ef260744df80931a510cce08d80f90202002402787dd00de09dcaf5801701ea1d4c1a542678012099a07cc06f001228f4080804f0fba314407c803f01ea442c13042bd80de1d3c3a983e9093a04bc85e947e81f3002412c80f90012314415e8d1b0632040445f804e82370404004806f023505f62ff82828007000c0be41538006054a06fc00301bd0cc6001884a865f000cbc440dd80060372196c003087d0cae0018958864b000c697432380063f0218dc0030da50176001805c862f000c6b44315800647f2187c00313a10c360018314848b000c122430b800642da182c00314850c0e0018be485ff000c3c442fb80060cb2179c0032c6d0bae00197d485cf000c7f542e58006173a169c003248d040e001810285a3000c9ac42c980064c2a163c0032a610b16001932a8583000ca2542bb800645b215bc00314c10ad600187de8567000c52042ab8006466a154c003245d0a7e00191ee8527000c3f2428f800642fa142c00321750a0e0018566803f000c00f4265909e5af40ee826482631d4c0984257a53e002412b41838332060c6a5427b87ee09ec0cc819b19cd09ee93e8f4a84f3002472a804e84eb3afc8ec8c7284d72814505850b140d09a616682db1611099e650804e81eb03d413382891c51099e76b828f1d150986130975d053d09867098e1504fa383a07ac0f51c35095611382f684a342b475f424b84963242126c24d124e0b344b2424d85ae0b2c492424b98be0a2c65942419ec20a2c84d42379e623f84145900884673b641288e9683171364391417f98ce31e40eb8c1a816f02dc472818b02fd071e001916f0c6e158c2f98958802b0c640048015009d01667a9805920e502a6004894a800302a4004806f1296084c004804f0002071a10bc217046609fc1798e30846734646a84217981e07640ef827f1abd07de66c821704fe07da0e4c1c90466403c143905484670724146827f205d085e7e58d7103ae3e720e3c213038e3bfa109c101044d07de6078e38839339fc72b82811cc5061669d8fcb03c235c2054c0a9027b002402787dd05f502a60c2813d038e01bc00482fb015209dc88586af0eb2147c76f8c72830b071c098413d838e002402781c9039a061409e41cd8012029a0e4c217001244341098237009e071c119957f290e07dc120831f039a00c40e492c701120bec3aa84ff094a5d544788177187d07de0fb8e5a8483071c0048c99009d08de004910d006255fca438236847f314c62a84fe846f56a447881771ec1084e0e68009038e013c18c82fb0eaa1d341198237042630f4004804f046334ec1188e2e842700240278319046644340fb8c0b0426385a11bc009221a31246258e16846708cc0fb8237047e079c4718d60847f3f2c13e8fda846f0784637423397123372118c27f11cd085e00486008427312462c8c08839b00240e382fb039a147c3008758839b04bc004806f1cce0722093cf2f078e32340938d79050a34f20e3c0090c76040402787dd0ea6073475f80090c7604040e68753009e500c3ee806f038d07360378877300657120e3d5eb18e506966358d5282ef06940bb8425085e2f020d2c431087a11145d8417797ae10ec5d941458062475a009c145239e219c00987fb026a04ec90180db0bf5059e315804e818f3acc74b81db1a69004e8e78177028a22bc43380310ff6004c28d80c702ce220a063d0b9116e031c7f988a8831313f40274013828a1fec4338135003204ec00988bb0a2a048c05680db0505060605180ec82ef473c0a280c10ff5056e109832f009d05160a2815b0012013c3ee8135027605dc1158319046505de0ad81450012013c3ee813502763afc3a9813908022114789827d1a9e21920adc227028b002479a804e823f041c57591cf157e0024027895d245204a474f88fd15e9041e0838009009e2aac4ae4107a39e2afa058c4eb286d02960018139275902867f08fa903b2415a04cc0090f8d01360048c3c803b473c55e401b801206740274015863a02c2008c0030eb6069428d84d12f31) (ReplayFast.packedGroup 6 0xc412684a3000e086ca0d849f2949098e1318b4a839f073c21b8263a6062d3a126c45127b6320c10b40ad849a098a02dc4512982016c1a3836b081a0d8c72e81bc80b7016c2c194c1239e11449ed852b027202b41a5803b02d20c941f190db0b690f8e86a87bd1f690d2ea60845103790c96228813909a2085c2ff8324815b17640da8149018202b20dec0bf037a330a056c97912ee02fcb9b405b88a20214056805b06950f76012837389d20cd21a5d31929890cd6269853a865343e420b42f98296086a170cb951989098e0188d3f05c2604c02187ba849b17e42be8318842f106420b849f275107de0e583f0837b05f44fd8cf482cb0be40b283e3000e01bc203801d06961d4c19a972703ed05960de860702ca01bc203801d0696163419a8216837b0f8c0038de702ca01bc203834b003a09340f281bc849b0d8400e41bd9ae609fc68e41879aba07646cd417d93f60dca0b2c1650ea60be20b2c3e3000e5dec037840719b105062ca817c81d70c6c8d940cd8eb2498428f841a800b002417b86cd0d9e01bc0669479014e1acc00e80eb03fa57cc674815d037a0014a8a830102823f0c7ea827f1c89050609b801d0282093467281871ef5050600e8ff3003a3d0416682632e6a061c67040eb80de0334a3c80ea826f007410583dd239e46c450540eb80120c04821813700390336053800905ee1b04367837d255a1bec03791d12bd6351463a88d8815f57cc6748116814f01bc1be80a7015e03349568e6105365fca057c37d003a059407d91d301a211d40b2837d01f6474c07580cf2fc6005c26c8067049e029c0bb806f0b1a050405784bb2dc20ca43538c1d06a512ee03780130eaa4de4186869a828305dc037801302820c5c327869a82cb0df426c8067049e029c0378013001212ec0e0806d02c912ee1be84d900ce01bc00980090296059600f82f700263e347339380819b029c1be817700de03340fe858d004205944688f3300190596037801300120bdc367875514b60c347a840cd86fa11d400e40a786fa033403780a70e36474c8d08164819b0df4037801d0976050436780cc89770074037811102d217ea066c0cd08eb1ca476c40cd829605a407980cd21910ede29485fd26c10df60188009025509ae13586730cf24292135d0970cda4262130c26104d63f6c7e5827f1c9109ae135837d04fe392c3348e4686fb3f643348fdc84d73f343348fc884c3098433686771cf240a413f904e84c34134130827f1cee19c473e4261a04e19c481642419d7e00720fac5fb003905de0bb8167028102fe68480bf03e908ee00e80310256098211bc75305ed082e8e7892682ef05dc12a4205853e13fa0bbc20b040a0074037803100121d4c3a781cb066631cc75f824b18da57ac8ec86ff01fe11d425b8237217a297c940837d02ee090211bc01d0ea631cc0378ebf2bd615648ec86ff23e611d407f8c6d01a2092c11b8e6701e600e466f823b25020edcba79304847758640e088fb047609ac508447598e60434119402b805e002489c84750f261e6c04d91cf00562daa1fec5272c9d0906120904a827f10ec21e813e87bb00c41ded1cf141904f6075801e803b01bc01883bd027a007208dc52909b25c64b7a811b27e10ef609e91cf00de25441de921b15810ef68e7813d00de0ef456292b512a10ef637b8529027a01bc1de83dd188a3bac18084d92e1641ac8e880a717cd0f76037811f077a04f47758301258a018419043bd827a0c3e018812a858b1bdc009936325be38b4187864115722adc1fe8ab484af0aa43bd41f9806a0f747f341d58aea454a0b7c1f902de19dc0ea41d38aae0eb416241c3836a1a8a0a0c00905ed04b69818986820f35cc68e82871b39032e37a86f905660a143b040a78f624762006c0a7001a04b4053800d03a6041c06583bd02822724379852b0386095c92189c683a70504053800d01960ef429580090976070a0a0c0a7001a1424b308008814f473c4c080a7256a0502064c1d30191071e0e981c682a7074c51e404f82a6013a26fc1d30f450b860e982e08997202c02744bb83a615ea197c32f009d128e3a2804e80130024027449983a6231a08ec1d30239124668f804e891b074cb6c448583a61832240c1d3264511860e9910888af170c027405d80ba013a227c9ed009d112e4db804e887f1ad4027442da84a013a210c1d31d5d106e0e98ede881b074c746440b83a639ba204c1d324f1101e0e98e1e8807074c9d7440183a6252a1ffc1d318a10fee0e98c3c82b3074c0ac43f783a614e2185c30b009d0f8e0e9980e87bb074c3c343d983a64b821e3c1d32fa50f060e98ce28777074c8ca43a583a618021cbd749009d0e4eb63804e870f585c027438383a657121c0c1d32be10dee0e987c686f3074cac9436b83a6547a1b3cc63009d0d960e98c3886c3074c422435f83a652021acc1d32afd0d2e0e993e88693074c965434783a64432149c1d305250cd60e99104850b0a1402743338c42013a105c20b009d0836106804e84030804027414b8296013a0afc1d302bd0816102804e83fb07f402742098412013a0f9c1f3009d07fe0ff804e8407080c0274207840e013a04fc09f009d07c60f8804e83d307a402741ef83de013a0f6c1ed009d07ae0f5804e813b027402741498292013a0abc1d302ad09660e982588663)) (q (ReplayFast.packedGroup 6 0x1fec28a817f0ec622a2005c139026a002c00c899b030105fe44d84bd0611055e8e788ba82a7004c2b18139026a00642ae855500124a140e3824d090203b2094d3db016602660188df2812f17fc34d406b993e304c60b83bf1829009e013806b025244a2035c02708d64d54252849b00d606cc0d883a108a600d403783d903f901ae04b846b004e4d5409a8c9500de0f64104817700d6447c0df406b89ea11c4273838d00d60cbc1f94097804e069c024978d02525cf2049c239047a2dfa013c129013200ec013807102ad009e013809902d2024c0f88c67211e414c1b48096812702640b4846f08d6129c24d80930b1a1f4a049c0990076024c03895d8812713dc27387610012126c04c816908d6129c38e91cf01250266829817e812f05dc004801d08de11c417b82770e7a025c04c81530bde0bb20bfc4a921c1054e6038c19050e303204ccc3319560a1c6404097994630c41438c7c812741b46584027894a126c013839f0b060eec0494027804e604c09a8f5b04123092013c4a50936025c094802702a60eec2c190b4804f04a404b802708aa04d427a846f094a139c24d83f507060d7c01d839f078e0aec30f8098825301bc64a40999bd205fa04bc4f509ce024c1fa81771929024e1048c94804f13d425284e709360fb41f7839b07320dac106402383661c9200dc023039a026400d831f0252002401391df28f9006e004839d076e00c4049802302020dcc000801d00360e5c04b940130510ede1db8008812f0d7c0b293388127024c04b899c8037073404c806f00350e760118213073a00221dbc099039a06721cec099004607341ce831d03390e760e68d8a872f073404c831300110dce04b809313450d5e7a58f690e163d8a011c099001207340118d34848f03c412340c98b0a51549d0915501910ab6156846900990d366e48dc50cde370a02cc05907f65e5a1a5c37b03390b161a383a522e25dea0acd1cf12a1046ea3d8008809b013408d8009003a51ea026c11b00120dec162811b009a00241298159003a0162026c04d02350b1608d8009003a505a08dd1cf069a2adc1a5801d002604ac08d8ac32d2e0d5c18380b31b55046e8e7834b157a25441628c8b02362b121a6d1cf058a0074009834d157615b4561927112a10d368e7834b15d22af21a5d1cf25b22adca078950858b473c4a891cf058a2ae41a58abd25b22adc2128095249e030c06d8061018a2c9411a833713d254d455d90410f090b168e7834b157a4f6c162434ba39e2b048e7834d06962b121a6d1cf0986568c55b801d2d2e495456142c58182254208dc055239e004c16286f72e1658f49568a010b920c6c08d421b8aae086a1a5d25309ba48e210dc55f04350d0e96c9812865b059c1278ee086530d048f38bc524be1b1c1d68282864b14149c942a78e720eda0e9c54f03a500a60ed802882630a9c0984323a826056a0bec41d02f90c263ce8012860b121400442c180260b020a0c13902810be6559861b00250a9e1538012827704ec355828285c31e541cb417382f605ca131c59d0bd90936037832c84230674108421b860a073e159875e830734fc10d4163a39e2d0a096cc6718e2076464940ad813e0be2032c1a90806056a02dd1cf1695001e2288007004b146419a4007a39e4f6c012908300ca060c12693db239e00940c1800713ba261a003c025210621cc26985171fca4f6c8e78183025a1c240038451006202541318b8700b6073c6be405ba7b611448e78007004a016c0c1870921062e1c056846b09a6149409c95991ace4a841a19281283a01a447c8a150646397467f81631619098e04a86ef2606493c06d92390eda54d42708641066e0f341e48607086e1a6c5a6822b108104b60968b5a8307019401291cf08a2098c0c18b5922b2234a131c98322b225f20c1c007004a016c03281832106473c22893db05c24b8c9568b450612025413142e189a62dbc28b861705c26004b20418389a6473c22893db0272566470c92a10212042c0348b6f13ca39741a1914721aa0c8c35396ca80cb134c0128007239e11cc03283252b324f246b38e1925425074034854d142205d45ac898326aa397404a8cfd0306342a192c065064a009400391cf08a24f6c1948b5916ba4c1c39592ad09d22bfc96b86f30edd0ca62398065064a0e740128007239e11449ed929d130625dc21b8339255a0c246fa90792b360d32192c0252106001c8e7845127b62e0c4c28b5b1c3202549568b4d0612098e21b8df522ae3612032c47309a600948418007239e12fc131898516b621cc04a926f1586493c06d832508ee1acc0328b4d086e1f54ad8845714250196269806525410c9619b92a11e09098e01291cf27b64c0c4c3927116b902b65ae80ff021203f418495991cba073c6fa405b88a218fc0129083239e4f6c02d80ad049b2dcc9818b70815b016c0129083239e4f6c05689dd170d02b602d8025239e4f6c056812da6062d72056c05b08a2134c29e84e9215600948e793db0d6e12fc096809525160bbc06d82632a723974986405ba156009484191cf198a2d649388982804b1144012400788a2001c012c009068e10341b18e5d0651001e22880070d1a085c19a808509d20092003d08308a24f6c018805b015a001c042959b0946320c1ee400788a2001c1b98414800f12cc841805b015a) (q (ReplayFast.packedGroup 6 0x31fc13e8c8880d7149c1d884ff0ee601ac0b688d302c24db20d2cbe1007e00c422d83a3003223340f582be803301bc301801883032f8401f87550d9e13643a6811f0d9a1d4c090806f00260aac0188725094e12b418684ff0c060ec40c0845b07460066053848d003106060188a20807f04840378013007e129c256825504c6069438c86cf0556070402280f3019e074c5368180834b095401f86f500de1bec85681210026007438f85db0ba20b44159830314be096427680cf0eb251fc0bb88770bf2069212cc06f0e3e176c009803f0dea048412a85d106060acc52f8e6705a24ce4131934f094e04040378013006209ac232825884c7095401f86f500de1bec8568121003a01c403681810e3e06d475f41818dee12b4253806f002600c438c86cf0eaa0aac3a980f3019e17f40e9869b08ca060201fc2552f8a1364390953326f20484037801329a21d5415587530e9a399c131947f091e00fc17380cf04d24324080826ba9e2074c8544269a836042c92683ad08c60fb2131c4d90e421d4c03787552f8a54cca6893790062098c03680d30ee65afc079800102c203440af4263af8a136439095330ea61d549bc80310ee65afc12cc161144d05c625684a700de004c0b8831505660ed2126c6c70db20a0a122d5dd234108e614b9692839306bc7334187830e0722118d2f30fb1061e0c381d91a29083e0379825188d081607a825483eb132419483410b7e5b8a0f2c46b2d6d04f60f2813d0012079e018812b003a458c23a413d803a0024018812b046503be077813c83cb007463981e1801207d42bf806f0d5609cc06b86e6822b045407f827083bf261c4ee8982828b05145b74153a162054c10a41dda39e260c1678964837f4ad45c24187837e39020c2c18519b905168e780310289057e00e8031025620c208fc06f1cce12041014107809a047a011c9f7020e08ac0f281d720e63eec00e8165214e057c0228de10045057e0f2907300de08ac0b290a7003a075c7dd815f0aa25ca4818828120ad041e4fb822b030e3604037801d02ca3674083815f0aa25ca46b982811af5041e00e80451bc2041a0e3d1cf16b104b6212812c838b0a94bad811e830b08c40f081e31aee09f40c241bf837e0a3413f8fce837f39341408e3e8033221c0df81e7003106fe6a18d9503ba35620c0c16f0019007e00f8153811243f2045c6d90d8e022c1414145a1662dda0a1c26b200a401c3358ffa828331cc00e412189b206e206fc42d03962ce2008c51b09a200c40dc80110d82037a06cc0d916c6110c5a1404b809a047c0258ab9024210c40ac90d1156e04b62898095249e036c80b412180962ae4026811f0242002c24b8ac482432b0455a804b1572004c2638517009a007429d845f2d3a2a9c096812100aa083a096c517038a39b404582b3051e1d7a025c013009a047c02581451582050c55b843d025a54d491683370d66050459d837515690506560804d023e169c14885ad263a27a2096c1590286600455b404b898e529c5618159098e145c026811f0a4a2adc21e80950c1204b4226835b009605046ca80a32ed646120a0c46b0dd64494a6a9022825b2b0c026811f156e182409682910786299484f412d809a047c00592cf158904865628ac30e56013408f932715810476269964081335d6c152804c81271aa4160808b0dcd021637d8c1080cb0aa43bc405780ae0b5c16c82cb13fd015e1348a11059e27d2011d031050e3a0200ccf1b03be350a005c03109a21bdc094800b0032015c00482c904b2126401192c1058e071c18e80ed2686604a02bc12909a2002c00c825d00ca463c3e486f704ba015c1809641255a03fcb738cce80cb1bdc39b873905a21c9202bc1b70e4900663e4800b02521344018811d00ae13ac28c936100ca1b1436a82b70dee1c943e180190351019626886f700ca034c02b8517023a05ac275936104c6139c09480310a52024c0d490eb010a0262069c1690e4902660de85371979021620880851195024e02b851900ca0104051807b0131019608e805709d608149b04057823a00c402b8181023a00c402b815b030601fc9b0873903a1015e26886f70e4a1f242c6812d09a214ec08e816b00ca002c09486f7006214a417f81410b8a176c195829f02a606a40478041216206fc22f83d309fe034c02b801f270e036c6ee8093070a145409041bfa94e028a0a9c7c3080a10e20a0c1410f92163400584d10a7604740b581290dee00c437183c1089e15641958b2f0f8633b486d41418f92002c2c686c500621344032811d0a7604b4151814105060bfc29481be8283155c39c832b072a05040d4804105ce045a096c11d02d61f240058129006211bc2b5979f0afe11b40a0971902a604b40a4802710d50816018818082d700c45cb411d823a134437b94cb0f92002c09494a713361b04122411d823a134437b94cb00ca002c2948725058e05ac14f81bfa0d616620b5c4d10dee1c940949361234e3e3a08ec4d10f92002c2b5816b20f5019600581290dee134400482c900ca532c0e340658012002c26884990f921bdc018852904f206a409680650b1a0c14c09811d01021c942e28519040906060a9832282ff0e9c211932c82a717fc2f9815a80333dac6f9400b82521344018801300324344188800a8033004c188812909a200c40a98157239e) (ReplayFast.packedGroup 6 0x7400a8237004231cc0ed810b1d2d0056047800f00020c4c132802f035600740378015063e089c3a98c731d7e090c8ec402f80a603e4113402b82ee0852010c0011e4200747de828b1f51003e072807700de003c894803b2b82023c244802302d200c4010810b005e001405580af021e0324060848b0cee0f14804802b1c9d032600e90a3051a39ea055c0e5005e17bc0108077007601bc007815d0ad244a404784890046002406480ae805f023c244803b00460084085806f001e57040bb801d214e035c740402181ca12240378169011e00ec0118177001e44a40ae856900423b0c77f8ef91de217bc33b802f078a02aa010c0e5091200ec037800f02ba00842a6950908f10086007808f091200ec011800900de042c01080ae81cb0004037803b001e57047de8489011e0074759810b1c7a035e14680ae801f023c2448001003a02bc06b8c671f2a31a4759810b1c7a0a3413f8fbd1f421aac476800f01ca02f47db400f8216001408780710202440400782988203001408791010a3a121a072c06f0a8e0e341ed83d10f1613fc002874d2899035e244808f0076008c06b837d1d85008e03783830045035e10e81d7034e0df475040c9807601bcae080e50216030401783c52232184a060c01d21160a3473940af800201bc7f08fa903ae05dc10a803b015e05742a6821d2a123dfa057c1a70451022600e8c2b1a3901560008d6f1a9e3c42011c001004640141788d6c807301bc3a984950191003e28f91f08003473c01c800f000a0004004806f018206fc8e7803900de003c90d80c08073003c00280010012077a007c00f00aa15340578101000207c40f580390f22045201cc00f020200040f881eb0375003e02a854d015e1544080825500721cc40378f370cc6003c9648e6702f253cc3818107058501560808255007217fc398852900de01548a58663001e022458d8e6701ae53cc08392f481af047c00081f1024e035c03782550072198c8a587310a52022458d8e670bfe015408081070229049e000810103e207ac3c8411f8002095401c86630e6214a400281f102ee07ac037875503ca054a08ac0050002002400e820b239e28449378a0a820f00040f881eb001206ec15c823a8203001400081f1027902be01c85ff04aa00040bb806f00260934b8d403984aa1cc4b0f80010ef21c0400281f102ee07ac004813d02e61a6c00b95a511f5005e05790a1213e19b4800400186f600e41a390f906b20b7c00b85eb2ef60fec1d280890002094c1024001863e00041fb884907e612746798cf90aae153c0378341071650bc0b88724802f04042f5977b0abe005c26d410180de02a4120403985be0dec01c405580de004c02a82568073001412a806f0202148408383fb2ef6005c01c910b08161d6201cc01d00de049c01c8184820f0d1c1ec856f07ea01fc1bc4101820e095403785eb06920e94200942f0201041e12a81cd003a01bc235851f0692100460582c482030074097806f019a049a06bc01d00de09d2057d751200a19a433b9006804302bc00280af239e015c06b802081cb02bc01084cd003a03947c58c72804300748e78145020e0b6c01040e5a39e015c07f80af003a00c406d81011d7e092c083846b01ca2844119810b029e02da072d1cf24360392083c01d0062473c0a282db01ca45a45054101815e00748e79129242e095485e8239028a40ac16d8281026d02be8e7903b022a015c07f8107020202bc83b828d1cd6485c837868b1422068c677810b1dc902be05795f3099a44047644101a39e045481d8057020e3d4c14481011cd5041e07f8c95192e013408389e9158216b483785e509ae4a6c8bb85df22f22ac483b858120e641b45618609035e2ada08ac1150a562eda08acc95192e40ec8e780c100161bdc55e83bd059a089450080ff09b202bc5dd97d682033d4c64a8c972076473c08080c100ae1c0c07f811520ee0a2c4f48abd2fae134c5dd405780ae2a9c4f482d51581045681d8c95192e03fc381916317ce4064269827d01ca2bb2080d1cf1dca042c67781972436284207ac5590aa20acc1334011806202149d58010812f025c0d440e183720aaa053c0310a36073a025d1cf009501ae263851b0062149439884b90026137c23082fb05fa0842023c0231fcd01160a082ac807f249c16a8964803300748b194d2800b095400c80f5000900860708a0a800b008416f80048073005c73391431471008600c8a0109b201bc00e91f30e3e499c37a8021242e0942010c01d00de045c0b48273025d006626c801d0032008438f9267022e06d4639402180420b7c0534021803200e418f97db004100e6004801909b20074037816504aa1d4c3a68101022a474c088958f030a12bc03684091971006601c801904a900e601f801d00de28048f9871f0dea06cc1284019807e01bc01886cf0eaa1d4c6a2811f003213ec06788ed228603cc1fa804500722f840239379000201ac3b9815e80d71d543a9801909f600fc367811f00de033c8a183f51a8a03cc0228039008e4de45f0803102c1011e09086fb0e3254aa00cc03f0eaa1b3c3a6811f0ea604840378013055600641d683f52a66011cbe2973d2ad9006601f87550d9e1d3408f806f0d9a1d4c090801305560074018872717c206040d985d7000201ac22d83a3034a006411f82a71eda)))) (q (q (ReplayFast.packedGroup 6 0x55ec50841b9889a114c00480310272473c504864522fa199c3b2825d047a19846b58f6b1bb5015e0048667239e28142218057037228442f28749212106e600491cf2af6284c967803080af002409c91cf00ae1f345034057801200c48e78449092e2822018c009239e06ec50281b9140e28540058a110062282cb398a13112e11ea018c009037204e48e7917d142a002c0dd81bf0bca28443a485250a2e131c0188731097202d457c80571ae900c60048517037e23ec09c91cf037628140dc8a07142a002c5088a130c1207141e18030838b10d41238a4d066e211a0dfc009239e04a450a41bb801204e48e781b9140e28549388a1302d6096c30383cb141106e68688009239e285400491cf0016284496c87490bca02ba09cc00904150456031800e81a7002409c40c1822a003c1b780228173030415780b9001d00ce0dc801309b21bdc0058529009a086479986510c9a472c9b487210bae1a1418d872100660d4c06985fb28fe04f2069c009242e034c9b341b98026136437b82eb0e4904e60958018821b002418340778272008202cc301001301dc004405580fa01bc02c805481eb0434b6281052301000600080f4835f00041b840978002025a04cc001013106a600081c481bf000406f41a580021f3a056c0010159017e000805e8347000410d4189800206220cfc00124b50676000842081970004065419b80020e4a0cbc001070d065600084ca83230004a14404f8002013a0c3c0010945037600080dc830b000434541838002097a0c0c001067d05e6000849082ef00040ce41738002113a0b8c0010895059600083a882c3000471d415f80023b220adc0012b71054e000883a82a300040d4414f80020bea0a2c0011e2d050600082e0827b00040c1413780025a5a097c00106cd049e00094b8823f0004191411b8002084208cc0010eb904560009060822300043b0410f80021d7a083c0011bdd04060008df081db000407640f98002056a072c0011849035e000903681a300047f140cd800240d2064c0011d9d031e0008dce818300046c040af800241ba054c0011be501660f18030808f000481d4009800202bc00480590fc20fec0234059815e01640548001033e0022054c00100b202a4004822b06ca05440fc4059800202bc02c8008815f00241bd80010235022600082b3051e496a010c021011102ae000947c81130224050c00120b50226000849100120c1a01ac001006902068e788b680fb00045d7407780022b8a037c0011fcd01ae0008f8280ab00047a94039805a4bda01bc3692a6500ce2bf813a80630004839402f800256e41bd806a8057000417e851b069656e2011c00120d10086000947a803b00043ad401980023b9200ac00100b1003e0008cee800b1334a2182e680030004109830f00030004002801d00de09540078009144a031c3a983811db23c0c1468e1c801f095416f8db10e7a003c66980051a6a00540fe80b91d8500560bb8eff001e334c0008eb3000a34d400a8e9700323c0401083b91c161f643d397bf02f65384b434021801e334c0028d3500623a8c05d8ef28033088c75091671df2066c3348610800b003c0008031000a008400c82df04aa080c0bb873d1d66334c74b8ec32c9a3bfc46d85770f5a1e348628e0b1b6219dc336867907723be478090211de5008616f82088037442c2fd4019861e001610980093026003c0378005080e0f6420181c902210016004981307fe0014007801d00de006c240947f010201f4266851d2732046425796d31d7e00e400c401b8012000400e806f144a4f84a69400f801e042c010801d0466008400d81e7001f003c00d90e8801f00740108c73004605dc0078203000200bc7d48c8f1e963f8482b85ef04aa1d34015819500aa4142017c02302ee008400e802f1ece0a24740402f803600bc17b80211c5e003c011820318ba0004790801d18e617ec4768177006e1cf43aa874d052a054c05183b907c20f5c73a8f5d006615d40ea87d922260cec1b68f6300ab00140f0402f80420074639800f0046080c00082891c9e38f461a81910bde09543a6802b8aee007401085fb18e6008c0bb800f040600dc39e8755052a054c05183b907ae1854bb782308047006c16f4021801e0004037820909124f84050800f041201bc9f08489080e00840b48001003a0a34017802b004607647dc402b80de003c9f084890412101c00d801d1c9e00ac1b0402f803a003c104806f27c212242038021051a0a0400d8e81206200ae11680d130220332011c01d001e082403793e10912101c010828d05020eec2a7854d0036000400981d90cee38f47d0822d01a2604411c971b05a60032007c00f000201bc6ae802b091200ec6b6821d1a9a069cae08d9d00460222015c00f1af600746a482891a3a008e0858d348037003c000806f003a002400d8d7b00463524145828904fa367468e926301a2442a011c01b0012122401d802280370024000801d00de006c203848927c20eec1ec855108060ffcc0981c904ee061a010c0011f7a429c0ec90088037006c00cc0010012006418f8a248037006c1f583e900420074639820f1d7d00863a98226803300046b780551b11005600083130055003e007801d002a17ec0858474802b00541be8021001e0062010c00f003a31cc0858232802b003c000808f04ca) (q (ReplayFast.packedGroup 6 0xaa029c4cf00550146976802a808b03c4b204043a39e067201dc03b219623e42a6841f02b901068e781b8802b149415e4007802a00ac0218041008a114496c8007099e0d6cbb5884c802b0da40218041008a4b6400a8051151e001e00380ec80a301b412781868087001c22892e300820114076845125b201449c1804306b61f12028d62d0056010402280f9001e0054127805a802b010402280148083010422892d9016e145c9aa805f00560144029824f022a00c2029c053036606ba020c051008211440228073837a38dc0a84051816e13a42288051082a0d8c039405180a201ce01d805f008a114403981b503621a8a02fc04125b202dc28b935509d20114228835b099e4c3419e83990d1a01f2020d2d9016e145c9aa84e900824c34219962c8083114496c8041008a604c54781ff0385010696c804108a2604c05181ff00f6017a004c00926cd012e004804a83b30024b4441d78012077201fc009007d055e004815683ab00247b84159801205620e9c0090541051e004814682db00240b641cf8012315a0e6c009196907260048f04838f002444f41c5801221ca0e0c0091c4d04ae004812a837f00243fd40538012014a0ddc009161506e60048b56834b00244bd419d80122d8a0cac00916c106060048b7882eb00245b8416380122d6a0a9c00912fd046e004896481ef00244bc40c180122612055c009130d0216004898080fb50d40a84045816e01f4022868508a202aa022c07d0d0a114428d808525c603dc08581b50182011207bc45100fa1a1410b92d9086613a420983632bce1a4c039803b000e046a060c5d7036a43ec04c40b788a20cd2055d5e700564b649719645018101f622892d900fa566401592e32c8a06ba042c5430a82127c785407d80fa02ac0428343041902ae1a182e280fb01f419882e301561144269977d0a76042c27480450132533c09d40ab80fa0b8c96c845125c64f249ed8525026a477c3508653061611bcbbe8181224e1e5c37a86ff0e0e02da03ec45125b201f4055813523be00ec35085f30ca60a4c0a98318815701f496c80ab0d1217cc07b811a81571144055407d88a2162403e80ab842e1a84a6e80aa80fb1624344807c82a704d40b3819d0e66146c179811881ef0c641bd8166810b114497192d927920d0c0b38331040e1a84329977d151e065408585b301ee0a0c04c808504da515a099c4d5194d02de0c28080814f11ac013878a812f029c0b38221012e00740268ce9016e4efc09940b782ce00741108ce902a5029e004809709b2059c00e86cf0d9a088400985bd0062029c9b395f31a8a05d405b415382ce007436782210f7a294c0b3801d0442006c0264133826651e42fd41338536042c0a940978442004c0b385d7062e093c04b410f89d213e40874081a39e0202073c071005503163b6876b09264f8a04ad26b0055020600489830102039c0d281b9012a1074222843b0882164c0b1802b2d3e2e146458b8303ea42cc09940958012039c4c181a5037600240dc80e7025602540b184471de50256004898303720254a0680c50b2608d46b3803083730024073812b034a06e4059842f2e2a36b43248593037e11541bb8162837f00244c180e7034a06ee936802a81cf00240738593037606e4ace816321a210a401541bb8012039c2c9898301d21f340b1415ba1a200aa073c00901ce260c96c8163012a056c20793cf1989039e0dd80e7037106ee0dd8ea902c506ee0048983012a06ec228863f02660bbc9a2802a837700244c180950772164c21e81bb099e52a4226835b09d234b4bb58414837700244c18095001200ac1dc92871a6a04cc9c1940481cf039cb28816281cf0024ace85930252039c5c241b98012473c5b241a580123bd20b1c009038d056e00492d916b2144c228845916ca00ac096812316dd053e1d58125a71a00aa091c0950672584207bc1c102160112075c00904b903660d2808da9ee09ea031c23d00dd0176004808c80b7018c018402f8c0e2b9a015d1cf001200bc4bb8b4d0a2a00ac5a28163024a503c091808f1682036c96c89e516921acc3a1874109c2181c57380eb01b24cca017c00902c600ac5a284c70a2e226c17c805b03762d3c0a7919708f6056c017840f0b0a1b1c02e81cb056e117a015c00912ee058c0158b4b00162d3c07b8b4d259e2d2496c940f168103de004816300562d2c0058b4f12ee06e400486ed09261bcc5838afd156a280435987d68057058c269802b001225dc5438b4c805700240dd8b4f12ee058c44d802b168249bc55a82e50f9a2d22015c0090a36056c96c817901ee00aa0ddc0090dde4c0c5a681b98012058c96993111692420c07541638012058c4bb81b92436016a0dcc00903722d3c004969b02c506e6004816312ee142444d80572d8214ca0b1c009239e2d1a09cc00905f903ae0048162811b09740374031a39e00c202bc2b5006500c60048057124e00c41de8509011a42cc50585330a62486c2608a11140a03ac22288fa80af002401883bd2a022852018c009239e134c02b8a0f25b2281c0188a050272284c28d853b08a229ac5044139801204e48e78057141e4b648be93ce806300248e7803100ae283c95f8a1303724c0c50841b98012473c02b8a0f257e284c01885d5255a48244fa405780ae00c40dc8009239e4b3c9698a130dde) (ReplayFast.packedGroup 6 0xa60208029017a03ac09c808303da02ec0d681010cd6371c1118dbe817b010411e80c6817700a402080bb0ce619ac3378dd70106380a05dc0290082381433d86751bb6381c041c139040d00a620e8041005e02ec0b3843d0106343c05e8ddb01d604e40d8817b036e36dc70286750ae2381c01481ef0699020e020866b1c1201043378673083a110c05d8167087a020c0758ddc810705ec05f8dd7010606d46e98db3014623ca05fc041027206ac0f781b7069a088c6de40bb8082107405d80bf034203ac09c866b0cde343468581ef035a064c1118cfe82cf332c020866f0cd605f46618cc9198e03ac09c81ef035a33041118cbe82c707046fd415d8256014c9ad802a82af11040ae415380ae00aa0a8c4430045005e00b869b0081051e0178152827f00bc01440f7805e03da09bc02f02b104d635180408077541c07f803a80b705bc34e804080a3016c028413180960142097d2d9008104b6062801c808b13340224129864e0102091c58b0181047609b80408233093c02040438086017c015406780ce024c2434041a39e010207cc4ab17c500ee0d3803a8113031407c407780ee022202ac4e700a9000605180008023028c00840df8146037a086c0a303ed03d60628e6881df028c0c440e9818a067a072c0a3087d0376051819681b7028c09740cb81460cca062c0a30395030e05182f481830da41a840b586d21792015c3a1005502a61cc802a814b0e6c01540a1868a00aa04cc4470055025e1c6802a81270d04015409186fe00aa047c5c70055021e2e5802a810b174c0154083872200aa038c3890055019e264802a80af0d74015404389aa00aa020c085005f034c017810d014100be03380570e06002c07f84d30086001c0a3802f001a028c398847b02d64c943bc82f5066619641fe82f303c900be0338043000e002c28a872d01064f3ca078747011e00bc020404380ce01c4094804280cf002c3338067001a1c54041c8df010101662d6805880cf199c02b87030016028c0bc847b02d60bd496e80ff09a602d4992809100ce096c1fe802b08de020a033c66700cd020e15b8897038d01e62ed802a80230044551801280e30fe4034c0b30151019e39880570e061de40b58f8f0b3e149407f84d3096e02cc072405b88b200aa02cc05b0061015e02c80a0809f028c0bc404b88a600aa00fc0a30566007a01ec0a3009d007e1428110801319e43358fdc8007007c9aa87a100064a7c264811701f600240b2804a804f05440528cbc8007000c09580268007000c115802726aa4a7c024858f297e01e405381350146149401e80f5009d00f6051801f0e4e00741068003045623d40c14003804e04149aa87270092163ca5f87a1099204d401e8003023100f639380490b1e52fc09a80a3007a032c0c5403d814600f4100801c807b38d40404027a6aa4a7c024858f297e01e43d084c900ce04d49aa80ef0e4e4a7c024858f297e01e43d0801f014616ec2578027007a04441008cbd0106021a01ed34f22ba020409a87350e660aecc0e4027a6aa1e8400f85bb026a03bca36959103b236aa00fc03d003e163c9aa87a1297e4a7c0388078803f3bec01e80a300ae1c9c2c592fd297e44bc038838d006201a400f816725c6009c04b8f6080d34a3c040929f0062024c0c892e3013206a401385ad2121007e0518187253e004c03480c1025648c4002c46b095e001407d801f01d9030603892bf01d5015e77d80a3003a0ccc17a8167207e15e491684cd00e20e34085803100ae18fc040802706ae025e82581992121015e367813080ab13d405383ec8067006c0404027827e05b42228040801b01548e7800d0302142401981d3240a5b94b8f802b039a058cb5286410189003602a91cf001a058c02b87cd039d00360198057039e074c00684970399003604b803300ae073c00684d103a6473cb8b96a521ae00c432094e104922fa40dd86fb01fe4a04075802718c1025e02b81cf047a00cc0e986470056110c04b81cd0cfe181c02b81cf00aa473c3e6940d02c6023c5734097805600cc32581d280af01548e7800725b207340e2816300ae00ac8e7812d024605d202bce19001b01548e78057030200cc04b800d25b2058c00381cd0102074c92780c3025a036c0308175164a119c25f83370392134c22c811d073606ec1aa8b2a812f00cc0e987eb0101015e040921b00a900ce02a91cf012e06040608055239e025c0c0805700664adc0e740c1a436020202bc0c100aa025c8e7818102ae42cc0ba80f12436461c040816300ae0c940e740c180aa473c015809724da060204bc09700aa04a40e791cf0f9a43440b1409780aa473c0158129039e1f34214816301d2073203fc44d005501568e780c08037006c051809702ee015436881950a4203740b89613006201fca0d8cde81bb0654290801b014605dc02a86d10026175c19686a301ba1dd422e419580aa1b4400986cd03460c5a00dc0a3012e0154368804d0d9e07b40ff8021107a51fc00d417780aa1b440098619062d015600e81670c52604c00e93a5003a059c02a8177071e1c7a08ac4d70055028e0518114831f0e7c015415da39e065208ac22f00dd03e61599260816f1154015400f815e003c0c7806a814702a400c83b3014101f627b82b080f75664015406d84020fc202fc35b0055016e2d385ab263a))) (q (ReplayFast.packedGroup 6 0x7bc2d48f61027e3eda00ec0190046010400c8023007e42440128d9701460ee401b80bb1ec205ec0168571007204fc3d58fb70f3201d400e4023807e006401984430046039c05d4025803200fc01280a3006a04a409a4035847a01bc012c019004a028c01a81190062081c0ff803f0032036401d40358032054405d80e7006900fe01f80430047006401a80230a32110c098403f807e06dc0318042807f010c0188249007e01ba021c12f01a5010611e8ffa80330064069402b80560102014c667005100fe33381d4807b199c1ea403b8d320102015c327005500de000806c806701bc057867b004500be02980a480570fc4000813c804f1a84017400581fa02840024019889201a2007c0f72b3a006a001c08f02a500060008035000204ac00c40018006163c0248115001e000489480a70a4a4b6428c8041004e002c01b809301ce02540258079008600ac05f815d096203cc01980cf2dc203e43549135028900de00185190b1e012408a853b0006163c02480c1001e00040139129026e045422483df006e120c3619387053a09bc213816502be03ec13986fb21e100de28c89210a7e042cc1380b8804f000c96c80410a4a003c000800d026e163c0248115014e020435c8027018216ac01d89212ac2041401b90a28077010404085ab0b1e000452794bd0bed00de2cc94bc804f056c001c0d30a8a034c00791290b1e01241a7811500061c9c013871f0101009e00791290b1e012408a834f01a6000c39381848007039c09b9641022e12d43928027084d000600080028033003c89481b101ce53248fc8146801f0064095800f029200c49aa80f11d5a020497180370a8e0b7416a8045002d00de9aa85170b1e01241a7854500a201042d6905080671c8c04884b6801f034c2c7804902924b640208031001e03042d78eb7016a17da007c1310b1e012408a8149083e029c27484eb07b60f9428e8031018200cc01b803b007a1a3401584b309622eec007403d8d32024420980b302c500ee0a4851d0b1e01240188115014e533401d806b015e0634023403787b60f9c1f2851d00662f54039403380820524018824900b900868e78020805f087c0204027805e075a010c02f007d007e01781be803b00bc04d401b805e069200bc02f0235004e017897c801300bc0554001818a005c000810f01e9000600b8009000203140138e708003005c29080c50026006c00080e5003e1cd45c580b10b1e009c08f401b80124b6402680170a420314009801d0036043407a92910b1600dc1d6813b049a048c02480211c55006e00e800925b2006c29080dd009a005c0628027010200cc02d803d0c9e008408082d9019900f60628017004e00cc02d80a3013e0074290800901ba004c12681231a421992019c0130afe0422010c42b02ad00760048013003a021c084401d8012148400b80a3003a009c0cd401d8012005ca2c4009802e0314004803300b604b400e8021009e45fa00ec0c5002e0024019805b0b3e010400e8081047a419429080e30126019c23f80a88067002400e80810082005c29080c5004e03d494883ad010600cc071865f028900ce0868f0d0125002600b8009004e03d401083ad075e0742004c041002e031400485950285002601781590066015c020823d00e20584051814d002e031402a80ad003a14840098089056600f4a1780f31cce033c721924d03ae197c00440718066028c02b814d003a010400b801300e2110c0478089007a4402038c041047a005c0684057818a010411e8017027a0554051809d0a4203140a0857f0066004c0478108807b1484062824d1bbe4c82019c01d018a028c07581732bea00cc04e81d08067005c062810d225204f2013c0a301790026823800920923f5a00ec071007a00bc0ac8017018a028c009928f01d2007439a8b8b01621b34b0982ab013a027c09983150bf603540608102802f00bc0518021025a1acc0ac80170062009c01981f30221009e96c802700360b6c0404033806600bc00b803102b2020416d8041025a1accb184033806600f609680210a421b3c73380ef01d213dc27882b08067031c01785fb02b1009e96c80b7003600cc3888080802f009c06280a3002e093c09e809d0a42008407780e901b601f200bc02f004e05640968021018e148406280a301de03a427b84f10bf6005c01b8b39013a0ac200bc02f018e009c0ac80710bf603a439984f7025a00840098099002e024c36c847f00ae00f2038c12d0d9a031c2508076804f028c01081f301be00bc051814b004207cc096858d03d2056406380c501c2009c060928f08fa020403892d9008216ac05c802f251e028c0f48159002605a413080d70bfe022c0eb40718d6601c401781a7025609140eb80c880e300bc04084c52c82075c3898711281616ac08e4027809601c404b812b271e044c07d802681c304b42c68483006e01c40704115822a13340604111a252037a03bc12100ed015e0738057011e063a084c2b301d1038607480130e6a1ccc07086e68207015c887401781d213c402780c5021e03bc29080a30dce038c2bf81270c5e43940f6801681ab004c06a81031cc1031e09680e90e6a031a080c02f034a20bc05540338b5e16c40198040818f1aac0fd8020817f12cc084802a817b07b40104007800e010205dc66701d5020e27484f90221) (q (ReplayFast.packedGroup 4 0x145c006800b01020004001c6b30d72275409b4001804a002c03f802b0a2e131c006851100660074073807b005e000c0428337001e0a7c01d9095000200dc002811680630064014800d0022002400580390101007600e8034805300940088009005605ac06580c30e62007c03286410552181c00580810046011c00d8045005100660a3971f00490046012872f0022051c28292b08023009400c803f0036007c39791c713ba1da400b80810dda0044559957b1ea200c4009885700fd006600c8024807348d400940358062020401a8710804b473c012401980820032007c587007a00e40924007800e0064007404782fe001a022c059000d010e190800680834fbc003403f892e001a01ec03d000d00ee1e780068073001c00c94e4806f006439340358b5a001a019c609000d00b621a8006805710f400340298cfa001a013c5ab000d009600c80f6804708f400340218d06001e069800700d1007601080808033006401280a3003a00ac0118119006e00fc0188027011a006401280a3003a00ac01b8860804f028c00e8129004a0064015803701da50d4011c0a3003a0064094803f0075007601f8019003a008c05d8026804705ec00e80190052008c0a740298166007400c8029020d008e2218025014600fc00c83b9004e20046cb9091006e) (ReplayFast.packedGroup 3 0x473c0128005028e000c0008007258a0184021400785d20202002c00300220024002952f0019001600880090016020401c80110012002c0408003098e465c0068007004a00cc31f841d00fe009c0024003804a004400480030c0e00cc006816b0255000e09580110012002c04080250006009c016800580460082001c01100120004381812b00a6000c07f801500fe001a001c05f000d000600c8017000200a400680110012002c04086f1000a006c02f84c5004e48d40098517000500161fc80068003001c00c80310a2e00a400680170022002400580810de2007c00084c5004e000e001870e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35436 : (runProg 6 (evenMask 217) (s35436,get4 s35436 0) p35436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h29 h30 h64 h72 h76 h78 h79 h87 h92 h93 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u12 := (R u76 Z565 76)
  have u31 := (R u29 (R u23 (R u15 Z1586 15) 23) 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u143 := (R (R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u31 31) u47 47)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s35436 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4156 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1134,Z5361,Z1134,Z1134⟩,⟨(R (R (R Z2020 u7 7) u47 47) u167 167),Z5870,(R (R (R Z2020 u7 7) u47 47) u167 167),(R (R (R Z2020 u7 7) u47 47) u167 167)⟩,⟨(R u113 Z2725 113),(R (R (R Z7162 u7 7) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4468,(R (R (R Z7814 u31 31) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1311,Z5486,Z1311,Z1311⟩,⟨Z2200,Z6518,Z2200,Z2200⟩,⟨(R (R Z2865 u64 64) u184 184),(R (R Z7289 u64 64) u128 128),(R (R Z2865 u64 64) u184 184),(R (R Z2865 u64 64) u184 184)⟩⟩,⟨⟨(R u107 Z554 107),Z4696,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5665,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨Z2329,(R Z6888 u7 7),Z2329,Z2329⟩,⟨(R u107 Z3042 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z992,(R Z5153 u78 78),Z992,Z992⟩,⟨Z1867,Z5785,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3263,(R Z7534 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,(R Z4188 u78 78),(R Z7709 u31 31),Z35⟩,⟨(R u23 Z1155 23),Z5402,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2051,(R (R Z6130 u7 7) u92 92),Z2051,Z2051⟩,⟨Z2769,Z7190,Z2769,Z2769⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4560,(R (R Z7847 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1352,Z5505,Z1352,Z1352⟩,⟨(R u107 Z2229 107),Z6638,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2891 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u142 142),(R Z5073 u78 78),(R (R (R Z693 u13 13) u16 16) u142 142),(R (R (R Z693 u13 13) u16 16) u142 142)⟩,⟨(R Z1672 u92 92),Z5686,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u109 Z2363 109),(R Z6918 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1008,(R Z5169 u78 78),Z1008,Z1008⟩,⟨Z1888,Z5808,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R (R Z7054 u7 7) u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3418,(R (R Z7587 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4320,(R (R Z7746 u31 31) u92 92),(R u65 Z67 65)⟩,⟨Z1216,Z5434,Z1216,Z1216⟩,⟨(R u8 Z2067 8),(R Z6278 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2787,(R Z7228 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u136 136),Z4588,(R (R (R u8 (R Z374 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u136 136)⟩,⟨(R Z1408 u92 92),Z5614,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2247 43),(R Z6735 u7 7),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,(R Z7340 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z904,(R Z5095 u78 78),Z904,Z904⟩,⟨Z1768,Z5753,Z1768,Z1768⟩,⟨(R Z2485 u128 128),(R Z6938 u31 31),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R (R Z3180 u30 30) u64 64) u190 190),(R (R Z7445 u31 31) u92 92),(R (R (R Z3180 u30 30) u64 64) u190 190),(R (R (R Z3180 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5185 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1956,Z5828,Z1956,Z1956⟩,⟨Z2661,(R (R (R Z7094 u7 7) u64 64) u128 128),Z2661,Z2661⟩,⟨Z3637,(R Z7634 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z4368,(R (R (R Z7781 u30 30) u64 64) u128 128),Z141⟩,⟨Z1254,Z5466,Z1254,Z1254⟩,⟨(R Z2099 u72 72),Z6354,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2837 u87 87),(R Z7251 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z478,Z4648,Z478,Z478⟩,⟨(R Z1439 u12 12),Z5638,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2309 45),(R Z6829 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2993,(R (R Z7366 u16 16) u30 30),Z2993,Z2993⟩⟩,⟨⟨Z936,(R Z5125 u78 78),Z936,Z936⟩,⟨(R u107 Z1827 107),Z5769,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),(R Z6972 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3209,(R (R Z7478 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z1107,Z5324,Z1107,Z1107⟩,⟨Z1984,Z5854,Z1984,Z1984⟩,⟨Z2677,(R (R Z7120 u7 7) u31 31),Z2677,Z2677⟩,⟨Z3845,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4164 u78 78),(R (R Z7687 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1138,Z5375,Z1138,Z1138⟩,⟨Z2028,Z6042,Z2028,Z2028⟩,⟨Z2748,(R (R (R Z7169 u7 7) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z237 65),Z4484,(R (R Z7829 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1321,Z5492,Z1321,Z1321⟩,⟨Z2204,(R Z6546 u92 92),Z2204,Z2204⟩,⟨Z2870,(R Z7296 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u76 Z596 76),Z4702,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5669,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u45 Z2333 45),(R Z6895 u7 7),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3052,(R Z7402 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z996,(R Z5157 u78 78),Z996,Z996⟩,⟨Z1874,Z5789,Z1874,Z1874⟩,⟨(R u113 Z2555 113),(R Z7014 u31 31),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3324,Z7546,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4268,Z7724,(R u1 Z39 1)⟩,⟨(R (R (R u23 (R Z1173 u7 7) 23) u31 31) u151 151),Z5407,(R (R (R u23 (R Z1173 u7 7) 23) u31 31) u151 151),(R (R (R u23 (R Z1173 u7 7) 23) u31 31) u151 151)⟩,⟨Z2055,(R Z6150 u7 7),Z2055,Z2055⟩,⟨Z2774,(R Z7194 u31 31),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),Z4566,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1356 u92 92),Z5590,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z822 76),(R Z5080 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5694,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6924 u16 16) u31 31),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3105,(R Z7426 u31 31),Z3105,Z3105⟩⟩,⟨⟨Z1019,(R Z5173 u78 78),Z1019,Z1019⟩,⟨Z1913,Z5814,Z1913,Z1913⟩,⟨Z2640,(R (R (R Z7059 u7 7) u16 16) u30 30),Z2640,Z2640⟩,⟨Z3493,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,(R Z7756 u92 92),(R u65 Z71 65)⟩,⟨(R u8 Z1220 8),Z5439,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2077,Z6302,Z2077,Z2077⟩,⟨(R u23 Z2797 23),Z7234,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5620,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z6744 u7 7),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2979,(R Z7347 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z920,(R Z5099 u78 78),Z920,Z920⟩,⟨Z1775,Z5757,Z1775,Z1775⟩,⟨(R u49 Z2496 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3184 u30 30) u64 64) u190 190),(R Z7451 u92 92),(R (R (R Z3184 u30 30) u64 64) u190 190),(R (R (R Z3184 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5189 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1965 u166 166),Z5832,(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨Z2665,(R Z7104 u7 7),Z2665,Z2665⟩,⟨Z3756,Z7638,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4432,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1278,Z5470,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6448 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,(R Z7263 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z488 76),Z4664,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u157 157),Z5642,(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u157 157)⟩,⟨(R u109 Z2315 109),(R Z6849 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,(R (R Z7373 u16 16) u31 31),Z2997,Z2997⟩⟩,⟨⟨Z960,(R Z5130 u78 78),Z960,Z960⟩,⟨Z1837,Z5773,Z1837,Z1837⟩,⟨Z2522,Z6978,Z2522,Z2522⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191),(R (R Z7488 u64 64) u128 128),(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191),(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191)⟩⟩,⟨⟨Z1122,Z5342,Z1122,Z1122⟩,⟨Z1988,Z5858,Z1988,Z1988⟩,⟨Z2681,(R (R Z7133 u7 7) u92 92),Z2681,Z2681⟩,⟨Z3868,(R Z7660 u31 31),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4172 u78 78),(R Z7695 u92 92),(R u65 Z25 65)⟩,⟨Z1142,Z5379,Z1142,Z1142⟩,⟨Z2041,(R Z6072 u31 31),Z2041,Z2041⟩,⟨Z2756,(R Z7175 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u8 Z258 8),Z4494,(R (R Z7836 u64 64) u128 128),(R u8 Z258 8)⟩,⟨Z1338,Z5497,Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z7301 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4708,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R (R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64) u160 160),Z5675,(R (R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u45 Z2337 45),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3074 u64 64) u188 188),Z7411,(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨Z1000,(R Z5161 u78 78),Z1000,Z1000⟩,⟨Z1879,Z5794,Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,(R Z7570 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,(R (R Z7729 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u23 Z1205 23),Z5411,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u8 Z2059 8),Z6206,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2778,Z7215,Z2778,Z2778⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4572,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,Z5595,Z1362,Z1362⟩,⟨(R u107 Z2238 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,(R Z7330 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5085 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5698,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z6928 u16 16),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176)⟩,⟨(R u109 Z3134 109),(R (R Z7433 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1027,(R Z5177 u78 78),Z1027,Z1027⟩,⟨(R u109 Z1930 109),Z5818,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,(R (R (R (R Z7067 u7 7) u16 16) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3506,(R Z7610 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4340,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨Z1242,Z5446,Z1242,Z1242⟩,⟨Z2083,(R Z6320 u31 31),Z2083,Z2083⟩,⟨Z2818,(R Z7238 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z440 65),Z4624,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,Z5625,Z1418,Z1418⟩,⟨(R u107 Z2274 107),(R Z6775 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2985,(R (R (R Z7354 u16 16) u31 31) u92 92),Z2985,Z2985⟩⟩,⟨⟨Z924,(R Z5117 u78 78),Z924,Z924⟩,⟨Z1781,Z5761,Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z6960,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3201,(R Z7459 u30 30),Z3201,Z3201⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5314,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1970,Z5836,Z1970,Z1970⟩,⟨Z2669,(R (R Z7110 u7 7) u31 31),Z2669,Z2669⟩,⟨Z3795,(R (R Z7642 u64 64) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4448,(R Z7791 u30 30),(R u76 Z187 76)⟩,⟨(R Z1301 u93 93),Z5475,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6458 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,(R (R (R Z7271 u31 31) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z501 76),Z4674,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1560,Z5646,Z1560,Z1560⟩,⟨(R u109 Z2320 109),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z983 u87 87),(R Z5135 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1853,Z5777,Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6988,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3248,Z7507,Z3248,Z3248⟩⟩,⟨⟨Z1126,Z5350,Z1126,Z1126⟩,⟨Z1992,Z5862,Z1992,Z1992⟩,⟨(R u49 Z2700 49),(R (R Z7142 u7 7) u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨(R Z4132 u78 78),(R (R (R Z7666 u31 31) u64 64) u128 128),(R Z4132 u78 78),(R Z4132 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4180 u78 78),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1146,Z5394,Z1146,Z1146⟩,⟨Z2047,Z6094,Z2047,Z2047⟩,⟨Z2762,(R Z7184 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z267,Z4508,(R (R Z7841 u64 64) u128 128),Z267⟩,⟨Z1342,Z5501,Z1342,Z1342⟩,⟨(R (R (R u43 Z2225 43) u47 47) u171 171),(R Z6616 u31 31),(R (R (R u43 Z2225 43) u47 47) u171 171),(R (R (R u43 Z2225 43) u47 47) u171 171)⟩,⟨(R Z2887 u128 128),(R Z7307 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4724,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1653,Z5682,Z1653,Z1653⟩,⟨(R u109 Z2357 109),(R Z6909 u31 31),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,(R Z7415 u31 31),Z3080,Z3080⟩⟩,⟨⟨Z1004,(R Z5165 u78 78),Z1004,Z1004⟩,⟨Z1884,Z5803,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3378,(R Z7579 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,(R (R Z7739 u30 30) u92 92),(R u65 Z63 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5415,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2063,(R Z6244 u16 16),Z2063,Z2063⟩,⟨Z2783,Z7223,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z365 8),Z4580,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1397,Z5610,Z1397,Z1397⟩,⟨Z2242,(R Z6722 u30 30),Z2242,Z2242⟩,⟨Z2959,(R (R Z7334 u16 16) u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5090 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,Z5702,Z1742,Z1742⟩,⟨Z2479,Z6934,Z2479,Z2479⟩,⟨(R u109 Z3145 109),Z7440,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5181 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1943,Z5824,Z1943,Z1943⟩,⟨Z2653,(R (R (R Z7081 u7 7) u64 64) u128 128),Z2653,Z2653⟩,⟨Z3582,(R (R Z7626 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z126 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5451,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2092,Z6334,Z2092,Z2092⟩,⟨Z2830,Z7246,Z2830,Z2830⟩⟩,⟨⟨Z455,Z4636,Z455,Z455⟩,⟨Z1426,Z5630,Z1426,Z1426⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6807,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2989,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z931,(R Z5121 u78 78),Z931,Z931⟩,⟨(R u43 Z1793 43),Z5765,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3205 u128 128),(R (R (R Z7467 u31 31) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1099,Z5319,Z1099,Z1099⟩,⟨Z1979,Z5844,Z1979,Z1979⟩,⟨Z2673,(R Z7114 u7 7),Z2673,Z2673⟩,⟨Z3813,(R Z7647 u92 92),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4456,(R Z7797 u31 31),(R u1 Z213 1)⟩,⟨(R Z1306 u93 93),Z5479,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2177 u170 170),(R (R Z6490 u64 64) u128 128),(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨Z2856,Z7284,Z2856,Z2856⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4684,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5651,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z988 u87 87),(R Z5149 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1862 u164 164),Z5781,(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨(R u49 Z2530 49),(R Z6999 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R (R Z7522 u30 30) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1130,Z5356,Z1130,Z1130⟩,⟨Z1996,Z5866,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R Z7150 u7 7) u31 31),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z4144 u78 78),Z7675,(R Z4144 u78 78),(R Z4144 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4158 u78 78),Z7682,(R u1 Z18 1)⟩,⟨Z1135,Z5362,Z1135,Z1135⟩,⟨(R (R (R Z2021 u7 7) u47 47) u167 167),Z5871,(R (R (R Z2021 u7 7) u47 47) u167 167),(R (R (R Z2021 u7 7) u47 47) u167 167)⟩,⟨(R u113 Z2726 113),(R Z7163 u7 7),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4474,(R (R (R Z7817 u31 31) u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1315,Z5487,Z1315,Z1315⟩,⟨Z2201,Z6520,Z2201,Z2201⟩,⟨(R (R Z2866 u64 64) u184 184),(R (R Z7292 u64 64) u128 128),(R (R Z2866 u64 64) u184 184),(R (R Z2866 u64 64) u184 184)⟩⟩,⟨⟨(R u107 Z558 107),Z4698,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5666,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2330 45),(R Z6889 u7 7),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z993,(R Z5154 u78 78),Z993,Z993⟩,⟨Z1869,Z5786,Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R Z7009 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R Z7710 u31 31),(R u1 Z36 1)⟩,⟨(R u23 Z1161 23),Z5403,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2052,(R (R Z6132 u7 7) u92 92),Z2052,Z2052⟩,⟨Z2771,Z7191,Z2771,Z2771⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4562,(R (R Z7848 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1353,Z5506,Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z6646,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2892 u128 128),(R Z7320 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R (R Z694 u13 13) u16 16) u30 30) u142 142),(R Z5075 u78 78),(R (R (R (R Z694 u13 13) u16 16) u30 30) u142 142),(R (R (R (R Z694 u13 13) u16 16) u30 30) u142 142)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5687,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2381 u78 78),(R Z6919 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3102 u92 92),Z7423,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1009,(R Z5170 u78 78),Z1009,Z1009⟩,⟨Z1889,Z5809,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R (R Z7055 u7 7) u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3420,(R (R Z7589 u31 31) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨(R u8 Z1217 8),Z5435,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2068 8),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u23 Z2794 23),(R Z7229 u30 30),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u136 136),Z4590,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u136 136)⟩,⟨(R Z1409 u92 92),Z5615,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6736 u7 7),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z905,(R Z5096 u78 78),Z905,Z905⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨(R Z2486 u128 128),Z6940,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R (R Z3181 u30 30) u64 64) u190 190),(R Z7447 u92 92),(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩⟩,⟨⟨Z1042,(R Z5186 u78 78),Z1042,Z1042⟩,⟨Z1959,Z5829,Z1959,Z1959⟩,⟨Z2662,(R Z7101 u7 7),Z2662,Z2662⟩,⟨Z3639,(R Z7635 u31 31),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4422,(R Z7782 u30 30),(R u8 Z160 8)⟩,⟨(R u29 Z1255 29),Z5467,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2100 u72 72),(R Z6372 u31 31),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2838 u87 87),(R Z7253 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z480 u12 12),Z4652,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31) u157 157),Z5639,(R (R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31) u157 157),(R (R (R (R u29 (R Z1487 u13 13) 29) u30 30) u31 31) u157 157)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u173 173),(R Z6831 u31 31),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u173 173),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u173 173)⟩,⟨Z2994,(R (R Z7368 u16 16) u30 30),Z2994,Z2994⟩⟩,⟨⟨(R u23 Z941 23),(R Z5126 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1828 107),Z5770,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),(R Z6973 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3210 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1108,Z5325,Z1108,Z1108⟩,⟨Z1985,Z5855,Z1985,Z1985⟩,⟨Z2678,(R Z7121 u7 7),Z2678,Z2678⟩,⟨Z3848,(R Z7654 u30 30),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u78 78),(R (R Z7689 u31 31) u92 92),(R u65 Z22 65)⟩,⟨Z1139,Z5376,Z1139,Z1139⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨Z2749,(R (R (R Z7171 u7 7) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),Z4488,(R (R Z7832 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1322,Z5493,Z1322,Z1322⟩,⟨Z2205,(R Z6552 u92 92),Z2205,Z2205⟩,⟨Z2872,(R (R Z7297 u16 16) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z602 76),Z4703,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5670,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2334 45),(R Z6896 u7 7),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,(R Z7403 u31 31),Z3067,Z3067⟩⟩,⟨⟨Z997,(R Z5158 u78 78),Z997,Z997⟩,⟨Z1875,Z5791,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3326,Z7567,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R (R Z7726 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1201,Z5408,Z1201,Z1201⟩,⟨(R u8 Z2056 8),(R Z6160 u7 7),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2775,Z7196,Z2775,Z2775⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4567,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1357 u92 92),Z5592,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2235 107),Z6694,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),(R Z7325 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),(R Z5082 u78 78),(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨Z1678,Z5695,Z1678,Z1678⟩,⟨Z2435,(R Z6925 u16 16),Z2435,Z2435⟩,⟨(R u45 Z3108 45),Z7429,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1021,(R Z5174 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1918 109),Z5815,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,(R (R (R Z7060 u7 7) u16 16) u31 31),Z2645,Z2645⟩,⟨Z3495,(R Z7601 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z4331,(R (R (R Z7758 u64 64) u92 92) u128 128),Z87⟩,⟨(R u8 Z1221 8),Z5440,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2078,Z6304,Z2078,Z2078⟩,⟨(R u23 Z2807 23),Z7235,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z429 u13 13) u137 137),Z4604,(R (R Z429 u13 13) u137 137),(R (R Z429 u13 13) u137 137)⟩,⟨Z1414,Z5621,Z1414,Z1414⟩,⟨(R u107 Z2271 107),(R Z6745 u7 7),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2982,(R Z7349 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z921,(R Z5100 u78 78),Z921,Z921⟩,⟨Z1778,Z5758,Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R Z6949 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5190 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1967 u166 166),Z5833,(R Z1967 u166 166),(R Z1967 u166 166)⟩,⟨Z2666,(R Z7107 u7 7),Z2666,Z2666⟩,⟨Z3765,Z7639,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z177,Z4434,(R Z7787 u30 30),Z177⟩,⟨Z1283,Z5471,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6452,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z489 76),Z4666,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R u29 (R Z1492 u13 13) 29) u31 31) u157 157),Z5643,(R (R (R u29 (R Z1492 u13 13) 29) u31 31) u157 157),(R (R (R u29 (R Z1492 u13 13) 29) u31 31) u157 157)⟩,⟨(R u109 Z2316 109),(R Z6850 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2998,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z970,(R Z5132 u78 78),Z970,Z970⟩,⟨Z1841,Z5774,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z6979,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191),(R Z7502 u92 92),(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191),(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191)⟩⟩,⟨⟨Z1123,Z5344,Z1123,Z1123⟩,⟨Z1989,Z5859,Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7136 u7 7) u64 64) u92 92) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3946,(R Z7662 u31 31),Z3946,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4174 u78 78),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z26 65)⟩,⟨Z1143,Z5380,Z1143,Z1143⟩,⟨Z2043,Z6074,Z2043,Z2043⟩,⟨Z2757,(R Z7177 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z261 8),Z4496,Z7837,(R u8 Z261 8)⟩,⟨Z1339,Z5498,Z1339,Z1339⟩,⟨(R u43 Z2213 43),(R Z6586 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z7303 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z613 76),Z4712,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64) u160 160),Z5676,(R (R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u45 Z2338 45),Z6904,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3075 u64 64) u188 188),Z7412,(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨Z1001,(R Z5162 u78 78),Z1001,Z1001⟩,⟨Z1880,Z5795,Z1880,Z1880⟩,⟨(R u49 Z2579 49),Z7022,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,Z7574,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R (R Z7732 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u23 Z1206 23),Z5412,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2060,Z6218,Z2060,Z2060⟩,⟨Z2780,Z7216,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4574,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1383 u31 31) u155 155),Z5596,(R (R Z1383 u31 31) u155 155),(R (R Z1383 u31 31) u155 155)⟩,⟨(R u107 Z2239 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5699,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R Z6930 u16 16),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176)⟩,⟨(R u109 Z3137 109),(R Z7434 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1028,(R Z5178 u78 78),Z1028,Z1028⟩,⟨(R u109 Z1931 109),Z5819,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R Z7070 u7 7),Z2650,Z2650⟩,⟨Z3553,(R (R (R Z7611 u31 31) u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4344,(R Z7763 u92 92),(R u65 Z117 65)⟩,⟨Z1245,Z5448,Z1245,Z1245⟩,⟨Z2086,Z6326,Z2086,Z2086⟩,⟨Z2819,(R Z7240 u31 31),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z443 65),Z4626,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1420,Z5627,Z1420,Z1420⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2986,(R (R Z7356 u16 16) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z926,(R Z5118 u78 78),Z926,Z926⟩,⟨Z1782,Z5762,Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z6961 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3202,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1095,Z5315,Z1095,Z1095⟩,⟨Z1973,Z5837,Z1973,Z1973⟩,⟨Z2670,(R Z7111 u7 7),Z2670,Z2670⟩,⟨Z3799,(R (R Z7643 u30 30) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4450,(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R Z1302 u93 93),Z5476,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2155,(R Z6462 u31 31),Z2155,Z2155⟩,⟨Z2850,(R (R Z7277 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R Z510 u78 78),Z4676,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1563,Z5647,Z1563,Z1563⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3018 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z984 u87 87),(R Z5136 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1856,Z5778,Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3250,(R (R Z7511 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨Z1127,Z5351,Z1127,Z1127⟩,⟨Z1993,Z5863,Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7144 u7 7) u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4138 u78 78),Z7667,(R Z4138 u78 78),(R Z4138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4182 u78 78),(R Z7705 u31 31),(R u65 Z30 65)⟩,⟨Z1147,Z5396,Z1147,Z1147⟩,⟨Z2048,(R (R Z6098 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2763,(R Z7186 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z272,Z4554,(R (R Z7842 u64 64) u128 128),Z272⟩,⟨Z1343,Z5502,Z1343,Z1343⟩,⟨(R u107 Z2226 107),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2888 u128 128),(R (R Z7311 u16 16) u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4728,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1654,Z5683,Z1654,Z1654⟩,⟨(R u109 Z2358 109),Z6913,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3092,Z7417,Z3092,Z3092⟩⟩,⟨⟨Z1005,(R Z5166 u78 78),Z1005,Z1005⟩,⟨Z1885,Z5804,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3380,(R Z7580 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4310,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z64 65)⟩,⟨(R u23 Z1210 23),Z5417,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u8 Z2064 8),(R Z6246 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2784,Z7225,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z366 8),Z4582,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1401,Z5611,Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2962,(R (R Z7335 u16 16) u31 31),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5092 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5703,Z1754,Z1754⟩,⟨(R Z2482 u128 128),Z6935,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3153 u93 93),Z7442,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z5182 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1947,Z5825,Z1947,Z1947⟩,⟨Z2654,(R Z7083 u7 7),Z2654,Z2654⟩,⟨Z3613,(R (R Z7629 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5453,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2096,Z6336,Z2096,Z2096⟩,⟨Z2834,(R (R Z7247 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z459,Z4640,Z459,Z459⟩,⟨Z1428,Z5631,Z1428,Z1428⟩,⟨(R u45 Z2299 45),(R Z6820 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R (R Z7362 u16 16) u30 30) u31 31),Z2990,Z2990⟩⟩,⟨⟨Z932,(R Z5122 u78 78),Z932,Z932⟩,⟨(R u107 Z1815 107),Z5766,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6967,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3206 u128 128),Z7468,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1101,Z5321,Z1101,Z1101⟩,⟨Z1980,Z5845,Z1980,Z1980⟩,⟨Z2674,(R Z7115 u7 7),Z2674,Z2674⟩,⟨Z3816,(R Z7648 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4460,(R (R (R Z7802 u31 31) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨(R Z2178 u170 170),(R (R Z6492 u64 64) u128 128),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨Z2859,(R (R Z7286 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4688,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5652,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2326 109),(R (R Z6885 u7 7) u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3035 107),(R Z7392 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z989,(R Z5150 u78 78),Z989,Z989⟩,⟨(R Z1863 u164 164),Z5782,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨(R u49 Z2532 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),(R (R Z7523 u31 31) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1131,Z5357,Z1131,Z1131⟩,⟨Z1997,Z5867,Z1997,Z1997⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7151 u7 7) u31 31) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨(R Z4150 u78 78),(R (R Z7677 u64 64) u128 128),(R Z4150 u78 78),(R Z4150 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4160 u78 78),(R (R Z7684 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1136,Z5373,Z1136,Z1136⟩,⟨Z2025,Z5872,Z2025,Z2025⟩,⟨Z2731,(R Z7164 u7 7),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4476,(R (R Z7822 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1316,Z5489,Z1316,Z1316⟩,⟨Z2202,(R (R Z6530 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2867,(R Z7294 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z592 76),Z4700,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1621 u79 79) u93 93),Z5667,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u45 Z2331 45),(R (R Z6892 u7 7) u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3045 107),Z7399,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z994,(R Z5155 u78 78),Z994,Z994⟩,⟨Z1870,Z5787,Z1870,Z1870⟩,⟨(R u113 Z2553 113),(R Z7010 u31 31),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R Z7543 u31 31),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4256,(R (R (R Z7711 u31 31) u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R (R (R u23 (R Z1169 u7 7) 23) u31 31) u151 151),Z5405,(R (R (R u23 (R Z1169 u7 7) 23) u31 31) u151 151),(R (R (R u23 (R Z1169 u7 7) 23) u31 31) u151 151)⟩,⟨(R u8 Z2053 8),(R (R Z6134 u7 7) u30 30),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2772,(R Z7192 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R Z296 u72 72),Z4564,(R (R Z7850 u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R Z1354 u92 92),Z5507,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R Z7321 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R (R Z695 u13 13) u16 16) u30 30) u142 142),(R Z5076 u78 78),(R (R (R (R Z695 u13 13) u16 16) u30 30) u142 142),(R (R (R (R Z695 u13 13) u16 16) u30 30) u142 142)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5689,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7424 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1016,(R Z5171 u78 78),Z1016,Z1016⟩,⟨Z1890,Z5810,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z7056 u7 7) u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R Z7593 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4324,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z69 65)⟩,⟨(R u8 Z1218 8),Z5437,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2069 8),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2795,(R Z7230 u31 31),Z2795,Z2795⟩⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u136 136),Z4592,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u136 136)⟩,⟨(R Z1410 u92 92),Z5616,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6739 u7 7) u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2976,(R (R Z7344 u16 16) u30 30),Z2976,Z2976⟩⟩,⟨⟨Z906,(R Z5097 u78 78),Z906,Z906⟩,⟨Z1772,Z5755,Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6942,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3182 u30 30) u64 64) u190 190),(R Z7448 u92 92),(R (R (R Z3182 u30 30) u64 64) u190 190),(R (R (R Z3182 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z5187 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1962,Z5830,Z1962,Z1962⟩,⟨Z2663,(R Z7102 u7 7),Z2663,Z2663⟩,⟨Z3641,Z7636,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4424,(R Z7783 u30 30),(R Z165 u12 12)⟩,⟨(R u29 Z1266 29),Z5468,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2101 u72 72),(R (R Z6400 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2839 u87 87),(R Z7255 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z483 u12 12),Z4656,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u157 157),Z5640,(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u157 157),(R (R (R (R u29 (R Z1489 u13 13) 29) u30 30) u31 31) u157 157)⟩,⟨(R u109 Z2313 109),(R (R Z6840 u31 31) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2995,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u23 Z953 23),(R Z5128 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1830 107),Z5771,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),(R Z6974 u31 31),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3211,Z7484,Z3211,Z3211⟩⟩,⟨⟨Z1111,Z5326,Z1111,Z1111⟩,⟨Z1986,Z5856,Z1986,Z1986⟩,⟨Z2679,(R (R (R Z7129 u7 7) u31 31) u92 92),Z2679,Z2679⟩,⟨Z3854,(R Z7656 u30 30),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u78 78),(R Z7691 u92 92),(R u65 Z23 65)⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z2032,Z6058,Z2032,Z2032⟩,⟨Z2750,(R (R (R Z7172 u7 7) u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z244,Z4490,Z7833,Z244⟩,⟨Z1323,Z5494,Z1323,Z1323⟩,⟨Z2206,(R Z6556 u92 92),Z2206,Z2206⟩,⟨Z2873,(R (R Z7298 u16 16) u30 30),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z604 76),Z4704,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1625,Z5671,Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z6897 u7 7),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3068,Z7406,Z3068,Z3068⟩⟩,⟨⟨Z998,(R Z5159 u78 78),Z998,Z998⟩,⟨Z1876,Z5792,Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z7016,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R Z7568 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4276,Z7727,(R u1 Z41 1)⟩,⟨(R u23 Z1202 23),Z5409,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2057,(R (R (R Z6166 u7 7) u64 64) u128 128),Z2057,Z2057⟩,⟨Z2776,Z7200,Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4568,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1359 u92 92),Z5593,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2236 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),(R Z7327 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5083 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5696,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z6926 u16 16),(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7430,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1022,(R Z5175 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1924 109),Z5816,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R (R Z7062 u7 7) u16 16),Z2646,Z2646⟩,⟨Z3496,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4332,(R Z7759 u92 92),(R u1 Z91 1)⟩,⟨Z1238,Z5442,Z1238,Z1238⟩,⟨Z2080,(R Z6312 u92 92),Z2080,Z2080⟩,⟨Z2815,Z7236,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z4608,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,Z5622,Z1415,Z1415⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R (R Z6747 u7 7) u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2983,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z922,(R Z5101 u78 78),Z922,Z922⟩,⟨Z1779,Z5759,Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3191,(R Z7456 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5191 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1968 u166 166),Z5834,(R Z1968 u166 166),(R Z1968 u166 166)⟩,⟨Z2667,(R (R Z7108 u7 7) u92 92),Z2667,Z2667⟩,⟨Z3793,Z7640,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4440,(R Z7788 u30 30),(R u76 Z181 76)⟩,⟨Z1284,Z5472,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6454 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,(R Z7268 u31 31),Z2844,Z2844⟩⟩,⟨⟨(R u76 Z499 76),Z4668,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1556,Z5644,Z1556,Z1556⟩,⟨(R u109 Z2317 109),(R Z6851 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R Z7377 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z971,(R Z5133 u78 78),Z971,Z971⟩,⟨Z1849,Z5775,Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191),(R Z7503 u30 30),(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191),(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191)⟩⟩,⟨⟨Z1124,Z5347,Z1124,Z1124⟩,⟨Z1990,Z5860,Z1990,Z1990⟩,⟨(R u49 Z2686 49),(R (R (R Z7137 u7 7) u30 30) u31 31),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨(R Z4126 u78 78),(R Z7663 u31 31),(R Z4126 u78 78),(R Z4126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4176 u78 78),(R (R Z7697 u30 30) u31 31),(R u65 Z27 65)⟩,⟨Z1144,Z5381,Z1144,Z1144⟩,⟨Z2044,Z6078,Z2044,Z2044⟩,⟨Z2759,(R (R Z7178 u16 16) u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u8 Z262 8),Z4504,Z7838,(R u8 Z262 8)⟩,⟨Z1340,Z5499,Z1340,Z1340⟩,⟨(R u43 Z2216 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R Z7305 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4716,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),Z5677,(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u45 Z2339 45),Z6905,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3077 u64 64) u188 188),(R Z7413 u92 92),(R (R Z3077 u64 64) u188 188),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨Z1002,(R Z5163 u78 78),Z1002,Z1002⟩,⟨Z1881,Z5797,Z1881,Z1881⟩,⟨(R u113 Z2602 113),Z7023,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,(R (R Z7577 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4300,(R (R Z7735 u30 30) u92 92),(R u1 Z45 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5413,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2061,(R (R Z6230 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2781,(R Z7217 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4576,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1385 u31 31) u155 155),Z5608,(R (R Z1385 u31 31) u155 155),(R (R Z1385 u31 31) u155 155)⟩,⟨(R u107 Z2240 107),(R Z6713 u7 7),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2957,(R Z7332 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5700,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176)⟩,⟨(R u109 Z3139 109),(R Z7436 u31 31),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1031,(R Z5179 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1936 109),Z5821,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,(R (R Z7073 u7 7) u30 30),Z2651,Z2651⟩,⟨Z3560,Z7619,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4346,(R Z7764 u92 92),(R u65 Z118 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5449,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2087,Z6328,Z2087,Z2087⟩,⟨Z2821,Z7242,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z446 65),Z4628,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,Z5628,Z1422,Z1422⟩,⟨(R u107 Z2276 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2987,(R (R Z7358 u16 16) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z927,(R Z5119 u78 78),Z927,Z927⟩,⟨Z1784,Z5763,Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z6962 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3203,(R Z7464 u31 31),Z3203,Z3203⟩⟩,⟨⟨Z1096,Z5317,Z1096,Z1096⟩,⟨Z1975,Z5839,Z1975,Z1975⟩,⟨Z2671,(R Z7112 u7 7),Z2671,Z2671⟩,⟨Z3800,(R (R Z7644 u31 31) u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z194,Z4452,(R (R (R Z7795 u30 30) u64 64) u128 128),Z194⟩,⟨Z1304,Z5477,Z1304,Z1304⟩,⟨Z2175,(R Z6464 u31 31),Z2175,Z2175⟩,⟨Z2852,(R (R Z7282 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z512,Z4678,Z512,Z512⟩,⟨(R (R Z1566 u78 78) u93 93),Z5648,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2322 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3028 107),(R Z7388 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z985 u87 87),(R Z5137 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1858 u164 164),Z5779,(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u49 Z2528 49),(R Z6996 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3252,(R Z7512 u92 92),Z3252,Z3252⟩⟩,⟨⟨Z1128,Z5353,Z1128,Z1128⟩,⟨Z1994,Z5864,Z1994,Z1994⟩,⟨(R u113 Z2712 113),(R (R Z7146 u7 7) u31 31),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨(R Z4140 u78 78),Z7673,(R Z4140 u78 78),(R Z4140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4184 u78 78),(R Z7707 u31 31),(R u65 Z32 65)⟩,⟨(R u23 Z1149 23),Z5399,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2049,(R (R Z6108 u7 7) u16 16),Z2049,Z2049⟩,⟨Z2764,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z283,Z4556,Z7843,Z283⟩,⟨Z1350,Z5503,Z1350,Z1350⟩,⟨(R u107 Z2227 107),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2889,(R (R Z7312 u16 16) u31 31),Z2889,Z2889⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z4730,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1659,Z5684,Z1659,Z1659⟩,⟨(R u109 Z2360 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3099 u128 128),Z7419,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1006,(R Z5167 u78 78),Z1006,Z1006⟩,⟨Z1886,Z5806,Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3412,Z7584,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4312,(R (R Z7744 u31 31) u92 92),(R u65 Z65 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5431,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u8 Z2065 8),(R Z6248 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2785,(R (R Z7226 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z369 8),Z4584,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1403,Z5612,Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R (R Z6732 u7 7) u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,(R Z7338 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z883,(R Z5093 u78 78),Z883,Z883⟩,⟨Z1755,Z5704,Z1755,Z1755⟩,⟨Z2483,(R Z6936 u92 92),Z2483,Z2483⟩,⟨Z3158,(R (R Z7443 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5183 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1949,Z5826,Z1949,Z1949⟩,⟨Z2659,(R Z7090 u7 7),Z2659,Z2659⟩,⟨Z3633,(R (R Z7632 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4356,(R Z7776 u30 30),(R u65 Z128 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5464,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2097 u72 72),(R (R Z6346 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2835 u87 87),(R (R Z7248 u30 30) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z466,Z4642,Z466,Z466⟩,⟨Z1431,Z5632,Z1431,Z1431⟩,⟨(R u45 Z2300 45),(R Z6821 u31 31),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,(R (R Z7363 u16 16) u30 30),Z2991,Z2991⟩⟩,⟨⟨Z933,(R Z5123 u78 78),Z933,Z933⟩,⟨(R u107 Z1818 107),Z5767,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3207 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1102,Z5322,Z1102,Z1102⟩,⟨Z1981,Z5850,Z1981,Z1981⟩,⟨Z2675,(R (R (R Z7117 u7 7) u64 64) u128 128),Z2675,Z2675⟩,⟨Z3817,(R Z7649 u92 92),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4462,(R (R (R Z7811 u31 31) u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1309,Z5483,Z1309,Z1309⟩,⟨Z2195,Z6506,Z2195,Z2195⟩,⟨(R Z2863 u184 184),Z7287,(R Z2863 u184 184),(R Z2863 u184 184)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4690,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1571 u78 78),Z5663,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2327 109),(R Z6886 u7 7),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),(R Z7393 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z990,(R Z5151 u78 78),Z990,Z990⟩,⟨Z1864,Z5783,Z1864,Z1864⟩,⟨(R u113 Z2549 113),(R Z7003 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),(R Z7526 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1132,Z5358,Z1132,Z1132⟩,⟨(R (R Z2017 u47 47) u167 167),Z5868,(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,⟨(R u113 Z2719 113),(R Z7154 u7 7),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4152 u78 78),Z7678,(R Z4152 u78 78),(R Z4152 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u78 78),(R (R Z7686 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1137,Z5374,Z1137,Z1137⟩,⟨Z2026,Z6034,Z2026,Z2026⟩,⟨Z2734,(R Z7167 u7 7),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4478,(R (R Z7826 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1317,Z5491,Z1317,Z1317⟩,⟨Z2203,(R (R Z6534 u30 30) u92 92),Z2203,Z2203⟩,⟨Z2869,(R Z7295 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z593 76),Z4701,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5668,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2332 45),(R (R Z6893 u7 7) u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,(R Z7401 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z995,(R Z5156 u78 78),Z995,Z995⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R Z7012 u31 31),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3321,(R (R (R Z7545 u31 31) u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4266,Z7723,(R u1 Z38 1)⟩,⟨(R (R (R u23 (R Z1172 u7 7) 23) u31 31) u151 151),Z5406,(R (R (R u23 (R Z1172 u7 7) 23) u31 31) u151 151),(R (R (R u23 (R Z1172 u7 7) 23) u31 31) u151 151)⟩,⟨Z2054,(R (R Z6140 u7 7) u31 31),Z2054,Z2054⟩,⟨Z2773,(R Z7193 u30 30),Z2773,Z2773⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4565,(R (R Z7851 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1355 u92 92),Z5588,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z696 u13 13) u30 30) u142 142),(R Z5078 u78 78),(R (R (R Z696 u13 13) u30 30) u142 142),(R (R (R Z696 u13 13) u30 30) u142 142)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5693,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6923 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7425 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1018,(R Z5172 u78 78),Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z5812,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R (R Z7057 u7 7) u16 16),Z2628,Z2628⟩,⟨Z3491,(R Z7595 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4329,(R Z7755 u92 92),(R u65 Z70 65)⟩,⟨Z1219,Z5438,Z1219,Z1219⟩,⟨Z2076,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2076,Z2076⟩,⟨(R u23 Z2796 23),Z7233,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u136 136),Z4598,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u136 136),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u136 136)⟩,⟨(R Z1411 u92 92),Z5617,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2269 107),(R Z6743 u7 7),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R (R Z7345 u16 16) u31 31),Z2978,Z2978⟩⟩,⟨⟨Z908,(R Z5098 u78 78),Z908,Z908⟩,⟨Z1774,Z5756,Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z6944,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3183 u30 30) u190 190),(R Z7449 u92 92),(R (R Z3183 u30 30) u190 190),(R (R Z3183 u30 30) u190 190)⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z5188 u78 78),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R Z1964 u166 166),Z5831,(R Z1964 u166 166),(R Z1964 u166 166)⟩,⟨Z2664,(R Z7103 u7 7),Z2664,Z2664⟩,⟨Z3665,Z7637,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4430,(R Z7784 u30 30),(R u76 Z175 76)⟩,⟨(R u29 Z1267 29),Z5469,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z484,Z4660,Z484,Z484⟩,⟨(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u157 157),Z5641,(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u157 157),(R (R (R (R u29 (R Z1490 u13 13) 29) u30 30) u31 31) u157 157)⟩,⟨(R u109 Z2314 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,(R (R Z7370 u16 16) u31 31),Z2996,Z2996⟩⟩,⟨⟨(R u23 Z954 23),(R Z5129 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1833,Z5772,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6977,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R (R Z3232 u47 47) u64 64) u191 191),(R (R Z7485 u64 64) u128 128),(R (R (R Z3232 u47 47) u64 64) u191 191),(R (R (R Z3232 u47 47) u64 64) u191 191)⟩⟩,⟨⟨Z1114,Z5340,Z1114,Z1114⟩,⟨Z1987,Z5857,Z1987,Z1987⟩,⟨Z2680,(R (R Z7131 u7 7) u92 92),Z2680,Z2680⟩,⟨Z3866,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4170 u78 78),(R Z7693 u92 92),(R u65 Z24 65)⟩,⟨Z1141,Z5378,Z1141,Z1141⟩,⟨Z2038,(R Z6070 u31 31),Z2038,Z2038⟩,⟨Z2754,(R Z7173 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z247,Z4492,Z7834,Z247⟩,⟨Z1327,Z5496,Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2876,(R (R Z7299 u16 16) u31 31),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z609 76),Z4706,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R (R (R Z1646 u16 16) u30 30) u31 31) u160 160),Z5672,(R (R (R (R Z1646 u16 16) u30 30) u31 31) u160 160),(R (R (R (R Z1646 u16 16) u30 30) u31 31) u160 160)⟩,⟨(R u45 Z2336 45),(R Z6898 u7 7),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3073 u64 64) u188 188),(R (R Z7410 u64 64) u128 128),(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨Z999,(R Z5160 u78 78),Z999,Z999⟩,⟨Z1877,Z5793,Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z7018,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3351,(R Z7569 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4284,Z7728,(R u1 Z42 1)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5410,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u8 Z2058 8),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2777,(R (R Z7201 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4570,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1360,Z5594,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),(R Z7328 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5084 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5697,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R (R Z2457 u16 16) u47 47) u176 176),(R Z6927 u16 16),(R (R (R Z2457 u16 16) u47 47) u176 176),(R (R (R Z2457 u16 16) u47 47) u176 176)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7432,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1025,(R Z5176 u78 78),Z1025,Z1025⟩,⟨(R u109 Z1925 109),Z5817,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,(R (R Z7063 u7 7) u16 16),Z2647,Z2647⟩,⟨Z3498,(R Z7608 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4336,(R Z7760 u92 92),(R u1 Z92 1)⟩,⟨Z1240,Z5444,Z1240,Z1240⟩,⟨Z2081,(R Z6318 u31 31),Z2081,Z2081⟩,⟨Z2816,(R (R Z7237 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z437 65),Z4614,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1417,Z5623,Z1417,Z1417⟩,⟨(R u107 Z2273 107),(R Z6766 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2984,Z2984⟩⟩,⟨⟨Z923,(R Z5115 u78 78),Z923,Z923⟩,⟨Z1780,Z5760,Z1780,Z1780⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3193,(R Z7457 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R Z1093 u93 93),(R Z5192 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1969 u166 166),Z5835,(R Z1969 u166 166),(R Z1969 u166 166)⟩,⟨Z2668,(R (R Z7109 u7 7) u30 30),Z2668,Z2668⟩,⟨Z3794,Z7641,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4444,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u76 Z182 76)⟩,⟨Z1296,Z5473,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6456 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,(R Z7270 u31 31),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z500 76),Z4672,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1558,Z5645,Z1558,Z1558⟩,⟨(R u109 Z2319 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3005 43),(R Z7379 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z982,(R Z5134 u78 78),Z982,Z982⟩,⟨Z1850,Z5776,Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R Z6984 u31 31),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u191 191),(R Z7504 u31 31),(R (R (R Z3237 u31 31) u47 47) u191 191),(R (R (R Z3237 u31 31) u47 47) u191 191)⟩⟩,⟨⟨Z1125,Z5349,Z1125,Z1125⟩,⟨Z1991,Z5861,Z1991,Z1991⟩,⟨(R u49 Z2688 49),(R (R Z7139 u7 7) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨(R Z4128 u78 78),(R Z7665 u31 31),(R Z4128 u78 78),(R Z4128 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4178 u78 78),(R Z7702 u30 30),(R u65 Z28 65)⟩,⟨Z1145,Z5392,Z1145,Z1145⟩,⟨Z2046,Z6086,Z2046,Z2046⟩,⟨Z2760,(R (R Z7179 u16 16) u30 30),Z2760,Z2760⟩⟩,⟨⟨(R u8 Z263 8),Z4506,(R (R Z7839 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨(R u43 Z2222 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4720,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),Z5678,(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u109 Z2356 109),(R Z6908 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3078 u64 64) u188 188),(R Z7414 u30 30),(R (R Z3078 u64 64) u188 188),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨Z1003,(R Z5164 u78 78),Z1003,Z1003⟩,⟨Z1882,Z5798,Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3375,(R Z7578 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4306,(R (R Z7736 u30 30) u92 92),(R u65 Z62 65)⟩,⟨(R u23 Z1208 23),Z5414,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u8 Z2062 8),(R Z6236 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2782,(R Z7219 u31 31),Z2782,Z2782⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4578,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R Z1386 u31 31) u155 155),Z5609,(R (R Z1386 u31 31) u155 155),(R (R Z1386 u31 31) u155 155)⟩,⟨(R u107 Z2241 107),(R Z6715 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R (R Z7333 u16 16) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5089 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,Z5701,Z1731,Z1731⟩,⟨Z2476,Z6933,Z2476,Z2476⟩,⟨(R u109 Z3143 109),Z7438,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1034,(R Z5180 u78 78),Z1034,Z1034⟩,⟨Z1939,Z5823,Z1939,Z1939⟩,⟨Z2652,(R Z7079 u7 7),Z2652,Z2652⟩,⟨Z3581,(R (R Z7622 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4348,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z125 65)⟩,⟨(R Z1249 u87 87),Z5450,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2089,Z6332,Z2089,Z2089⟩,⟨Z2827,Z7244,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),Z4632,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1424,Z5629,Z1424,Z1424⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6805 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2988,(R (R Z7360 u16 16) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z930,(R Z5120 u78 78),Z930,Z930⟩,⟨(R u43 Z1789 43),Z5764,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z6963 u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3204,(R Z7466 u31 31),Z3204,Z3204⟩⟩,⟨⟨Z1098,Z5318,Z1098,Z1098⟩,⟨Z1976,Z5843,Z1976,Z1976⟩,⟨Z2672,(R Z7113 u7 7),Z2672,Z2672⟩,⟨Z3811,(R Z7646 u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4454,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1305 u93 93),Z5478,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2176 u170 170),Z6476,(R Z2176 u170 170),(R Z2176 u170 170)⟩,⟨Z2853,Z7283,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z528 43),Z4680,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5650,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2323 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3031 107),(R Z7389 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z986,(R Z5148 u78 78),Z986,Z986⟩,⟨(R Z1859 u164 164),Z5780,(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨(R u49 Z2529 49),(R Z6997 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3255,(R (R Z7521 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1129,Z5355,Z1129,Z1129⟩,⟨Z1995,Z5865,Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R (R Z7147 u7 7) u31 31),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R Z4142 u78 78),Z7674,(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4186 u78 78),(R Z7708 u31 31),(R u65 Z34 65)⟩,⟨(R u23 Z1152 23),Z5401,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2050,(R Z6122 u7 7),Z2050,Z2050⟩,⟨Z2768,Z7189,Z2768,Z2768⟩⟩,⟨⟨Z292,Z4558,(R (R Z7845 u64 64) u128 128),Z292⟩,⟨Z1351,Z5504,Z1351,Z1351⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2890 u128 128),(R Z7316 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R (R Z692 u13 13) u16 16) u30 30) u142 142),Z4732,(R (R (R (R Z692 u13 13) u16 16) u30 30) u142 142),(R (R (R (R Z692 u13 13) u16 16) u30 30) u142 142)⟩,⟨Z1665,Z5685,Z1665,Z1665⟩,⟨(R u109 Z2361 109),(R Z6917 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7421,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1007,(R Z5168 u78 78),Z1007,Z1007⟩,⟨Z1887,Z5807,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R (R Z7044 u7 7) u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3417,Z7586,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R (R Z7745 u31 31) u92 92),(R u65 Z66 65)⟩,⟨(R u8 Z1213 8),Z5433,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2066,(R Z6270 u16 16),Z2066,Z2066⟩,⟨Z2786,Z7227,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z372 8),Z4586,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1407 u92 92),Z5613,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6734 u7 7),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2970,(R Z7339 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z894,(R Z5094 u78 78),Z894,Z894⟩,⟨Z1756,Z5705,Z1756,Z1756⟩,⟨(R Z2484 u128 128),(R Z6937 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3179 u64 64) u190 190),(R (R Z7444 u30 30) u92 92),(R (R Z3179 u64 64) u190 190),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨(R Z1040 u92 92),(R Z5184 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1955,Z5827,Z1955,Z1955⟩,⟨Z2660,(R Z7091 u7 7),Z2660,Z2660⟩,⟨Z3635,(R Z7633 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4364,(R Z7777 u30 30),(R u65 Z130 65)⟩,⟨(R Z1253 u72 72),Z5465,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2098 u72 72),(R (R Z6348 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),(R (R Z7249 u31 31) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z477,Z4644,Z477,Z477⟩,⟨(R Z1437 u12 12),Z5636,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2306 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,(R (R Z7365 u16 16) u30 30),Z2992,Z2992⟩⟩,⟨⟨Z934,(R Z5124 u78 78),Z934,Z934⟩,⟨(R u107 Z1819 107),Z5768,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6971,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3208 u128 128),Z7475,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1105,Z5323,Z1105,Z1105⟩,⟨Z1982,Z5853,Z1982,Z1982⟩,⟨Z2676,(R (R Z7119 u7 7) u30 30),Z2676,Z2676⟩,⟨Z3823,(R Z7650 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4464,(R Z7813 u31 31),(R u65 Z226 65)⟩,⟨Z1310,Z5485,Z1310,Z1310⟩,⟨Z2197,Z6510,Z2197,Z2197⟩,⟨(R (R Z2864 u64 64) u184 184),Z7288,(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4692,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1605,Z5664,Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z6887 u7 7),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z991,(R Z5152 u78 78),Z991,Z991⟩,⟨Z1866,Z5784,Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z7005 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1133,Z5360,Z1133,Z1133⟩,⟨(R (R (R Z2018 u7 7) u47 47) u167 167),Z5869,(R (R (R Z2018 u7 7) u47 47) u167 167),(R (R (R Z2018 u7 7) u47 47) u167 167)⟩,⟨(R u113 Z2720 113),(R Z7160 u7 7),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4154 u78 78),Z7679,(R Z4154 u78 78),(R Z4154 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35436 ok35436)
