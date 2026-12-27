import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 1062977062656868400) (lf 57349)) (node (lf 999887088878043286) (lf 139648178307096) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13893181639) (lf 116009215311886) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 6789149491433807593480) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 131953475846196) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097415308) (lf 130856044986478) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429734148749317144652) (lf 87970460188686) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 16308986035) (lf 1144019866924613672) (lf 16308986035) (lf 16308986035)) (node (lf 680007) (lf 1071979318270083114) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 801734202898137130) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230218758660702340) (lf 954870335869190202) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341811) (lf 639585919447449608) (lf 4228341811) (lf 4228341811)) (node (lf 9224371956932425629850) (lf 1062972120760156228) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358985975) (lf 6789203550022498926628) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1204363) (lf 3260715) (lf 1044936275599540280) (lf 1204363)) (node (lf 1008911880453079192) (lf 9371783742546483036184) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877768) (lf 1044957718626762766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 801715505831755784) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 139650862661696) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 950367284521107492) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856897103) (lf 87970862727188) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 44533509398543) (lf 548904) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557072917) (lf 954862088592457780) (lf 3557072917) (lf 3557072917)) (node (lf 1728663) (lf 129757338239024) (lf 1728663) (lf 1728663)) (node (lf 7852564565) (lf 97867272798258) (lf 7852564565) (lf 7852564565))) (node (node (lf 31337759301653) (lf 7822104113566684741648) (lf 31337759301653) (lf 31337759301653)) (node (lf 532533) (lf 1004403881100640264) (lf 532533) (lf 532533)) (node (lf 1843423) (lf 1071984262045827155) (lf 1843423) (lf 1843423)) (node (lf 141303352131776) (lf 1044926379994775590) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10000343173) (lf 3178813) (lf 140750642249790) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 116558836432926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 122605479116820) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1071931485487497224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 129753983254668) (lf 123159530176596) (lf 129753983254668) (lf 129753983254668)) (node (lf 62128917192777) (lf 116009617195046) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 828743700665794580) (lf 17114734831) (lf 17114734831))) (node (node (lf 87970662170764) (lf 13826023502) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098979476296319124) (lf 8855392017465150701620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973286937) (lf 116010825269304) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 10738073662) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007061) (lf 9371657637358869921808) (lf 119309428007061) (lf 119309428007061)) (node (lf 17181450424) (lf 1004380791624548364) (lf 17181450424) (lf 17181450424)) (node (lf 1153045214564909216) (lf 720652915320127496) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178765) (lf 140748897370154) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1071986461069115472) (lf 10134560903)) (node (lf 1892519) (lf 12483657786) (lf 1892519) (lf 1892519)) (node (lf 100344827885064449117683724) (lf 122606956314666) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 1098966279404814348) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 3424633) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369155862660448272) (lf 864790088797028392) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 102762974726248130400632900) (lf 116009885630506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 1071946882005975076) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801155093) (lf 918841536971112478) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 8855355995265201438784) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 116011630624830) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 1071986464424575084) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579275) (lf 7600923328666862616592) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 122604942245900) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 828750301493657608) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 140749836845104) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 1071986461069115440) (lf 155655)) (node (lf 88521357598865) (lf 810731499300388888) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893165191) (lf 950350790370050062) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 6789167505832317108232) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499207) (lf 3473749) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 112162668904506) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 17181179987) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 828740400520232974) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 13087408144) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 1008916274136809512) (lf 1482805) (lf 1482805)) (node (lf 778263) (lf 122607492284464) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 140748898172970) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579607) (lf 1144021520219095098) (lf 2080579607) (lf 2080579607)) (node (lf 8254873651) (lf 122606285029384) (lf 8254873651) (lf 8254873651)) (node (lf 794717) (lf 127557509644368) (lf 794717) (lf 794717)) (node (lf 1153061709118619870) (lf 8560118002699601379364) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1071957873766563896) (lf 1597587)) (node (lf 303139) (lf 8855301930079440338968) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 1071979316391034894) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 12550758539) (lf 123158724870216) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 1044951123033391140) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 1098966279941685268) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44533509398537) (lf 12080021539) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740197) (lf 1080976072298594380) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023623) (lf 134155384815664) (lf 2023623) (lf 2023623)) (node (lf 134706416615636) (lf 1062947379332612146) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988180) (lf 98965710602256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956063) (lf 116007604191240) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1071986467847127148) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 8560118003799113007142) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 17180524606) (lf 11074117765)) (node (lf 125905692565637) (lf 1409064) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 1044951121959649300) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 1153051256106614792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1207006482650996746) (lf 3285391) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16040386703) (lf 139653010145376) (lf 16040386703) (lf 16040386703)) (node (lf 101553901350691461298454544) (lf 1004403883113906214) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 1153049057888632852) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (node (lf 12416606359) (lf 7822320309438543102010) (lf 12416606359) (lf 12416606359)) (node (lf 14564368537) (lf 101160640446520) (lf 14564368537) (lf 14564368537)) (node (lf 7852597305) (lf 134151156957246) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007049) (lf 927820693310341136) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441873568) (lf 1004392886252634124) (lf 140750441873568) (lf 140750441873568)) (node (lf 876647) (lf 720654014831771656) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 140748897517610) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 31338833174565) (lf 13825835086) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 122607493185586) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 76971183046668) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 3539321) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 900822184887795752) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 1004403883382341674) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488242360368) (lf 91270202916902) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10182981059645083369476) (lf 105564055535656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639449) (lf 8855392024062220468288) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 127557509644350) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 140753461575790) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 837756402512576650) (lf 86871619387416) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853765) (lf 122604942393356) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1044923083607834632) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 134148203724848) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 140753863868464) (lf 1138821)) (node (lf 123705863954577) (lf 1008889885857480728) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259986953) (lf 122605076348942) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 828737101985349640) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3490135) (lf 110511187370117) (lf 110511187370117)) (node (lf 89464347826477860678582280) (lf 131953878499386) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644899552838074382) (lf 950352990869733412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218402152620) (lf 140747018321934) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892837519) (lf 900827138058944536) (lf 13892837519) (lf 13892837519)) (node (lf 3557187605) (lf 954876376337989672) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038938879508502) (lf 14965784624) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 107762877497392) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 918844288233209928) (lf 10268893319) (lf 10268893319)) (node (lf 137451504287914) (lf 1004393985495842824) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101305045) (lf 129757338239056) (lf 15101305045) (lf 15101305045)) (node (lf 141304358904033) (lf 140748494864420) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 9003056044246666379320) (lf 2483101701)) (node (lf 1351843) (lf 10603528222) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 950350790772703252) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1153022668803866632) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 1071972720797663268) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584176538450182222) (lf 8560027921910960783380) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10035389090457605750792) (lf 13087752250) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 116010422616114) (lf 6510288981) (lf 6510288981)) (node (lf 134705476960436) (lf 101165807681592) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 84122774184073) (lf 112159850332176) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 1062965519663857672) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 140753327775852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 8707908129171172032550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 140750642348100) (lf 13221798021)) (node (lf 1026919682161262724) (lf 13422362664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710789) (lf 1071972719723921428) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 639588118269378572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112709673787531) (lf 3441009) (lf 112709673787531) (lf 112709673787531)) (node (lf 15973302414) (lf 918821190502776862) (lf 15973302414) (lf 15973302414)) (node (lf 942163) (lf 1044951123167608870) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 90170691289124) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 12013854871) (lf 9371864826031473524794) (lf 12013854871) (lf 12013854871)) (node (lf 761931) (lf 1044957721445335096) (lf 761931) (lf 761931)) (node (lf 1693418338057388088) (lf 127554087092304) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7969822186296669536392) (lf 1143993478645350416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 1004396184787566604) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 720657313366704136) (lf 1892581) (lf 1892581)) (node (lf 3326223) (lf 97861903990832) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 1153055660595642472) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 17047060606) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 14161281086) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 1044912086343876620) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 92487031319405306755432466) (lf 1080966172666970152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8117540287063797563540) (lf 1004410480452206634) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 882796797167697958) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136283283) (lf 900827139937992756) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825541145) (lf 8265069196502723313736) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 130856849883198) (lf 2056415) (lf 2056415)) (node (lf 1711434936395595868) (lf 747687703466000420) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10551960982613777399830) (lf 102264782405656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7822338331541218279556) (lf 1062972117002059788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 140748226887688) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1062957271447273520) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 8707908135768241799218) (lf 1138823)) (node (lf 123708011454617) (lf 7084360455804573614104) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 78070896263182) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1062924286098276360) (lf 7449944167) (lf 7449944167))) (node (node (lf 900799099506311300) (lf 3473755) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1342130966965346338) (lf 113262583201856) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 999912930287337614) (lf 950360687451242532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 1098956382189256718) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 10603749406) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639445) (lf 1080980466318344232) (lf 3825639445) (lf 3825639445)) (node (lf 2023641) (lf 14160625712) (lf 2023641) (lf 2023641)) (node (lf 958565) (lf 130852622024752) (lf 958565) (lf 958565))) (node (node (lf 10671546503) (lf 954875284275494988) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 122604673695752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 17180549200) (lf 794719) (lf 794719)) (node (lf 141304291786976) (lf 9003074047650059616292) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 1153051259327840312) (lf 2483200005)) (node (lf 1351717) (lf 105563719991326) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 122605479002132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274537) (lf 140746615668744) (lf 7047274537) (lf 7047274537))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303844) (lf 116562057658446) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535388905489) (lf 140751649669156) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 1062930883168043028) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520417992841) (lf 13087801408) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702591025301) (lf 7822338320538517733428) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 1062965522482430002) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 1071957877122252856) (lf 974951) (lf 974951))) (node (node (lf 101715094462601) (lf 131951059927056) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543153) (lf 1098994316682887176) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942040) (lf 140753462091886) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 1098971775351783466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 1062977062656868432) (lf 2617319431)) (node (lf 1324114368224616482) (lf 15033172008) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928820162573) (lf 122606553661476) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 801728703997820940) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695639569) (lf 7822230222052832739358) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990867) (lf 1071972720931880998) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 882795697656070180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135252279705750) (lf 8265042170506912530496) (lf 135252279705750) (lf 135252279705750)) (node (lf 1007699) (lf 1098994319904112696) (lf 1007699) (lf 1007699)) (node (lf 1007731) (lf 17181179984) (lf 1007731) (lf 1007731))) (node (node (lf 2080595987) (lf 7822257235954015617040) (lf 2080595987) (lf 2080595987)) (node (lf 46734412128261) (lf 1004400582834143244) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 747685508200841224) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1044936275599491120) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 112162266251316) (lf 57727112241161) (lf 57727112241161)) (node (lf 990904631520952460) (lf 127557510103144) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742797) (lf 747685508603494414) (lf 7315742797) (lf 7315742797))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816485367955) (lf 927847081589604392) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 1044957720505810986) (lf 729171) (lf 729171)) (node (lf 140753663541484) (lf 1071947981517602854) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136283269) (lf 1080962877555081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 8855446074954330406990) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 17181696062) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 90165322580004) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357615255) (lf 113259898847256) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 1099000914021089292) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 738665111048454152) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 129749620490288) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 1071984262045827120) (lf 90117)) (node (lf 999887088878043278) (lf 711652306692849688) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15503794375) (lf 122606285078542) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 747672310303211528) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209030) (lf 3293521) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 139650057355316) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 130856850292846) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 87970460336142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 16308920467) (lf 918844280247222312) (lf 16308920467) (lf 16308920467)) (node (lf 974931) (lf 1098994318964588586) (lf 974931) (lf 974931)) (node (lf 7986896947) (lf 828755800662409258) (lf 7986896947) (lf 7986896947))) (node (node (lf 954862087049461892) (lf 1008913531397734458) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341803) (lf 950340894362599432) (lf 4228341803) (lf 4228341803)) (node (lf 1810525) (lf 1098994320709419076) (lf 1810525) (lf 1810525)) (node (lf 141304358985967) (lf 9002812838871671652388) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335435) (lf 3309867) (lf 882806687403638840) (lf 1335435)) (node (lf 1008911880453079184) (lf 7379562404179991855128) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485861384) (lf 1062965520066510862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 828737102388068360) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 112163608428616) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 1004410480049553444) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 828750302298963988) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175837705) (lf 1597480) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852171301) (lf 918836590108311610) (lf 7852171301) (lf 7852171301)) (node (lf 1827015) (lf 130856044576816) (lf 1827015) (lf 1827015)) (node (lf 7852433461) (lf 882803394237464626) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759285257) (lf 86871082516496) (lf 31337759285257) (lf 31337759285257)) (node (lf 173727132631092) (lf 116007604043784) (lf 173727132631092) (lf 173727132631092)) (node (lf 1827023) (lf 1071984268823871592) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1098969576328527910) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3244349) (lf 127550328799294) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 123155906297886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893214411) (lf 950367283447365652) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 1098953083654373384) (lf 7047028777) (lf 7047028777))) (node (node (lf 1206973497100812292) (lf 3342701) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11476983951) (lf 131955623329876) (lf 11476983951) (lf 11476983951)) (node (lf 53331750363153) (lf 122606686961702) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194319) (lf 9002839851673342902292) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170760) (lf 14227767331) (lf 87970662170760) (lf 87970662170760)) (node (lf 1098977826827436180) (lf 9371900851529957670964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729113) (lf 122607895035960) (lf 729113) (lf 729113)) (node (lf 2089207) (lf 127554087092286) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 837748699420753936) (lf 101715631349897) (lf 101715631349897)) (node (lf 140750441873568) (lf 950340894631034892) (lf 140750441873568) (lf 140750441873568)) (node (lf 843877) (lf 630578717843881992) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 882798990822244394) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 140753326932048) (lf 11208302727)) (node (lf 15503515783) (lf 12886310976) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947084) (lf 14161281072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 140748226920460) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3449251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369155863667154960) (lf 918833285130780712) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 102762089264516544363790356) (lf 122606955397162) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 1098968479770247204) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836929063844724740) (lf 954870333990141982) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 9371864829330008408128) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 122608700391486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 1099008062188847212) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550660251) (lf 8265006115321614434320) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 950367282910494732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 87970057535496) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 5369217072) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1099008059235991600) (lf 155659)) (node (lf 106113677910169) (lf 837753097467265048) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 1004393985898496014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 7231889363602151653384) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 113262180548666) (lf 57727649128457) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 17181696160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 78070694674446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480967) (lf 918841536031588368) (lf 10671480967) (lf 10671480967)) (node (lf 3825639475) (lf 927853678659469352) (lf 3825639475) (lf 3825639475)) (node (lf 974919) (lf 101160640249904) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 97867272699952) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 954870336271843392) (lf 1677910023) (lf 1677910023)) (node (lf 8254873643) (lf 950349690455752712) (lf 8254873643) (lf 8254873643)) (node (lf 6241820749) (lf 127550328922192) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118554334) (lf 9002839860469435924516) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 1098979471933440056) (lf 7158066364012550996100)) (node (lf 319523) (lf 9371810764144247308312) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 1098994317085540366) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885902347) (lf 3539297) (lf 2885902347) (lf 2885902347)) (node (lf 15772115115) (lf 131954818023496) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 1044957720103157796) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 6567779561946705330196) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035244958226898321416) (lf 12080930868) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101716973740181) (lf 1144026467081896012) (lf 101716973740181) (lf 101716973740181)) (node (lf 1630359) (lf 17181597744) (lf 1630359) (lf 1630359)) (node (lf 134706416615604) (lf 1071954578587369522) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560988168) (lf 102264245534736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 122604673957896) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 1071986468652433516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 1153029267886997542) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 140753058463806) (lf 13221601413)) (node (lf 810742502000967812) (lf 12080021544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893197963) (lf 1044957719029415956) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 1153055654153191432) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1207006482449645572) (lf 3342703) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11409866894) (lf 139654083887216) (lf 11409866894) (lf 11409866894)) (node (lf 101553901350691461164236816) (lf 950367284655325222) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718415) (lf 1153052356423565332) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (node (lf 16577405107) (lf 8855337977568157040698) (lf 16577405107) (lf 16577405107)) (node (lf 15101272265) (lf 116010825416760) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862825560) (lf 17181179966) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 6789122479188201341064) (lf 954842291477217296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 565315) (lf 950350790235832332) (lf 565315) (lf 565315)) (node (lf 942183) (lf 639585917098639368) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 1153049059365027882) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3539273) (lf 9003074085033454960744) (lf 13355835527)) (node (lf 22542605918217) (lf 14228488276) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 101165807853624) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1044912086343614476) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 3187075) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289668610479358230546) (lf 918836583665713192) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 134705007206549) (lf 116009885745194) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312604388730732592) (lf 801732003874881574) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182981059645284720644) (lf 139651063988264) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35737953443865) (lf 8855446067257749012544) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 127558314950718) (lf 2056413) (lf 2056413)) (node (lf 1007733) (lf 140753864228980) (lf 1007733) (lf 1007733))) (node (node (lf 1302559) (lf 10200875032) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1044951121422778380) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1062937482117349384) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 17180377136) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 9002839868166017318962) (lf 1204357)) (node (lf 123708011454623) (lf 1143997876691861528) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 950360685974847502) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 882780298319101960) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 89464347826477860678565896) (lf 139650460008506) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813078204559) (lf 1004396186398179364) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218401956012) (lf 882783597659455502) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7600770206283894702214) (lf 918841536568459288) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852171315) (lf 1008919572671741992) (lf 7852171315) (lf 7852171315)) (node (lf 1777875) (lf 116011630624816) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 10738073648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253527) (lf 927851487487967304) (lf 1253527) (lf 1253527)) (node (lf 137451504287898) (lf 950352988990685192) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101305037) (lf 130856044576848) (lf 15101305037) (lf 15101305037)) (node (lf 141304358904001) (lf 8707908128071660404772) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1153049060304551992) (lf 1409392645)) (node (lf 1368227) (lf 11544018974) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258756) (lf 950352989795991572) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 882780298319216648) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 123158993305676) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 1071979317867429924) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 9002749779680795328532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389090457605734408) (lf 12885426211) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322573461) (lf 7527172400960118521908) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 122607492382770) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 101165807829048) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 113259361976336) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592313) (lf 1062972116733624328) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457315920) (lf 140753327874156) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 1153049059096592422) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 1153049061109858372) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 13690830888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1098994317488193556) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582792) (lf 1152999579327774732) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 15973269646) (lf 927828389891735582) (lf 15973269646) (lf 15973269646)) (node (lf 679955) (lf 1044957720237375526) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 801730904363253796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (node (lf 16577355943) (lf 7822347331036307374138) (lf 16577355943) (lf 16577355943)) (node (lf 1007709) (lf 1062950674377629752) (lf 1007709) (lf 1007709)) (node (lf 1693417238545760312) (lf 129753110380624) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7969822190145161576584) (lf 7822230214356251344912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 116007872364556) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 6789068426640514777096) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 1098976173398310960) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1153055660864077932) (lf 1122313)) (node (lf 57727649128487) (lf 102266661453876) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 14966587454) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 140746884251660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593097067841052682) (lf 3416479) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12550840499) (lf 1144016568389681192) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 116009885892650) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 91270203179046) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190661) (lf 918833290969448500) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710483300376) (lf 8265069198701746569292) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826971) (lf 134154579509310) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 8560036937906308562980) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 105563317338136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 1071972719187050508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 1098986069003108400) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1153049059901898802) (lf 1204359)) (node (lf 123708011454609) (lf 7822230218754297856024) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 116008006844430) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 1098953083654111240) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 3490139) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130965958639626) (lf 116561118134336) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1071978770998050958) (lf 1004403882979688484) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826572574827) (lf 140747018469390) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 44531361898509) (lf 13087522846) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852204085) (lf 1080987063388209192) (lf 7852204085) (lf 7852204085)) (node (lf 1777815) (lf 14965932080) (lf 1777815) (lf 1777815)) (node (lf 958549) (lf 134151156957232) (lf 958549) (lf 958549))) (node (node (lf 1302679) (lf 83572547584016) (lf 1302679) (lf 1302679)) (node (lf 4362559541) (lf 950357387037261832) (lf 4362559541) (lf 4362559541)) (node (lf 778319) (lf 17181597776) (lf 778319) (lf 778319)) (node (lf 141304291786944) (lf 1153055656032239652) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 1153055657374416952) (lf 4630683653)) (node (lf 55528894308389) (lf 109961766567966) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044953874296258696) (lf 950357387842568212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047258153) (lf 882780299124572168) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 1062944631225090188) (lf 123159127523406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 140752454975524) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 6789203541226405904404) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520417976457) (lf 13422362659) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322458773) (lf 8855355988668131672116) (lf 134702322458773) (lf 134702322458773)) (node (lf 794713) (lf 1071972721737187378) (lf 794713) (lf 794713)) (node (lf 8523800679) (lf 1098979474886524984) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954912905) (lf 139647641436176) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 1099000913752653832) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 140753864646772) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 1153019372550635562) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 1071984262045827152) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 16107044904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 116009618112550) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 828750301762093068) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446929) (lf 7379535385880762466334) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 1071979318001647654) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 90170691551268) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 107212987236382) (lf 1220629) (lf 1220629)) (node (lf 1107986675349635222) (lf 8855337980866691924032) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 679963) (lf 1099000916973879352) (lf 679963) (lf 679963)) (node (lf 1007675) (lf 1062977066146562152) (lf 1007675) (lf 1007675))) (node (node (lf 2080595979) (lf 8855274904083629555728) (lf 2080595979) (lf 2080595979)) (node (lf 97926681079912863791333380) (lf 950360685840629772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 765699906710355976) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1062950674377408560) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 113261777895476) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062962225558880396) (lf 127558315409512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194661) (lf 87970460073998) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956871) (lf 3383707) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 954868679756480552) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (node (lf 140753663541480) (lf 1098969579281874982) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 810731505810817156) (lf 1080971125033140276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 116009886015530) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 116011630723140) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 1044925280483147812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357615247) (lf 116558433779736) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 140751649472524) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 8560027915313891016712) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 130849266335792) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1099005860212703280) (lf 155653)) (node (lf 999887088878010510) (lf 7084261376612771282968) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13490512007) (lf 950349690858405902) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869320014209028) (lf 3375445) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 105565599039546) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806735) (lf 134154579869812) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 1044923084010487822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 3539327) (lf 10671480971) (lf 10671480971)) (node (lf 133603213598867) (lf 927851479636181032) (lf 133603213598867) (lf 133603213598867)) (node (lf 679959) (lf 1099000916034355242) (lf 679959) (lf 679959)) (node (lf 111830139851395719213236274) (lf 93469226287146) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 954862087250813060) (lf 1080966172666970147) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341787) (lf 1004384089891045384) (lf 4228341787) (lf 4228341787)) (node (lf 6510321749) (lf 1099000917779185732) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 1153019372147982372) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1044936275599687736) (lf 1597579)) (node (lf 8265006124671624741008) (lf 7527136356769936703512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128106595147973) (lf 1062972117136277518) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812045835) (lf 3473761) (lf 1812045835) (lf 1812045835)) (node (lf 102815948431499) (lf 113263120072776) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434573) (lf 116009483239460) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324303) (lf 87970862841876) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361882121) (lf 1409187) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852171285) (lf 1080973873275338824) (lf 7852171285) (lf 7852171285)) (node (lf 2023647) (lf 130856849883184) (lf 2023647) (lf 2023647)) (node (lf 134706483601589) (lf 97867272945714) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330428896601853558792) (lf 9664004112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244511) (lf 122604673810440) (lf 35738356244511) (lf 35738356244511)) (node (lf 2089183) (lf 1099005866588143720) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 140748628820006) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 129749620490302) (lf 13221568645)) (node (lf 99517413499013) (lf 131951999451166) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 1004410478975811604) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 140746615816200) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797105876965343236) (lf 3162479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040419495) (lf 139652204838996) (lf 16040419495) (lf 16040419495)) (node (lf 62127843385361) (lf 950357389050527782) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718443) (lf 140747421122580) (lf 17114718443) (lf 17114718443))) (node (node (lf 87970662154376) (lf 14228414548) (lf 87970662154376) (lf 87970662154376)) (node (lf 1098979476296204436) (lf 7527136375461634375738) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101272277) (lf 950367285863284792) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 129753110380606) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394313) (lf 864770297587630096) (lf 119307817394313) (lf 119307817394313)) (node (lf 17181450400) (lf 1004384090159480844) (lf 17181450400) (lf 17181450400)) (node (lf 876645) (lf 6789032397843495747592) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 8560172049193664806954) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 140753461166160) (lf 13355786375)) (node (lf 15503515783) (lf 13423181896) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939107644646129676) (lf 14966587440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 1153011673955860492) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124835161333628944) (lf 1008905279020367912) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 950357389318963242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 140748495519780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981059645284720658) (lf 102265520603176) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 4362543157) (lf 8265069192104676802624) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 14160625726) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 140753327358060) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 1004410478438940684) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 882793497022201864) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 127550328651824) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 140753326932016) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 864774695634141208) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 950352989393338382) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 765686708812726280) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 116560715481146) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 950350791846445092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 140747018207246) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 1080971122617221136) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579237) (lf 1008918473160097832) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 116010825220144) (lf 581655) (lf 581655)) (node (lf 16846348531) (lf 101165807632432) (lf 16846348531) (lf 16846348531))) (node (node (lf 10268893331) (lf 1008913531800387648) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 1004392885984198664) (lf 34638576115755) (lf 34638576115755)) (node (lf 761941) (lf 129749620514896) (lf 761941) (lf 761941)) (node (lf 1153061708850118878) (lf 1153022670682914852) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1089541) (lf 3309873) (lf 140749837041720) (lf 1089541)) (node (lf 352291) (lf 7822320290746845429784) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 116009215361044) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 8781478916191355863048) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3162467) (lf 5033517067) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 139651399532616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 1062965521542905892) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584177088541573198) (lf 6789140490831622602772) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10035389073414974177288) (lf 13087703092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025331) (lf 1008922876307046484) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023575) (lf 17181696048) (lf 2023575) (lf 2023575)) (node (lf 134706416484532) (lf 1098976176351641650) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10330573028832560971784) (lf 105562780467216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1432179870104240158) (lf 1044951121154342920) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 12986944728738600517712) (lf 1099008065611399276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 1044926379995037734) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 1044942872669454404) (lf 11074183301)) (node (lf 1026919682631049378) (lf 12482723880) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634004080183119200394) (lf 1062965520469164052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 720654015100207116) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1207006482650996740) (lf 3375473) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 15973302438) (lf 837756396002148382) (lf 15973302438) (lf 15973302438)) (node (lf 1728595) (lf 116009617457190) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 1153055654958497812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422740499) (lf 15033720928) (lf 3422740499) (lf 3422740499)) (node (lf 12416508055) (lf 9371846811632964010042) (lf 12416508055) (lf 12416508055)) (node (lf 15101272217) (lf 122607895183416) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338862825528) (lf 1098986071956291652) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7969714099905612644488) (lf 1008885487810969616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 581699) (lf 1004393985764278284) (lf 581699) (lf 581699)) (node (lf 942187) (lf 6789041405042750504968) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 828760191729549360) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 1153051262549065832) (lf 11208417415)) (node (lf 57727112241189) (lf 15033794656) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 116010826072120) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 140746883989516) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289920815357093109794) (lf 927843783054671912) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 134704470204565) (lf 122606955511850) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 828753601639153702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190675) (lf 107214464712756) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 7600977402648716738632) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 129757338239038) (lf 1810587) (lf 1810587)) (node (lf 958573) (lf 747687701318516772) (lf 958573) (lf 958573))) (node (node (lf 34636696870935) (lf 11543969816) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289221) (lf 1044957718492545036) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 1071944681372106760) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 107757508788272) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 140749434241074) (lf 1335429)) (node (lf 106113677861009) (lf 954857689203769368) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 1004403881503293454) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 74772159791112) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 3391835) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 122606552743972) (lf 131405532684431) (lf 131405532684431)) (node (lf 1067481769849749676) (lf 1044913185855504398) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187857) (lf 954870333587488792) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1080977167783411752) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827033) (lf 122608700391472) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 127554087092272) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 137451504222362) (lf 1004396184519131144) (lf 137451504222362) (lf 137451504222362)) (node (lf 14832804045) (lf 130856849883216) (lf 14832804045) (lf 14832804045)) (node (lf 141304358772929) (lf 9003056033251550101540) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 8781713129760258621496) (lf 2483134469)) (node (lf 1400995) (lf 98966650126366) (lf 1400995) (lf 1400995)) (node (lf 972888033719779464) (lf 1004396185324437524) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870068535266164902) (lf 74772159905800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 131955086458956) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1098994318561935396) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 1153011674492731412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 7822320306140008218676) (lf 101716973625493) (lf 101716973625493)) (node (lf 729173) (lf 1004410480989077554) (lf 729173) (lf 729173)) (node (lf 974963) (lf 1044936279357980728) (lf 974963) (lf 974963))) (node (node (lf 88520954929289) (lf 116557896908816) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592305) (lf 1071972718918615048) (lf 4362592305) (lf 4362592305)) (node (lf 141302345474209) (lf 1099009165123027054) (lf 141302345474209) (lf 141302345474209)) (node (lf 3350935) (lf 801734195516145706) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1153052359644790852) (lf 1105927)) (node (lf 1368103) (lf 13825065000) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 1099000914557960212) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033566408) (lf 747685508469276684) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416572945) (lf 1144001175226744862) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 1062965521677123622) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 828752502127525924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403111059) (lf 17046986878) (lf 10403111059) (lf 10403111059)) (node (lf 101167016493206) (lf 8855364999165921312826) (lf 101167016493206) (lf 101167016493206)) (node (lf 761883) (lf 1062965522885083192) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 130852622024784) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161560200) (lf 7379535378184181071888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 122604942131212) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 666607517010395144) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 101159230963760) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666164743) (lf 3490125) (lf 1153055660998295662) (lf 22541666164743)) (node (lf 31338833174537) (lf 105565196386356) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 14161281104) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1153049057351761932) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 3441021) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170899) (lf 900825483422728232) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 122606955659306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 1044926383753330726) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235077) (lf 918841538447507508) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 8265096221399022469198) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 134155384815678) (lf 1728715) (lf 1728715)) (node (lf 69826975227967) (lf 1153012775078117412) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10551960982613777367054) (lf 109961363914776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 1071979316256817164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 738665108900970504) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 140750642249776) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 9003074055346641010738) (lf 1335431)) (node (lf 864779649745617040) (lf 8264952076524132401176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135164195684672269221896) (lf 122605076611086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 140746615554056) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803498022609030) (lf 3318163) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10994736881380117200906) (lf 123158187999296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 116009483092004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856929871) (lf 1153049057485979662) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 26939175854089) (lf 327715) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 1144037459110920232) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 127558314950704) (lf 1728711) (lf 1728711)) (node (lf 958517) (lf 17181179952) (lf 958517) (lf 958517))) (node (node (lf 1237127) (lf 684626310882066448) (lf 1237127) (lf 1237127)) (node (lf 532539) (lf 828737103797354504) (lf 532539) (lf 532539)) (node (lf 1040479) (lf 1062977069569114216) (lf 1040479) (lf 1040479)) (node (lf 141304291655872) (lf 828753594659766310) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 107757508788286) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 112160789856286) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044953874296242312) (lf 950360686377500692) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584161865) (lf 1044909887320621064) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 131955220676686) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395921) (lf 950352991003951142) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 9002812830075578630164) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 13423370312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 828761849185206420) (lf 7822347327737772490804) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288921) (lf 1098994319501459506) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 140749837697080) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715631349909) (lf 711647908646338576) (lf 101715631349909) (lf 101715631349909)) (node (lf 141300197695649) (lf 140751649439752) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191840) (lf 140753864745076) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227913) (lf 8560118005998136262698) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 1099005860212703312) (lf 4764852231)) (node (lf 1324114368157466630) (lf 17046683688) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100344827939109294114947140) (lf 122606687879206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 87970326118412) (lf 7315742763) (lf 7315742763))) (node (node (lf 774698310208405636) (lf 3375481) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381381648) (lf 7527136360068471586846) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1744981) (lf 1098994318696153126) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1044925284241702948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46730922074131) (lf 864780749256523806) (lf 46730922074131) (lf 46730922074131)) (node (lf 135252279607446) (lf 7600977398250670227520) (lf 135252279607446) (lf 135252279607446)) (node (lf 1007691) (lf 140751649833016) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 1099005863165591656) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 7379562399781945344016) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 1004403881369075724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 87970057420808) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 1071957873766367280) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 116560312827956) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464460) (lf 129756533358700) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 801728704132038670) (lf 7584194637) (lf 7584194637))) (node (node (lf 113809185431687) (lf 3408255) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602810945683) (lf 1008911876090232872) (lf 133602810945683) (lf 133602810945683)) (node (lf 974937) (lf 1062972119015325738) (lf 974937) (lf 974937)) (node (lf 140753663525096) (lf 140748629737510) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 954846693886673028) (lf 878307492936286266) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532881048) (lf 950336496316022792) (lf 105565532881048) (lf 105565532881048)) (node (lf 1663131) (lf 1044951125180874820) (lf 1663131) (lf 1663131)) (node (lf 14093884494345342271550) (lf 1098968476816900132) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88521357582479) (lf 123155503644696) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302181895) (lf 140752454778892) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 134148203872304) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 140753058463792) (lf 90119)) (node (lf 999886538786652302) (lf 9371657641756916432920) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503843527) (lf 1004392886386851854) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 1153012773199069192) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061833) (lf 109963645616186) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197556295) (lf 134155385176180) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823949) (lf 1153012773601722382) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 10939924496) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061900174174208146) (lf 954873077803057192) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778311) (lf 116010422517808) (lf 778311) (lf 778311)) (node (lf 16577896691) (lf 1044928582776586282) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1080966172667043898) (lf 1237015) (lf 1237015)) (node (lf 3959840811) (lf 116009215262728) (lf 3959840811) (lf 3959840811)) (node (lf 6510321741) (lf 127550328823888) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 828752496758816804) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1062950674377605176) (lf 1335443)) (node (lf 1008911880453030032) (lf 7822284261949826400280) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 110514274869385) (lf 1071972719321268238) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 828737103596027912) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 116561655005256) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523155985) (lf 122606553006116) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 1044923084413141012) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44533509398541) (lf 1597612) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 954875282731991116) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 134154579509296) (lf 1826967) (lf 1826967)) (node (lf 134705544077493) (lf 1044932980823097394) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573011789929414664) (lf 11543904272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956091) (lf 950367282642059272) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826975) (lf 1099005867393450088) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 828753596270444582) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3211583) (lf 134148203872318) (lf 10000375941)) (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 116008409497620) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1153049057083326472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3244399) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040419471) (lf 131956428636256) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192721) (lf 950360687585460262) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 9003056024455457079316) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 7822284280641524072506) (lf 12416606375) (lf 12416606375)) (node (lf 14564368585) (lf 1004410481391730744) (lf 14564368585) (lf 14564368585)) (node (lf 7986815033) (lf 130852622024766) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428072601) (lf 918813493921382416) (lf 119309428072601) (lf 119309428072601)) (node (lf 140750441873568) (lf 122606285062156) (lf 140750441873568) (lf 140750441873568)) (node (lf 942181) (lf 630578719991365640) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 1044928579018293290) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 140753863868496) (lf 10134610055)) (node (lf 26940786663461) (lf 13691617356) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 116010423418930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 1153012773467504652) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333628944) (lf 864793387331960872) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134704738771141) (lf 950360687853895722) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510795824) (lf 765703206855852070) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 107214866432040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 8855365002464456196160) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 14965932094) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 1099009161700474990) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 7822320286348798918672) (lf 12550627467) (lf 12550627467)) (node (lf 125908377215173) (lf 116007872626700) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 87970057682952) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 129749620342832) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 140753461166128) (lf 1106053)) (node (lf 106113677910161) (lf 954846689523728408) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259987013) (lf 1004396184921784334) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8560054936911655288840) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347826474012186542088) (lf 123157785346106) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 100949364644900102929432590) (lf 1004393987374891044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152652) (lf 9002839848374808018958) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892706439) (lf 13087473688) (lf 13892706439) (lf 13892706439)) (node (lf 3557187621) (lf 1144026463994478632) (lf 3557187621) (lf 3557187621)) (node (lf 974871) (lf 122607894986800) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 10737926192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 1144021520621748288) (lf 10671562903) (lf 10671562903)) (node (lf 102816283967642) (lf 950350789967396872) (lf 102816283967642) (lf 102816283967642)) (node (lf 761933) (lf 129756532932688) (lf 761933) (lf 761933)) (node (lf 1148555360443678942) (lf 1044925280483409956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 8707908139066776682552) (lf 1409359877)) (node (lf 417827) (lf 8265096191712208519192) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 950349691261059092) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9002839845076273135624) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 113263388508236) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1062972118612672548) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541540430) (lf 738671708118220820) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10035389090457605750796) (lf 12483584058) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 99517816152213) (lf 7527109350565335220276) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 950360688390766642) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1103514964915290292) (lf 140749435043890) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88520954929301) (lf 109960827043856) (lf 88520954929301) (lf 88520954929301)) (node (lf 1432213955031851066) (lf 1044957718224109576) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1585320401457348696) (lf 1099008066416705644) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 140748629082150) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 1098986069003206724) (lf 13221666949)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1062972117538930708) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 639588116121894924) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743115) (lf 3408241) (lf 95117487743115) (lf 95117487743115)) (node (lf 130853293572238) (lf 864777994169024542) (lf 130853293572238) (lf 130853293572238)) (node (lf 696403) (lf 122606687223846) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 747687708834709540) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 7822338323837052616762) (lf 16577405095) (lf 16577405095)) (node (lf 14564270233) (lf 1044951124375568440) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338862694456) (lf 140750643003460) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7969822190145161576596) (lf 1080943082922639376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 950352989259120652) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 639585919246123016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293455) (lf 97860696031280) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 1153052362060709992) (lf 13356032135)) (node (lf 31339370061863) (lf 16107536496) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 122607895838776) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250155) (lf 140746884104204) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961376916589078724614) (lf 3375485) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289920812058490978322) (lf 1008908577555300392) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406084) (lf 950367284923760682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 91270203031590) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108257235091) (lf 900818892459933748) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 8265060189303468556360) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 130856044576830) (lf 1827019) (lf 1827019)) (node (lf 958557) (lf 6789149506826970382372) (lf 958557) (lf 958557))) (node (node (lf 10551960965571011592206) (lf 98966247473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172896167502018) (lf 1062965519932293132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1098966279136378888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 1044942872669356080) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 140749434388530) (lf 1597573)) (node (lf 123705863905425) (lf 1008900884732313624) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 122605076463630) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1044909887320358920) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1342104577679573002) (lf 112163071557696) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1071978770998051014) (lf 950357388916310052) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080994217999302828) (lf 1062927584633421838) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9346855575561) (lf 10603487262) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639461) (lf 1144027563506122792) (lf 3825639461) (lf 3825639461)) (node (lf 1777863) (lf 5570691120) (lf 1777863) (lf 1777863)) (node (lf 958579) (lf 129753110380592) (lf 958579) (lf 958579))) (node (node (lf 1237139) (lf 927853686511222860) (lf 1237139) (lf 1237139)) (node (lf 1126002723126591642) (lf 116007603929096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 134154579509328) (lf 1826911) (lf 1826911)) (node (lf 141303419248833) (lf 1153049058962374692) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 9003074058645175894072) (lf 4630618117)) (node (lf 1466531) (lf 102265185058846) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 116008409235476) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 1044909887320473608) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 95119165653132) (lf 139651667968076) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843418185) (lf 1099000915631702052) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 81369229557780) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520417992845) (lf 12885450816) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025317) (lf 7600977391653600460852) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 1044951123972915250) (lf 5973385241) (lf 5973385241)) (node (lf 1040503) (lf 1062950677867495480) (lf 1040503) (lf 1040503))) (node (node (lf 101715631349911) (lf 123154966773776) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356228145) (lf 1071979315988381704) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345441441) (lf 140753461993582) (lf 141302345441441) (lf 141302345441441)) (node (lf 3514795) (lf 828755793683021866) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1153055658179723332) (lf 1006706695)) (node (lf 1324080283297005574) (lf 14227767336) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388872717) (lf 140751649538068) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 87970325856268) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 3506545) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446953) (lf 918828892587393054) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 1062972118746890278) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 90170691403812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 17046683715) (lf 12013756563) (lf 12013756563)) (node (lf 135252279705766) (lf 8855392020763685584954) (lf 135252279705766) (lf 135252279705766)) (node (lf 680011) (lf 1071972722139840568) (lf 680011) (lf 680011)) (node (lf 1040507) (lf 134151156957264) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 7600896307069098344464) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 950357387305697292) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 738678308946083848) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 101160438923312) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 109963242962996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472097464516) (lf 14966587472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194667) (lf 738678309348737038) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 16308936883) (lf 918839882200645672) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 1044951123436044330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990184) (lf 1062940782262845478) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136316053) (lf 954862082686615587) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 8855392031758801862734) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 17181597758) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 828752495148138532) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86441664369572064459407374) (lf 112160387203096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 1098994316951322636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 6789140484234552836104) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 127550328799280) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 101160438972472) (lf 1597575)) (node (lf 1008894837821472912) (lf 7084387477402337886232) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527523827993837576) (lf 1044951121556996110) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274535) (lf 6789203534629336137736) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609028) (lf 3375457) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12550774955) (lf 131954281152576) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092016033906830) (lf 122606552858660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574823) (lf 747685509006147604) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361898505) (lf 1335336) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 837768498280611892) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 129756532932656) (lf 2023635) (lf 2023635)) (node (lf 7852433461) (lf 828760198708920370) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 950360685572194312) (lf 483381) (lf 483381)) (node (lf 778271) (lf 1062977070374420584) (lf 778271) (lf 778271)) (node (lf 1157564758318907584) (lf 91264834207782) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 1044942872669356094) (lf 9463472261)) (node (lf 10773348927599102173218) (lf 113260301500446) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663051) (lf 116008409350164) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1062924286098538504) (lf 7584161833) (lf 7584161833))) (node (node (lf 7453250302387237781643) (lf 3260781) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 139651802185806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418129) (lf 1004396186532397094) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 1153019371074240532) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724123619464) (lf 13691805772) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098979476296319140) (lf 8265096207105371308084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729161) (lf 140752455090226) (lf 729161) (lf 729161)) (node (lf 2023667) (lf 107762877497406) (lf 2023667) (lf 2023667))) (node (node (lf 101715094446217) (lf 6862900443329807499280) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953518240) (lf 140752454746120) (lf 12953518240) (lf 12953518240)) (node (lf 1153045214564941984) (lf 5239505895649074839560) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 9002839863767970807850) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 140753058463824) (lf 9597689991)) (node (lf 1368199) (lf 12081004596) (lf 1368199) (lf 1368199)) (node (lf 100344237589254090412032012) (lf 116009886548010) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1044923083876270092) (lf 7449960491) (lf 7449960491))) (node (node (lf 918813498284261508) (lf 3408249) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369155863667154984) (lf 116559775957032) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 64327135043605) (lf 140751649685542) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 1062939682751217700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46730922074117) (lf 878307491057238046) (lf 46730922074117) (lf 46730922074117)) (node (lf 135251876954262) (lf 8265060184905422045248) (lf 135251876954262) (lf 135251876954262)) (node (lf 614427) (lf 140752455139384) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 140753058922600) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 7527136352371890192400) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 116007872479244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 801728703729385480) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 1098979471933243440) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760533807327459983364) (lf 3490127) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 129757338665068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 828750301896310798) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671497359) (lf 3441023) (lf 10671497359) (lf 10671497359)) (node (lf 12550824083) (lf 1080969471201902632) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 1071972721200316458) (lf 729111) (lf 729111)) (node (lf 1990771) (lf 93469226172458) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813074) (lf 954865381221548067) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 1004379691844468744) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 1062965523690389572) (lf 2056347) (lf 2056347)) (node (lf 115457101795695841518534718) (lf 140748494602276) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191075032088930599054) (lf 131951596797976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217785703672605851654) (lf 950340894765252622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 747672308155727880) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 17180524592) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p37607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38328afc29f0d21457640d880905320a5c2e4800704b5456e40088db22b3210c1d1515784520a5a8aac6cf0d1d454e1268df904520d1c701826704b145462a3852ea29f180c326514d89da060a8a5c5ef0d0619328a4c24d061e37e285bc04f216d451e1268df9061e0d1c71051458592373a8a1c6df05bd45060f381e5005544fe1168383076a442289ec00705351f0e47687c28f471e8c006513ba1de380a89cc11905b944de0f28392a24b2024475882705b91e9e3d3800ca1e3183c34850ef8456096412b862300b639041638dce8f8f236c45e47ab8de63912172d11b05c91e961e783f788e60fda127c3cb0bfa137c1ef424d8f56390c3b68e3f0c1e1eac72187c7049e004c01680491b8e39143b68e3f1c4e449470a823121de1bfc3808e211c6a0ca418383b5049a0dfc15883a30f4a3832877c24f009a37543d58e4300a238ec26f802d0f8e389c89290f106523884117814b21dd43c63d58e43049e00b40248dc71c8a1db471f91251c2a08c412682b11c1a1e948788e34a22b1f6c879c8eb106143c61da838307451fbe0d587b98f721fba127c24f21e52b7e2bd847c849f2b7c6ea87c71c4e1eac72191250462183c127825105620ca47068e21045a0e1c380814b05e24454597c83511b6207a456c5cf117223ac4564adf8f8e389c3d58e4304620cd459782508f8f43cc3d58e431c8a1d2471e86f31752385489287ab1c861f1c0268dd500a238ec26f87491c7a43cc3078adf04de43b47014adf809a014456f824514952b7e56f86930b2a13da876c62b0c991f1e8788dc721e643b41588e0d045a38541dc912522121eb61c18e348f4b029c1168841108a1e943d6881b0f8e0a6c06586570cbe113c72086ef0d1d44d61e783f680df01bc29750f38f5643ca878c7ab1c86012487682b521e144ce367864ca25b44bc45d50ed8f56390c118824f165f183c87847ab8f5644b415882af21da44cc14f8b2ea267449470a833b066e0cc46ea8e271c420ee44614b2f9b8e38fc89291291c7611ec22d8b2ea1db184c118837f2266094400990f521d944ce19890eda1da3882898c7c3225f23b4414512d8c26449470a8231049a0cec19b83311baa389c71083b921da230e11783a310821e94418910c8f57184c8928e150462383411687ab049a093c19b83310092389c7108dc707720e1c88447ab9c1a08b430991250462230c15e912d00924454128881f06760cc43d58dd51c4220d4886512d9c1a184c1188387057a3884024833104a1230e70686130462230c1bf83871c420cc487a801304a1230e15a8dc71c1a08b48928e1522120ed471a47b58f6a230a895c8eb101144961848231224a183c128804d1baa0c941888e43222e3882892d12521e544a611880510c2a0942892ce3f061208c4309824d04a2004c016804900a201346e38e3b1baa44a4892865d1c1a0c44710829f21e944a671f8e150d9e1b7c8418e3d224f189432651259c7e17e422d83cb0c261a0445e87ab10b20f7c26e831121ba3882891c7ab1019448688f865d104a22ce2e787b5116512561e8806b092a18b4205511f8cba0a6288ec68f0cc619942c0511b901223ac41342658bde00ac13285ef00561d140ce835ca233209c17051178e161caa88ad1130532371c32e82b51c7d444e0538296a223202c887c8ed103944360a582eaa2171eb441b5109814e0e8c14b90fd1081441e118824ea20b43f43e05103879e014430a83f2a2030f3c028861507e91f8611582588f631ec43f050ff8bb6193287ec8eb103520ce4768832849708c412544818a360d7223dc4810ad211ea3e4c89d0f9143ee40d87a50f82032a87cc7c521ef236c42c50f58e160c1a877c16921de1f6a879ce4321e31db471f50ef8f4a20c417890ed870238d2875c23100a2185412750e9917a439e46d8800a1cb17ec01c8242a1c719c405e82ac915f1eac45785ce8d2f16442a285ba8d271a4c2e98696a1c323ec3f850df8a221fd4471888ea1bb1c2c198872ea1b737e41908dd4a1b340b41d9904896671c7459950d7896e18f482c4eb186460c9475850d580b2187c12d50d3817a1602868c70b219f1814394484f8e6e1d441dd88e111c6213a866c5a10b6e1e1c2bd8496a1972394864c8d510d119562d0854b0b75194e32a85d10ca5431e2d084d50a8a14ba862c27304ce37ea853c5a1214d430e2d190a2a18310ac212852e9a2b3454689852e97bf2f7c5f0852ea17f19ac36650bd872e42ee3b387650bdd42e68458207087b07840154437887a145c21b50b7879e13b430883f68cd719ac3348580a16b153c0e850b38a9e074a858c8a1215f23cc443445f8882117a43fc20b13e91ede3db887ea15b086451c50ab82ee0742284c50f0a121de2854c5a30802429e2218498a14b0a7c1ca50a388021272850c4010b42126284fc7630f1542762d085930b71426e2218476a13316943a187630f1e425e1638394a12b1d8c3888306a12737fc70882771c2d42463f888fb0fc9423e2cf81dd0eba07cc846c77907231fe4454890283ab19c42c041cb83aa146c0e5438f872215fc1c7508b832a077c10350898c0a192a843c1e3040142162cc85310b0a16ba841ce411c7e1b5470a50818b32131c29e85b2a0ff161c2cc84bd20fb14f42d540b5816202d42c0507b845a0e0c14c50798452090283bc04701bd) (ReplayFast.packedGroup 6 0x1e228cec7610ebe17ba8cdc4d90ebe1c4a8ccc6030c9d465e2d287630f1d465626a859509e5464e26a84f2a3230f84277518f9e620ee4787518d887e11fa8c5c4d509dd462645488a6a30f1694360878c813f0664202852e813b0274007809ea30b13fc2d751838d8a1b1c2f75181858a0e3a8b4c6c10f0d4596179838ea2bf0bcc1c9515d8d661ae42f74dc78b3a371a8adc5a722af066c1004dc78b5e227c47d87f111f2371a6fcc537099e37e2701ce03110d452644f914791f623e289ec2f306b144ee15585eea25f066c84350ef84c20d7a841c53d0b5d390e200843a9c8323cc4784e3f8b3e0e940ee81f09c7b108c71dc88710cb23cc4324e21899e14c427290b12109380e47988fc9bf313940d48dd5910e23cc3f34dc783e2143c3bc48bf8326073a3fcc8a90ff120f63a78837914e22a447348318fe223ec426481d8326206e3a183589013063c84346978b421a5a400c1e10401090601e82408f5b16541f084f08f570dbc2a181aa87ef18cc318852e861b1d8c11dc7430f1105364068e151c6a0394710824d1bf208a4877830d1c06053471e827f07ee1ff43ff88eb11da206c418882904760bc400591571c1a0b1472086ff8db20ed416f423ba1de38541268df9029a38f413f83f71002236c45e87fd11d620c440d830d1c0620340728e210452173414c8e0d058a390436c910d103a37520a6d0ef049a37e41148809029a17c43038243007a38ea0a6d0ef10120534713880d0f56375411d80e51c4209346fc82290dfe0bc400282430c0217fc71d8e43067243d237fc0e51c421bfc3808e4306721caa11dce15047643bc40483f705b20c347018115049a37e41148837119222fc410881d0b8a090c0168003006a1eb46e38e0d0166037416282b31c82196471f481da1de0c34701823b022a203470a824d1bf208a414c8e0d0586373c08c8dc7008e02cc06e80df0566113c71f85fb0d011eae8778809061a380c315824d1bf208a48728e3f0f561932404d0ef1c6a38541da880d22b51c0e15185ee829b38d470a83b50c6e43bc40680e51c4209346fc822904f60fdc3fe87ff11d623b4418883d05da443417583730e061c040a685430e96069c1dbc8e7063b22a43f6423b9c2a38d41da823a861b38541268df904ce0394710880d04520fdc3fe88eb101220c412b800905d5096687987fc8477203470a80e51c4209346fc822904b2373c11d8e0305920b0c7208e0d0cbe0a6440e88ed10520b74171827f0d9e0eda11dc26705ba20ac46d823b0639096670a824d1bf208a412c8e0304ce016c16e911b04ad09661868e271c8a420c46d914704b143d630884ed0e61420e4068e15049a37e440f882b22ce0b741718e0d04fe1b3c16283b79c7a45a48414259901a38540728e21049a37e41148801106a0fdc13f8e3d0c5609640728e21049a37e4302864d0de638fc2fd83b6861b38540728e21049a37e4186827b05ba43d41fb42599c8617fc3808258a1df03948a48e20a1b71814326480d9c6a03941c08e20863f181c860865084b30c7c178423b8b8e170c114880d106a096411d82ec876f08a4175831f800a090a18ec22910022034120800104ad039618e8e0301ca1ff4475881b1012436c713824d1bf2385413d822921de096412b8e0d0b9244f218ece3521b6389c70a83b7063e0c741268df904f608dc114913b1c1a0b0c1628dcf225e371c8a28e3f210617ec16f90f5047d44be86d8e27049a37e470a827b225d451633380b305660ab289dc0e50ffa23ac40d913b0592459289dd07b1c8144be08c80e505ba43d689787fe863f09346fc8e15063e383407287fd11d6202486d8e2704f644ec18f8e0d058a09346fc8e15063e383407287ff11da20a486d8e271c6a0edc13d82df0d9e390484186d90cce38f4301915e863f436c7138e1506fe09346fc827b04520c7c07287fd11d6206c8ae82971c0602a48a2431f849a37e41bf82291c82197c14c881f11b62004072d0db1c4e09346fc8e1504f60c5c1fb40e181c20044072431da1b6389c1268df9063a0c7c6ea8e43046e43d28bfc6110e5545ee32f917a87ef09346fc822907ed45f602d822922fa096c2e185c9047e45d48bd517d8452202440588eb11da1ff440e823f0b8a45ea1fbc23f22c608f42fd8e4307ee38fa033c0670a5d433628b8519219921164648844a1eb054c19990f4a2f702a414d51798b2213ca8bbc3cb08b60f7a8bad0fd0ff9217644e885ca2e711b423a8580a2e3182c395516f94e60e7453a516d82a6011c0bd516b8c4e17ba8a9c4050055436e1268df91c2a436c13383471c0545361e584df07b9436e8a690db1c2a45341628e411c6a454c36790830db238f48b4c60321d9459e0549156a2cb373c05487aca1b7383486d87fd11d6206c3d680a91b9e0b247208e3520f7197c83d5153a1b60ed43ff912f05bd1eb61268df90f5a455a8a6d15311d61ff486dc24d1bf208a48b18e43065a459471f85fb047e090486d802d007a054c8a68e3aa2cb0d241268df904522ea45d5860b07ee08f412090db0c0217dc71d8e3d06960f3c02784ed21820fd21fbc60b049a37e4016803d007200d471d8dd51b8e0f3c27683f6a2c708a42ff8323047d454e70191531c29458605181190185454e40d8809049a37e4114915304ae1724311800700b639046e7829b058e)) (q (ReplayFast.packedGroup 6 0x1f7a3d1c8eb0f45225647588c48f9b23ac3e6470591b21c122e7c8b10b9d158e44c85629127225c2b148919136158a447c8930ac5218644a85628a23223c28847b3912214421ffc86107fd00363d9800c8f531ea400652918e6e481e3ae81dd240d16ae2cc85aa83e3167c0f845ad8b3216b28c8c5470b2a4642947c18f04011df62ce877ca3b7086c8ed424f8076093a8bdc22d22f5437630990dca13f169484f5095846e4252129c23104a50946118825087df0f3c1f743f5879e0fd2389c4d90e25056626d81588b7f16842df45bd8b4216f22ddc5a10b7513de26a84f689e3135427844f589aa13d2226c3d308990fc61e783f087e70f3c1f944998b4612622e0c5a10b81102e1e8840a855b08d4156449b8b46126a24bc5a3092d12762d1849c893f168c24f478f8b4a1e3a3c3c5a50f0d1e2e2d2878a860f08dc18342058b4e08120ffc5a703fd08062d382008407169c10147898b4a1e223c6c5a50f194a362a58876a3371cf48cd5145846a4512871c23521c54a2e2a5909ca117169c845524f8972493a944c19b040f169c1035287880614ba942c1ef0abe122a941c44108b941f629e8599035646ac83e52818fde22aa93fd1cd0e9d49f601f8094a4f7162427752798c0a1ca493bc5dd0c99490e0b0924281f3190c07c52738c4e1942918c5a3080214ba8d6c07307aa10d2841c19b06b123de26f8d26914f19d423d48778b4246b242cc2d90dd11f1e34087c710b1219e918886690eb22a443a486990ee23da432c3fb08be1074432886e8fdb182432747e98b4a1d8c3c444ef8b32420c45388a31152238c47387e9248103e626a807d0a860dc4939850f0a1606ac3f587ed11aa22a443488e7083e1d4c1ea871509dd03d607a80f9005549d617991e0a483150c1b8807d0c8649022d7c5990b5d482e0c4920aa4e713542a183710c8649c43a8850d11ca239c46a88a910d21fb420f81a507aa056c27852718a860dc403e864324df06ac1db8750a4db164c23b526ba1d60cf28f2c37702ee4792934c59f031207c2933c4a9246d49964718866a4c746ac0d25241a48206aa851c6c32145498634c86370df5497e3a888dd11f323ec2ce88f90ef149762d286c10f1545a62d29168906b236c41a525b906e1d426e3cdc709fe13f4846525989b614ba92bc5a1042216fa92ac7430b4a1a643c7523b80f648ea929c5a50d7e1e1c29481030939494629d875d0756371a927c64300f60f5c211423b8b4e08ea926c0c108c5492e2d3856d0401218e0d68862a147169c851524981ae00aa851c1112145138e26784e2a48f063c10492458b4e03fc10252438e3e37e22dcc5a10b7120c62cf8830a483143c3a8523f85ae18fc46686e8a47b18fc803523ba43604c491cc86711c61f52592c63f0c862c9291bc3fb084148d6375923391c248c647188d0a45f085c32a520d84620cfa3f8c3a90e6e0db42cf81890a8648343f847af801a22743d751af8b3e46ba916c6030bdd48ae0c481a8a453099c786522780ee06aa186c5a5061948962a78093028a050c05780e30096011c911c435244314ac0e6521f8206428290cc7510d46222e90c88e490ef22a444547d990aa1f620d6c8fb10ed06960d684ff034920262d0820d101148768a388cca32313548c847ad89aa1eb290dc6430a7e01ec1fd84ad0841486637488d391aa234a90bc2f311e148561358e10a427066c843c1e30b4e421c8d88206a4230b0c1ae520f80860d12849cfa1051a424a906c8fb109a23743f283bb0ea20a2c0d5520b8eb61cdc90352098e4a17ba478c377103913ce26a84f286af0d5c478509983c642648fe5207875642362ce908ca3d3150c8f45205a3b21d3a8f7c17723dd480e1628354a40347fc1a087250e4e17ba8ffc17902e200aa8fec5a70336078c10351fb80f218f421051f98a5614a41ac51f78e8647ce2d291f2a3eb110c2c051f3861a1d8c8e0878ea3e318f420d51ef89aa0ddc2a4834521d613d28f6c345068e0d0a8f5c74f064a06a28dac5990b121d5c8da47f18fe223e40f885610ef1221e2c68886a3d306a41db874ea3cf16843ca830c86af23cc46f435586aa14b41ab48878eae1cdc26785350e36221a1e1c793078546de8db874aa11b42340f851e58326478e2a481cea3c315ac2b68392a3bf133c38d84e4a25f169c897483183e220c41dd51578ada15948ab51dd812642ca8edc5a10f2e16fa443c4e5110e222c47988a911be23f447b874b0eee1b443b851d9a15e237a8ebc08d010e00aa8eac71f0e9d474e46f874ea3a31b148e551cf815e00aa8e6d14711b9223647d888d0a21472e39e87410bdd47262d0854b0b71214e42a8852a38f240443ec8d510f9471603c81aaa3871c743a751b58ef245242d750978b4e1d8c0f191b50406425c8cb51c18d821e82279c17709e546fe29f863d0ea144ee85d913a8b5714e426085aaa37b0404854513b87260e54180913aa37701e40a651b9816a00aa8dbc50b084120062d3880100be0812400c5a722b620040ef802aa36b14942969086a367040c85451b181fe089a8c2c84d10a223ec45487f1114e46140f8517989aa45e28d7d083031222ac0f887fb90aa1fea8d6c5930b7546ae45191a991c61fa28d3c67d20e54696426885111f622a43f888a703e215542d751a38b4e421a8d0c5a71011467e2d282010afe) (q (ReplayFast.packedGroup 6 0xaa878c111093d43561ba91fd05e60d54161838e9fc3199c8784a1594c63f8450a821313da29bc86a8a6aa7431b0c37d50d5946606249d291e7274229c486a8a5ea74b1e5c53088e314e24e8e3a19186a7430dd49cfc79707814e762b485b8a44f0dc4913536d808a44d250aca151fc2298c4f68a6b14da4e7453890851146226438d873726da1d3a9ceca6f0f260c34530839f14be4e6e1ba83c0a73301cc21b5397855200aa98fc71d263d4e563098728a7271e4c9c8c6c1213d4e3e41b9084a71b01ec098538b8d7e125a7f0ca631fc227b45358537042628cc0c4821b134e1c6c9bb8a48a7131b2c3c6538784be00aa9c2c6250c0a17ba9c1c3710c7e0b6403b8290a27b146c28c913ca1ab1cdc86a53818e6e1d3a9bfc60b26fb19842f74fe19fc229aa2e7c5cf10ba0f6a9bdc2f326f31d8c1c9537780ee4dc41b888e7063a06aa9bac7570e6e1dc43a586d10eed4dce87c83daa6e30dc431f8752a64f03a4993848ca6df03a40f74fe1942a27b47f0936d86e2292298ac1dd26293f865369085114622649b64b2d8cfa299a50bc27d1fc1285650b8a150a7a2cb250bc5370a62285a9b6ca490c7e1c6c3a9536b8486217c40353698c1a0fca9b3c7fb0a0a07ba865d0cb0e954d96205852ea6c723bc3b8536181d24b0243ac87512054d7e27091d90e954d763ad888e8f671ecc473442389be108a9adc5dd0e554d66384872aa6af03a474153558802125a9a9c63f06ce1d4a9a8c89924ca48f29a7c441111d4d3602583f0a69714b40e753498afa11f29a3c61107e94d161fd91a4a5674acc272534387ea183423e5341840e4cfe082810b00554cf622192b8a36f01ec32191b6a6771a6497653398d86127299bc07306c2072a99ac3010e254cce28b852b03a14afe9328899257d4cc630a9134a65f0cf48688344a65b21f4452532b831e074a994c4a323494c9e2af81eea64b451c0d693238eae1a8c3bb850b091d4c861ea871523154c7e1b4874e9c7b1084431848889c70f5c2c58e3d09c54c7607488caa637481427253198e6e4c5e34c8776a62b0eac934531380960fca434c8690ee14c463618496a61f12248e38776a61b46a4966530b8a5a0802984c3fb01d24b349328420a60f118c2ae8770a60b16340b0872309c9206e0cd881aa60715ec23f53018e861e3a97fc0e7040d4bf602f8096a5f71d5c973c73725cd4be60c492f781d242b297ac09725e7006c0bd52f190fa1fda977c1611bf14bb63ab8776a5d70da40d492e98a1e1d3a973c6a30eed4b96022803f08f5483e020920e9bab37540d252e38e7e0bdc38952e18aba1dda96fc5610ef14b761548394a1ab0da438f816123d11ad62a290d4889317bc22486b5092d22d632c85f30c8a1a0444d88b4a5b721f424652d98eae4b5e39b8776a5ab078c10352d387f22232844c60521124b462ee8728a59f1b2c24d4e3b9c761382951c19725454b363fa887b215919ee33d8770a5971d74964c7370ef14b1e2008498a58b0f5c85852c38e6e46d2960c3fb09154afe38d863d236d4af63058690a18b067486252bb8206126a95cc6c3093542c62c2871b210a42c427052b7a1c207ba95ad1490b5d4ace85788a10b5d22464488902a563122437287b78f6e235a957c19500554ab639b92ab8eae1de2954c67d0dcd4a9e29e85b2a54b02fc01552a385ea0562950c61107e54a7e8ec84e08e63110c24b472d8e62175439651d38a6e1c6c2c684e51bf242bc28791d2a53b1104245529b8abe122a3d4c1db0f514a662c2871b252f16b485884e4a52b06540ac52939c7610723d7c7af0b9d4a163a18788a4a347e421a523da47a1d2a927c67d0dc9482e44c920b24760f5438a84f68f471e8c3ed523d8a16106a91dc63d0ea5482e93288990c7a106c2858750a34b1104244518585e60d528bbc04f07e5448607f91fca23f1a8c24451138c0e0fba3ddc7a90f891e9e017815d01021e9c3dd510d81364426020804509e143960ce80650a5d43562c885b8a18b065c01550b9835a21b2856c59b2509423e11691209c4312b491d48018336200247dc599234923ce2cc918491db08b488448eb8b4e42e2471c1dd241523860ee925091b714cc92748d985ae48f246ac5851c41232e1d5908e84831804120409f8b4e027a464c5f922ed231613890c4917708bc88648b784f24352458c22d222522a6116911e913b08a48724855841a42b20f9c59f03e5095e11582568b6716642d942ef845e0bba176c22f05d90bc611782f085d708bc175425b8456096a12ec22b04b90a6e116829a852f08b414b4299845a0a6214ec22d05390f6e1e583da87bb0f2c1ee43df87960f7a11fc229047d090e11482428917166c24544e5899e1392270c4cf09c116c62cc85b08ef316743bc41f78b3e07da0f7c59f03dd07d62cf81f48ef716743bd47778b3a1dda3bfc59d0efd12462cd8490891f166c24744898b361222246c59b091908f6114823c9033215440c4891915222423d9c8a90f651ea646d87a88fbb236c3ee47bd91b61ef23d3c8ed0f4d1ffe47687fe913723b445d487391aa21ca3ebc8d50fad205e46a88168a23238c288481591c6205244cc8e311c12186479886090df23cc437488f91f6223a425c84b1195225e42588b690bf212c42f4883913a220a3e7c89d0f9d1efe44e87be907f232441f47df9192) (ReplayFast.packedGroup 6 0x227c870838303e552662d285a1163a524e29d85b2a75715cc2b885a527560e5457953ab8ae615c42d093ab29262bba9d5c2450462168c2b985710a4a149c9d583a9072a2b9c576896706ea12c41ac835d05ea097c01580af18394eae2d185730ae24eac28781f521c2227ca4c949315d9526627e84b10b654eae2d1949715da12c42c48757275616c2a4bc5730ae2524e1798396990f169c5184c7f98de2f1c2d38c7f0276321c51885a301d22952a3fc5a10b4e088a674c5a30b4e2b340748aec990f0ad42d085a719d2088a63fcc6f01520ad463f83b128fe045463082dd0cba209c87e8c87052d51fe6378c7f076202a415a824719d204745d9865d053643f441382df0d9e1b5436f8bb7224e2eba674c3b1015215cc2b88c61214a19744e18c87870635b263fc5a50b421e7452783b51af131be15a8bc70b4616842d38c6f28fe524c643822318fe03646748cf507722bf457c84a315ed321e67e85270a2a0dec64381d0a927168c2d3813b292e034ca499495181d524e2d185a7134a524c52a5497827651cc6078cf50242271aa49c0e9146131fe67e833718fd51fea3f94931869525602f8112938f168c2d089cd1392128c4e35493856a33f42d085a70442087c1d881150276036409b8b9519ea303c02b802f0dc20b9c41587bd0102103420a910319e151fe15a8cfd190f0cec63fc76d1a0931be67182af17a9315662a876d189d3186a3f82dc978f091c5e382af056a318463f8c65292631bc1dc8c871906525436786df224e31eaa4acc6518de0ee432e9494990f197436a82df104e43f414c838718d20cc4643549585be209c87e8299070631caa49cc7f066e321e3b68c86a92300d411e548da91a3544687827f1935523e2a685bca91b523468e82831929523613d82891955522e14482831ef9522613f82851c21521e19f84ed0679031601b83db21f20312a42c03120f11a5630782b10d29520e8748680a90300d483c547fa75e0a6a898c2e12262031a88dc2e12236096a2e1c5c30b921a0275dd47f1d760c847c0547f86220c3c756547d8a9a085c43b547b87f612a424554798a9a08640e753ef841e4fbaa3bc11123f951d610a83bea8e700fc09a943496db12ec5b64b6f894a12ac5b74b6d895e13045b654718cc21a3a35dc6bb080e125aa37c59508861a1ca36c3eb08ed51ae2178607008a0fd2a34c539095216b205bc151016e00aaa33c5390b6551960cd820f04094d4629f863d26a1518e480890310fa462424484fb0b5951862a4808d02ea0732a2fc0450c0e10bc1f9545d855e0124071545b92a618f449e51cd8e6e4732a2cc8d31149515e206864aa88f2aac31f8a509bff296c31e8a509be737fc13f8273051637ca6ffd447050a09b46ff5447a88e37d2a2ac01301bd2c965928a48a8a71bb48a7545183760252a27c01d003e472aa26c60f220d3f061c38fc0a52f14c494b544b84160802a24cfcd1faa0e347db53bba7761d42a23c2791ed9496e29d863f24b616baa22c2671491510e05a941501b951062c885450b7950fe29d85aea87b056ca0c543b8f161e343a0919ca873161c2d6410d8b0e12ec2d64107821a041c0155437809650d605780dea867013427b54018c6e5002a18c04d00a213c23d1c5d9002a17ac0bd872b23250766017926903ea156c0ed81d900ae14440b483cd0f454f169e288a08aaf1fdc43e87f50b3e03a41fd85110aae122aa17c6cb213d50b62a181a8a8571574244487588821a8c23188750eed50a62a28591284b462ca129192a84f464c8c58153284b013c0bd54238ad615b41ca5421853e0ae2a0fc757239b1d3c8e687768333422c0cc820711d615f42048498833314ac0cc8499283b112c015541b893a126c295857d040d50662a387aca82f19942265415808e012c27840f5a7fa03d421ed3fd040a080c0cc843ca827472c3c6541181ee03ec015540fa33a47463c491d10f154f4626193d0a81b14f42d7540b9ffe048c73954098c8a225c4035245841e49129e0c75d2781501e78583871dfd50162bd8476a807078c10154018a3614ac21c40fd881203f424c531b8e6e4c6a9ffc111157147ae2d788a3113246a48f553fd83be065410053fb8e462352959c58525654a560ef9294a7f320f42d753f7853e0af29fac4a327e7110424653dd82c24f729f8c29f071d4abe0cc92aea23f12dc22083fb223d4fbe07f8202a7db14d429f8a2ca7d31e548cfd3e90b7a146428d919ea7d7152c21d53e98ada15ac9858788a40b1c6c90253e78b2616fa9f2c54b0b814f8e0888202a0af0f5c38d9056a7c30f5c7a75205a40a13829efc7951ed54f762c68df8a7b71d843c753d9a1ce1f129ebc51b0b794f5638e871b167d28be29d8a2ea7a7013c89a53d180f241f29e7c5530b5d4f368a485ac945f14d42a18a2ea797162c27253c98c52189c29753c78b0a13929e2c86f08c54f0e1168240a7834eac2d6531b8b0a4c6a9dfc737276136f638f858b263536ce6d9876d1b7949fe3ab927f0ef14ef63a793bb906e16b29dcc543113246a43a8850f03514ede05482969a7f32ec1878d3ea76b0a7c15b53b3854e17ba9d8c5350e36163498d53afa21e20a29d6ce4d1b92048c73d536da6da10ca9d5c8f9113d06161b88077034905fe0c2801302fd4ea638d874e910f167444353a787b6217c00653a58172)))) (q (q (ReplayFast.packedGroup 6 0x168c2d3846287bb168c2d3838b05c204541ee846399ea2eac32f917b05363074050949487bb168c2d084bd094e12e45b8438b8b46169c36d8cf51756197c8bd829b183a0284056c135292902ae58b840d07ba0f6c267858b089e165c586865f22f60a6414d80ad0156272436d846310da0e2c44749c98b2e0b844e4846310da06b4447875d0d5a1aa4310848a961b33d436d82e1139312f44e445c78b8a0c2402584730c1a0fcc2068b1d172a171a2e2c309047a171411f45c78c1a012c23983f3161a197c3d283090b42169c3fe880321fa1f7c14d80a10006171c58a817701be045416e82e107621b6c1108c7b28be2eaa58ec309081a2e54586865f00622c748ba823c961b2dfc5864b958bee1b6430c9409047d2c761848031047a20143df8b1c970b1b6430c8644963b2c745bfccf50db604a41704b1d881a012c14d80a1000e020458dc11501bd2c5e678907b1ac5171e02584730f4a0fcc26e85c7161b2e542178cf88b8f0a6c00581688b8b17fc2fb86010b8e17142f88309005a000c002803100722c3414d881f106a2c5c6228d85066634d41c382f0962f11cc1f98b15216e369ca2f8bba962b2e142178c4a961f08a4415882721ce43f4120823d047e000c01880390be217142fb85ff0bf62b44159829b161b33c461a8d0508e613b49e94ad1961a367a4e6c3730fa60c244e686cf161e20ac873823d15a208fa587c5a50b420b7c5fe83b10f392b462ff8bf90bee2fb43008be5006200e45bf8ad117890dce1b98d10907f018c01543738ae615c48528b0f0fa60c245ea82b31a4217ec11f87fd22560dcc66187e104ae188c02d8d25058e30421b9c309056634842fd823f100620fc0598235058a0b0c6928c1104be168c1b98aed090a346a1b9c3090b4616941c08d09068e0bd468783b306e6067c58a83ab162e25ac074802b01aa274258ac5a10b4e2b3c4ad83bf0056035410f4b0f8fa61dbc1848bd50572338c1c18b0f0ffa44ac87e907b1a4a0a6414b85c9000e02a412d8c110592330a587c2290a4614942938515048208f48b18d15007234a423990b718712b365738acd15e70ea45794b0d9766313c6d78d8115a313b4a35480b80b6096a3e9c76f1792202c56887d319660ae4585c6250b46169433086ed0d992c26891825a8fa71a642d185a705a20b3405780690fa6044a582c37703a52bf6311825a95d7197c6304ad18ede202c6498bc915d62b4257cc6cf28e12bbe34285ee95d715c42b990a50b46149429385a715d62bbc57c8c9f0706270c6748c07015e044c034835c95f3085462c4aef9956168c29185a10b4e145462c821f01b204ec653843b171a10645848b0509462c0a575ccab0a4616842d3851506f6316410f8c9f02760e0c653843b171a10645744ad18ede16942d0879d1975273e057811290171dbc5e482b3195e3254151880b139e0ed464f49cf856632bc6558c950dbe0b7c4159123139e1bdc16382c5180e323c509c05b0c3e096a4e7ca031975202e11a880b191e0b14161862b1966327c60386590daa0ed416f8827112a273c3558485194d280e2d285a10f31273e16f88291136170c227876d196e1814653845519460f3c02592092269202e2d185a5139e301c4058cb30c4a1b343788cba90171b54311880a939f02cc2d185a7058e327c65983b50daa188c16f882b2246096c02a8059022604d45c6480b80b6446c0908ca68fa704dc62c47ad86ea0d723b7c76f055e0ac45f887ad17c20e044058bd88f5b1dbc15782b1053e2b442d28af30b4e2b34292852717c20ea4573837506b11dbe2b985710fa62f443b7832f072e2f641c38a4c8edf1f4c3b78bd1178e148c29285a10a4e169c28a8a0307621eb410f811502722f545e080a905ba209c87e829707062f7a3d6cbc70fa61dbc5018245042a1eb45f449cd8b4a16843cc8bfc8f5b168c5098bd5057a271c3d689c9096212f458549c98b46168458984a716191eb62d1856f0b42159428a868b0f5a11e4a358bed0dc62c6c2588b14938f168c2d089c9139a271c257868b139d284e04c805f17822f5409089a49407168c2d085a70442088c0e1809317ba2fa45ea83b915fa2be42548af48edf1f4c5e385a50b422ff43b783bd0f391dbe5758bf90ede2dfc29285270a2a280c50981d094072f7429285271406284e1978358940715cc2b885a50b42169c5e281a31406284c508839511c2282a575cb7f17a215cc2b885270a2a0cdc198833b03a22f741cb8bd9178a068c1c38a0a95a32fc4405c3310eda2fe23e9c5730ae2168415a8c6f18fe1f4c40583971a120e1c57747d3856a31fc63787d31016168c2b98571072e34241c38ce915da270c06c8d1b09462baa405cd2106621db469447d3856a31fc6908c6f178e168c2d38c11026e02bc089805500d2330c56887d315a62c3c12b880b221e321c4544b0f8b4a2c745794ad38ae615c485247d38b46169c56984b1025e1f4c3eb81ad114a16c42d9855129352b46608813715a22c3ca4b89c3190f0eac6884c7f978e168c63f8c8727562b4458787371196525c4e180d9026e2bac60e84a315d9526e27d848a961f168c2d28b1713a2036409b949b161d2b462d185a715a626f406c813715a2526e2518c1ca757168452c4c8798fe31bc64393ab163a526639b88ca963b07742d185a50b422c7458b84b12932) (q (ReplayFast.packedGroup 6 0x6ec9518bbb12fa263c4c688e1079e1614278898a978f27346884bc5978a3442597cb2f05d52f166a182891ad52f0614f94968b2f165ca3f4bb380c6017c16749cd8ae615c485285a10b4e2ecc4e683770442171a5dbc2a1270d2ece2d38a3917662eda5ddc5730ade168429385a70a2a0884111859703a205cc01582a101ee033c05f45978ae615bc2cb4bb78b4a2a822cbc13b0b2d2ece1d58a84975f2ebc5d9827b1a36115c5ea4bb397ba115c6a64baf9792115c6534bab8a46149429385151946345413d8d4697232e446878c9504d2330a5c8cb91191e09ec6644b9184de099c64d4b7f8cba0a6a5bcd265246d2dce3ce8c8a96e30624937425984b2090a5b7c03504852db60b692a28f5b149429387ac963b1db46904b13963a2c4c5d74b1d85160a1c6a84b17962e330c5cc826b19292c5e58b826704e22e3258bcb9104fa323a58ac6590d012c4e144828b17412c362d085a704412c2e2b9857122bd2b4602080988b8b00cc2e2496ba75e0b8a4adc33b25450e361c6895b191e09fc669495b84e6099c655438d992a34741368cc281570e341d880ab0612256c4b58d1119c60e0c476496b815603041c685710ae642944ad82b7057a2c4c123824504620ec4292852712d60dd45858ad101ee03ec58685e500560bd41ac4b0b85ba209c87e8ced1a86029c63088b10cbe0e1c6b88d3316160cc46b587491ae92c4e2d185a505960b44330862f0d9a1bbc9cd496b8ae215cc852895b0b4a169c4b58ced149a29741d58a3092d702ac0938d67061244fa4adc95b05420e341d880ab061225ac6888b1305620cdc587cb0f1ad925ae4ad82a1071a02ac4b58d1107620c24589c5a30b4e327ca4887ff105244e416e8c17022a048c089805f174925ae4ad82b11ada25ac1988b0f8eda35d24b5c5250a4e0d624b3c5650a2a0cbc198919292b70a8415185710ae6429405580c112b62c3c160495b871a0dd41e082a3046a14942d285a10a4e169c4b3895b1625259e4b3838d06ea0f0415182350a4a16942d08527075625ac5894967871a15c42b990a506ea0f0415182350a4a16942d0852712ce2c4e1ac835d05ee09842f786890f312c3e11a838d048a091c1ba8b0d8a4a149c2d38b0f1626256c5864b138a4a169429383ab12d62c32587c5250a4e259c586c35905ea0bdc1324ad18b4a169c4de89d10756270a566c6d905bd0e362b98571159a42941c64acd939235e24e6c3b50766343a4e4c5a50b421e724e3d3d9018522de6af83b91a591f4e1d4876f8a764b0a2e3cc65076a31ca2e2c7c90185165e09c91d7054202fa231c58911c10e362d285a7159a16942d3838d159e0f761d58b00871b16942d383a5074e2b521b9c05915f908961c682ec815b02a414d40ab8fa61dbc1848373015602b4018823d0ffa1ffc89590fd105208941ee82c117ea2c2c4e48bec87bb1dbc3e98373015602b41848031047a1ff489590fd0ffe20a411282b30b4a16841ee82dd05c20ec436785c50f3e36e21eec11d025230741638d71076a0b7c3678a031b71089611482b9056e08941ee85c71616118c2cb811d184222dc60545978cc22c2c2d185a505c21b3c36686170b2e22dc3718cce88c72c2c03985a30a46168428a846305c21b3c4e380d9026e10ec63b8b6d16de2c4a4e3c9c71399118e08a8129139a1b3c23182de939b169c2d180af0226015433085a50d9a185c12d8cce8b8f336c02c825b0b922b4414c43dd8b46169c1ee80af00d2044c08a82c905ba0ed46b843dd87ba2c3461443dd8b461694330862f0d9a1b3c170811d02523072112cd01161633e445b8cbf059233b460783b5023a0b72056c0ab06e61f4c3b78309044a0ae415b83dd176e273405685c718512c368b38ad1870635c22e3cd950242271a056c5a30b4e02b21eec5a30b4e2c2c1ee8cf9175e171c0568c208b8f2c2c8be8cd315a235ac413838321fa459a1eec5f7047e1ffc41485c707ba1b8c0a643dd87ba0b7a2e3c5f7047e1ffc41485a30b4e2b442e380ad815e02b22e3c5f7047e1ffc41485c7161a0b7a2e3c5f7047e1ffc41485c705c22c363718cf5183a45f46674ad18cc2168c2d282c90c5e1b3436782df05c2171e08a85c6844b02ac3e98309044a0acc5fa8b0b17da17dc11f87fd225627264e482c51799272630f825b00b60b1c5e0422581560dcc3e9876f06120b044e487ff10520c24112811505c227243fe912b0b8a2edc4e6c13b19050896184822505be27243fe912b0b8a36ac3708d948b8b1b3c2d185a50cda0b1436682c70c2e18942cb86df184a202c66b459799a6202c61043dd876a2e92055c3090fa60dcc4e68b0f01560acc2cb85c507ba0b7c112c3b1076a0ee42d085a718e62e941128d42939308a4120823d047e458c01c85f70bf62b422e3c3b10b42169c1dc85c70242300c1128c148b8f16842d38c771a9a08960e182248b8b04541ee82e08b2f0acc1848b0f07ba0b7c170812908c70ed46b343dd8db61b546c840ab86121f4c1b989cd161e1dbc15c85c50ffa201489590fd112a21743df85c7162e00f405583dd082a33d483d8d6687bb168c2d383dd022a04740948c1d015e044c02a806915fa333a1eec2e101021b6c0038cf50717197c14d40ab962e00f43008675161e02ac1ee83db07160f742d185a105c2045423184ad09862de43458b7288c7) (ReplayFast.packedGroup 6 0x4b242b092689a5b0e940c48b1321221eaa694d0e1228e07cc2b092c89a4b150c1b7875096e3150c5b84d219e620e0c781435786ae1dc2653c44107f6329a68ec71d0e362cc268dc3d109ae14ba68ad4470c8637fa688c0cf01aa00aa65dc535197533b607d825f19d9343e17c8d009a133f5c74484851fb934162e985db0ca134060c6815899fb14649a54cf9832201c267ac23704660d6a678c517244133b6202807099d310ec21a86072269338e29a91d499b7133c2c5886099af25144a4802a99a74fcc3db86e8999f1cdc90c40858a7e163c1eb871b1c76106a041c08300020212582c19316091d363a684fd0ea5138e25b863d09c5332636193549987471c9f94cbf8b1614d465f488b8e3e14d416b863f11164d4a65fc63d07ae32ee94f8752996f07749ae4cb38a6a1c6c270875307aa50022e3c5350b8d080e10182050ada4f5a657c103258d32ae36190c2994f1cdc3ae86a3261d328e33e863d096e11041fd92b0993f163c1eb92049937150c0b08dbc992b0814101851b0ada16ea649c19b0409323e6418c878a2e16ea641c1030d96127263fc5bb0a2e146c24c857d03fd2e5613f8b9498f71cdca0f4c6f8a764c6a391c72327b931662a1922698ab14e49624c4f8a864dc2271c53309c5312e29c923a988b18148934c418082514261cc283291130d62c292968d2b199c34a4c298a6242c2382c4d10e090ffe1e683fe89db18442764c258c4a514a610c18f28953076059945c982f150c9f6453786ea44f2120c537260908a61148240919300dc4644bf1831e2fc2292c5450a49305610993e898231d741d392c8981f0bec8cd4c0b86f2064ca3c4c078eae0ea46e34c03893a126c204941c97fb229446986ea97f31e4c1e04bf5843251025f8c20b23451e2e3a0873d233a45743c54bed89aa45425f4c4a907f612222b7c56f06892f96220947a97c3463c1d983b51e192f1e1e783d10bbe175c2a38bc697bf23f45eece410ee121d6252887497b315142c8918a97ab0f4c1e88bd1820612625e6c3cf07a649b25e4c3cf07a2177c2eb854b178f19342194bc5879e17a42eb854909e2462c0bb872a97831da42c045c78e36171a5d5d0591fee1b5482d48c59be62eac4628f7304fa38125dfc3ab03e31de428781f09743169426b83d1132f1d0c5d04993932e128c25a8992932f265c254899097770f3c1e880930a9e10d25d7c3d307a24e2a5d5cdf31c2e3dec1358fa09743064c2974b0b82c225224b3c19b06b921a61b7942c90cf12ac91b88670dd5198ea38868f0cc61e1a2e3c58d10d213922b2c4bf255114962c884f089db13b41fa45158a764a62055c56501561494293851517562ebc2e38b0b06b20cbc52481d1161e2eec5e283ab14c1171e5d08baf077e15942e380ab0a4a149c50a896706b12eee2d28a70975f0dd45d04bab8156169c5194565815615945244b918aa615848d74b738ff624143bd497d868a182c2b7c33d0e161ca22b2cba10aca0dd45c845658ade15945d08981077a25f22b7c5650add25f662c8b7318c915be65d8bbf04fa34b22b2cba106ea018c5d080ab0a4a169429385a7291a2c2c1ac83bf07820bdc5dd89890aca517c5d58baf16462cac56b83ab12f915962b7856508f92eee2b28515007e04ec04c9451085e0d1427890ce8f4b012c30687a48d6f1af435b85ee974b1c6c57d4ba18b8e02ac5314b99846e08d41cb4b8d80b6446a5c4c06301292dce13e8b888ae715cc2b8839296df0124a26497d92fa34424c6c70105e1257e13f8a48916f00d44ae45c7916e171c1d8895e916f263445b4b1d8c0a1942589c1dd24d12c3e3048b0d8086441a4e6c45914cd272604087bf1009263e51987f114e126361d889c8931717fc5b749898c56260a2cbc2a1005502ae05583750b2d099642283a28157165c055856f0a4a149c2b28265291a2e44119862b1302018c1ac83c1077e0bd44c182b905820a8401f813b00560f3c23b80de93071bcc8a749819302260c64a82811731260e143827b171926066878c9b04fa2e823d6c0d908f909961238245046215c42b98597214a0ec405583090a4a149c3d683590782098417b82f512ce0cbc198898b04ca26042cb8245048e1eb412f85250a4e0d6417b82f512ce0cbc19883c104ca0c241d8898b04c20efc11880ab0b4a16844c185ef0d061e624c1c5a30b4a169c01285e5079e260c32686cd16260b4409c81129307148c28a86f30dde2c4c21982d1027202624c0c5a50b421e644c685ef161e263c1c189811312260c39b8531210a1c6c4518d5b11320a243a5498f9a0a1db467e498d8ae215bc35b867284cb08c415182a1055e0ac41328c550aca15bc1e7847f131a36bc5fc8d8508b624fa4c6c3cf0eda360426f894893173444694898b19c60ac458e498b870623b45ea82b5163925f66a1827b193d165e2cb85a10b4a2dca2cbc59712bf0ddc586495d938e090a2cbcb0d0156165c1b689cd1a85165e29185270b4e14544be895d12be165c0e8947f02da2eec12f80fb00e1165e2d3895f12ba15cc0dd92a30b2d25f605589cd17822f145e380ab0a4a149c4be823705ea350c1ae827b050e097c64f8ba512ce0cc41978bbb28d6262c6ba8c4109be358a4bec5250a4e14541ad823304be25f40e8816d12722eea4bec5270a4a0d6c12f82330ae616942d085650a2a))) (q (ReplayFast.packedGroup 6 0x106e31e853f1132106c28591be990b3214a63c39d1ec70e845394c85a97a321439683b11ec547ce29691f2a98b0ec48fb4c85990a52f2a61c7910b81530625b923c990b1cb438d8f6b190a113c1d08a7714fe0f5c7a694a907de181c4428f5d228e18f49b08a81297f1e445414c85a97a321438d872d07420ec44f7836f06fa3cea642cc85297b0e8453e54b58cfa2b1a642c72d07421c6c6428f6b0a6a153c1d88193296a52f43cd87432462292c5408a7b06da19f42529234a97b1c6c7b58791297a0ea454154bd8e363d22a5ac3b1296952ee14f94229ec716a438d8f6b1ec61e82a5cc36d05aa0eeaa5bc4a325393d8e2d4871b18523d5c7b584550f3a3d8c3a186ef232d52d68fb879ca9670d9ca4d54b1a8a652a2a57c3d7295152b65ad8dff15fd48d616b863f246948f62c583d70c7a48f2983c441260d52ae31f8f5ca95314d42c584e0a46b48d43a952878e8a4a1aa4fc0e90882527aa53c743232d529630683eea47b14fc91e54a38e3637fa678ccf1092d528622080e9260d4c7639b931ca6bf14d49af524d85720adc33a924ca93f07d49789306a93b1d0ca3d523d89c2222485790c911be48f2a4dc63f0e994db63b18d6d072a19c6338844ca6cf129c22f536187524ab2990c71b21c54c1e253848aa35b12e42209360a2f321e4440936710c1454e2a29178a273152c200843495e3091c15c4aed87a2454a4ebc7710aba11924c3c86f1c824c1a3d9c04b086919e626785430cf21d3c1fc87b2930b1cdc8e1497f8a8a50549a547898d321e22463c79106191ea6200854b26da213a33cc5430e9e237c47390af063a13848d681aa8c430a8c339441b913249943a9932108350ff61b7839d07fa19f431086790f5244e457647a9873a270a33cc2d70c7e48d46274621897e12944eb43fd861225fc1b7839d0b1e06242a18b5713b6261c4c28b55099e474c07484a7227205740af867907fa21ec8d48af087fb11042cf848b27e6142c31083fd0d321d3c354930111ba231c3aa87a9111d36561b7854310f221ec8578899235213843a98d950f55525e3659355291b15ec980548980f203a41fd930d0f5551fe3a983b70f5525fe1ce81a926e21c6c4bf537186de150c39b83a926e151ee3c89186a8f31b0c37b50cd8f221afc2df90cd0b711fce2cf87f29aa3140443047f3888203a42538d5103de140443087f2a8e31e448e450a181ce428295bc3d50e2a2f6289cc58f0312150c07494710a1644e43a78561256e2372a38c0e90882163c6a8848b0ac22f7443c545d8a8601e431e81ab076e1d328e0c2f327e11e2625291a483b31e248e0878e83530dbc0c485430b3e1cdc1d487570ef234cc47f890311ba1f943fc874f0f5606a438d81d89a6743848a38d32a8a721f444454518e9a48cc372544d888206b444785012349512e35f849aa88f17ac395541f80fa06aaa0ec049221d4d6e2e8935aa8130c847c554018bae17a439553f98bae177c32652978ba24a5a5e0c5e90bca0f4c5e053ed8bae177c32553e99b06116c6d653dd86f20efa9edc6531ea14f662ec85e10c994f5e0c9835ca7a7167c0ee875b19b54ebe1ae8355141f1cfc18349a1941e01ec4d053ab8c7e3d7a998c051266137c603c8df0a747190c9ccc7370eba0eac92f50ff8ba643fa9c5c335270f013412853718e9e2374870914725be49a29b1c07716e14d762e985d50ed14d4e0a98306a69715148bc92a10a4940a636a902888cf08c411a82b688c311842a88466a63718f482f53058a32146c1ad4d6b8f2a35ac2de52eb91be313a965c53523bd4b2644c8c4ea06b3f6c81a86db204d199630686650d1d4b163078250a5871b2c8cb52b190ba201411452a98cce1a3a94fc60526b6193294cc6030c964a5e2ed868ea4df1db4836526d8e121da2921c18923d148ee074848aa44f45448b8522180be0252871c75721c52b963ca9284943b174c2f1872894232b9450e8367142148661aa835d032e0c1a904c25f06b9475e0259134a3ab4544867518f83124dba8bec7430f1945d63ad8cb726c5438e5ef92ac855b169487180b30b021d8415651678e1636028afc60b0c1a13da8a8c5d50bc61a3a65bc59f196d44f62519438a2730d5c3a7511b82060502152c2a50729443e309825095cb0da41b88ae4a19f182c39450b18fea46a462c50918812127a83dc14b05e1416e14f82d0a0b31b0c95d4e4389720fec6a84e3b853e0b326ffc6430b160f5c65d4df3821e00aa6e3c57d093120f638e883c9b7b0d9c3a7483d8e6e20f23c5c78b230d36e612282c09b5f1a0c2f744818a3212026d5c375077d369e1d592ca976f0b4c5db82d09b3f1e4c9d14d9587aa18dc9cc4d918a7616bc451889923524baa6b5c5190fd1336e72090af0b1e14d438d84e11ad6336a6c2c73727f13606309872a9af30e3c1a382cc9aeb182c6b8d47127b61a3a6b6c5a50ec6434c1ca4af198b22bc264dc36919352d0638d871d168135ae22887709acf08c419e4d6384be01c26afc3ab2781356e91591ab2819350e88481cc997f1c6c65f4c9b9936143c6a1484f8a96390a418c3a9106213fc4274d51888203a40f792f10915353616b8a4891f3062439b88f91a6b43848a38d349a8f0c1c1af4d438b16490a47cc36f0a8623743f2874f064a21a2418c73707520eec418884d0ac223e269ac3a91a67) (q (ReplayFast.packedGroup 6 0x6a4547402f86de0e742a181890d9e1e8c18482f313b2535c4518899235248ac0d5802f16a63cf4797814b117620e441d87b1112e05a438d8c291ed61d343a785f5066e105c39c8ee5050a19124ecc1a913b20c345644d958fca1eaa647c72707d613da63cc7250e25305e63c825916a60c345004b53835227661d886798f3a0fc63b194d284b30ec40d487a10f460c241f884dd0e363dac33c836f073a474c79e815f065a0cdc93c8f2f1dca3d7c12c88ba87e32d4c1f881a90cf22ba41b7839d0a86276c5478a4d0b12535c277863f11462764543467996a60ec40d487a10cf227c25a9c37f07e20ec40d487a10f460c24179830d1e5e2d4c26e871b1ed628041b791d31e7a057c45d833721e649e477287fd1ebe2d5e2fb824296a70c345658a0106de2d4c5624b5582b64ee25a9c543159229742c494d709de18fc4518aad13b350f49dc43f193b20fc41ce8a8887e30ec40d487a113b22ba433e8f65252e0fc43a186630c063d7c31f8b4b873a2932574c39d152127661d881a90f420c3456589d91eca19f455b49d9861a2b2c94b83f1a29e4eac52e41a98f4606a42a683f126c223f485789d90b1a138c96549d98a9a47942dd927513b5138e0ad875287fb2b0c16b8a5687e306a43d183fd09c62ba41ce84dd0a9a1d4c54981730f224f949f38a8707e24f8454444e387fa06a43d18ae90a9a2c143a9815b073a2a4427188771511138e38d839d00e614d433e84e3150e024c52689d913552d262a6887695d30ff434b89db873a2a321fec1a90a9a1e8c1fe88770a9a485c582837713b6024c52e89bb06da0b5478649db956e13746ca836d14b9276625f836d246927560a582eb222a058a12cc5f704b122fe1ea863719751d4e1bb88be87fb1a5c56287a3242e06a61fe87a306121d4c0d487f112391d4e1fe87530d2e27ea3a9d36111fe226439b85350e362e443a743fd87fa1d4c9468697182e4f9c3c889d503122b1438d8aad14ba0dbc03e864328fd27561fe875327ce1e4450048a78182229a3a9c3fd07621d4c3f3c79b27cd1d4e9468697182e52245a994d9073a1d4c3f3871b0b1a062494694c513aa4ddc57447e7a51a2d244ec863d098a4f6a3a9c36f073a06249468b4b16ae276c03c858d0e361eac3f287e70f7243840d690af11d213843a9840f08264be48448b5496a752249468697182e53641ce8189251a2d4c2c6871b152253145434b538b264a345ab8b490c7a4f6c2558c8f16a5536663c9489a9121e8aa62c36f0c7a32ec3a988e7063a1eac20a8f50a963039c0a154978c02090aa44d48910ed422636589709ea33d5c8448f50a913146c28c934585e6465c8c0835ea56f06741af43fd87fa1e8c1ce908d95260bcc9f88a709b2b2b1438d8aad1bfe29725a0c67d0e363d948ea8f6a8cf30e947a543fd87fa0e7454487a305e64fc453343fd96820dbc1ce83fd0f224f94a2086788f132a9c2508ab88cf30c345438a8d294629321fecb41211a0dbc1ce8a910312163c3d1859f0d2e2a3438d8cbf150e19e4a4b83fc8cf3152c1b786551b2a19e42b4856b0a16487c9808789151542368468b40a19b152c33c508d8d2e0dbc3d182f3211a4784179865527e229ac65f8a64a11b1e8c17993f114dd3a161eb94b1167534d6a0a80de990f117495b8770990b0fa488494152862014a5a0cb4118f30e744f84b9186da27aa5a0c7a3238227b259ed0cd0d7e15a42b584970a521e1a59dc4a126892ce68c19300966f0bcc9bd838f046a45024bbc53b07521cdc0c48d351722227ca6c908c8f470e843d1897726c2240c8c48a7f166714eca6b49778f460e8464289770a9a21dc53c4ae38b1a4b2a4bbc3a10d2e25dc38d937113dd25de4bb81a914351e8e3d18ad187422a0a4e9c6430e9925ee1f08093086d25e606c847a92e703640a247a3873a1e8c7b149718b26321c39847a3a98a1e8c38d83a10d2e29f24b7c54d0b751e8e3d18f490d2e1cb23d1d4c5166e1c6c38a83a1190a1e8c1b0836d06de2b8c94687630e864cd48cb8ad112dd1e8e59b87630e2a1d0c99a9197118e1c6c1d085a5190a0ec436386cb12e64a344b789710c7a25e43d1854d03262e843298c790a5e102c24a801d1d0a460c4ba8b3d01d2274a3d1d28d12de1b2c3d18a1b167a274c25594888f47164c2a28bd9079e0fac8c180270f4525e6a3e88770a8a2cf4255837d1e6525c638a897b12f22ccc5a0496f92de25c459a8b33a30625d61f58bd892e71d0c8cb87630e2a4cd4463871b167625cc4ba8b3923062f641f386070c1a2ccc31e94df8eda3d6a59bd4df074232143a188c7232e2cdca70836106da0dbc568c743081a28242a6947d0326074c0e7835d04be2b42a70c743232e1a6446394df07422a04365863d14f61d3425594e0966f1a6459d86cb0c7a2cdc25594e10e9a0db457154e191ca234c1da86e8a9bf0e84a6f928d14ed537e1d08c8514f153761558672a9b315542d753598e5a15ec2b5935907d65362a6dc57b0ad646441f0935929b3182c23b54d78b1216baa6ac589277b14ec9de54d38d824c023dbc6e90f6e123aa44c189291153460b091d2a99f1e449f354cd83121c8a974c4ff25d1532e3659300990b0e84642839d14e545fe278917f23253216a658c850d2e0e842c78a7f0a7616bc44f914726c22a0aa65d4c50d2e3212a64c4950a5d) (ReplayFast.packedGroup 6 0x28a629a871b25f20764542921715421cdc513d38f0e95076629a871b0b1a076446f88a10e9651a454c844302061cdca258aa083b31d6c2c690af1c8213843b883d503b1274e03a8c6b28fa0ab40178939126a19e429a871b0b1a1374049854f03262c148ee81cd0e5a29d41b0815b2446477c6378733215e2a8446f874d073e18dc54284370ec64cd41f193428cf300bc6358a9b00ea19e4a3e89d30f4200bc9d4865316b64eac57a4679a83205d40bb867892f71a2c1604679a32225ec33c8605288d274e0c9946123ca01d42ca8bc509aa51f401782ad126a29d452785890e3a19e454a89d311ce46241cf9469150a2a642d1844328de1aec85d858101fa450233cc5490b2a1354a0c83e10126536c0b784350a462bb405a844700d501d60178a97144e01d4635854d0b1e00bc0c98a29081a14fc33c871b29820f5c57f94ad09c2190c1b0888903a643240398af6945301d46358a27005e19e429a871b0a9a064c2c78a95012647740e6836102b6477c85788df0e9a2a7c31f8a4e8cf319e40178a9a944f01d4635854d2986163c33c802f0326289c5a08a2915292d0604991dd039a0d840ad8a9b18f24ec257bc53f26be142c20f441d87f6128420e4a299536293c55083d70c861cdc9af4a278cf200bc38d8a9a944b181c32646798d2e01d6156802f152e01d457b8679144a00bc2c4853b15364f8454f80930a9e12ec2d685151142228c0ad90af113207340e58361196528963d0802f144a28a45a08a268cf331ac57b802f152e00bc64481930b1214ec53a8a9b27c20e7c04991dd0a9e2a140e6836102b64ec48ef94530cf13226017819306ee47749f04c6b80ea00bc4f94bd18c1a182c8c54af780ea00bc15689f3152e14eca6b889f114606b444c8af70f422a7c33e8f6523ca29d4913871d1ed52bde29d91e514ea1c741cf8a85149e36f433ccc790a161ccc8cb86990d7e4ca454c43ff91021fec0f741d98cea076423d407580ea19e401783ff10ee4f9c94685170a8a1e6c57b871b153e2a5431e8f510956320c54c4af790ee151454d43ff805e2a5c0178c8915361c6c03a8bd1150a19e454f8c9b14ea0ffc1b082f315ee4f9432a879b0ad615b43a183992406465a57bcc6b096e2a521ffc075005e322454d8c9b14ea19e454f8bd1150a0ffc57b8aa10caa15b49bd4c898d2e01d2635d23d15292f4601780750d2e2a6c38d875b03ba00bc33c8a9f0b3e2a5c5278cdb25d52bde65f8a9480eb01d4156467980ea0ab433c94cf251a06240178aa10e6e2a549388a4e8cf301d4156802f0cf22a843c885bf27ca3d6454b856b152a12849298a988cf300bc63583ff805e01d415687370d2e2a5c2a181890b3e163c54d871b193e433454a42ad805e2a720ecc0d914c501d62d48543033e00bca6b8075113e07641568a9f0f4232241ff830d15410ffe8a385430312167c97d87371532223422183f917a10ab60178c6b0a86535c45185a903b2226444f9147005e19e41868aa10eae1cdc3bb92610ea107662a194d7113e438401785a9033e01d42c48189150a077447081ef1542039c3a181d90ad615dc2bf83ff1e5e1b04168814101b20ab21ffc54329ae227c870818903ba07bc07388a323520d840d58073028501d601789f3152e01d41ff8a85005e2bdc797c7a118d63cf257bca9715ee31ae1b88a4e95ef3cf4799879d09461d8c3a18a990d7e1e3a1ffc589005e27cca06889f21c206240ee929103de2a8407389d90af64b745278a9506e24b1c6358a99088232da03ad3db15ee0d842c4853b005e2a5c4f98189281a228c44c91a9035601cc03a8a9b0e3630a43a683d50c6e10da03ac53b06c200bc4f981890b12503445191a9035601cc44f91471ab6167ca3f8a850a760d848d481ab00e61624527807507fe1e8454f830d24b631e639b8aa087ff29d454282f3127224d420683ff0e860c343b1919718f21bc48ae83e7086d0ffe44c853b0f3a2a846448f591e5e1cdc3ab87770a22128c0a582eb0ea2186441983fea6871d0c9a1547f8b1200bc4f9940d113e43840c481dd296207ba9f0ca9b18aa2a529edc30906f94ea63298f5f0c7a190c57f4af7805e2bda9a1d15d232d4b7652784ef13e52bde1b08a950b122bdc96e92f98c86293a96ec53b0b1212d42d688a324ca22643a8850b0842293c03e89f295ef28942778af6a46b48d447352238a9e162429d93b1240a056c1ea9222a59723fc44c874a93a70d9c4e94e03a55a380c5715235a3122cca8d7c3ed08f101ae1f0847880cf01ac03351158e4a4b8a844c589235d356e2c48d5a9a1f017c0154c178a6a4ea25a9c71b298120ee29f8c9e8f63079468747a3a68611e20d4d2dd005505962bf89d8805f0ec40d4802f0ee60ea43ce8f4a805f05940d48ac9005e1e8c90b8165107509661ce8a8e82cb00bc0d487a3076247941ce8259242e0bcc3ce8f2f0a76535c45090af0b12067c184816525962b120b2c8bb029620e43d8816502c600ec6144259805e09641b68b4a93b31d0c0ec42598f460e748f2853b29ae228c44c88a1215e1624546871b25961d340ad87530a9e2a1c3218a4c805f09643d18c17073a00bc4ec8a9306de150ca6b88a3235248ac0ad94d30afe4a8c0c4839d0a860dbca6b88a3235206ac039892f126229845268c591356050c0a280fb1a212766017883b873a))))) (q (q (q (ReplayFast.packedGroup 6 0x227a4f3c2012362081a2e7c3cb0b9d272e4e58ea306363aa24e5c319064a3cea4d0c9a1139601f403b89e69343268451655318c0e0fd2056c65d015954be22a841507b531ce2a685c098e331cc638852ea3af181c8eb552d87020e1c782552b8cba0a72a94c68b08f543a68748242aa2b10bca8a4f8385622c3a75ecf8306420c8c1878ebc9f0754a418883251f0554a675583131d65549e08d8e56962b1b4c58a55258e0e1c3c1a142ef8e020bbaa91c0110542441a408c811104a548612d80070535547ea1b9473086954760cd93012a3715fc10355198d96545e088941aaa2b181c32851c58a824712a89c54f15da00ac0458434aa23077c0ff4dd58432523a42dc1611baa09020b3c16710b60f7aa87c14b02c53e16135827d1f493afe75f8eb506223e1275fc321061e3afaa84c0112a1154361bc947482a305440f4550ba52e453aa84c0b929cd541e1cf8a7ca77714ec9dd53c58b1e4f12a82c71d29a94f1622084a30cfa4f142d851dd8422195286fd0df23b9092e96282bd049520de29d863d0b5620dc3a540b783a6073c02f8041016d540e02195018c120942a7fd4ff200e1b5c7ff54ff8db61b6482f54fd84164f726a1c54902ea350aa7dc18f24894e1e19d9386a9f3070c04a54f78962524aa7ad1ff22a5404e27f850d084113ce2a484f2990b151c6424f8b8432285263bcc771f060c5c8094c7786160c3c7c54c7598ea31dc2c054f3a92653c68a48c108e47485c10e448d835a451c246436386c61c8aa77c71b26e153b62a1836f0e9d327e0ad8c9ea5a31e54a204b1da5a22c72a75c0330185520619b910ea79f09fca40539580c6026a970cf771f1209cc7b751dd9da23b541448edca1bf437c13f827b1e69437e78a82831e193b0e1fb936498ff161c25e85b08aa3233446b81ad231216c42d9855109f612223bcc59b0b0e4d3a243c501090e2182246c48f091a142c9704687820231fc10885690ada126429581fe8ac3180c328455f8f2e4f9a2acc37923b90ffe3c9868683ef0ffc3bc88ff120614443fc855b03ed0ffe2b0855921be07da0fac4b1271e227c9e783fe83e707d40f9850d0a1e157c2b08491238e1dfa5b5c18f041a08125acc11516b62d642628b6a9d5b3b0c1918eaca1674e541a048018416064c1bc90b301222002a74c3a91a51510e8ce8b38a71f06b4870938ea78f0b549c643ff8b6216cc2a883fea5370ea4428c4b12536227c4284c7f842231fa99ac531278d199639f933488d311a43324c458de231129bbc4d528854c5e2a19376a36f14fc8db52bf8a664afa603c589180d155e256855690cb12844324687a9c21b048c387610df21a1c8e552f1888a19ca91dc3f90a164c5c24f4bbf83ba451c870875d177d214607484b110a216cc2aa855109f607cc978923a87ff13fc1ff53cf8aaa16c21ffc0e907fe1232993c0e9096216c444f878f21c206b434c932691f7130ca334851896216c494d889e8a130ea4426885111f6451c8c493cf0a11539e15e92c5056d2c1e44f85b09397272c03c8b069d170c6c3b84e519ca2048c74554e58d964ec2a71c2a9017d53863c9925ca9b746243fc940d0aaa49a2a6cc53d1ab54a6e0d690e101d207d40f9850d2535533e0c481f4a98b14f4a6b4cbf8e8632fc59c54b186da2922a3fc64928fd52b628d835ea91306248f5547f8c8e17baa37c68b08f951861b6949aa72b4e5419e544b898e16ca5add44b13ba131c5ad54538c7a1b92a25c4c309822792a23c6bf0f414f8612f91849acf08dc6b353db811642d2625c1a318954ec6081920a90d30624434485b8fbe216a8e1c36523851c163a585f30cb20c2c30c86810e0a22b28f5c3690e6e14ec2c491eaa417110c24d51f58b4647d21f6c3ed09e133262218cc896ab14ec31e915d0982228c5aa920aa7571db4831446d88da125a6f9c1091be54dee2948070a64f4dec2589326a71f03a49c753a986e2496a3d7c7190f5d4e3e993937b8a1a123a9afc71b0e954d0e03d8420a66f110c9aa52f9880219e2975c25f19f146e6290819123714b76203852e87230e440fb52a1a792193292fc837296506a68a081a8a4a71a8c54c523d8e2a4e0288fc4b7223e1a8c22083fb10f64c3c2ac8510a447464c27b85472205480e2c281610e3e3642570c60d226928665708a0d06ce2862570c36906e22b82772cee504ce3bf28efc04d030543368668f3ca3b3036498944ed809e13b28aec4c10b6543361dc8f1c9ea312a455b8abf08864162579c3a515e53d2e27892a123253cce39b925e9e5f0e941d48a9294130d941b6836f141134b603e8d2c8f6305b43d84dbd8e3e292a676c29f059532fe11b823306bd20c616b863f106132cea2c86e8969b0e941d48b4c993f1c548a94c898db63cca63cc245056d31be138837298d70b5c52c4b418c7e0b5c3744aff8802320a0cec089033a33b257bca8302c22b12514cf4b076a3c72513c6cb1571274e11b8235071d19e60819338855b432445241d982b6072a03ac07518d651f433c85350e36163401782ad03b22a7c4e98a95098216ac28a88a302b6226495f93371895274e049854f0a6a1c6c2c68193160a07345278a7502b652cc8ec91de83b301d4635947d055a19e426e802f13a62a54514872d25f214d438d81d9150a289c399873715421d8c186878f0d7e1bc454c84a920b9) (ReplayFast.packedGroup 6 0x16246af94fb12350f0e10a83790785258e48a8950838324544a895d1128224240e08d9f12364c744ac41c19282242425895d104160704610856d178a25244ac871b0b0a1cdc9de896186c20efa0e0c79303812456ae88797122a08642af92df127e57445fa905712792456ae88797128217a42eb8e4312c2086c9f293e728821704394851b127e244c9228962922724f41e7899092230f3c4898911122a2646250871b07ae413a4b0c90f2b96005c00f809701ba390cae8879712c226446f2c2131235264600b801f012e0f3c0148025288224f466b890907ae01e46f2496192c2264448582131be1390eae889412bb2086cae580dd121e24fc0c481dd127a390c48455d9aba21e5c1e295d0a8f71464a3d548f8f2e523aaebc37517f1572e1e7801707a2007c2a595caabab153c4cb5057879e17a42eb89490e52415aae9c21127cd03761e7801707a6009406e55d1873a24e2a94c0d92a51573e2ca8bc4ab9b135c1e88549132d572e04a8434ab931a2caa455c785b23882ae2c2110d2d570e2d4822081bb164c23b84790d160372a8dc23b0336546aae0c2c9040d56fea968f20a31f07748c74f81913e44f263bcc771f020c6c63b55bd83ba246a3f9c1890fe556ee49f947d12111076864841cab731d74351877aab6f0dbc39b8c16ab6b152427852b38a76056c95955b38a764acaad8c219002e00a46058dab030556be2c88bc4a4d715249355267841e55e22b8c5770ae214ba357c53924cd1ab635685c90d5d4bbe1b492ee873306241cc4daf8d1236baad6c60b0bdd56ae425882481e3196407847cf8f921f3c063800101dd56a60bb9418a6bf14cc31e935eab4f030415e486382323702245c3fb07ae110420e88630915478e0bb91e2ab4b366443055518c7e12bc9dd542b8d4654da99ec2112aa12bb621d843707ca2bb296bc3fb09561a8ca1592d6a37f044499e501380f218f426291bf11ca239c864831d2025568e1348fd8a6df0dc4718522b8a8648ac64f874ea61f03e4524530d82b621a2985c57d08ed05960cd816513cd47ce0f191f313cd2cf63c88b3ca5b71cfc1808358a4d705dc27a522586f21524179927502ee49ac27851a1a94e0bcc1ba9181230921d6a5c8a488ab721d4532928d23424b7c912869314ce29bc2ad89a6a34321d496d8a631aa2468451947f78eae1cdc252844125f61a8c3fb930ea44b4a349124d51873a29820ffc0ff03fd1fde6a888fc83e71a8c3fb80e903e521d643a8a64a5b700bc53148758a9621d453185bb005e455c519487590ea2992871c797261521d687191570ca9159697d84410d4621d42b2890102324b6a871ca33251a299c4f6858f27ca195434b87970f2a29ac5378a710e36221c33e90e30fa20eac93a8a608ab712fc33e8f528aaf155c288855b26dd4c262ad8510a38b223444294ae9d8703a425683fb03124c348e243998a8201e4984406f80de3b0a0eac1d507315686ad08fd71f4e099c7c355a1ab423de41378f70ab4309a413d8f9eab3f384470082671bed4bd602092f4ab3b02bc83b559b842a269aaccc4dd0fa1565e7d4827f1f3921961eb8864ab2b3b3c13f8ef4ab2709f4767530ba7ca47242c88a148fa31f4452f41c1a9c2461c2bf930a836707040d9852e963b181458e55918bba1942ac7c213225d563610b8c728fa3058453540f18da6188c24280f10d56212c3e8407f833e01faac5c5492315453601d914cab13052c4c65587837e0df2ac2cf5f0e923cf2ac1c71d1351560610b8074aaff0844abc5013a0264712abed33f11d54c8e87584f48ff705dc8a947f78ff624143fb887d01d24c8a9cec54b273a4d52a19c051286555ee8ad857f260155e607f8c92aaef089caad8222aaeb4abc297557386f21d0c1ae557187f612b4247527f8a6a1c6c39b927eaadf347cab6c76d1a4d55ae14f93f7026e0b42ab4c22100e94ace38d92b2aacf083c1df53aba756419aab2c1791909558e00c80deaac30b54098555f830e468aaaec54709e9556e0c792d4aab305cc0e8524b831e08349255557830e4ba41b081ceaaab0f5c7f655539132305a095c0c10255554607f9402aa9f15f42b683e501ae11e2aa6c613071e0cc488b40b7831e02da950c60925414e1e3099386aa4308dc11983549f87078c3b183949d27188c32f95209b9f373c74a477d8e6e1df26e7cdcf082e3a4a706cfc3082e3832aa5c6030d1d55262ca83e108ed551e15b8a62aa8b4ff499f5263a4c616ba42cc63f10b1333e2598cce816302c406f554389b20c1aaa0ce57022e377287cd0f90195265e2d2899692bb17ec4ae52bd943a4af2a9fc233046a0b3a8dcc18d237154f6262863d1fed4d8e31f837126c554ee8608652a8cb0404a32540983c207fa937d26f20e14dae01e936b07b53ab6756832528113e061918f8086270c4c63b42a58056450415241c7841246820dbc1c7036e14baa9cc53f095a49948d492370e8e47122b2c6a309661d5c2b288cd2a6f06b48a391a50a161dda96fc79727c920c61b68830a497492ca4740b7841a15345b580b704014ad616491fc91e714ec95a8c108a13213428488f3228e13f496f48d78a72130437588d723124572a9ac52109b615d4103847708fa012c99f4f4ba2123d2a9a5c59122124d2aa99c2470d1a0aec8d8c0d301b600aa754c19b13cd28b625194390ef2)) (q (ReplayFast.packedGroup 6 0xa0c7d04b819ede3db41448f729617099c13695a2933317eca42440b881a102a4cacf691eb21b4c7b249918baa49da4a0c65f070e0a6249cd1a30a5a465a48ac2111929244e10b854d298507661bd80170bd2175c93a82f3178a1ca419f91c1220d07062f285d7122903761e781d912a2037438a871b17b2252206ec913132224f40e081d912a224fc1e780170bd200a401285d7003e037410d893917b23d341eb8cd692731ca439592910a49037648981c1127e25044c8893d09420fec06e81d912a224e448781890a8607ac2cd8017004a007c0898909012e03a403c92cd2a722e042884991922607644a88d5f179124e6ad795b0921714d4267859b07f647120ecc53b1282244c0e0893f227a227c0d680dd1272243c1bc81d9127a46b4a3a890883b3244c0e0893f1272243c4a0896d06f214ec89e88a1215e16a45f280170052009400f899119ae242c9e58215012607624c8cbc50ad615b4852892692db0f3c38a871d0e3624b49358948927314ec4a081c1127e44f445188990946163c06e83cf002e00a41e88025003e06244b6893d12460dc483e8073086a10dc2a38994838303740f58941004a007c0e08951127226440898909043e03a42588e82932307044a880dd12722ccc45191a91132243c0c4853b12820f3c00b8029004a007c4c884a9127a248c1b88d5b0356056c0399419086e265666b863713271c6c3a649918382254449c89910e2a1c6c4a49191132624f24c8c9130382254406e8939121e14ec4c9893d13220d841ba8d5b280224b48c88b0a93230f3c1e985e907a2175c4c891910b2a151c3958479086a04ec6d549918bd2175c39489912055264e487896d8b1213bc491493992260704a86890b803e00944a88be501ba07ac4a08113121207d434c905b124d0706227891317ca03744a08593209e254c0e082192b7651f49468d6b01d2242a0e0c913209e254c06e89410bca177c4878bbb0a8606243ca86cd17920702489c939122603744a8899312b21cdc9b088ff12da0db4491499397ca244c4a889271282231c4a991c117925004496893d27da516c38e84ab20b925b644c91a9182e2524ad7922b121d244e5f280dd0b5214ec49c94d7113e451c9b091f712b124462a6821c83834fb42cd945b12a6256449e86a30e6e0fec1298da10a2103765f281c1123625b41e7958f225e47f4108891101ba15142928bd9239a0ccc19c838f05864612488c19b225e169c3b18743047616dc68d40dd9282264c06e95cb002e007c04b85e90bae1ca44888913136a26644ca84a72375244e489893e932717a42eb8729128217942ef86cd0f3625644a98017005205f41e786a313262522485c959127a1a8c4854ec58e3631ea583c7970789264e83a8ecb20a92436292833917b1242e1fd92d9120221f42478b3b2ae212ac48580dd121925b648d8be5101207060e0895084a721ec47f92d68383246c0e08b0704a62fc44984253838224c48d3912f03c6470c1e780170052066c8fe90d5280247340bd851909ee15ac2ca90a51326094c1de92112845094e2eb801704a6419c7628f91064e25b2973d18b067613c28e1cbe52386151c86a91cca5230ce41df51cd879e005c014817b280213d28e1cbe5234f243c4a4920321aa24b2583c91b160e2f960e08930960f24e48e68959252214ec5f28547234e2f142c185af1146226439b91c3160d469e1e783d125ce44bc8d391fca5cf16a49734be58b524a44890890917ca4b9e113912e97cb14ec4a084b10b66227c0d695cf23fa039c49e8be5127d4a46948893912924b462c487370a7616bc3b788a30766554a948d1cd12b13b2e26f8ecaa39b1d8c2d489d8a34f04e421a505785e60dd4859504f8b26476c06e4d5f8a960f3c00b83d1003e4b7c21a821b0432025248acbcd122a357a7c0c21b27c92c1e49391c1125907ce25981f2891b12345834df585120a0c6fa4f678a722cec0d68f809c87161c22094632a6e1ddc44f84fd0b5937c6abb94029bcb190491b4d5f879e0f4c2c9847898e71e5c6394ba180ee5582443c21b288107064a080170bd200a401285d7003e0704443853b12a612bc2c485ad113e451c5fa89591abe57345d08cd70e52153c38d93ed28b641726afc53b0b1216b44a988a31132005c0148025003e243c6af8cd70e36313c4914d5f921e14ec2c485ad12a6228c44c8d5f12460f3c62784ef0e2a557449e4d5f921e14ec4a985890b5a228c0ad89230c7e0dc49dc4bf58eba4b9a5e0d57312c755ec1648204910f25440e08953038257441bf8941002e00a4012801f110e258c4878cd70eb62f0460a879525a256f448d8bbb043624fc484858f0fe52f062c885450b42135c0148025178207a410985ba92c756bc4a4488792c6243c26e85e90bae1ca438d875b002e00a44b1817d0a6a0704ae889410bca177c4438bf50f2a1b344ac86a3239a06849488de51ecd2fd62f285d7177624fc34791a6910f1c6c4438ecd0f2a25625ddd28b27da24f4a2d84ab20bd258e26e85e90bae574439481c10e36258c38d8219128217942ef86cd12b21a8c7b3496384324f7a48ac0d90d21070648a89510b120704ae8894112c6242448784b1002e007c04a892300ee05324c8c3711245258e4b18d9f12b1258e470926712350706ae8894103822eec4b1853b127a12a41e189590e6e) (q (ReplayFast.packedGroup 6 0x2e4c1438a4e862315dc2bc839509b6020464884d523be136426d830719ca33ac1c08c33062229ca173c51d0a2610ea15dc38119d506063a48cf6814302046488b0d161e184c91540838086135426d8335037e0602040c08105ce30ca040cc5f0142339c04081c30576303401c808319ee2c7c11c8ce1056e09fc01f813b0e5e1ff48958a13171232f215dc08301022c7c0508ce70472017c15d8c5f03864d2c15b42bb81020c9c681803909aa01149a3840d010633dc2fb8ce104fe1cbc40382bb112e32f45c2931c864f02041f783270272317a193c3ef0072020c67b85f7064e090c402885d092233bc9b48f908923020458f85790aea135c26d8045057632f411980631a224a921f7c039010633dc2fb832704861ff4895849119de132c1f78cbc8577020c67b861f04da02040228807112e1ff48958b1f04721354670880b181a0aec1fa840d09921b8c67942bb8bb2183468782ba87df020c67b861f04da0fbc4058c0c87df020402283ee8997020402280a119ce018c5ca8094899317dc136861f0c89124601c808319ee17dc1938243100a217440187df0102137c7c8840d0921020e17380831865124604e819f02d50b9e04080412399020e67982e70106020426a946b19de2c7c11c84d919c20adc2488c0d024226d426f87291a051246040803f05ce0fbe0508ce7172a4882173c2e704720adc58f42e7a52202020c5c40d0139020e301860524e902066708b93006209f439787ff105233cc094808119fe1b6c1704081972633cc018827d0e5e201c44b88050f7e020467b85f70dc61064322931f0c3e30341648cbc81032e4c6798129006209f439788050f7e13543128083268a08cc00a8cbd00b2020420684152a6233ba041cb9319e604a4018827d0e5e1ffc41488050f7e21740418b1f0472135428e851319f60aec7d486e119de0b9c303804b25c20ec41fa8ce9033e03641138c5e81072e4c670803104fa1cbc4038897100a220c3df87c90ffa44ac2d48b7b0aea133426a85670a2633cc2dc8129010633dc0c5840d082a33bc303953107de012c227847d179e1bcc8cc80c70c2e18ac003825b1979062e094803104fa1cbc3ff8829100a1efc98f8081181a016465e862b0592260c67f8cfb0da60b82041c12904fa00c42fb86e308324c7c32284c90102020c26586190c3a186c2a184410316144443d84908e5f41e411e85ff0bee0c24681872f19ed48463129344a287137c22d8b268e5f136426a872e972b070c62f4b1f963e3382590c71b16412c7e58f944519792c7e0508ce70af215dc1a38ceb072a33941da830f0702298c1ba8b1e8143484465e8ce1077209ec0508b950ffe20a48a182dca68b136426b860326f9471e15b8a14a28733848e391431819471e0908cf2a28718ac67083b90466136426b82df2286180c2f7866119fe1b6c679514399c20ee416f8cfb0daa4c725cacce104f60c5c11e823f172a17ec67d40a199c209ec1dc831719ee17dc11f87ff105202848a18cfa81432e540508c5e972b135401e803519de1e945e740a1a42232f49a28b9300c6338413d831719ee17dc11f88050f9208cc26b84d509b62e540228ae10f4a00ac679844f179e028409380c6972b4d145c98ce119ee08e46778b95056e257a5cac03f238e30cc5ca9369882633ca5cacce104f60c5c2fb823f100a21749088cbd0466136426b8b951f2233fc681862f26fd4d1667b8ce104f608e426a8a49268a0adc20b87a519dd4d2e01f851d0a2610cc04d534580620c5c13d823d100a1efc9088cbd172a4c7c67f82c918194c7e02b811d01014c761648cfea45748ac67b52e189aa012ca98840d19e604a404152918276317a93bc1bb18bd49d668192418eda33ea915c7491a05484612a8361240b147c290835ca39b471c62f4d0f807e135c26d80af1a1d471e26a84db037605f28e2cc3f03462e8a8e1d103270e462a8d3c36d149545ae22d8d7aa2bb11646bf514d8ad2125a8a4c3d714ed3ace2d1851d0926160263bc89923524902189c31318ed1cbe302872e9d5b3ab418c831706363aca89ec40d26d10dce32f8372a223197c053837386e6444414d511f8e7e45aa877c15302f9424e2138476a0eb078c9bc505d8b1214ec9e692d8975f452496c495d8e3652ba284c3a90a11141e01a895c890f141c24343ff975e0ffa82ac0af2a113bf62c68efca09f07acae14fe1832655ca7d6c54526953ea62fc952e87bf18041ef4fa185623f8218ac3152b113e7e190889c9f2317f48a64f7380864e525eacbd501b92dbe02194808ce30ad45b740bd817a19c25d7cbaf01b92edea9f8bb69ee3167488f4f6d8ad24db27a6c59b2899329e2528ca699a712946694efd8a6a4812765c543263d38163a193449adb079c6b6497b81b225ea6d0c53922b928663a290ee9413282450c406b8b2a01aa4bfc59112fd0f7e01e83de8eef1ddc8e395709abf3c7479e826f1df9356e12f8d1097cb09841ae46658eca19920b3c5fd09be03140058166979315343d04bbb84e209bcacf43ed8b2a0fb25c0cb8117763de41398f8e977709b41338ff697033eb47cf827f1ee12c2e5858b8121260a241438e0497032c2c7008f9d05163ea2585cb0b170209c41398e2897032c2c70882791fb12c2e137827704ea385a141c28316164b8413782771ef50a0e5c0959704f6) (ReplayFast.packedGroup 6 0x17bc317822d1a9e33441dc826f05b908b637182e104e60a24663422588fa2732004c009061244fc698408381060a54166416b9ab2137c6a240838012020c1dc83b5044a34c41da8d6f00660ed41dc80a7052a0c2426a838b103e208c87387c929d6032c093812305aa113ca488c9d06520cc49988b9f1ab23514021816a844b002405383091876314461e838b06520cb440f8c2f18a6439c4c541678bfe090a041c00901060c2489f8d31061244fc01980a7052a13541a38d411ade0e2c40f882321fa439c3e48827045a53ac0658225193a048c2278d6906622e8c9988d7302ce3582041c08303030e0c61f4083801230ec1848347030230f2004c4d909aa0ba485983870af203042bb829505d20e5c12e84d909ae13540048c31046630b4041862f0b8a186c1bd8a150b960ada30dc4d909ae298caa385cb848e4df415e45c5870e15e42bb829505d20e5c12e85ca81070e1c2bc8577052a0ba41cb825d01062ffc08c80a7001230c414b90fd104e31442e585c481070e1c2bc8577052a0ba41cb825d014e00246188297185a43f441380690592314404185cb876a30fa041c295018213542e2811502462e0c04181c3238d171617186d90daa3124626898918ad09761848a4d014e0a5c476882305aa1712004c309070e029c14b881f106a448c17582ed0012172c12e45fd89b2135c9bf44c98c461f82188c27319510a6e18a910b10420a5a116c03504f608f2112c289159906061dc88ec80ff059c1ea80c10c1215d426a856700fe11fc0c08bb108b6569c8838b27009a137c5c1418181820af4060856707aa15d423f84d5220e29240268287187a450c6aa407f8462484404081670bfa00dc1e580a70612182411684d909ae135426d8181044a2e7c61e8d5702460134197865f0716441c697881f070e1c0441a87bd115e0bc430b80091b5e193c206807f02f908960b38081046248440c080a7053608940918311065e31441dc8aea8623059c11892110102060414d82250246029c1dc86090462136426b851f0a42318432b85ef0c560d6a112c081014e0c245da8b8307160cbc40f8b9b106a1c041128ba2853708c430484d909ae0a1c1378b83171e0134315914b220d060626f85130a42056c0e880a70612135489f89fb238a2e7c6ab812307164414a7541678102029c18482310086059c908818105360c4422b816b89be00dc04080a702d6217c7c8840d099253ac3e090fd0716364a264c11507df2ecc04c416b814e1f2c3f1882522c205ac1c58c81184e0c9e0cf84cc862300dc0538310853700dc14d8311a1f2093a14dc4571a3106060c0845701420cbc62341818462059c90880430bfa0f5404080c10aea159c14d847903010a6e01b80a718a230dc32f829b103e208c87b87c907b6031c20681150232026402f8bfe830308c40b392110bfa00dc04080a70af215dc197839703020e1c69d865f0536207c41190f70f920f6c063840d022a02740dd8c668303135438d8b4e82cf02040b3876d189a0cbc05041678ace03041ea857508fe135426f81671562115c6c7416789be029c464885721fa2dfa050c51f0a420d62041c04329f102060408c910622020c050833b02cd02860408c91062206041988d03010602040508c9085770e04461418183020c4426c84d52165060604183110102324419b81679a060286338924081070c446708081192215e42bb857509aa159c0c080a101060ca419b8c3319ca0e5c681816719de4cc4a3590eb19ee33cc23e86e30d161c6c561416789aa137c15d8a8c81430204648818100860c9c6708bcf06220c2411884d909ae135426d851f0a42339c05082bd048e0fbca35921119de00dc264826f197a18ac6d7864f06b22edc1df840d06620cbc2668cf31a0630cc0cf812708ae059a264c18109aa0fbca358cef0622020464885790aee186c6198a5709be1324681461b810232440c0804323990fbe6708ce719ee0a241888081192215e42bb83ef09930cc467283970c350fbe9158ce683032f3c5c98ce102460c9c1d883110102324426482bd0e5e339c3df833b1a06060467082870102324412383ee8f7f2e4c6708ce7050e14842898c3303a2068c4f543ef99c202046488231184a0fbc67f8cbd224a31ba397c08119220c446708bcf064e132412382bd02460ec4118872f19ee30941f78cff197a31bc13891248e5f020464883110aee15e4194839719ca3384145861b857629321f7c4d909ae0fba264cce114920a1c1ba8ce6864f3384188808119220c9c1228a63076a33aa193c4d509b60c9c0be84c8899b04e491044c9864e33840408c91046215e42ba84d709b630cc2648ce7077227cc0d18a4f1726317c1378cbd00c600ac04a8139017d132661985790ace0c446708081192215dc2ba84d506520cdc1cb8d03099633bc99884c928d633dc679847d21d61b8c3458ae9153d132626a8081192230cc2bc8bcf06220ca46728577072e0cdc68184cb19de4cc42278701029600cc67083091726048c06687c5106a1322265c4df151a12461ce8a9a864f2f3c1888309010232440cf8327186600cc2488329066e3394681814b2a1e1c043ed90f309930aec178449199c20c440408c910462136426b8ce70772298c15e8247149e0a241378cf7197a0fbe315914a864f49dc0408c910622338419a8ce70772)))) (q (q (ReplayFast.packedGroup 6 0x2ee20c0c0010102031c0b5818104ce09c45c584d528d6199c06085750ace11e4aa586f31971031e0b5827104ce03042ba84d50ace031c0c08b8b195a51ac23f8ca108b60b0453340c782d609cc138826f0106000404082350182135c26d822b187a355c6aa8b9f1a9e00cc0218b0f0b2e35142fc80c711820a843e4802b22c2017c609422b82d609cc138808300020204194833704ba08ac5d8822f8eda2ee2115c0c10ace15d42cb847f09aa010c587822b189a36b46bf84df15620b746c7422b845608bc6288c431876314c3118659079617e40638701115908be11a84d709b600cc3b68db51b0617e406388c105421f24015916100be30aa0b5c16b018215d426a8567045e141c02b822f19aa05ac61880330106336406083090aea159c665847f0bf2116c06388bd118243dc3ee87c9049e33741989161019a299c6628c0902460914a878b8f064e316a117c16b00ae020c00080810a3a147c188863519be1bcc7d0416b80ae1354646827f04fa33445c7946b199605ac22b8ccc82d70c246468c3100661804121880510ba13541ed824f081a2c7466e40c78daa196422d868080af015c063830902d618ac15d8ca9051232641a38c97045e327215dc27b04fe353c1a38d371ad208be1c083b5118505ae290800101020b0c2bc82070106147c2bb878f0182015c8f6822f02d60cf41798a6114e228cc1d58c9d04f635020b5c0c1045e0ddc1ba816a845f08d426c84d7054656b4160416b93da263c5314057800202040b580c7046a0c2402b822f06620cdc309952309962e6c5cf83b905762e8a117c311046a136426b822f0bde548c2658bb9054608b2265c4d709b6010c41f422f8ace03042ba84d50c2a091c23f8a6b14ce4fa426f85ca80af0c4411a84d909ae0a1c1458057099617bc304825c80af00cc0608331066e34bc117814b0586165c60980571a89132e01980c10996356419482c30b2e34f46158d83045e052c02bc0a300ae45841e587ba89970304161859709961db46aa44cb824601cc06084d50b96137c4da8a6b0eda04f41538db1077a132a2e5c76d1afd165e2ba84d50ace141e23e9330862308d426c84d70cce183c2f7416b818e000404084d50c5605ac143828b1a9e0cdc6d2825d056243ac53584df1af909766d2876d1b3905ae31580c7000202040b58bad05122e7c19b8bb9045a0ac43b68bb0845b13548758a6b09be2e9a0b5c5d10002020411a84d709b608b2063c001010208d418484d709b6031c0b585d10c5631241458b83045b010c0318597220d05ae18480010102031c041823509b2135c1168b83050e0a2c61e8c49066e182462985ef0cce05aa116c235018215e42bb857509ae136c28f85210ace010c031802b05860aa415095230f1e081c61f90eb0c1e097423f8b2315ae0eac59540c7846a136426b84d500fe30bc13f827d18922e0c161862b28d62ffc62180a30232180412188050f92031c12e86672459020e0008081058e020a0c0c2670621020e0008081045a185c2e5818100fe00040408309014604648b087c521ce020c1628c8d0a0e3352041c2352422020c2fe862f191a09fc66840838612020c2ff4617845a060403f800101020c242e591610f8a439ca4885ff858a32322e5c2c5181108b60c0807f0002020433682350612172c133823d100a1f248b085ff242208b4611876d185517fe0c0807f0002020411a866d0b96099c184823d100a1f248b080c109b2135460f895f0582295c38d90cf1855172e60291610f8a448c2e58ca90be709cc50945cba42208b4656876d19690ba63e488388303060419480010102147c29082c506bd06060c08d410002020426a83b505d20b1c5318c13077e0464acd8a1485d308d433682e91a9e136426b82b1048e35542f786df0c5e331c13986b714b50ba626c84d70c4a18242f7418186c20004040851f0a42060212ecc4d08b6310a116c4d909ae4e120c0c2c506b905ae3b68c4c81072d5c12185ff1b4901fe01a8033185d002626a851d0a2608b2000c009046e020c05380c10aea136426b856700fe311c093816b0cc2484462486e30302113c23c860d0bde185c3178c3104e60b84898882b00022c220c0c009046e020c03f816b2422311c14a80c109aa1474289818108ae310c116cae1294a011421d4181988e08dc9088c490dc6135428e851303020adc1949331187a310c219828908262c0a0c0cb290dde315a0b5cc470182159c05382950aea0af4626847d0cba11643708c5716521bc462485f30d0222e487e81812a5501fe0608567052a08b415e857508fa299c004830909aa05ac12e832906624cc416e8d891b2e01fc6bd42dd88ae457212ec033014e135412e812708ae1164a758cad1afe36743e2946b21ce2ec413e823c84bb13546c48d8f194a141c22d81231af651ac5d4416b861203042b38295045a0af42ba847d14ce00240b5825d05ba0cb41748d8f0b8b1db46cb42e98066029c093845929d632b43e290e716ad0b766aa84591a9509761448a4882d718dc53384d514d61474289832906624cc4219816b14ca1d241eb8d82845b0c24116913f1ac908b60048083014e00cc09380c30f9220b43e290e701820c2489f822d04ba1b8c53786ef16ae32e419483311aba1d246dd425d846e48446b4422d846e4844330829509b2135c15b82470652) (q (ReplayFast.packedGroup 6 0x502c722424f809654c211fc129023a3942114c22912c64e4c11f8f430c9a18244af423f92c63c3c9c9898b1dde0a2479894a7068e4602114cf0f12c64e4c1d8877306fe093c7a1823f1e0a0a7c15582971e8a3e8476b82290ffa1ffc895882904b60b7c36c8f46852f1b7c16f882b104e448c44a825b1e8e186423f425b858a0b1c7778a131d0108fe1d8823e849f0a5c79f896327260dfc1278f0504b61ff49e187bb1dad0a5e4b19393144a3c3c1d8837f1e86093c782823f84b6209c566422984523cfc14b8f430bee08fc83c830900723a9487a91631e910a5e1148f3f0c0e192c3488f45085e26646f1425ba25643f414b93b70532001c74085c90cbe096c7a382c91ddd257e76b8f0f12c64e4c1d8837f12be3c144e68f4304fe17dc52482b705722b5c9e19163047e3cfc7a4830908e6489a56bc7ff10522b3616f86e31e812736329864d229e181c20685f11e8a3cfc454803d103e43dc1ed84551e81257e787896327260a7c4af8f430c9a453c302898f9e8a1db47a4498b84ce09cc76b87bb1e85258e3638741232d24b63a1819b12c60d72494c02128a923b6476832306363b52476cf3b062e3b8a026c04d26a6175412848d5ab7e54b41c18f00919306449ed48c391860a041438f7a91873f6413e8f8891831e6c2df48bd86f60d023bfc49709321a6407383910efd22d625d924e915b4bb490e86e4913b086c34b48878da61b6c78b488382fe43bc19f483f83364d02405d1ff2831201e5ec917722a51f86198910e8fbf1b4445a47dd8fba04840948dc88fbb377408f8e7a8f8b3c4c6f381231cb91efe34b83bd0d691ef617e87128f77182432647ad81ba503c366472f8e4e464a327c75f0ec2460ca09461b9d5a4d4c18945cf846608d416644cb801e4bca264c68b0f590f0e1fb835e8623173c3b1831114e6132426589f10c362a3c1e18a910e3a15fc6108a370ebe15dc2b5874303260de440e909526a6006c01082dd0e5a193c543854f0a0e48c44d58a8b0226293407483671d1d193e38e863d20620c6476345cf8ec60c4453984c9099627c4498892f0ebe0de47f0881d0c564d4c8ce86090c0a3ab21e1c7930ec615fc6108a37078645f44d586990d7e07d45454311873e132c4f7831127ba1322188c4c90c9e08541cf89a90c3629fc496892b12521cbc3af87610ec615ac29d8b331142228c452889924ca234c3a18fe10622367c13082dd14962a042f78a7d0c7e0b6426385f10e3630a446a93d30e961bac37491b700761ce439a86590b9d1cbe2bf84c90c9e308432ec39f1469193e265861f873e27ba30dc4c90f2a15ac6ea84cb13de1d8c1cf89f08993132430f8a748b9701dc52644cb8c9e186c264864f14ea132c53f879522fa1d0c60a8a35031224b4495876314e6067c3af856b0b4a1974540938923061cbc2a28327110e172c4d48715262e292a397ca810e5a29f438d8a4b0c7e313c83888df0ca64f4c9458a788cbb305451a9471167a476c53b8a7b1d8626a2327c4cb0ec6193c32e8c150e5d197626587630cba1cbe1cf8a8e8cbb1d8c32e839f151a28dc1b494cc8dff0e7c51b465d8c9e1e5435a46578d962a2a327c4c90c3f1d8c30bc39f1509132e264876309962a141cf8a7489971d7c2b586170c3e193c51a8d9f1502186c5aa94d914ee056c265464f8c3e185c2c4875f0ec615fc2b585fd26a645fc2a38a7709de292a2fec19b22b61d0c2fe8359077a45f230fc71d0c2e16243af87630ad60e7c6c8815b22fe151c543927b1499185e30b8a7d0c361c6c29e8b331852228c1ea889923521d349748637035601cc20b843714ed186e1b88a4a8c2f1d8c1cf9203151917fe3038605231517f60cd95c106bd172e2e885770ad650948c5801b029e0f9c9b2455980260262283c21503261562265c54722fd13263b194c688ff196435443cb8bde098490c43278a8a45fa188c19326a606f41ac42dd8a9245fa15dc18f041a080212ec04d2a01090e307860b1d5908f60cd80ff040d089626d954282d70e8452f40c785ba45ac6c740838bf643a4340407f8bf6520c44e405786ee0742004c0090daa1b846c940099b521b6c6c74001818e0c2402b816b00fe002411e87ff1052020c0008d6f1ad21b6417081271ac90006121826102d6089412180010102199c11a84d909ae17bc30591ec849f0a7c5244243818e0c2402b816b00fe002411e87ff1052020c1218cd90dfe3342121c0c70612015c0b5807f001208f43fe912b010613243f0861f1b45031e0418001010205ac11280c70de6180c33385770a3e552c11683450ca61e3c3cd8799077a4a32116c4d909aa1ca2112c05702d603041608a48818f020c184805702d601fc004823d0ffe20a46db80c705be1b6c6cd40c7876a35da004c16b010632c41128ca90db2015c06080c70582296c3458ca50012294c22b8ca0844b05ac1168cad018215d42b382c1044a3292116c16b0106015c00080810aee292414f8a4d19721bcc52d822d26022972116ccb10aea14743518a55093e044451883ab193908ae50a83be830331346d684df1afd05ae060816b0b2e060416e8d7b0182165c16e845b1b1d0606060856702d615d42cb847f00ae294a0b5c00101020ac4063ca4900af020c000808109aa147428f805702d609c4063818106220ac431a8b0f177a2e0c37992bd045a) (ReplayFast.packedGroup 6 0x66c1ff835d100226d24a1ca2f034a2ac41ba875b13f6163c52081dd077e087c52b93a909de140c5538a2d17290ffe1078daa849f2a349cd9506834b286c0d2859312de286c0d2855f07fe164c6b589fb15862b1439b824f25b223fc44c8ecb1285093e34c86a312e22ae20d2c3ff1436164c1d88219034a1e5c945824f1429251639b927114ad093e345824f09ff15ec2be90a4834b286c10d89b504320ffc22781a523ce27ec56284ff1586124639b936314ad0ffe5468a1b16fe286c24883ff0abe2b0a1ffca1b04262cfc5628491128a0ffc561424f8dfa11dc127847c96f32de412947058c7a1c12603c4ab28a52f063518776966b2cd45624bb38e864e22248c49114362dfe2c98b438a9a08642dd44918922113c0d28b4306ea0c445728ac09687124450d8ad98f2a0f0250dc44f034a2b021c8c9fb1482286c0c481dd0721124656c8dab09212b665628ad904262cfe4fd8b3591c6290256cc4910d9e0dd45e7470593f62904553839915711246248839f0e09286e6d38ac48e0b2d0c50d926711c62b62248c9b5073e124227fcac104262902248c44f034a2cfc5a18a1b11c62b64109928d166a1cdc4b09012834b2ac43828491034a26d427f8215128f0e7c4a1cdab14f913fe0d289b5128629040ee858913f614f40c4940d113e228c87091a903de039c53580d914ae0dc45d981aa834b069456184ff0b1225144a484c70b6222944698a6b128e27ec1bc8fe1103a097c1308a57073e18fc16c885914fa1bac34c82f50cea4c048ce82472a660b0415080db19ad251e4a18a41034a2b0c2c484c70b62227c87081dd0312463c0f78ab901ce42a45538a5706e24f424a1c19b248a066c27f89b5128627ec1058bc092870694561819b09fe1d0c84088a3102a0e7c53e837506ba200612a938314ad13fe0d284ff100227ec4a18ac515362b0c92389b5098e53ca4a1c4ff100253f44fd480189fe2b140d28ac30a7a20044da84c72102227c451914724ca1d745fa8ab908860444854923b23f62a9a400c53d158a1d740d28ac310022a6c1d389470ef6240c8c48da1128616ca4a3c6990d464ec455c4801a4ce13fe0d28ac3158a29040ee880109fa26d4a868c07153513f65df889f289613fc27e9206900329041d581a5158627eca6d8bbf1206227c5bf90811b422ae44da91b3154d16b64da94b914ad06962488947148206944a4894510022a9c29c858924ce26d426185ad114649948df8ab92436295a4a3c4631861069661889fb185e290429e873724ce26d4a6b839f113e228c53e9147235246fc96c8ab90d3212c452b837512920dc403b81a529aa056c38a894714d530be6178c319b3e2b12617c1dd07564222613c20922b615fc3d0823a98434ff499f8204983f097c9808cbf058a54ca609c56b0af611e25dac31113b12ece039813e96231cdc9d449778a7a0dc403b92632702056c38a8947aa420d141a0824505ea4cfc5db47058b522ac44bb8a8d16222a6c29d87051586251c4da944b113e451c8fb8ac526c24bec52094771571251e2d48a9b038e29044a3889f228e47dc9b08ac4928f524c6d08943895e2a9c8d98ab88e0b2a344a389430d9e0fc4562870517692c464bb8a8d0b522fc4520950d136a14ec6098ac32896228c452889911a62ecc562858916212ece56187730e6e2ecc3a587990e3a4e6c53e4c1392ee2a341bc8193128e250c3679393158a1c1453e8b778f620bcc9f0916506b20aa439f8b7719ad1c16599889f228e4b644518899114239048c485890eae1cdc29d871d0ee21c149c040d181a2111c0f380f729c5303606d8db8981354a4894897a96ef05cc82b4b118ec61d0ca5393270d321b2c5888b77098e2162602c319064a4e025ffc49f01b92f3e3cc83c0977317bc3468af0974f036c63c49778b522a345d3921313f62a6c2d48221148225dc03a8ac5136a529c513c69903ea289a5daca7d238229aa5d3c9fb0bfb14f45d381e329ae228c44c8bb9158a17f41798bb497731cdc76590d514f92e9e4fd853d29ae228c44c8ba7158a46845dad393158629f438e8c4f14ad2e9e4fd853d29ae228c8d48899113e451c52081890e6e47ac96c8a7d0d320bcc1ba918522ca47e41618a57093a0dc45d38ab8976718fc52b4bad98b2143c9d44ba98d0a0a8c15e4ba783561d441458d08974703649fb4b9b81a249225cacaff15712e4e8d1852d0fd107fe10892570ada170428d81fe971f47242b5925c97171b0c9ce4b89a0be4a648314b5797062d5a5c2c2c1056e2f449544b83a2064b9a477c6a30eae163c33e84412a6e21b44778c8696ff0eacadc4b7b8a8201f46f24b57a862470c887922296ab164c8fa43dfa5620f7a5a7c10128352cae0808b1e96530124a804b218e3a2c82593c4b528cd2c8e0a1803f02812c7e361941a961f14f49314a138baa5642172c27305ca284a586c5170a3218d2584c5690ada02fa50bc6b705990a061408f8d1efe0a1c6fe4281850238c413d8e1c85030a0450b4b0387a20f4c24b80dc95d70be489b4ae187a20f4c98880dc95af1af432386fa959b08d435b4a258df2189437e46b78d86037435b49cd84fa401a4afc5eb0e7e257c015498b86060d7a4afc3030e2520ae2ee87451a8d1ffe7728f1c887b4cfc21e45c9896e0f5c230447f88861aea14cc15703d10a5e9e4865084b7))) (q (ReplayFast.packedGroup 6 0xbd494a40e181c216549bb47618ec215acae6854902ee330a69bc16d05ea0cf267fc63d19fd34c6828934d1ce534be1068b48972708445c94d03898a4afa610c18f184133fe35186e9119a06b48a392d699f70ea47994cf7a7660e52679d2f51f59282e03c807b141533be2518e4299c3188c3554c038afa3382581cb03180522ce1e888b299d70864a47404d865e0132116c60b045933a6302822c99cf0cc48b34a9b8bee4f3a35cc0e315350fb62a483ec8d671ae435986bf01ba17ba672c5672a6906a64e981a883ef16740fb40f180b603c2293c527237133862ba8f6c8fbf08d4aa246198c321f7a1ccc4ad0731218e9d69541023a218a66fc02b05420ae21e1c7450785327e2a1889923524e0464f8184988701e4256814c94434fc414f82f918860b420eac1e30b2215142d084d505e6066c4e981d50eca4452503ca21074a281a66cc3f7142d112616386f6878714a439f844883ab07543a283c299a30c44a6940578326015a666c73d22d132469578c9092eb1c9c4ba4ccb865e454a662c2170d2d2c7e0888b1e81fb164426a844316aa03f40f28b9b235e450265ec175032632f46104cc38e5e17ba65ec18f02ea05bc0de957d04be4eba65cccb12a9132d62d1874525b932c6223941907c205bca894ca588823292459c5d70bd222ca656c3d107a62ffa327c64f23a132a650c81d5a17607542f74ca784c236ba652c4a125810fb60ba83ec99434c04a908946993b251c8cb4c99898a46ea648c1e31921325e8cd894699232e649a04c8d82de05d499f4c79894631e49fa4c8787d213d2640c4d517a2447263cd32d0b6131ce24c80dc98df0f9c27a4c61846608d4165448b8a6612842454c5fa28e4aaa62bc59328dd314606e9410816f0ddc05b4c4d8d861cc2624c59b269d311e0b980de988703eca088d11048a4ed25d1c68b174522ce35b83d321e20372353c579040d1a9635286a7116530fe14f8245057130f631690be9877063c5fec35906ba0bd412f957c972b18941674b8981a6036c957934096f704449054b7783c642925a7c1112ab52cfe1fd84a1035a4a7259ac79121392c8e1bb820912592bbe01e808295871a345774ac18c1a10da4b3c74312cd28be51791968f1b1e843c647e98fd228be29692d4944f3ba478a82791bb9286e15c8b290579258615c941d0579251e36580dd2305251611d857f22b522b6080920a90f712ac5bd486b8d7e2d3a3fbc68b0ded1fce66192d8892b08342a6915722b655ec5b5922f0af212544cb47ef8f4245f211ec19b047a03fc0ce954f11d51e260fd85808eff12949f9470580e61eaa2b2c6cb190614a48cb44fd83d60874017424f8c7e31642878d24834b2dec03e87ef10d5038e07181a514822fc4546820b128d069638289b5049e038c0d28ab109fa36ac53e83910e5a1c7456084bd1ead13f6071824f09fa4e4c56287370e0a26d40d28ab104322b0425e856514fa54141b38a568acb038c0c9837916ed13f654680e306f2093c3bf8ac5075615941e4879709f91dfe6cf824e8e0b5434071424f81c60de4127456581c6086427ec76f1581093e27e8565136a038c38283bf049e0f02382d1e7294e289c56044fd81c62a3427e837b2a0d13f65468ac30aca26d40d28ab10cfa038c3828ac509fa2b0410c83be8e0b069455884bf07821e5452b8ac10c7e0b645fe8c7e8acb51d407144918e7e0d621c8c21918e5093e10c879884070de440e40e3849e038c109839125be2a9c3cb81a51562286c1018ab90f12039c07f844114ae26d4960887b24ca486a1c8c24f01c60e445ca8a6a87232a3412780e3182a2b145618213034a2ac41c889b50922159455c93e30ada19522b2c737097e19f43ab858f0ac9124612780e3182a2b145618213034a2ac45538ca727fe324a1c8c24f2afe038e5208391151a038c12787970efe27ec0c48aa7049e231c562894513f5038e52080e3136a2b0c1c88a8d13f6093c38287f30f2a12423f9c24f0eff29ac14f942323911c1652080e3136a2b0c1c88a8d13f6093c3828b3f092312445624705954e069455884bf0e09038e1c88a8d1482093c10d80e3154e19542b6856b0ad22b0c0d28ab10cfa487c8528a2f1571038e4fd8189034a2ac456184b713f61504127821b16fe2b1433e863d0e6e3dc44568ab90d32040c95d82d102822c8c225829f01c50e461c889b50efe27ec127879516691dfe52081dd0eb60694558858f13f61fcc55c88e317662b121c8ca4113f6062412781a51562086c1c8879723b64b7c2e085690ad6145c3bf94e115891dfe0ee875b0b1e167c1d58737255a1dfc47e8ab90f121104ad24391849e086c52081dd034a2ac42c7859f158625849f286550f2a15a456283ab0fee0e448508ab892c306945588ac3154e12dc4fd85410cfa093c10d863d17121e545628961273130ce7368e53024239ca618c6890c921bf2617c00f2ac52e5610991a30a36078c852856b0b752dfe3ca83c4967f1e54a174a2f894a1a4c7a94a1b8426044410145fd89720532127c24f13f617f45604977843e0efa4a4c57b0afa0e4a4a1c311250920060888c92849f2a34a838a8d049e2b044fd8949034a2ac42c7837510021e4c6178ac51482499c4da84bd20fe41744518699113229ac4bb8a5690030dd44fd81a5156228bc3cc8ac30e86043445188151286) (q (ReplayFast.packedGroup 6 0x64c283806e86f7064c1bd849117ca479410a81771ace22f46d787270d6e17bc15182b9057a0b441229434917b0dec0c98be502ee359c24888bd22bb0d1417a9056990f479410a837b1fc2064c24881771ace15242d284d507ee1d8498080570e864394ae683330d961c9c6378c870131453638a815b184d452e3b69026973712ec45a9459292501be365806e90171e4c4a1406ba83206740b8880b1736111c035514386ea0d020d3c54728320f848c8815b034d0cce5f29442834f069c199807324a144de33086cc8e070b0415e82470e05108e29884c3236e190c211455980361562659ccb30b5d44c6332819306f22f9456141d993a61ec41bd81d8a25b0b649c651258ae21e3a82bcdaf048e091435b85ef176e0a8c50b82bd04be473a0ecd1650326124482b81d902e64f849cb4bff8bae2ffa88ec2151b55337e329864d229e3ea41238cdea2331eec9974c27868a0d04123824505ea0bdca088721928e2eda33dc7210cf50386ad4854f0b2a0f848c88c2708f24d64ae480e09f933ea4661818f17fa43d4abe852901164baa4efc4c713bd346e82483831f912d9e2588b66884701ec211409f8b4e346c87a957d040e15e404f5113846e4832883c5ab0982190465951058bfe23127fdc6530a9e4a82368c6d11ff522be1058daa878f1e641e3469fa3fa042c0cd8b77053e38ec2b58765071e098417f8daf2afa2584a1982b88d374b649ba869f0d361c6438b88ae89230bdc2484af18dde2bc435b5103aa4244140b8817922054416a9083450682091417a9103a1ea2eda877c2c5058654727c4c72721dd33d638a834499cb1294a15485b8a92216a65ec36929a1309e1e98c26833331cc0cc4b578b222d5a658c20d1f112b9609a8ae496c711cc5b148b38bda22ca61dc17719792ff61bb8c3a8a8333d45fe41a58a820692656c4d719c92ede6568bb6984f0fb46584495892a309a87cc365234d1f3e05187ce98f3161c63c44fd876213f24afc5e912bd22f60bb88bc864f16441934bbb84aa2eea87ac11101ba4cfa878c245068a011c15b50ef82f20d127d4c54f1f51413e34c87ee83e30ea40f84b5d8a860dc4a0f45558d1603646d245538762413a284c4b116b907c6426850921c2451c2aa855303e13fc64fb89f5236627e275cceb91fe2137c80550e989be3c4240cc81911d1321e26a854902ee321c037504fa09e00ba430c4cf0b1a2182647c177191d42860f59568a12b53945595089851209bc77a508382f2321e2a38c8698df151c6374c8f8b2a323a83fcdff14911c7e38f92eea0bb29e453b8b5315012c4e4ff8b1315213ea61bb819302e602440e84b3fa2fa0b24a8d486d967e21b2761c6b501c52e5e7618b4d00f627d25becb7d00022e5a432c53310c93d2e1368e069d87067c03b8b4c8deb444ca5286f490fb0fec8d6949f10fa143c48092aa90b706ec7a5474783ba2a122cdc36910b5155e08c81271d350e661fd84ad0b36150c0c480e91d860e6496687470aad2b6e56d8a9e80cb01948534ee38b1a3b8a7d0c06100ca431a680c16d1a012de631e84ab16f12fb62d085251f5a109c5f64f8d8d96523424b47499e361d2478a4f898a9a4caa7bdc8e314693dc64d4839f13553db66ee8f15050a3b421eecacf07ba2b9a21ed3fd08793d1e1d089ee9e8b0b6c4d34f3185ae0b6c4d24f058bb617743b44f0189664c92777c44701a6315a432c58b10c93b967ab8f1b025237ba771c58f156136fe09081271b7d393e0928e4e9d2716ec295914c9d031c5438d87fb1369394e17e81589c87127424d85170ad216ea6f2c02f1465277e25d89de9bab10343284dc9856243aa6b4c34d1ad136e625384bd16c936de02182509b6b0654a884c7387a20f4c63949c9846a50ea4ccc52103a114b6296937a80b3266402c89c88d0311543404db18ada4c2a56fc56b15bd36a62b593029b4b15b49a44bff8bd20f4c4a38bfe96af15145ab4da3838a06d42974d9386521c4a6c8c5950bfd35ae1188d6a9b131824893436383120d8a6bfc5a72ae935f695782069af70d7c6bbc73f0d6d0336862835a81931cc428b909c8007032400180cc9ae71ad49984d6fa1fa3a4a5ffc3d117fd0fce20683f29ab3029c6ac80ca9ad7184c35b4b8d8dc204845c682e1225a170a6b4c34f0a5d031605180c48fdb4dcc06640c5823603122fac6250fd9031620984570bea03125b1c60d26252b06347954b15812d364d289eb00f22942515ca2b13f52bce895911895cb00fc9104adba4a62a8256ad05902061b0c24e8a238ad2145c2dc499f933e288c03d8a0c945749fc5004a1f947a28ec1eb8a409417238c4fe4a079e5e2a141d58aa0940b1c6c35c49c195ca0dd418849bf943e28144df83a715aa270403b8a06937f2b6c50589be940b27145024a1f943e2bcc5a683a900fa281a50fc9c514560eac50f4b519ad22d8c1d28b509ad30ea41d58b44965b2cb45374d61a96a2aca6acd10507152d1e38d8b469a9f09c47ba4d47841e44ba5f2c74517c932e61f68cb893bb1e5c84e477f8d461dfa4e2caf5138a01f44ee4af580f201dc57a4cffa026143ca2e4cf7a17633da477c4a511dd2f0639f83012105094e31e853f098a1cdc5e0825307f633fc932811d0841351616c8cce878b084c1e24c21831e455c6a18c209a8345c44b04d3b832a077c4f34cc382da) (ReplayFast.packedGroup 6 0x26dc23189ba89ef27bc1b384f69f0326dc4dc89a929ae560c92f4e89a21248826dec6531c5132be07390a913ed31be52c8a4d14ba118c5184bf5898a44b25dfca590ede297255ecabd158d2ebe31f8baf05b2270453f8abb06ce03a474449c18a7616246de4655801e0efa30fc76322820e522c1c76300210ef613b8ee8876f1cdc38d92cb2559058638e9316801f0d841db83bd0c3e003c0b08a51113a038c10d858314a62d4c5838a5a8b072274071821b27ce21dc3ca851b045229741d592451461058644e80e304363e0496f8655251a1e5452d858314a6058452e461f86ea003c1db83bd177e086c30f8b0713822274071836118de14d45fa9465230131be4e0889d01c6086c32a8569195e2fd65fa839f15012fd638d8c4f11ba0e7c8a38a8317ea29ea5dfd50d076d003e1ba800e82c319f41ab400f876e0ef444e80e3001e0d84539837913e227040b093bf15252e6e4f588e3146125ce0ad8c6e877b0dd41de49438b1223847f443bd876e499c1bc916b077a250c53f8ac913fa290c41e8bbf11b9250e2c4839f1506238451a43bd801e2d0c1bc831126021a644a183bd101645ac1db8361202a16241cf89ef146a2a0431f9167173601cc4b98a78a3030e7c5418a35274629da8b5c375001e2a3c007837913e229cc52683610e3a458c548880b04ae2a4a8b1d23529350ede1db800f149a0dd480a50b1949a40561cf8a4a9fd718ac3954fc19f8240527c2c99b11c6268a7bdc8170fd53dc60118015046208d423380df0d160ae2762d315031242c21dbc375076d0f164cd82d913fd0ede762800f1ee21e5c1e28379293a0edc7f4839f1ef627ba1dbc9f113562a4c5398a37107a06241db4f71801e3b147c283c506f2250c8408fe91ee23faa891c9a305b229127f5cfeb073e0eac51a508193e226ac5498a91146e1cdc9b14f8586c2003c76283bd0f2a0de47c28f711f0a3fa41cf89a913de2a0447185430c7e28d46678c93022229ea7f4c39f15053e164f889ab15262a4439b854305b218fc9b18ccf146e20045454f71873e3dc27bfc9bb05b22b2a7b8c9a905b22a02762cec5001e0dd45a14ec5801e3b141bc8375001e0d847b88ecb1edb162429d861f00ee13bc8b38b0f073e2ccc53b8a3502b62a0c44f88a303361cdc58881ad228e22648d48a8125b2305c9c087510356428c34c80e30e2a18dc2868a7b0fee151c8c98a790ada4bfc9834ecb93e22a4c12b8a729d8b0de41ba880b06224c047b886991a9e381e2c4853b073e2a0416c8e069d4f18fc6594bada10246ac5d64e078c7e36f62638cb29a9f27c45488a7322c62cca5d7c39f13512d0e547839f14fd2bc67f483811fa52b4e2be856d08f20ad423b40559eda01546eb828b1db90ede1db8c5892c70cd491147bf9d3e09cc753472b92c61cac7c28d4e801f2b4c14f800f06c22bc41ba8d790d321efc5a18af781c62ce457b91d29687038c5008b398a6a3b12578c29f28462d0c0074ad3a3ce003a4b1c72b1bfa099c703472b9c3a3e147bf43afa4fe2a0a114d27f14b9003e4b1822917e2003c564829f071e0a7c4fe83610a860ebc14f836115e20ca407182b90b1a1caa4b1c229001e212414f838f17e20d842c4896315e20ca4071872b0571258e1b08d790d3213dc29e8baf29ad21260f193ef17e2280452e89bb1666228c44c91a918b2143c76590d5150520f639b8eca89ef16244f7853b107a50fa114c00f053e08a427b472b8cea0d5e39b875706ad13de1bc89fd15920d842a18375075f35e453f8699075d08a6007822914ba28c41ba8379149652244f5422986ea08a21abc71b06ae305a114c379053e0e3c00783611af20bfc1a383010d320b2c1148a4709ee28d2114c58913a608a43958baf28191cae4f784f78a760ebe38e8c7a845316244ac8a0129b208a40ad8af722fe1cac27b42578e6e2b4a114ca0122d626ea008c0250021079e1398dd88023006400880210549003e3b18b77061a0dd400740559eda09fc13e8de8801f1d8c85281e5053e0e3c4b18b3913a61cb43a191970d9603740078665068e510c8bf82ca801f1d8c852829f071e1d0c8cb86cb01ba1a6459c872d077a079c4b1939301c6274c3b9837f06c20ec43328347059608a408983af001e015442494e701be448c5618a1b2302095c6de8efaa30346049ea94ab158d460e56389b70c7e0b648025181957a18fc4c94abd957a29140fa89b8a2bf12bc26389b29327038c84288a31132264a59cc76316ee274c3b1837506f2529c27f829f0d964294a11838f01ba079c0f2834706020b2c59c917f0226003c26594e722be51b406f517f81f650448bbcd1104924ed28b5c07722cd458e38e92c9114544c62c7877097bb163c5ee4ad3a46a3b2a058c9d315a60a7ca11838f0602350414f950d0a92562c8c983cf2252013c15b82b9226202c464044f7853e508c27b912922c535261a28d4906812bc614f93f129760cb41958329232613dc15c82b70a8e2d8a510c9d307820efc27f829f27e2087c82c82fb01ba2bc451051699bde1db46f542a593a60a920d4c9d30ec62ffc57581a8a2cf14f40c492812819458e27b9193276a5084306854723b1303e3928c0e97ff03740818bfe9a930cbc991435585e60d548b289d305e64f8415482ab04c22b8490048bd894635243bc406f86224c047f087430b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e4657865282c3061400786550432095c1b8820304260dec0b083ef21023b1432e43ef8846415427f86550406061410c8213001e095c1bd816100ee0fbc34c8e3b04be044c9aa809d1a2a36f2211c6550406061410c8213001e095c1bd816120b61a641f7d2d915ee327c47f437b934626ec4d481890e6e3e141b89583197a47a44d580e302b64fc4180832684af0f144ff89ef0c7e1c741b38fdf253e3f620b0ca01148e2b2c541818902c1061632a83ef06f6160c3ab8257001e548410f819b17ca22cc2488daf0e06108c23184e113fa2a3c03b8371030a2b9471183831c120b0c157959e830b003c1b887370a8601dca90819b17ca22cc2488daf0e06422c82b82b9054617bc2288899235231dc9c08c17030a2aa438a897301c511460cd820703ae167447f8621181a00fc0258f89156638947158b9d1dc6114444944e1801e066c5f288b3092213840fd8b331146226493291a90c7214f4007952106e2061427b938102b6415c67a4639822207ec007952103362f9445984911b5e27e490d887f09ee415c15c82a3058651fc14144f7a546056c0b895b301c513862c4800f2a42066c5f288b3092236bc18486cf0b3a081c84581d720ae0b0415c82a30bde13dc03b853d29ae227c4509147215e3904310802d007e011c7c4834501c61c5443084e10ee2196c228808306e237da310d08b033615045db8733267513de2ce800f1666227c450914725b21a645db8c0d1f1227dc66d80e288c7003c4db899b0a7a1cdc1b88b33113e228c8a3889925b24e0460b86990e2a440c07144238c4247f212bc00f0b0619541bd821f11660fbca908257084627f45088a7f00ee150c2cd871d01c631ec34c869f1685108e32a83ef06f6160c12b821f040613dc23184230c43042c08288b3001e066c5f2952117824fc417f863888c747f4211d0151d95095e4db899b04ae26a21bdc3ef0406195410585830846118c39b862112a2290c5478da7119623f407380e9073e2aec53f86c324160dec55993d301c51886007819317ca548429d8b33113e228c8a3889924ca4b6434c86b10e6a124439c8da7123636bc40d8621123636bc15c82a3058617bc14186490f8e28ea40dc91b0326003c2488be52a420b4415185ef048e0b0469b800f03262f9448d84912a420b4415185ef048e0b4c12f8bb723623ea47c48a1f1852038a39cc193001e12445f29521126236bc39c881b0c43415c1238b6d0bde15f42bf8620903724c46d782b905460b0c2f782830c922a1c3e3c4c32b411ce64988193001e12445f2952105a20a8c2f78247058234dc007819317ca24c4248952105a20a8c2f7824705a6097c5db91b11f523e245448a8711b6038a39aca731b4e28d231dd58b01c5108e00783c10caa082c2c191c10846097c9f882ff06020a7c0c98be52a4218ec4a889b7148629fc6d7863906ce1c744b090551d1e416c07486c3157518ee00783c10caa082c2c191c10846097c1f793f105fe0c048e0800f03262f94a908737166614ec44f88a3228e226496c869920b6415431c85d7002e25b4a0082510e9e522c3a54639853e36bc01593f700920ae2211c29f1c760b2c37886c320aa525458543ef801e5484101865512b226ec56483ef043e28040cd853d17ca535c451889923520924424837118b206145498f6d25d2056c248871522ba450a1f7c203159226ec4ac800f2a4219541058193148e2f942c186cf166614ec45188990c722a4c4a184911b5e108c071854906f60fb4647817719721adc2f781d105460fba211c1dd0eb62ccc45192651132228472085990b121c6cad98c2927a6108c4308771007617e41ed865b0f8d18e64ac89572a420dfc8e0829f27e20c045418daf06ce1c744b08a1b20623efc3a790370c7618e439a908e8d630d9c4c24583840609260078bce8407003c56c8d9f0caa003c101821f12ce090c2c1867704922d0a33bc96721de546406e881b033654843a182f70a820ccc1228ba721e23e248ea82b88b07546406e896704c2206c0cd95210e8626dc4cd89b91f0226cc2c48b3322be0dc431f82f70a82554445193b906660914287815b1f1241f488c88c284930c446a792551c0d090e95a94a68407195410580b104863f84130825f001e080c6cf8249190e0bdc17a80e32a42160c521891b148a448c66f863f098e3fda2c1c1932a42160c16c895315222b1c1998b332b66091c450815b27a625f455a91b10581160e38d81932a420a944a88ac70666337c31f82472306182c80082c123623582152c2a526021a643658ea715790a9659988a3113256cc932842311423904614803b02b61c6c2c6853503261dcc2b585770eaa15ec3b88675054a2a4455593d32baa42d48498ab4854b17e459988a31132227c0d690e10c7e131c4e086770cfa1d2c1ed850f0a161ce442b92f7112a1ac2124c31126021a6436582c9157a0b647538a43175e2a3a121cfe104be064c101800f2a42367c4d589a3121226dc7c0875b03ba167c2c48b33190e0bdc17a88a101c6390466d871b18521dc44d883d50cea307c8d88da881633f8412f8203001e54846cf8743242e160c3b194a706020bfc14f80b10d8a1b2c64e80e301ba0a9412482b7057246c483b803f04862b0482e4f81936e14ec7c04bf9801e2fe2753c5890a76457c753501586e23db2231c9ab1346) (ReplayFast.packedGroup 6 0x13bc1b89381182e1d4438c871701c618dc3fb81ef1232245c51d8a3d25f228fc35284a3105e0b8c7eb41ef8c6e43842cc93150312459c54380730516151c21d8d0b25a50686599889f21c202c400685891b3e03ac0078a47152606240ee875b03de039c52e83710342459c97c8073157e04fc06c88bd156d0dee0af800f001a14542708a20849319947fe876d1b5e3fe20d0ca47155a062403e907d096a3d420afc15f0a2a0ad45a1415f89c20ad40589267049206842c4815f07de522407542b5801e548400680b108460efc27f93f120b20bfc18080dd056a1adc377917f27ee356c67642b5a7e20c0471d8ca72ad509265fc800c834f2e6c526415f93de28d44718a7282bb3e9c1398fd6801b02c40079567001903b603e842081d727c44f488e1140101ae0818c50801b02c4007800d04360efa006c00d049100463af9114801b0dec27080110162069c5638a4313fa06242a191a1151e1d6c0ee8a590c7e0034554927116ba01f428587eb219221ec2108abb096e4252006c189001e02c45638951129a29642c187f503de039c31f83710e86167c4a7894b081a2bfc55d80eb01da057c006815d01c6091c0358d71156635846a984411125057e4a689510b1a163c071806b1565057620688f511a2253c4a58ac7129a2544058800f001a038c0358ab31ac212943b886e50e2a1a640b09083176d003647a84cf0e36474c33d815d1976224c0af800d0882217c1ed41a789c20044058800f0b125484599889f1146438444c83c117fe069c4ff8a451522296c589837122ce53640ad8c270e2a1d341c0828505163ddc6738fcc834f02c40078b330782004445182b50b062934518875b001e02c459988a30b0654845ff88a511a62284720889f21c216240c481dd03de039c0d38d1514a2130422e80e309a2091c12284d30e2a309c197817123361c82269c4c10eb616243b8883726a219d433e850307aa294c65b80d90b2a4632268d52117fe13443b886e50e2a1a64613816102f22eda268c6750cfa0b0406c8a5288bb130459988a3113256cc38d8c4b257d069e0c48b33113e43840f780b1001e228c2c18921123a46a44508e410b1214ec2068aff14aa03ac076845d14a6069c07195b3185219ec0ae815f274d11762578b3311423904437889f0b1219f43bc8441278a3d343b884d109a6117401b86a10d3a1eba2c1d52117fe22641b88c4f0c7e45349dc42b58162003ca90853b0b122ccc1e08bff0022228c932889913d227ac4f8863f056a194c4fa84c10b0601cc4618b0b048e0984a21919d26024b8c34c8715220e0a1ca4d45838d5e10844fc83f919050ad60ee875b0162003ca908bff1666227c3a18aff13f212bc2c18247056a038c03589f71ae219f46c68778856b1d6c59988a11c821624614871b056a0f543b889f70cea25e22c1c4af016206743ad8b33114239044378589001e160c03589f70cfa11043b8924d0e2a0a840b090830055160e058800f01c6160c15a82c101b227da2c1c0e3256625f21e0d1a10023003c1e080110a2b02c410d865489ef18fc52540118162003c3cc952117fe1e6427b80110162003c1df821506224c0434c8a81146a29fc4f78a730b121d6c59981dd113e1b2c53d84af1e9a29e4525858906e218fc27794d9132650f453b44f78f3200445a180b1001e0efc10a839f0e3a27c45488a4d06d2458a008c3110022003ca9080b1214a4fc40f28301194245fc676825f22ee00aa270c0b1042a1952185cebb062e0c641858eaa88c7387c1878df6881f01dc9b743cb8a9244a4a18910f2b150f16a18941505810cce1b3925a860b54841e542b58a7604349e988a084af440423b82b50f45090e85d914100560e4c1828cf6843f14d41db41a19fd22a4a0b0c34502a60cfa058c0b1078a02c40b08655043e367c52c820b13d614f4a6b88a31132227c8a3800f03362f9452e8923123e2efc96c883d0d32292c86a8491149a36bc0d080e322061c9c2f782a305a20ae40fd84f720ad068629e94d7113e451c96c8737114622644508e41215e16243ab859d099e1c6c99a8c29182e0e143b8874b0342336c288840f0c31087e0b080b11b3e296452e8923123e1954007821f18de064c8e0829f27e22f945259423060214ec5998daf1a82228c15c8899180a44a4ad9863a830b26744e889bd11c6270a058c6550162084c0b08a31043227ac1bd8a5d11c629348e0829f27e2292c18082ff197a3504a1480e28163058432a80b1041627ac52c8a5b134a131ca4988a31132061452e8799107a4e6c525418582c2003c1218a4d073e095c52540b18492195410f8fe1001e20740b081931462296452d89a5098e524c4508923123e02c452690b1190e124417a80e306662f9412f851527a6091c0ad8a5312fa0612228cb3f12cd108e00783c087df1bfc51a43c5801e4e7a1bdc00f15b1095e0078bf90ced090e1218966840702742668c41190906168d8870282c3003c0c2939f02c107ce12b89aa82c319540c2821304321684101800f078216dc0b091c1210207cc12b837b0e6e0dc42a18ec5148a448c31f90131fae3f546678a3b097e0e0c51f8a3d1f6e42a4163933686f701dc5238acb1efe06249b18371262e1ccc6868e110e2a4394907809484af3e144dd41f3933628044f483c513fe0eac31f87371fc607cc7f288cb097e)) (q (ReplayFast.packedGroup 6 0xd564d38a6f209212fc2628a6725162992129c1a9285e354210cc3a906f2013a0d4c21914c6094c51981a9009e0d5453883a906f352c493f43558432298c1ce8a6104a60d545194253843206a453489a704a608344f6837906f629c4531839d0742298452f879b009e14d438d836f2b6e163463d88e506ae1a64864867503360bcc5248a1924361bdc1cd864914c90dee0d4837914e2094c10689ed0432298c53489a7073a29841d08a5f009e56dc47290c905e629248f0921b239229921bcc1a904a608344f6821914c629a44d38927124a072c027871b197a297c1bc8a650a960dec53784b3072216d41cc83bf07820f1c6a887631f8641d46b68aeb01fa43449728aec878f08645318a6f1e8a29a44d384b31ff90f0610c8a6314de3d1453489a7096606a4027871b03964af47fe43bf8af232b4116c22d1b2d0e661c885b5077d0e469458693165a418a1bdc791171d0de61b7804f0e3633fc1ce8a6f118e2982129c21914c606a4534837904a61e6c84b8d5084a7156c531879114e2013c1298a6710ee146c8d18d5086f329a40d4855b0432298c8cf944114e229ac9f38a6704a71cdc38d839d1216557c5304219835229a44d38219182a084c538855b0eae0de41298a6e86f3084c5834219835229a44d3821916fe156c5198a710eae0e6412989ed072229ba10cc9a7076206a410c81cb142906a653681a906eb01bc53141a9934e29b453484b12926227c8a3837514e206a46088a60835329a41ba8a71134e29b40d48a330962524c45587d9114622648fe80e706f229949e38a4886f3066c1d89087225e249c4928fc914be1cdc1b28ce302d629aa1bac9a714d229b40d48a33213235421b4cb41149106a60fa929b10a21a6453883a5294e29820b5c5a709aa29b4493892502d601bc5318227031e47bc3938725073a29840f182f323c232a20b5ca6d00de297c1d08a6281fb0aa4648404f94d6072c02786970422269a027ca6b0396013c6f280fc809f28cc53581cb009e03f6531889d134d013e53581cb134e085c4f6816b14d615142c8804f261e2992027c04f0e4e1c541ce8a61040629c460781cb134e24942c8956528e203f40ad94190d261d8c0d443338f7223a4a308a4881fb0dbc92187331939013e1ce8a61040629c460787630a86072c4d389250b222f648a9815b009e21a43f590c901fa0da453283e728e21a4c0d4c947193a06a42b28c0329ba513a07ecbd907aa1d8c49381cb134e24942a280fd23222cd45348a6514de0fec25591f084074d849b888ff0e2a46a4986915283970ccc51981cb041a16440c78d43178a249421e41cb822a15142c883750ab60de4531837b124e0e741d08a6114be47f48b281d51492072c0858203058644121dfca6314ce51c45378693165a0b6c25f8ff88737249c492839d14c2078c89d437b86f20dd42ad811504390de61ba855b0666084c519437593da0da62a28591261d0cce1998a630a8a16441b487950b710da61998a6314e21cdc1b489ed031229249b1927114de438c53243698e6e1d5c2a2859119d6302c10c8a6f02ee156c31e8a5f0a7e1c743a5887711be2cb45ee8a66866704541998d5114e20d5601781eb07621c8c0b54333a6c20ea4482885310e907660ec81ee856b109c216852e854b0ae453142419c8e09ac7d9422ba9fe403c83786e320c908560e18c8a841f292c527839b1499082e1058ff720021b4c801420b84161b7436b900884171b447fc41ef97561b6c370906883b31b64371906082bf176c65a844c81634c1402b406f816201bc0af8375001a0ec40ec415f801a01bc52f80e302be27b4acc93fa83b34474115415faa1a02c6037800d0162076453083b129fa28541cf815e83b300341d8912f17e22852058c06f01c600341d89085114242bc0588a1513da09040afcdab14bd02c60068a33016229c46cf806f001a269c51980b114e20de440e80e30b5229bc0af8a5f05e6292416c82a482bf1c6c84288a3113252cc52440b180de038c84288a3113214c42c4800d11c229840ec8a5f180a4fea037c06f02be0dd40f795d72ace082c00685890161082e0af837506aa01ba0f7c15f06ea01bc2c4800d1492082c45781ef134e29c44f6853b00ee0dc427785af161e2994451815b0a8e226491e8d488417057c0378589001a16a4aeb80b106ea0034912897683df1e4c22841a78eae33ba0d0cf0d051637820afc00d149201bc4058a5f14e22ccc29d88a311321ac2037c06f03420dd42c4800d0b5229240af892d078d057e006820f0416057a0d0c00d14be06841cf8a60834301bc00685891a8e2fc40d0406f80de00340d383750b1229245378a3313da2ccc1b884ef11465364532889902b6151ca4d87151a91072e87592e6834f01bc0068a6f14be27b4599871d06d2228c44c949b14910686524815f94de269c5d689ec81d714a41ae406f89aa00342d4854901d6085428391e50ca62c9403787991ebd03ae2c4800d01d6321c3a18311260228cc4d393270d9629a2075c589001a03ac91280b194c202c451940eb8b1200345378a5f14e21cdc1998a4881632384538400fa566072a006c00f0a2a00346cf8ac90162057c1ff8a43056a2a3c2708a0a801f02c493380b1001a1b3c08a800f076216241bd8d9f09c214ec0758b33113e228c8a3889903421cdc96c8699034e) (q (ReplayFast.packedGroup 6 0x13a151c2a3009d0a9e153804e85430a8402740d381a6013a31dc683009d18e6345804e85830b0402746218d1a013a30cc689009d091e123804e856f0adc02740cf819e013a06ac0d5009d17a62f483a10c322a0230fcb85009d186602791c115d1036606c804e8baf175c02745ef86de20ea2f6d1c1009d17a60f88a9e8bcb5024015445d8f22117207ac0d701e9177e8958d6e80eb19b41ba400d801a01d207ec00d01f909260068248860b00341824243801a090a2ebc00d0e05168e0068df28b3300348d84583801a2ee2083c00d020d159600694428ab7003482b4541801a2722066c00d0199149e0068d7e8a2b00346be4507801a30821e1c00d0785075600681d48a07003461d44ff801a3232270c00d2af9135e0068ac289a700345c444d1801a2ff2236c00d0a8102de00680b6847b003411e4467801a20fa232c00d26811176006878a88a30034327444d801a447a21ec00d1b5d108e00692ae884300343ef43ff801a149a1f7c00d2a250f4e00694f487a30034a3f43cf801a32fa1e4c00d166d0f1e0068d108783003486243bf801a450207ac00d01e90eee00691fe874b003489d439b801a472a1ccc00d23390e4600690ba86f700344754379801a42f21bac00d0bdd00ae006802a86d316349904355801a187a199c60700490a7e14f804e857f0fdc1ad42bd96b62d644f142b98f42427a02ccd1311ee30da018c03104d60162154c2c30279094e94a90f484374fc4027421983e224d41d0892a839708d411b838f074e24ba0e0c79d1d7d0376233804e80d70ae4027402981821192012c56b2809007e00682352749005e02480d0801b2b842eb85df001a192c00b85e50d1e254c49f867d21ae24f2006cbc70019005e00685952b9e07c406e85a307a6135c1e880170a8a1cc48538ae1213a21dc0e0879b043a1e0c3c44017802e007c4a8800d2b9e243c2a180dd07a211b434c94d7113e451c96c86cb12b1007e006859501ba0f3c84d4017801a0f3c1e9859508f1003657080170bae179434781cb0019005e0358bcd15c2005c10d93ec802f01ac5e685d701ba1ea449e806b179a2b8449f80170052009400f821912a6530466b400d80d62f5406e80170bca00a42f683d10bae164c5e690a70d22003487a879b1182244484e421b8bae01ac06e93f90f5101ae57081f10bae1e844a885e90e52005c01485ed043201ac4a98909098e419a10cc0170052009400f871b19ad07c6006804e839703742f485ed07a2175c4a3873080d701ac63941a98eae2dca0b5c4131c6d034615e804e81930afc027407597ca44ea037c6c90e61013e4928927019203440b589ed00de298c0d48a3303120ea41d28a7114c2529c18683f114de428403a836f009e16dc8e9871b2b320ccc8b28e050f56292415482c70a5643140398b5d027e1ecc53241a98192448406481cb042229b40378a6301a229841d38a712a3203fc534951d0d321b0453781a90aa20da20e5d579019101be064806f14da086c2ad840d039622740b589ed1b5605fc3e8872d1642194c5928ec682d703240b5950d14c505ae0b58a7101a203241d483a71466071c530416b81a205ac519821914c60e940f88a608433543406440d18432094c53780d106aa29b42ad804f0c7a2d4c29f83b714ce29c43ca93e686ab01bc068421981a2032410d821884a703440e5821980de29b20e5c0c9113a086c3cb855f14d6156c1e48a670e360d8483f40d194c60864536804f01a2072c1bc8a7083970324489879113da0e745308b9306aa28ca068c21914da013c38d825314d2298c0648a6f06ea51f44f6836f01a218f43a688e5219221ec52440d1843229b40278a6301920dd4a3e89ed06de49fc538859314de163426e871b039624942ad8a650422474c2a58a330fa20e740c48a610ec60ccc3d580d100e6407c8238aeb065a4af45768949117e11da1bac1cb0d262cb48224253843229b406486871466298c027958113da53bc1ce8a710aca29820e5ca63043229b40e58a6104a628cc064804f2b0227b4a778a7106ea1594534437594c6086453681cb14c2094c51980c92b0227b40c4804f0a6a0dbc38d83a106aa29bc19981ab00e653bc538876314be249425584a514ca299c2a580d115d62bb431b874d11d2214c6a683ba86ab013ca7788c714e1094e99e80c88433072c53085a914c603243b78a71213228cc85081f18742485c52f41cb873a298a0d4c0c9095e12ec2608a6914ce46f4532416ba48e03260648a6d0352072c0378a63044605ac53585852a3251dc53888f314c1072e0f88a7103962ecc0d441f1819229b44d38219146601bc53183a903e221d210cc737019229b429d806f225e298c53083a72369072e0648a6d06ea03241d881a90f3a072c0178a33127235420e5d4470f3903260d489a70192298c1aa8a710eae072c02787370432156c129879714de2d4c9af8a6711ba25c48a3931884a703244d381cb0432156c1aa8a710e6e013c1298a6307ae3bf41b083c886ab06a459e8a6f0192298c3ca89a70396013c10c855b16a6094e9f38a6684333e2c53140c99aa203245199477035103260f580c914e237940f583b107420e7452f872314c10326064821907621dcc3cd42198f22086453840c9934e06a41298a7107520d5436180c9273a1ad45338a6514d612e41eb86f520a1) (ReplayFast.packedGroup 6 0xf0c30d836d0d061ce44fa8a010a7e190c3ab8cfa8e731fc45568d2d10350f0e10b821107861ce4341c68313d11ce611a87cf13ee27d45009361074223f44f790af12ba1ce44fd47cf873a1f3c40dc29f15251f3e1ce836f04060ea493f829f15191ce61dd897e8c372a8451c89f311c60a7c54243c3941a2c0456788e30e710d9636180eb053a1e5c721849b089615f424e8517241632ac1e187cf0c360d944d2928914960c1c10e8c4700ad1f3e1b6861a87871b0c075829d0f2e482c65583c30c351ce614f8ae68c3726b454b8a950bfa293a1e1c6c301d6482c6558b3d0c36206c1148739078617342fec07b0bf9186e36180eb0936112c2b4849d0a2e482c59e861b0f9e206e58f829f1e5e1fde1ce8a368f9f03ac6558b3d060e1ce64d789a5137614fc32187571e65186e69a829f13b5173693f8ab6878749fc5564307823e053408d881b1b950bb66e681211c21047e08f87ce844b186c1818312830b0bcc1be41578e4a1fea087c0b9046a007c1e0898a81d70a7c15181f105da04441618103021e1b0c11a80eb02ae087430c83c303e2061421e822505ee0df42408e9306b908964178e9306bd061620386bb0c6a15a437985be82af18641e186390cea07c40888b3d0a9a064c1af835d06ee089488b9231100e055c503880f1471055ea63830481d707c405c8b3d0b4208d437c86f7058206142a681930b9a16d4075873902ae14a4398947300ae07441a58ebd22dd055e0c9835f06ba1fd41bb8225246206dc5098eb302ae0c1a39cc60519d21fdc1e1923081d7064cace81bd01d61cc20c2c1f1043a0b0493e86f703e202e459e869712e241dca1b9139163a061439189bf13423cfc75284df1e911c8e6ec8ddd04ce375a0c2c1851dca2d2c5d2465183e208722e6c54d10ee16eca3990770ad233c2182c7230d710bb615186c301720a7c15886f90f2e1bdc17582c3021e08d41e182ed048a007c1e082f506bd0bb6a8091292a06004c89c8a130ca20c14415819306f90bae3078738853b1274511849a801743f487982eb05da002c2e6829c906f02bc034802a847f206c11f824c905f1464a56481d8a26266240dc23f1b7d01d631280748be703fc2f9480f873a28dc405c3a10bda28d2341c3b1148e0dbc1ce8a37033e088410e8683148215142c885ed053e086c180942722e21a42341c58d16720d5c1ce86990cea1a0c51b47f78c0a0a5a032c05f00c91fd638887688137103404d47e987321e3a3efcff508263ffa3e8c27b1c2d13a6274872c8aab2ac44da84bd094e2dd20d3caa1152e2a740d38a988237048408d8dc2823f047c2aa47cf9ca204a472747cd938e41e23e3c31104751ee631484d68f33230c3cc82851eed1ece3a1835e8f5f136c01547a38c4a18ac16647998516230a3cac2c91af51e4e7898e5d02323a0a3bcc61919b210f215ec7930ef20af23c9c79313c612fc5634793897a12ec4f247798f261de499b89df16c11de63bc8b6713c91e4e5638b5f266e1de23bdc39b232d1de63bc8b650966278a3bcc4c7095e278237fc6c105a117d60b7802a8be71b0451745ab82b200aa2aac23f1ca2045c734425985fe00aa105c20b00b6155411882590c1e11442d487a084b3016c10585a90aaa08c437f86150f421142105c05b01fe245410587e90305082e2aa80ff122a1e820c1c259153903ce1ce8a8a80b715542f481ef2ba6016c34c88ad0416162407f926715b6113c0c187930f323a6c29c85ab01b2228c7ff926505ae03cc52a4183846208f2077c3350305016e2aa85e903de574c933805b153a03bc26084af152a46cc54c405b8aaa17a40f795d300b617cc6358ffe8be707bcae980ff0aaa17a4118877901fe08f40cc879480b715542f480d900b61d5c07f8231089e03bc26084af0ef205041048ff1298a227c8a3877b074e06648fe8a8a81df08c40f78555047a03fc22780d9022a07ac8328e9b1ce63ffc09f81410f9e17d4104880f01de417a02dc1ef0aaa17a407f811503d6113c06c85f30d16016a2f9c2d714b903ce07f811503d63ffc739813f02821f3c0398209101e48dc077cf730be63eba051c39d1525016e736900f1d1a000c05187c10f9a03cc077848300b61b343178fa483df499c0f74799955a1a8c55247958f262aec2558aa88f2713042578aa48f171baca2c85b284172b243518aba83df15543cd41d98416076436f81ee8aab18e406c80d1054203fc3bc8555046214523c4c79d0df11de60248043027d1ce630486f68e6b18d41ba472386d22a8219dc33b19ce4a52390c33b21ba4a5238bc33506524a5205fc2a1017d0f1619382ff284e05ec8b88ce7282a0322027c3c5009d0926124804e8e0751bc02742438486013a37fc979009d1bd6569804e84af095c02746dd9ee2013a2ccc599009d1b66606804e8b07160c02744c98992013a2adc55b009d15562aa804e8daf3bbc02746d1a0b6013a364c7f7009d1a9661f804e89af135c02744d389a6013a350cb77009d1a7e5d1804e8d3b315c02746939436013a348c961009d1a36618804e8d172ea402746899812013a21ec43d009d1a16a94804e8d0755ac027467ba49a013a33bce3b009d19764bd804e8cb74fdc0274655a842013a327cbb7009d0f1e1e3804e8c971a140274245848a013a157c2af009d0ace159804e81b7036c02742b18562)))) (q (q (ReplayFast.packedGroup 6 0x53c31c86d92516018404f86f12116193a04fc0a31a5e053c31c86d90dae045436e842300c2027c6d28206813f18e437b80a31a5e053c36c86d7022a1b74211854b00c21684944857903be20ac04f83e31aed051e57a89f280c3028c697814f0c7207ec08a85930b421b7403085b925161be451286fd0a2619ac1638a130b0501860518d2f0c72132c0a382a5237e053405182131a5e0184256825705f2061409589f880c3028c17c82131a5e095c0c2806113e9051e2db8147022a028c0fd8d2f029e18e426586dd052e036c2c985a1021643d46568581088a11ac21a84370a520f443de833b00d60b0c0874147822a028c0fd86dd052e134c31c857b2a92009408a80a303f60be41098d2f029e132c36e83ef26ba15dc18481fd03d616840a3855f0bc619bc3348a1d00d61b2438b90c1142e0d4c1d682ef1c5e1a263b68e2a85df0bbc342c3b90d1219de1b889f285df0bbc70d43ad8d0a1a741778af11f72402c33b8fd285df0bbc7da8fcf07060ecc5a342ef85de20cc42383ad0eda3f9a1d6c3b307020eb234ec2870d130ee452746858d0a04a48a5902a8d0b51247db8fcd1fb619de59788a88abf18e40128115014607ec17c8d2f029e132c36e83ef26ba15dc0fe85a10ed21fd438690c10f2a1bda1f7c63907de1d94012876707a20f8c35b86f687df1b5c1ca839315d60a9c1f744cba5ca13321f7c2fb07dd0a5e14b863908f60f840518d2f029e132c12282310d3a111456f80d1058e43d4364872125c60f4214bc0a31a5e053c26582470d3a15d431c847b03fa16848808545052e112622480d0899718e416043ef8a960f4457642a5822a2e5a12bca99095a2a52109c2130abd028e051811501d633240f8863907de01ac152859308861a7406d825709aa18e484d86150a9a168462686c30a560a5c36443ef822a164c2df42a58f2e1b0c10e8970814707c40518a390fee07c4051880b1471028e05184cb01d20be4550875729322a1417c8aa10e6e24d431c86d70bda0a7c10d80d1054a0bfc18080db0b32097c33b8a170d3218543bb814f07de2a52051c4cb01d20be405185ed05f22b4426580e907520e84694884d0cbb52e452540a381463cbc6949499109a13f6a5c8a4c899707c454c83a114f617b407942f9a8f62cd2129c071005507be34291010cb907b61ce869f152506161ce908d029d04ae0f68061830a04ac0c28061251602720c2c1ef2ba504ae31c8543029e132c1b5839d025626ac497807705aa46fc0a68e191c222a2c36c876d18f6386c2428339065a094c6e5412b829e132c36b863903c604ac48382f882570dac2a183b100ee0b5431c8e191c221db40c2938123fa252447280e70d3a1f5c09544cb923e0e7452681e30c721b5c17cc21b0d4a108c17c846483df1e440f741ed901e132c1d4820303d9132e3f8880e87d713f440740618c724b943c8859303de027491080950a96006c00e806300c218e4944857d013e0b2c16984770e7e0f8c56641ef83de197211fcead0a4a1cb2107c7971d85053e3448639029e0b020bdcead062605fc0a99428829f1a240f8865d02f61e441be8a09029e0f5410783e102fe1cb47568a7d047e2a0a107c6890cba083c1f58b4d133601f44d743eb8d1219745cb820f8d12197404e814f03e20df450486391c56083c2a2869707d608742658a4b0742293a265cb9f0b42036c36b821908460a5c207ce29187237da107c72d0eda38ba0bdc37d0d6a4a2c0bf872d013a3ab44d489ef081e292a0a7c4cb01b6053c31c81f106fa1a2403586f7058a0a0c14f820e829f18e42c984770aea1a2432e85a100d620f40bd817f029e15146c88296907b07c41be8525107a0a7ca6344cb8c72164c23b857503e20df450486890cba16842a5882b0c9201ac41f85252322132c88b927d053e45bc10794c7135a27cc03b8462907f07c41be817f0e5a3ab414f916e8d13164c2d091290c721bd4344847b08ee00941578b29283a15d45ec883f0a9620aa41fc1f106fa20f41ca94c6907b2824396809d1a3a20bc7174259aa42482412c838e905f27144cf482b886e10cc93e852921c9206e66a876d19b91f76725876d1c911f3e7308f57024e3c6a3c9c05f003d1ce63c987391c9a049c73d47398242549a2acc7dd1e263a0c08e8de6847f1cdc77e411fa1861564581411b823e093411f811a8b7f16e448885be83db27ac1b781ec8d071154577461b8312150c98492688237046c6e543c386de23e41d7820329790d964f78217135108a67898f1708aa3c420f6c22914ad03ae36180eb1956390c1b2861b0786203c59e86c301d632ac721920b093a102424d856908960d941e18683087e0fe439c821710361f3c4fa8a0103da27ea40dc7cf13ed1ce636180eb24162cf46558e43093a102424d856908960d941e1868300e610fc1fc8739156e2ac42e6c3a90b9a0db452947398e720e7414f8a868e731ce44dd8ac5097214fc1eb929312b91ce61ce829f03da2a32341c23510b63eb41dd86830f9e3d1a1e1c3650d8603ac14e87971c86126c21f8569093a10241fc8517241632ac59e8a9715422a5458f8a3903da0f0c35c41ed8a7e1cdc3ab859d0b1e133c4ae8885228e223c44681ed2559186e343820d01390f0e42d910c86cb2cf436180eb2416127424d8e43053a1e5c1b28211042e04fc65584090896) (q (ReplayFast.packedGroup 6 0x47f4073820f1506084c4f7880914fe131ca49889f1e022d3c53d421382162a041078a83298e04344d482db06de150ca3b8a7b09ee333a107d099298d0436abc820f15064484539810b150208441048a7f13de14f4a7882191b420434112420f82162a04abf820f05ae292a107ca7f02162a0418893010d9629ec25786990aa213dc374410b82163344541410b821629fc0518061002e017453b924b022a27bc0798cf300f238e41da8e1c8217066c1d885a90426042c8438a728217042c53d8213041e26a410c94f3094612a4112ca79047a29da107c5a9076204542588227225e083a109c2130ede0e9c3508a728427042c53d819b0ad615fc10082070412039c4d484b10426524c45188990ede0e9c3ba8a730eca089453e83b3182d089610c84ff05b9084e2c4848c841f53cc539410b84262a0c085820f14fd042e00b924b0215084e18886bf2601083e8518a77165626a447d889f228e51dc6088a728147005c35a80a28407058411240b186ee02c20afc57502bd03f611a80fc83ff07c424a41f384960ada0f7c1372b3907b601e949683b708cc41b4075846a01d20ead1130431072e6b38218834b274c1d24185846e1c2c1ba416380221d820a7c4ab034905260cd846c8267129c1eb813302460474436845e822f34c482880c1294a058a079c0f30217017408a801707d6038608880e081e7028c02e806101e6042c08b8aa3156201e42cd81ec822f045c1ce83a1150e17b453b41178e6e0dbc1ce83a11076083c53e410b93f627dc4fa83d70a66042c4ae40f3814601845528ab9155e27e439b85ee8147017408a8017076247249f2856b0292028c10e81170d4203ca051c3a1029e005c9f2820d02921b3c08b8ab9147e29ec1d480a282c74cc4064414f80c206145584149802e4f948e4856d00ba01840a4820d073a120c08a86dd029e058c2538a8882c72b5c34683a4829f04547ff83b9205a070c722940b023a30bc4e78e9a8293005c8e4856b27ca017408a83b1043a1a84030801700ba4f941d88115043a47240a48773029d05262b583a702921a845444149894e0ed47ff4117802e2e2a085c889083a22244398885035a0f5c2c59367022e329202ec01700ba027c0ff880e813f0e844d4839d0bda26aa02ec09f00ba0ea400b86b52b1a1dcc5c88a2a813f01744cd809f00ba266c2a6806113620ea400b86cf021616440bb91c91f5a015a085c0a31369017639b83a91a662374692863706de06243f2942d021601cc00b86b50fe2167437d86990efa23fc48187f90c36533c93483f9079a017420881db27d624ec3d38aa68267122c08c8864821706241d48d331b29005e03085a1002e1534085813309aa16440ab8cc502ee1cbc34b85250292058c0c98057250e517c35b843d0ded061e21e85d682c705dc2c8854d10b6015a0a4c023046208d469a82b68267005c0998809002e042c09981490d9e07bc05189da8293072c05b413382660ea440741338216005c0f783b10d9e4ab4482885301462904ac085ac81471d5c95688fd12021f5c47f8899215e1cdc184854d033e1674267853501461c6c93f8369076e336c4ae94a902b60d841b683b90cfe05241ec845508b6058c3f188970c8a187428881872aae074410b807302662692085c0170ee60e7408594bd074229cc4048a35075243e41d7410b802e15342c885bb0742005c106810b146a0ea49b0890510a61972085c017013f15340cf83a106ca00bc51a85bb0ada4a3a00bc10b013e1dcc00b880f07520f0a00bc3a1013e08642d0819b073a29cc14f86a1043644bc0f185770eca0bfc2db877908ce005c035410b9e8e027e04f839d0bda27c204fc09f03e657140ea820313a6042a101d2ad120a0e7442984fd135507ce04f8203101d075604f81ef0752072c1d3880f2b8a0754ae285450b2213542d0819b02160dbc58f8a8b094e293407c82d500ee2a1c7eb9565121a1a5c70a82b507ce0254266873f00361adc32741d59356042e0ea91fd0216041439383d2813f07cc3b9839d0bda027a0f9c3a703e6083e2f68a8c83e707bc2c583a707521cdc38d85ed146e27c4abf8b1f06de53b44d58a8b1dfa0d5c1da88e5094e116c3eb85cb026507be03083a103db29e41ce85ed151106161d08a790ee615340c2820d0b9a28f20c2c4e30145051e0bb805681c31b0c14e40a39c060ecc9df4061828e0384051819f00c20be44d689dd041e084c65e81f30a6e26a20a3c0e1028e061405181890e6e164c8ed92070d3e2a120c2c59323b603840c286b92b8a28e20c2c59323b603840c291dd1471061626e81ee828f038417c812b83e22a82070c2f900c20384051819f025626ea070c2f903da0be4051819f0255028e0f880a301c2051c1ce869f13e1051e0a380e183e2028c03082f90b4251f469789a313760ea49b083a111fe26a444c8e810e6e03844da927f06da2692070c90701c226bc29f874b0c8626920a3c0611335028e03089f328fa26b2030c0a3237e018405182131a5e21dc28d928d022a468c04e8146829f0e7404fca8d152627c41b7927e80c3027c05182131a5e01840a791bf053e051e0c2814704ae05320c2c39d150e2a2c62189f081e703cc54c414f814634bc04f81150139018608a80a30dba1b5c0a7806108460dec12f82ca829f028c69786390db2053a04fc0a31a5e) (ReplayFast.packedGroup 6 0xdb433b431986420c647c3449587361e32246cc350d71122e217865288db1d7c666405d83e201743c881f100ba4e44038446b87321e72232c16d08c9017602e89ac88bf1034276445b8c0a0612187cf79061e3f421d7c51f075d0c4e8b794c70c2d03be18980ee883b062438f441184fa2eec7b7440f8f32103a1fed32d164d0fbe8bd84852b561ab2056c96b01590fae163820487bb00d43e6405b8442016c11343d98cc2325c36643d18bb2179c34782fe86c703cc5628a0106c6291a1e2c5450b220a7c10d8301078905ae0b58e35207a105c821416b82d638cc20c903e82d710540b543cd9e360f0e3b68f16876f4cc494691008763115455843af8a3a136439a43ad8f0a53221d4c1bd22d90e9e073837a874b0b1c28a43738e8e28e20bac1750be902ee05a80bb01910da61cd878e86b7066c3d9405d80ba26ea19fc339062213a439684eb06fa06f42dd89d881470e8405140bb8176434a19dc3c106bd0c567bd82928617086401542ff846208d403542f98b1a32ea177ca9f152e129454c42e98b46424401542e78a9a015a15ec5a316050aae185833d047909e66dc8ab2849b39d4732826d1ccd08be36181110939077611a82ab0ef5068e28c8529086a49ca0c0c56f0e5905f603d824c81df0cfc11e409d813a20bc0a640cb9f2e3dd413c8dfc818f3ddc90a8f9c814319b4330806a80e326ac1ce805983e226b201dc1dd0eba22446d34009818e2f8c5f7845517cd00060048071066e0ca401d84d5266208c42bc85770aea159c00086390e061324ab782af01020e5c050876d1b2e34f41c389ab025204841178d0f1855000601d800900e20cdc19484d5266208c42bc857700021e9415780d901020e5cab78059014334e46c78387135604a40908bb11a1e308a02cc5c50dc217a2000c07100120cdc194805909aa00ec998844f074a1db40008c371a3e2f4c68380331b920204053838701960ba418a4001801201c419b8059074a1db401d832909aa4cc411884d900022f0c5f78bd71b92135c0408387062a442c410894117e618943178beb179602841398a5a80e344a401d40598076014400484d509b603ba004c03b00a21354998823109b2147c290912903e2002431c84d700b201c4197835b09aa136c317817d0ace06ec049896f0f42366c6958d5d07720af2038c03b09aa4cc411884d90012135c31c87a5225207c42bb851f240a18bc17f928b0f1e1e6a02cc03b0012372404084d5266208c426c84d70f4a44a40f8851d0a42144c21d92110c56016403890b516fa1a146608bd31a4609d488840718a3e1484197835a801300ec0f8805109aa4cc42bc85770aea136c2b3818101b20b9ca35800900e205f41138c75185a2e1c6318c6d0252068c143899c80e3002401d84d505ce51ac0c093310462136c2cc80d903e201442bc85210a26074c11182ef09b6147429090f500e1002601d84d505ce51ac0c082af266208c406c912903e2014430a85790aee1364030928d19d20cec40e8cb1065e0e5c17c956d045e43b440d827114b600243708f31128e0f746b2433b8af2136c290821d240a0bbe0ed820685cf00ec0c084d5266208c426d859901b207c422785790a420b9c687806301160d5c2bc85770aea159c63a8c5b1802318c63e8c6d04de2e320c0c5970075028600086e317cd00ee19d803b065e0cd4050405997b634346638b9f1aae029c138837280770cec01d8331066e028201dc51d0a2610d40c08d8300b20bbc04086711b5a17e4629803b081a08c46878c2b015a207c87b83db08aa365a0c0c059030219c43b68d1e83030164338818106d10bbe1778c1c86d3016417782310aea135426d81f10ce20abc1b48d0f075226d41d392c70aee15d426c84d50a3a159c289843307a219cc37885b90aaa366a1d4c089078d0e9e1d382d505b22da21d3cafb05b62c621d2cbf70002349a0c0c76d0301016619d840d074e0ea402c83a500022fda1d4c4d50d72276c26a85790d7215dc1d4800107722f6c19482b1072d0ea61bf8d27186e344c7c8885721e60c541798d06874b016400083a4874f0bbc26a83a715620ea40638bee87530ea422d876d1b050ea63b68bf6874f0cec0c0876d17ee000402c43a59786137c5f143698a26147421a436587fa1ae219dc51d0a260cec21a4357840e087219dc51d0a26540c21942ff8f4234ac0008bfa85f3347c6aa869d17610bbe2ba856708ee19c423c4153852e05840a9831304790b761a18ebd04790ae67b982ce856b05dcada42a5851a37d214bc3451d5a08f212cc76d1e75094e290851d09b6094a12bc5170a3601c2071c0e31661092e1e09259005508f60f88225814629d2109c4a3250506768c494d6821702f4a0b806a81470ec48b7819d1352084c540810b146a028c188874326024b0c34c8a7b09664e3c91f8a4a84273344051419d814606746688a80833b084c05182190d8e0e74539819d0436036418084d70cb506761ce8a730146084c3658a7b0d8a1a64367821914f2328c53b819d053e0d5404780d51582196a109c0a3041f0c449804117853e0962051c0a315022a0c0858a351062292a051ca83042629fc02e80a314ee018453c84b9021628d410783a910fa29ec07586b514fa452408b42139506042c3e98a34841f005ca5f410d9f860b1c15c410b82162a0408689a9298e))) (q (ReplayFast.packedGroup 6 0x14de0f88b5089c707c4503449783e234ea249c1f10f19112e0f887ee881307c45e4416583e205921e3c1f12b0d0de60f88ea886af07c44f3433583e22762111c1f104450c4e0f88934844307c411042b983e22b72122c1f1153908fe0f88a96843b07c44f9420583e224da0fec1f1126505fe0f8879c82bf07c43cd411f83e21e7a070c1f11471037e00b84d306da528c5624097812e004ca3c40978026018436180eb01a2025c86184010a964be4a8f409781d61b0c11880970a6e0b3a04bc061002603ac06886c30462012415e80210206037a02ec72b0a25004e02e85690d76004c37986ed273a158202ec1f100261bcc2dc851701c219e42df401380264e8202ac23304620b9a009c6ef0026098420387450c69004e02e809700aa183c158815f089615f42bd80dd0dde10f40bf884f00c22d5c2898b0b00260af4122811e80274e2c00992a304a105fe0fe824502fe256c97141fd83e20c4c180837882ff00ac0348b0282bf07c402a80dd0dde1aec24b852b0c3210f40af857f0e220e4418985d9048a124419a81590579057e35d805501ba1bbc21e84970a5214ac04b884f00c201745ab811f09220ca419b8712823f07c408f405d8bb201560f886ef00ba125c2ba8569012e19c41ab82b9015e01842d08055087a05fc2dd813703de34d4867829702be08740db863105cd057e0fe815e82ff025c338835700aa10f437782b9015e213c5b180610a8a433c0bf810320ed05fe2a2854d161a47b411e817f047e0d1c75e40558dde017424b857d0aea15a404b867106ae0ae41598619040a16dc02a8512840b07c403085a10b7604dc0f782050a5e07f40c9821c840b07c42ee95250e1e0de4189405d83e2025c15c80af0566186437780610a2e14ac02e856d0b7604dc0f781fb125208740f48d7903a10176249840703e2213c11280610a26190c82c81a500ba01ec2fe820509a62d121abc23305cd0ae60f88671012e213c377849d0936390c20484070ad215ec2be844b057208cc5cc88c512ca0e744b442b983e210f429586710566186431d8b63044a018415c80d5078e085c1ab85ab100e243427183128b57257c3968339030a05621abc1f10a26190c20788c30d0a385a15cc1f1087a14ac28b80611a6a41dc15c835685cf231428942b983e20b9c08fc72d0cca0c4a04bc061012e00fc9d086ef023e51cc49486dd1605047e09a813b1c85025e9d085d900861bbc30c82b900c2047c2d587a9012e4bf4204849c8b5701842c885450b562e0c67945ab8a8a164474490c2823f176402180dd0dde018408f86970b22070c0da81bb10b6454c464935519ce15f422585aa823f176402180dd0dde186415c80610f52026402f811e8573176456a86ef05624be488d8103042e0ae22ecc0eb056d173639b871b0b1a172e3ab8bdf25d9171617f847301b916ce1e084908003135400091008127024c112437d83e20df22d6c7090e220d022d1c4370449166e946822480e3147c94680708a6707c4299459783e22ed22c1c2d90a2515be221855fa6aa089228fc1f100c21f9a254c2830a250eb60b183108403064c3a194cb259e15c4073851307f2147c91c8bf4813b571c2894071875a08040f88071075a0274abf89ac813b07c403884a9153e0894a8c8a990956045404e45518a8a164429cc0f90a2512a6a4e83ac8403066c2a6820d24960804abd4071873a01c21d6c22500e212a41d645379a0a284c315860906e912a625485158c86144a254c1f106fe060c29c8313073a12a42d988a324ca546407a92370a26486c03e89ad164627ca254c1f1098612a44d6886b01e90ab615686ae829f053c28943ad875a07c43d0816506ee1f1a1d6c1f112ce0eb416487ee875b07c43d0951a840b38dc1c18e0e8403169410283ad04010aee16b851281eb07c454c407183e24264542909900e22a3c07a89ab0b4a08940cd9519293a2a2c548851513e208342a6924b057614dc5b545158c7a0b6c29f807906de33fc3b688668417083415d856d12dd071e262931a81eb07c407a81c7267a47ca0ffc245058103d60388225151e03d4086c1f1150903d6108851504222a44abd81f10d0e2a2c255863d125e084434c8ca3151251f4ae2820b13e22a3464a836f01ea1c6c163855128a101c60f885a900e204340ff8164821b07c42d480710b1204340f885a9044a14e454289ab1522130c31e82db209e32ca038c1f100e208942af89ad11f6228c93281f12a322a6490d8a4e80e317cc038455fa1320e74038d5191516162411294691146499484c855f01fe01c490d85128abf1b04a8e455581a20adc307868e8aa319d4064410d821a37c2112c1f10aa22a1c2f682248aa30e742a843ab9062144a0d4d315075606a22a8c1f1152913b629d858907663612112c4ed044914deabd83ad8af20eb2299c0170f35089e0f882268a3f190426293428a27144c28f81f1149d147e2f683a1149514563c889448a2707c4526839d149d144678d90e91d41142601f8043058113fe0f88a9909662a7a0e0c1f10381138e0c2837889bf138c26f44fd9d1a3a741398e8689ef07c418944ed83e20e8454a44eb858a01aa271c32306423b3226fcf9b064a3ad213cc1f104f212f4284406f880e01ba269c0610f22005c55b44cd831a05b40e844c983e21e8225cc1e3072912564a384948947) (q (ReplayFast.packedGroup 6 0x2a32098c92f0b52195c0988a8d08ce064c28383350b2e070c5f2816288cf04c45468657021a24bc549850703860e843b78a7309da330c38a84f3241e15b42334131821a04c49688a92874f022c2704131811a195c086908511561f6445192651132064c039892f0e365464545851309620b548db8131011602441d346578b5202341118a370c2700bc08645e5a1ca14bc04c842687af1bcca8182c0877703dc07d83ba82eb084407f813c811b02340ba83d7027d104e0b18a8c828f15240a343d7821a104c54983d7151e0234249c19309ee4b441bb8a8d0a9242aa209c3d701b22a2406a80c102ea1d0c2cb841311e21b042f24413951e17a424993c50cad05d61eb8a8f01fe28dc0818a8b01f603dc073808d02ea04342098a8d0a92015c27b4413951e421444f88a321c206b4a7488991526144c1b68597182e1c6c61480570a1e142c3a6854f082642b20bac92f02b605d4ad98a8c8bcb0bd432745bf9516100499c43d7842e02341eb44b58f222a4c299810c87af15342df8b0514e50ee610b8b48857f18e42f4408d89ee0434043808d125e0afc10b83b9031e03fc2f243b9946e0afc10b802e857f144c0498087011a01cc4978a8f06ee0ee401582f502da0cf411c82bf23ca186c5468255210a0db432188a3102a0a3a15fc92f011a021c1dc802b02da0ddc17a833d0682184c951857d09b6064c54780ab0612144c049819f027204ec0e282bf07ae0b5c2f492b9030e102c3838da287af144c1eb85e90dd212d454486391b491ba67348eb71fa200cc4ea43d78d9e130432094571fed0ee65478513012602343748139027606ec1dc83d70bd21304320843b1fed0f5e1dc8a8f05422c2406886850c720fcc54495b5096a555454643b986ee2a3c28982d70bd20a8458480d10d0a18e41f98a892b6a12d454683d70772408a374c0f7019e0502371c4050a5d1b7620184328db3100424e46d7827e016407f82208d1b040c09f465182224a22278c54707c213c224cd0e50129045620084988133045404c4095822a0252089c1150225062e08a818a844704541114227822a089a0a2c1150ca101660a280588283050402c414382860162047c08f00b1022604480588127024c02c40d981b2016206bc0d700b104de09b80588207040c02c40ff81fe0162108c21100b104d609a805881f703ec02c410182020162067c0cf00b1035606a8058827704ec02c4087810e0162104c20900b10236046805881ef03dc02c413982720162329c58f130d192609c868c8077167c01d45238a4630f21f5c23507d5162e6e785a2874b08d41d2417b861205ea299c53302fd084e2c382128267162c099435593a60d5207ec0fd09710ea619583a88b7f0e842df44e9867213a2206c60927150266206809887eb10341fa443b881a194a112c43b044910ce2198224886b10d411243e987d208921f0c3e104490f961f28224885710ac112408f811e0892213c4270449109621282248c8f191c11243e787ce08921f1c3e30449175e3248224885310a4112443188620892217c42f044910b6216822481130224112408b81160892048c0910449151e2a38224880b101411244038806089220bc21906e9043e39f810e850b0bfc2eb41b383660df2120c4171c89032e0658241050a3d2a1f8c3f10bd11b3636784c88d8b165c0bf46bb8dc21b4c7ee46af8586046a353cb0b0a25046e08d813f827e016218cc5a50e8214ba18bc3190d4e0c5c75746a786323b02339cddd0f8a049472b44199c1a104c20c8e0a882b3f1c7e284151c1d10de21b82250d4e1abc3398e148d5f104c20c8e128d4f10dc357822483f307e435346af9fee385c20a8fee882f417c20b90508d4f07ec1bd45218a421a9a356c23f097a0912352d0cb246d1a7e34790128d3b4a2c112409d81d2027210bc21700b114de15185d2857314dc1da82b8819b1cfc021801b00420c0c0668b6f1b6e4e2c4af857f25451a3e1b885128d1b017c02180948d0f00dc22b8d588a9f153c1124685848e1864035424393a6090a33fc37709ed19e678e8f590dc63d7a2f3c4bf09662aba2edc5db229d174e05082b700d6174c168864b28e5178e0af822a8ba7178c2ed85d30bce1594035843d0bd2057c289914f0c7e19de72389cd1f2d103e28982a5881e0a9446187d11bf510467a98f550daa3c4a1f5c42307d5031e20880c682d705ac2d142bf8e8a0afa339cfed082e3fda24ac991023e43fc24a443988720892337caf315f919b619b89628cd74e1c332c2c10c1617ba32ec1410e7201621a2c17f219904f609e834485530aa4161834590c601621a1c3430689196e1bc82208c8b1bc46c4461d873605fa30dc16d06ee1d4c17a930486870d2c1a145e59b6a17920b3c32302cd185e34b83b68beb0b1c980408181020e0c6b245f3aa0609740e845ef85824aa415b4401880208922ecc36d0a25027e31f851280b3027c02c454b8a9608922e5d1c9044913f616382b685cb18e40af424d89fa093422b8ff520a60b947d540eb8b96163c11f400980020022009c0eb0025025e02582c08027025c009806a88d708344b741f183e211aa251c1f1094512560f8849480b707c402d430583e20c121b9c1f106e516fe0f88616867f07c419f42ef83e20bba0d3c1f1034d16ae0f886848ad307c43c4418383e2060a2b0c1f115b5) (ReplayFast.packedGroup 6 0x344783811787060d4c1a880cf022e003a13ecf3705123d6a0ecc1d90495093e8b4828b29be3d72125c6f70bd108ee46a8179871e003a08cc2c3001e04640bc8f26823308ec78582c51e563c841da8118847708ec28941199cfa3c2c1258e5902320502125cf0b055e45147698f291e4a17ec36a865902420b8c06c882928be226c3408f2284773c2c6ef813d04fa0abc7694201870205e678588d50a260a2c13f82891bbe3b4c78f8b6f05623cb43b68f2882c73d0c76b827f1e1d053e1a78347069a15c4638814f1ad215e463383930229053e2b98c69022b0e04007410d8d464ca2079d2b90bd1035ea4e85e8811b18e456f404f88023e32017c7430b4a092a007c04f005e2a3c007927b0a25013e017810d001e067c027808d04421324514408d811a2a2c04ec401016d0236017800f033e0de42bc819b0b4e013c2f48a8f095e4a9c44f9147011a0274297874325f62a4a04ec04f0bd200bc007819f06f215fc04e8a8f095e4a9c44f81ad0afa15b424b819b125e0fe420284e1234a123c54480e707ca324c11380d708f1027634c86a326022a4a046c02f151e003c95388a511a6013c2f4810d0a8e2a342c28513175a2d0458880ff0d325474549404f809e023451b802f021a2a3c007819f0aa50236017810d151e003c0cf80ff0222089c54584b11e260ed47a0404f8b7e00bc547800f033e013c11384b119264d5c51b404f805e24bc007819f009e08840cd807d0dae03541bd84051ac501f6047808906f5013e017810d001e2a3c6498143146e01cc289836b0b12459a018c443022900be03e802f15261cdc018804f001e02345458401013a02dc51b809f16e102de32881111b8d0276347800e811b144c01780310d9e01f42a5808515261cdc0078543009e0dc431f8b71146e3514108407d806218f401786cf00fa023454484b70876057c82f408d805e2a4c018863d0d9e057c28f86b504222a3451b84e3043d01f6018802f15261cdc34f800e809f043402780310d9e00bc549800f0a261fc403e8a370a960844042c15f0b81014e2a585ba809f003c03b8512806300c425a85e880631ad42f4802f1526003c0cf80f3021900be01780310bd21e4435a4031805e15142c8800f0062013c29c83e0809f00c4497802f009e15142c8918b09ee25d439289468063013c017892f0d962a2c34c80310d9e02345448ca300a6251c00884f680a715142c885ff07ce168c292918b027619aa027c00f011a00c41088a37031200bc497810d06de013c06c80530d1a04fc545809d09560f84042409d81ce15142c8809d07c20fec20d92cc813b14941dd84f680a70aec018800f011a04e49058a8b005e15142c8910906de067c68484f7121a1d0c1f08fa10135013e007810d06de3d8c544802f0a8a19f404686cf0b2224bc007809d009e076481a85ff21fe24341f9805306ea1c948cd832b22a5014e0ec85ff0d9e43fc1cd805309aa18ac20183190a260dc481a866d0692187c067833a813b1b3c4978bd122a24a5c2b2408598264c02018c697005f02340178211006217a403080130f222a245458f590b8212842a54031951a0234017821100e22a245a9854b22ae16ea017c4f7146e003c546871b0b1a04340c4836f1bf2056c01780850bd202342d085130c7e526c16b8cbb11ce349c808900507aa0c7404e843b0f5601cc21a852b08064a844c18f7d23da3ae40188fa2810b00bc546871b00c2004c3c88a891516419c250854b0b7215ac942402f946e043401780850ad616d49424085801e2a3451b810d031202143c885e906de1c6c2c6851324f218fca4d82d71976239c1ea831d0e0a10da04ec5b70c2502165468a370e36027403080130b722a24545854b07f6128404292611d0902760078a8d0e3616342f485b90a32152c31e8b53151204341b7809d19761e1c1ea875f219e009204ec5e9001e06241b786cb1516003c0a7854a80a750540bc910928620fa4029408d801e067c086808d146e0514017408d821a02342b5856d047616d48ad408d811a17a43c891870a3216e2046d519151612cc0078513011a1f544688ba110b2039c34c951c811b22648d4824e801f003c547808d0bd202dca4e8a92811b27c40078a8f016e2a4c046809d1512058c1008a8b041628dc074810d05b6144c1b6809f066a4954669433586220ddc7eb4201816e2a4c04f809d1512532c3a189f10326058c0078a8f125e15342bb83110ae20fe42008085196a104a04ec9f1001e2a3c05b8a930b2611ac51b8335013a2a2c221808d0a7e1534100409d93e20274046433593e202340078a8f0b2611ac51b80b715260cd454580e90a9a427449785a1032612cc367851305b218fc2338e9518364f244c190db1d2e1db474c44678966119c68c899688cf12cc1fc8403080a1edc0898699088e02bc980847d0ebe135a19ac4010d961cc20b1c9f1001e2a3c04684bf094e17a40098a8a829301842f440b7816e0432098c07b098a053205bc9f1001e2a3c497808d026228dc106851306da05242f48801016e141c5458a73151a12cc351888a8293005c33f8f3c826327c43b9808d1e5e144c39b94b918be2132007c9f1021a003c54981310925003e09885a9011a003ca8c8a8b29ee228c93285130e86063c2cb921b06ee05242a79558801f02342d482230262165c0a38377001e))))) (q (q (q (ReplayFast.packedGroup 6 0x3da43438f4e82433d941278b6f028500f6071803d01060abc09081239b82377402c81271bcd048601e80e301060abc0908ee91caa048c02c412184e200f40718083055e042e339805881071c8c03fc07f04d609c4768407f81c6564c774403d81c6013409e81cf007a145c218807f1dda072421d818b0ffe038c02686f30de23bcc1608ef71df22b9406c8e79093a517c2428ef108aa2aba03fc04d007a10c428b813d04e6072421d818b00fe099c13486f30de20b0476f80b315ca036413e849d021501fe026843b01c601fc3ff403d827a013412c826d04e604847688f1304f201fc21d842f1e2200f430081ed100a21741ed822908ae0acc72b407f809a3b4413c86cf0de61bc41608f171e32196403f844f28be08a203fc04d010601fc01e8ea11e2206fca2f842f0316036213cc30906420df40df8ea082430134136813d04b2099c76d827b0bd21bcc37882c10a123b7c770865904fe0484a2f8ed90bf2115458a88b9112a338424184851cee04d416a8278824302cc06c81211cee017c04c84290e621084089427d9dc23b6ca2f94731db239dc24d845504f909fe3788ee10de63b7c76d87910d2e147c009946b1db251cc22a8e7704fb1214557427b8db61b847708c251dbd09ce0e792291da909b609e826981c61ffa12ec0b31635096609e80e30ffe038c779804d01c63ba412c86f3184a17a436d8ef884b3013409e81cf01c63bb47678c5d18b63ba411a82c10a123bdc05986e10bd21bc477c865904b20df418483c1279254543418ef084b3317462d81bf03723a7c9e483210072545404184551de1073e07181cf1dd209ec76741cf84de09a4768413d81c604f412c81cf18b6318c1378c6c84b3013415795030086038c218865d00be1e4c30d809a849f038c6af41cf809a010c157865d0f263e0c11a8197009a540c055860901c64f240668284831b05b40c681ce8403439404d41599eca050e3b68f6a827b0134a8183770652103402180ab1f060abc304823501c6197402f87930172026c26d80cd032e0564218842900ea15b4950802f0b7615a2071c04d0286038c02180632a0604f41a383770476025415782c3028104f6026814301c6068409e823a8343540c315804304660abc7c182a10b660a1209ed5030c56182411982f705ea156c32640e381c6050c0d0813d055e093a071c143034204f4157823b0286068409e86710092038c3f09169050e096479b41a18342003c02681430c1218ac11982c304764594180869306ea10f42ed41a181c602b4161823b068e34841438ddb02330e0c6f140e38232038c05641638bda003a071c04d02861824315823300d20b0c0b1823b001e0d1ca1181a506020bcc5f083bf04ba44a46c094331396144407141198286013431595030bda003c0b182af1f060a1478782f70231058e0d08efe829f00fc0c983c1012a033a0a1c04d028601ac301862b046608ec2e9834706a2116c1ba88ed092208f20a1c2c30cba0b0c056825f04660a8c16280b3058600fc32783c1009a18ac119814f0c0a116c2268dd502860d620a7c153068e0b740df809b028710c4214814e815b15640a1404d815a079c100959502c6079c02680ad04025654127c3470475080613982671db9058e10081e702c60a7c08cc00f07020462100c3470099079e13681e7056208ea0f3c26d03ce0abc11d41e7840201340f3826d01a22dbc14f800f02320e044c7420183ce02b4026820105520342100c0492902093a0f3c04d015a09b413f81e716de080413e427f83ce2dbc13e80430ce2183c962938b06121efc158827f04e6397c7838f27014e0e1c14d427f9dd6395477387010296029c1c382f1107243cc3e4884129d60b541d1426d815a0134194834703ce2dbc021827d258a09b213ecefb04e63d72136c04d015a0d1c100d4df04e61db477b41e784020a2c0f342019dea09c46f440ad809a3c540568a271dd209b47688b6f00863c6c1008329258a0f0a100c04d1e2a02b45138ee904da3b445b78f1b04020ac402680ad144e3c54774826d1da22dbc1e642019e163bfca0383c30ce2183c72b938b014e0a6c75041a187063c3a08bc76d066e3c6a056c0ad0099045610d800e815b0d1c7858f0f04360452026d0df04fa013478a8f0d051a37740218201022e19c49628e5706120ac477f80a7008602b43f093871e16501c750800b0f8253aa056c7491e19013605690df009a0a241438de900864b1418486711cbe0ac4783913f1e85013686f80ad0ce209f479a8e5b03420804158804d0c7e2f84171404d9e06029c413882921fa1f0c45894eb06fe08ec0268ea284fb09f48448f3504e63bb213ecf15077a3c32100d0df00c6010c04a80990a9e080413e80ad00864b142a7823b065e1d4a13ed0df0086018c04a80990a9e0804786823b0fc21d2213bc39d001d080686f82b1015a3c547878193039e0a7c007804d0401045e0568f151e1a0a346ee82771dd2437c02181d9058a08ec78780d1022e3bfa056c27d04fe0a2413986df1dda0aec0ec82c9058a39fc5f080ad1e050aee13e827f0512437c0d082731dda018c02180950132153c0c981cf270e096213fd0df05fe3cd4143826f1bd23bd4031804304fe025404c81930a9e073c9c38f5d063608f42f6832f02da003c793802b070e0a84783427f808607641628f430476) (q (ReplayFast.packedGroup 6 0x29e338812504b50236289863f24dd00d606c808c805b130482f40078a9e152c11040039c4e001c1b78e2d1c221b6c2f4838f006a01ac00182ed058600b401ac00706de38b471586591c221b6c2f486f90006049c6e282ed00920abc70480351c02188c05385df1022209c425810b05bd029e00386091c220dbc716800305aa0944184876d1c5e1f8470f8941070e09944104035855e38243048049015e18ac034824300fe388a003ce110006389c09382ed1b8a144c1528b0b0ce20b240ec400586ce168a001c0051c12001c71582b1081e384400185e906de38b436d8e26800f384400185e90daa1b7c716836f1c51000e05486a70d9e00d40028e09000e0ac471580a71b8a000c3e587b50b861f2441687c1112a38c4708836f1c5a196435480e305c502a605380051c121abc0034035800a382400382b11c56029c6e284591c4d001e0538dc5058218e40038035055603bc05490b7100a38943e4800308ae389a003c0a7058237dc70886cf1b8a3804acf8e310de61bbc7148e2d0bee19bc00383dc806b001470480a70582199c6e28df7006a384406188050f9245841618dcc8187029c6e280351536059c7148e2f0c56116a054cdf708c603bc0f690b71c49029e0028e09055e103c016862b056638ac31b80d9046a1db471786051c4e1d3446f90af05460c8c1ba8185047a0aac392815b216e2b8c1d88e24805b567c2894005800a0dbc207802d1c5e029c3388688814f00141b7840f1b8a00b47178e11014e02a46e98325227e388a054c32f0e3a08f2053c29502f100b6002836f081e00b4715860b000a19841b78671270e37146e980a729d61f0487e86a7059218bc6e6818506f24eda016c2950cea01ac348833102f100167138e2d052a384436d85e90152371415b80d1014e18e41c5881f104643f441a87c9104e030ca7582e3005a001401b8dd303e6389485b8309065e38bc70f839d131902a67138e2d1c220a541d382390ce238ac0ec863701520dac09b8de0815338b471386db0cbe209487e884b104e0b8c17083b51bc204dc6e680a9090a0fbc07886ab051e1cec62f8812874f103c14a8e1100d61b6c2f4838f8de638c20bcce1f070e05e2191cdf70646118c22d8e2e86f30e1c70f436f86de1bc4718436f9c22189471385e90dc2453c715436b9b9a38248bd8e2c86cf106420a43538bd2132411541a18586068408d435180c602521a4c64301be3ccc0954307860e05e219ac0bd282e0342183c3071f810aee11b823513a6003c15d830787060e047dd42bb846e08d44e98fc1001d049673681251c390866183813e841f152c2a283f48367144c11e820f08f644a456f83350bd24d6c0d9871d06ce18fc264815f0b261d0410c86250f1d086615d903106fa06f44b7420f8ba2036c19a85dd04320d240af8947041d0d2619a85d104a217a40d9c513047a4d6c6d9871d06ce18fc8388dbb207618a431381b309bd0cd6512806119a205fa18cc2a325e106fe25681be860340d435d90291fad0bce2a7854907e90bc6205852e857b089c01e42bb9d623b1c1908f948553012458d429b9a32347c3698d2284db0244136428d8852265a145c52b036a0892144c39b02bd0a1e015840503223fec1124285899a10d42028598825f1f5c469812f114e1baa13fc5910a962f6497387250e4e14dc1ba84030c8e10ca13ec655001d07fe06a81fe84f701840af4279802617a213ac0ff0281041e083803084e70f845ec427187c21492137d099001d09b6045802a84d717442ea81868047008c00a8b1b01b909a614f800e822304440184259831e153c02b8cc301220e9a05fc4db0aea15e405f802a849f088c049423b844600f2114c1910dc5073e110803c837f130c55d4159880608920a1c52700cf019c08941358d860af2091c51b0a5610ca090c23f094203d208cc6cf0875045e301860502b1042e35480e38ee614ca041c06b08e60ada03fc383001d016620290e50449013637e85e8807b144c019c0e3006601cc03f803d009a09c4779812900b20354338948101063bda026c04d006601fc01e8073021619c459481171e2d020e3b68efa807b00cc071803d04e20a1c776403d8066038c77482751e1900ce01e803300d604842f4804d0106191420888871e321b847b04083807a00cc03581210bd201346c4899480670484026843b010604842f4812305b2033c019803f01c6013404493d90f5e17a416c80930c0630943268119026a02ac1be4123810619c40e78033007e0134301812118ca318c7868f13024610c43268627279204d487281b9012904d604484310bc2053c9e44123810601343018033024217a401e80e3098a515c09a8b94810701340198121010610ec01e8eff1cae029c026842f1e223c4c22b81230716309478c4123806e00f477f80a721f5020e0268083184a038c09085e9023304641378ef90db63bca08ccc891e71020e0268033007a0adca818329047500ce09085e9007a038c0268ddb010637746ec82d904de37842068dd1024619c46e080a70066030c3e090fd023222c2091cddd01c604842f4804d010618246f586d5224e37b2090c0e3009a04840418ddd1bb2048c1378671165237846f583370eda37ba090c121009a00f437880e3059904f6a53800e8243038c3ff804d024219c4376863928be00f47848e631eb2) (ReplayFast.packedGroup 6 0x83e26c85a1041e0df422681b6841f1c948a983d30752097c22692b682af178411a82ff02ae260c35a41f582fa07d42f0801501ba0bfc6ea822b1306172a0fac17d000214dc0fa8239041e18ac1ba864d0f2211b211cc43b00c20fca107c17d03ea1094107422b88e2164489a420f82fa083c000853707360b3489282a1078107d600085370736012c160845d1ae210ec1f2414380960364107814283cf06f40a2401fa1ea007c11d80fa83a7057c00840ad844602b20d8c39f047906be025804503430adc16182188323041415082d0831b0e6c3f4417d8c1a181c0ec407f872a01fa0b3c395001d0576383872882b30b741a18a0e82af01ac3d282b6828f138c0704127858201ac025825c81f30e7413440f187e6012c2f740a7858a0b9a028c12b047e23bc07a4035857a1b5a008c6fb045617a2000d129006a4cc405380110b221a5c0bb915302ae185402883f30a8e0004078945f036a109c5f685b90462265c3a2815f087a35ac37b40f1806a4cc40a38010814f00440538231006a185402883f3266205dc12c40a7807a00d499880110c2a01441f9824f028d01962f68276802f508c0074011806a4cc430a805107e608e400885130946029c11381450b2203c43368d7300ca004c07c8017043a01dc001835102b9005e28982d51fad004e3c88013024a134c00b84a7157d049611f84a701e903e6812842f00063f5c03b82d5043901962f4815f00ca41d413b821c814f144c008861701dd004601a93310c2a08c428980a70bda03e400884c902fe042c07f86c105a61bfc6e482af03420762085c221006500461188615006a4cc405385ed01f2003c28984a30d2e08441ce800f043a0384471812b0f2200443a185e9128e35c418040f98d6a003c28984a3030614ec1ce821d01f2114409540f9a9ae228c44c889f228e162439b8b1125b21d4493085e881e30cc466540a78a2600cc01a93310cda15b402894810c2a4e2c8a9865a80cb01dc16c83710c7e150c032850f024d019603b82d906e218fc18a8c58806b00d405383e100c217a403285ed001e0f5428984a30c7e0e74061c6b9140a0be205cc39d043a03842b081a90255029e30a805107ea00d4107859301e100d603280a7007a088407f861500a202e41fa8065007a088402d8513046203e427384a30c8600d4085832923365474a8d86b3099100d628d85190c2a02e4032803d00b6029c05580c31baa189401a878e821740cc81884c90eda18e481740f98c2a014405c83f50b2a03c603285130bda003c07c839d0439030e000953a814f0af4032c0ab00a21854000823105e6029c085806501860f84049808b024a06ec9c5938702da06c407885990bca111c23e864b0f9e0e6c1a28a04824b08c406182590249049e14988190ea1049608580c30a26024c03282230065030e053861500a20fd4279871505e6030c0bb8065021601cc2f6800f015600041ea85130c86049406c812702b203c422381670e06122a0b3c1e70a250566321853f00e6368c1fc841f24ca432445188e516661d341b68244824f14fc3998cfd0e96082446e88e511ce43848649189083e2ccc28682451c7e290a092c5130c2a0144321853f05e602ac000809921ca1ccc3a588e7231223ec0c14065821601cc053861500a217b40078061077217a4289812507ea0264262864109e63e8403287150e6614fc352839d01e9049608580a70c2a17b4055800104620f842cd8427085e11ac0e18da303761d1409285ad09ae0dd433481d8824b02ac118812506821c3c26b8375088a160423e80d30531049638383312165042e053861500a20bcc0928061077217a428982d9024e059c08585cb02b2089429485130bd218fc0be9333270e0cbc3898ca102bd05f611894810212135c0bcd0010eda40120b3c61500a20bcc02b8061015600040bb818d076d049e092851300c217a41dc80a70c2a014417980ab000208c409386711692059c0bc817d031b06bc7fd417d8c2a0144179805682f315fc0ac822503b20e64200852282cf13140be41278c2a014417980570eaa17b4007815b02ee2b7c33a839d0b8e1ae2092c10b017317b41f083d50171042e30a8051028e0fd2084d4811b25029e2f6856b08e211bc2c98595014e042430a805107ea15b400780d1021651ac0ec8699058e00c40c1839d01ea07d407082a10749042e068861500a20fd4179800102360b1c36486f9084a265c0bf41098c2a01441fa82310126034408d82c70df205fc3c7868b073502e60078183073a30a435c40a78c2a01442ca83f50b2611bc23880a70212024c06880b90235042626485e90a260b647ff84c709662aec0848030814f17a402885130b2611bc2b680ab000208c4053810b29020ca468084c9005618fc93781911ff5042e30a80510b2a0fd404982f30156000411884cd050d029e2f4861500a216541fa859308de17b4118812501e2042c11181bb270e05b408384c9014d04962f4948109924eac263818282171854028859507ea164c2b682f3046203c4111818f03a209b468083310b2a185402882f30b2603c4111818f03a251ac2f4846f09920232078c61500a20bcc0c6861500a20bcc118802b032203c413683f50186478a078c1cd2716074a077c2270065038e0a2859a818752049c59194814f144c16c80a7275602a626384b31575))) (q (ReplayFast.packedGroup 6 0xdce1bf8372872f1b3c1ec43958d9e0f421b2c6cf06c907760ee800e87270dfc936422f845e17a2177c6cf05dd06960d2800e84070dfc10142eb85d617a20c3c1870bd10e46350800e871f1de42f4438d8ab617a20c1c37f03050e2e3678d6086ab0d540074379a5b6003a07ec0fd001d092600782490bd1090e121800e86e31b3c2b0436f8d9e36221b5c37f09c50da6368800e86cf0dfc2814353969e003a1a8c6cf19010d1e367844a868b556c00743438d9e187a1a0ca170bd10cc635b85e8865f46fc2f44325963e17a2191c6cf0f750c563679126861b1b3c6ba43018d9e264217dc6cf08110be621e85e885e71b3c50142edaa9a003a172cfc3001d0b8e367954a85c30fc4007415186fe054216fc6cf2a150b763679296855b2e6400742a78d9e4f62152c37f275d0a7e3678d7085371b3c23442958d9e489a149c6cf23a90a3e6bc800e850f1b3c85f42838f62003a140c6cf24f109de367866284eb0efc00742658d9e453a131d1fd001d09768cb800e84b70c34007424f8722003a11cc765001d07960f2800e83d30dfc0f442358ec6003a112c63b0bd1086e3c885e8841f1bc42f441f58dde17a20f3c6ed0bd1078e36085e883a71afc2f441b983c6003a0d9c6bd0bd106be37c85e8835318642f441978de617a20bec393001d05ee1cb800e82eb0bec007415fa346003a0a1c6cf02bd047e367811e828340343b69010803b007414490e481b3044c033801d0511031e07a8245055a519a03fc639012d01862a5835280bf0f24007402f88f61ee421a402d854e003a006c02f001a0ee406c81430d160374016807300be01fc00082b10dea010c609815716aa0e5415880610bd218842c9800f09ee0e7410e80f50a26150c31f84a3018e0b940958b790b95031e1cd894702123ef41c1902080ff017c34c802d00e6003403085e90286188433a80d901ba1a2c1dc802f09fa0adc0a082a1053e0b14108800f09ee12a41ce8361043a03840d48543031204ac0d586cb0736251c3f580f511a6301c06382f70675017e006806101b200bc00a801118264c040af402d801a01840a1862101b20374345802f027e00b400a801118260da40af402d858e13f400086f502d6304c03f8004801b003406c829f056e000437a8c1307290036006810300be00bc06c81430c721a2c06e86210bd2132400884fd00021eb43168679099217a4110813902ea09042608182801b017c017800d01b2050c31c813f028217a42648221012618f40168182801b017c06c8143053e037409f81410c420adc11081c3036a000437a800c80bf144c01780d9028618e406e82750c4217a410484c911b21144122812b043a1624588402f8286180c31c802f0a26453c21d91270c5218ac00a817500be042a0bac54f012610d20abc5670aea11e2017c143005e0ac431c87a30f75053e3dd843b0c5202e62a58434805f036406e81430c720adc15080b902ae0b948a7843b0806152c044808f005d010614b817b008208f40a78fa107a5055e2c9843b0b95053e44182968173036415b829f001e050c31c83b901ba192c3018175027e1a3427e801518260da405c405b80b600f20a1c0d9012f025c23d410f8fbe401a062ce91209639bc82480c52081038e31c86f8818f023c1f285a2812f0004160406f956615bc55d4021898a038c2f340158002144c00a8021008a06bc462405f81fe0b4a010c0150a26000429b802104c217840be8001071a23141418b0d075e1d1431a805f0402100a036c6fb0bd1017e0e181d902fa000431a840307e6020c31c8b49099215040e94021800200542898021050623140be853700da01bc15b82d300be043a037c01503b20acc166406d86ea105c06e953f06ee2b92010c001002a00842f4817d0a6e08cc0c685e2804305f4000853704660dd400a86fb0e7e0084025c5a10b4a05fa010c01503b218e4025817d226a0fcc2a386fb000214dc119837509b2144c2978059084e0a941a3818d043605fc27b86970e4a0f4c8f680210322079c07b864e809705f489a83f30a8e000411980150a5601b4112814f032e0adc3c9864e802b144c0be80010a6e01bc00a804b28be44d41f984d5012e031c119844d02860d341e0828105422624035414389aa0c7c2d280ab130208f41a3817f1a7d031e212842b000214dc58b872b13060bfc03582a10782055a056c0c70005025e00a817d00960fcca2f809680970054037851302fa00040258dd508760fd4315862708fe18e426a82c10366036405581bf00f603bcad0814d05e606e42f2404b8002020c15085c5002a01bc289817d0a6e10ac21784250096050c326863905821be406c847103e203bc1ff81570b4e2c5c16180ac82af18742974143885e025e000806f0a2618ac32384c90e55012e26d84d900560dd41318647092a1caa00ac06f0a2605f40008015009601140d782c10e561bcc24a406f8002144c0ab81f50b4205f4107862b0c52189c04b808300c2164c03782a10bd210ec2e582e50582036416c829b02860b4a04bc20f0a2605f400082350472191c379809707e508e6000851303ea083c0af8235a8be3faa115c6470bd1083e000851302fa1934a8a8061041e1ad489a81af0e55083e0be8dd5084a10ac00081570c9a018429b83750de60b04035804b0456475c150829f0b76083c27b82f7290d) (q (ReplayFast.packedGroup 6 0x16401783f901ea0e9c24488810fb204b407380e906f6038205ac02d0292009434c8003001a1314a9e863d0a7e0b6c07a83fb1c79019e016859308ee15d40018149004a02a4365807b0f0a1684069800d02d610dc2d183b5098a047c03b821d05f611ac03340a980f609ec01640818292000c006851d0aee15e41e28167098a020203dc02d0292164c001800d038e172a03bc003001a10dc0a6811d0b1500b6001802d057e01340bf81e3004900b636680d301b6003403782bb08460ecc7ff8161098a02a403b815f020e0e8411382830479009600181d908ea19c4006802516f61cc428b823b0b7600840348233005901a625481c305cd00b6012800303b20afc39884070c961884008818d0285009600181d9057e0044366800303b20afc00882f30566188406980db001a173c16682d103b601a408984db032a4ff40ef91730b6e0fdc1cc8142804300840064003801a000c016807b02860464366854b0e86166c0a2819b004a260c612862922490096001807b001a00b408c86cd0b3605140cd81430e86152c18080250c0e10942b883ce804b02d4001802d00f60464366859b0996050c0a780250bea01aa05ac07b005a050c001800d02321b342cd81450336164c3a1854b05e61484103951d279215f4612831f08ed01ee001800d057a00b42c981190b9500b60018513001a052407740038006019405d80b5032e00b4071814902fe0bfc1078513001a203403d80c6805b038c05d80b5032e0bfc016820f029205fc289800d037208d40be80c901ca01ec1df40c984ba03240d140e3817602d40cb82ff005a083c0a4817f001a0cbc0df80c784560efc0f88319031902d605d814900060d8431b80b5057e031c38a874d11ba239c8a39189035e1a6496c8b3303c62b22063c00d275604a40a040b5817602d415f87dc816b031c2a780bb077e08ac5de814900de063c2d380e3086a101415f83bf08f600946d8812f0b2a0fb427882b5016a05bc185412fa1a21cb43948d010bd61662071c3e102ba0c7a063c0bb029201bc2898637018e387205dc0bb005e003428982d900060d8431b81190a9e00f40de80e310aa09c40618a0507aa526c21a88e5080203d41d380e9025d038e017800d0a260b6412286cd098e3ffa05dc00300cb070c01e403182c608f2017c3a100ca08f2010c1450079000e289800d01c607540178245098e02ec0a680030476063c010863705b201ec2a781b103a205dc0ad86b9078614c43b6878a805f075400180bb01c600342a6802f098a0e9c2b7803108020b1c21a8001010500be00185930a9a16e405d80e3001a0534289807b005e000c2a680bb0042038c0ea814d0a2606c4006807b0626054c1424077801a131c262869d0489000e05d800d0a26075410e80770946000a0eac39d004102ee006802101c6144c16c80bb02c300347ff84c7098a1a740c140bb8a26003405d80ef0042038c16c818b02c209cc251839d140a3f7a0b0c00d01c6144c16c8021188a15bc251839d074e3f5a05dc0e303ca02ec6748119051a050a05dc0e305e6144c01081d5040610bc21482370452189c3668143064609942c987810176058211bc4db02ae034c13642299b4600ca101c11901c505860ea826d0406058411e41e5801a10c417d818a805f1b3418082a70a9600bc0a9c6070629047e64c800c81fb155c00640c7801a01ec0a482d5065e06fc06340e3805a0524010800d0a2603bc1ce831301c60e7c11e8cc300fe036c2cc84d104be189c39f838d2b41038e0a48245005a0034258832f01e900b60a4806e804300340108149005a08ea037c23b001900b60dc802100de00b40e581d5055a117c15f8024805b008408f814900fe038c01682af05ca05fa016c0210292047c07e80e3057e00b403540c9829200040718083005b00b406440fd8c121814301860702a60a5c012847b008e03f208fc0210c4a079c17f83910666093a064c17f0c3a0972037c021077e08ac0dc81a48043003406484c504d201bc3128021023e169c0dc800f0222005c2bb8286823f01bc00680c904d2008426381e5048a047c11190cc83cb01bc00680c9098a09a400b80210286172a010c00d098a16941728235022a1b2c11b801702ce02a42bc857d03ca172c2a580210f0a08a41aa859907ca11e2037c00d01921314259844f098e01bc2c985cb027a050a0bdc001056211ea064c26902f60324035860307660c6c18743b38b060032064c0c90ce2000415786f5004a059a18dc3091fae0c6c88b8ffc82f7032406d800d076619c400082af0dea00940bd85130fc20b647fe876d1ff10ece00683c90b063de47eb8fed03da200c42283a307663f8a1e4c2690105032606483c90562000437a8c1302cd0f2613482b6862b0c5400a40c988f6000413480c8878b152c21943c3891a091200ec6cf0039036636780d886ff1b3c89b407f80fe17a2030c6cf00c1053e367814e81c7038c2f4414786fe051a0acc37f02b103c636780f085131b3c1444013802617a21a4c3490bd109fe13f85e8826b04d42f440858d9e0212135c26b0bd10efe2eb85e8877b0f5c2f443bb8d9e199215cc37f05710ee622485e8876f1b3c2f743b18d9e15521d7c6850bd1037e06f85e886c70d8c2f443a986fe3c121d3c6cf09fd0e9623685e8801f12e4007429986fe0a621cdc3c5001d) (ReplayFast.packedGroup 6 0xdd415182d0800f0024006822b077e068c01a80070432033c02181ff05fe016400d854f02da015a00dc01b00b50166067802b080a097c02c4007808607fc17f800901ee03ec07f813700560884003818705820bf42668d010afe042201ac0030a260024021819703ce00d409b80dd030e019c39586950599019e161806385ee0c1a01ac219003f0acc168400d806a04dc00682b30352079c167862b1ba900360048035019e035409b804305fe003400d801f00b605b417a80b080b70884211837a803f006c17f8043003e08840fc9288803f18ac0b68dd5048e18148f6400d85fe00d406780d50056097c0048035026e035406782ff003e04d4021805b1baa091c289872b001a05fa02dc0030a26375412383772b4202b41b6812080b314b402d401f836618a43158627003e0b3a01ac53f0012010c06e826b00b203446ea86290c56189c01a82a103fe007e00f802b00b7094c12b8cf90a4e088201ac6270c5618a402180090156136c01a81b727ad01660018009032e00d409f81830eb60e741048103047e0dcc07a81211b3228b2021c23d008606c4170802104420e6c0018ee306c61ae410e841d01c1011610e812b11c60382021c1b1042e028c00182e1047a08fc09582450b0e14ec2d788a311321ac428940418e3a0e843a6923504890096130828f27ad008607f8262803b0e740904009801219d400e802503860df40b180210422009c48686b503ea0052010c0030082008401281c30012007409d80dd027205fc28981cf0336066403e82d30c861a646129007034e0ed48254041804204e402081b305a50106001813b0086023c0228021004a070c1be8163001206a400e80dd02720be46ea873f05ee0b4c1af81f50336031408783810a260ed415c824d202d008601281c306fa02ac00481a90cea007409d80dd0272018c130834d069e0be426c80210082026c02182b7058a01b40bf82790b6e0bc2020c34f069a058c05581c30276037409c807d000e0104213852e8083073c4868027804e00b640780e0804f0dac01340219baa023c2188020804b00240d482250276037409c802503ce113416882d30542098417c8dd5011e193c1e0830306b1009e1ce8304804b000c004813b01ba04e4012826105f21cfc01380430d2a4b1416882f703ea0c1a013c003001204ec06e82f909b206a4112801d056e09a415082c500da05fc2d08217042209e42da80bd00820e4c0c2858102a20aaa012c003001204e416586950951002609d80dd05820344284800903660b14012804d04d2000415083c1004e12041ae85290e7e10cc0c382a50036026c10b86c4804f03740e1837d0652061c39f833a804b034416285090582037430480751baa0a8404480cd00550026001801d035e04ec16082eb03b20ef428980d105420a8c055945f0a12037409c844d078205fc10b85b70b6a4b9c010820101be002411f4021811210a405f852e803b078c09c801d036a070c04381c501264c043a1857b0ae22f94079840a803b144c09c800d83c6547406b810a8007000c012802d0b2600842a68b49001a0a2c00e8231000205ec37a847b08f2168c36e8447008606ec26b826d1ca607ca00ec02d0042003400e8b490376070c14b859309e20094013847b0c420602013c021005a2d2400e81bb03860a5c006859309e20f8c0c0401d801a009400185a300b20052006c05b001a00740988512803b007402d800d098a00b4010854d213a2d240dd81c3052e0c5c0e5823d067a1c2c01380150c22251c0a14027803a00b40108b49038606ec02d800d098a0c5c11e802508f614944be401d805a00842a6909d0b261684013805b004a003400086f508f6304c0ab84790d1647d4310844701b2046c021801d013100860138020803b00b42d0805b003a427202cc4fd043100b60378027804a016400a800109fa00b42d3805b0006003404b80dd0d16020c10c862105120a84162804507d61484034802680b7009403f4059805a009423d82bf0d9a0094016847b057e050c012805908f6192c0168621057e0374144859308f215f4609878f09fa4a2202cc0250b2611e42be8071041a304c1c8847b057e000c0bd80590b46048c324820680b3000c00684c50c7a410c1c18fc6805b0094016817b0002304c007805b0d3a016202dc02500fe00342628d1a80b3000c012802d002208c4000847b0c42114403f811106fe1b742a7805a805b000c008802509fa0094006807f18660adc07e816104d1009e0c5842d0931009603d802d0292009406980db0006009c00085c508e6028404184eb058e0b9c02c854b0b36109c1f1806905120084290852680b3000c0168149004e11cc000802509d600342628b810a25009e0168149004a000c00680670ce2009c2d182e7098a0b2403b402780ce19c433a802d0292009434c8003001a113c0398027098a54f431e945305b241347c788d11a060f7a013c07b004a02a43c18067005a1684159808122e61884363878501a6036c001854b0b36016412180b5004e31840fd81e8816b034c06d80670c42009405486c7005a1684001854b0566020403d878500b2090c2cd878322e619c4365814903f2008414c815103860e5c292818080cf00b405480250d9601ec3c281490b26168434c80db0182000c00682ff08ee15d421f806700e602d42a583c50246)))) (q (q (ReplayFast.packedGroup 6 0x1460018051000902360468004813f027c00240d780062c6a069c10d00090216042800481a3046400240cd800a000c1dd40c9800603aa063c00500060eda062c0030762001205fc00500060e5205ec365000902ee002800305dd02e600181ee816b000c1c580048163000c55940afa9360012056c69b000902a65888004814f0dc400240a399ca0012050c36f000902763bf800481370014001835081330d1c00240978b920012049c00500060d0a048c8b50009022e00280030619021e651800481072d4c002408180060b8c002407fa9fe001203ec00500060b7a03dd453000901e6002800305b901de0028003053d01c614d800480df0014001829480db000c149800480d30a040024067800a000c13b4063800651ca02ec00500062be202dd0d70009016631f800480af0b64002405585ae0012026c67d0009012600191550009011e0018ab0808b000c4fb4043894a001201dc4b7000900d625d8004806712fc002402b8dca0012013c6e700090096899800480471304002401f8d9a001200ec003047d006e0a1800480271bac002400f800628f2003c0050006001c01e8145098a02742f34007800a000c25f84c7156600f41068a3d000e2adc0028003075608fa003c0050006131402785e6800b001c001800f000a1ab413c8124800f003c002801d000e03d413c8401045e08ea003c003003a0014009801b001e04ac189823f0882001c11d80e101d21fcc2c78699002a007c01194a107f202e41e2809101160efc11582750349008e00180050036003c11f8441000e03840748313003a08ec2c7801f04d204ac3f986990b42004c2a7887910de19ec175819302c60a3c1b4802704a20de42f98049071e0ee200fc12b0e6e03840a3803b0a0a13e428081f6800f004c105800f0036007c44f80230d32001a011c0030906069a00fc003001e091411f8c7f0009001e00188a110de003c11f82450b0e004c0c78441003a153c0c8801f068a058c134828f01ce19ec2f98006803f000c0d6800f047e09142c384410026007400d812b0b3a0c4c002875d003e039ca5b84fb0a16121c1c293c0803f4a2484581d704da223c0a68c19023a345a00ec003000a003c11f801f048a08ec593889f035a0c9407a844117d20074001800f047e007c12280050476004c189800d004a039c35c834506ce4a242b695b4803f000c0028013001e08fc13c80f50046007c01286b90d2e14940dd85fd0a25009609995548047000c007827901ea08fc00286b51ffe04cc35c4013801e001410e801300f205340c580048027003c00282bd04f203d400d812b0eae0c4c00986b90d6a007c13f823d073e0e6a00fc003000a005400081f5024d004e001800f003604ac11f87370b1e08742678c9b047a004c93f8c1711ba058c1c28c488027003c347821c801f0e74002801f0a260b54019802b000a144c16a81150026003c0ba80a2801f000c13481a9000a008c00782f906620d040a286310049009e2bb857902cd004e0018269000a008c03580d1004e0bb4057814105a2004c0d98248801f09a40dc800f0aee066c00185a1000a008c1038105004e06a41c782f90662152c2db87a3002a043a015c003006609a400280230446089c2d3834506a6063c00780e7020a2aec2bb8239004e0e3c710854e804f000c03582a901a1007e2ec853b003e0674473401f803e0e7438e8030803f14ec9c092e90e9e1ccc1d0823d0006006c55b8005097a31fc4519265113e43844aa85a902c6144c71f91b701de291c12c817309a1006e002801f043608ec00d81b105c1006e00f821b000a006c013818f0579006e00180050046078c2bf81b903c2077c3c7873d0e82006c17c8b1b0092011c29b815903b218141ba402784de000c0028023003e086c1ab802702e61192013c01f043654641ab820701ce000c0028023073a03d411f8245001a096200fc1e322f9007634c8014801b0ff46524009800644f2002c03d000a058c0214007914221bc44f81ad18f252dc34c83f9049610cc33a83d50425001600f80070d6a001431b801d0019001e01380050012001c000805c804f001400f8027000e000400a81e709d5009e00686370d6a00761d28211003a0e74095821f0d71007e002820f002a001c10b821104360e74022401d86d6203c0a340058012001400682e7034204dc00e801f04950076173804309d607d41628062800b0024000801d009a0ac4002838302d500760018001001210dc2d1801d042e16d42db81b125ce0e7450286b90a2616ac6ff823e803b05fc0138003000200242d1824100da074c00e40278012086c006839d000600042d1823f048a163c1cf8c55047a1ae439280010a26168c93584ef043900360048043001a01540138331075e091c0534027804e002400681d9003e04fa013c0030012003402a804301ce040c07f8137030e06cc00a875b0b460e7411f80e106e603d42c7859f088245e4652400d8006010c055800d01ee03ec08180ff026e0cd406e818703660054003802703fe06bc015821b0b6a16dc26d83a90b0205549e440278cea065c35a917d004d003600682ff03ce54fa006c0090086144c006820f06620ebc12382c50e550036006862b05a500362898015000e085c251821105f206bc10d85b50b6e1d6c00683bf0bfe14fc06f81470691006e06e8186801b) (q (ReplayFast.packedGroup 6 0x1601b80018006007c000804d207201f42898059206500062ec8245000e0e74003875b000a00d4001801f0b1e01342d8889f1142451c72093d31b4e1dc438a81eb03621ae4095800104421d0c7b29585022e019a003c0350006007c816801f006208140fe80090b1e00d42d888a311322284720889f228e14ec02680068013096c09540078eae02b47459158800b00d42c7804d0b622284720802d000a001c3b887550721001e01a8003003e436438e823d0e2a00140168003140a008400082bc800b00b42c780350b6222847208003009a1d6c1cf839d0ee21c5411e8a05000208740008165025602a42894001a4d605dc00082968007001c31b800500160d84001801f0282011400e82450b1e00d42d893bb114a1cdc469812b01221a6404c4003800600141ce827d0006001c002800b0142144c02a8141027a006a001c0070c6e00140058361003a01342c78003047a06c438e90730e9a006c46f886f215e39043b8855d00121ae429a84e506423e6430480a103ba1a4a004cbd90a8a16441ea80010052024a001c0090a8a1644001801b0b7100261848005003a01342c780070c6e002c1b086b9140a030c29a874d11be42bc72084e500321dc41d187591086439c41a81ed20f63e64194901c8007007402680070c6e0014005836117b2454c2a285910d2e1fec1ea86070002056c195809301720874001806b2772466c060807510e21b6405d8460800f001c0008513000a002c0ec809f02f2015400e84eb009a3ec41338f92800f0014003800b0a26002426e801d009a281402c906a80130014003800b0d722f6400f808c800f0014005851300b201540bc4005800a183c02e807d0a2600440008671001e002c00f871b0e3201645ec86b9017a001c7fb4005800a1a6400a800500fa144c004801f00fd0026007807d00162f64004871b008e00ec02183c508022ae2004c00f00162f645028055013e01f47fb400580fa003c33a800b000a0acc06385f10c1a1c7411e8009013e03e40124007804e008c28980551cd6001c7f740278a26015473584571fdd009600e80270b1e39c40158f8f1b0e41346c588b70ed6234c22980a50ac50026017800914090016002871d001d001611e802f0009008e01180b117b21c6c023400580fa003c33a800b003a001402e860d004a009e01d8035017601841224025803a163c01288a511a6027c0154005803a163c15b80c100fa003c33a800b000a00cc01c802710de118433d83d5087e110407a8401093e018c21c85471409009e00e8033119e009c01fc0570a2500e600e8033007221bc467807a80730074019809708c21ae41ea8009a4d62f6415e4005817e003c0058005003a163c01f80f500760adc06a8009019e040c01c801d0076002415b80c10cea025c33d86b9087e0ba424f81710a2e13d201fc03b08822cec85c867a800b00742c7807d001e002c00280f50176110400a867b007321bc4508024800b157c2008071000a10ca012ca050b622f64122400f8a26002c007801d00aa01f404f9004801f01f42c7800f0cea0d840128055007204ac3ab877111ea22640574039815e237c720801904d204f433080c4804b002c02c9004801f0d8400788df015e144a007c0bf0ce20acc0608e4110de19d4012801901aa003c2c7865300721dc401d83d50eaa00fc2d18537010100fe044827502cd003e03c800b001e145401f86031ba900fe00e80452009003e005803f003a0e84338800f0be20104022c0550a2501067be936b1fe5003e338800e807f19c4306800e8073163c4eb4025806e00cc0268652801702fc00586050e2a0d8403e80d100d20094022854709aa4d6c313862901560cdc29780cd03fe033c1e0400f8a6e0122005c00b06c2144c02c8039007e08f4020800f0016144c1b08715008a00e401f81930e5a152410b85910b7a073419f801a807f0cdc4624039801e00fc1bb803900de1cb4188801f0b224c041e584ea807f006c01cc51300b2003c1bb806f047a036c836400f8016144c1be8337001e231200cc75b073a00740269130801f002c289805906fa0cdc00786770036022c27581d8801f0d3c3a1801b0195002e38a836116de003c00c834b007e144c02c874d11ce462402583090e86002c00d803880970d2c383872d047a0c9c3a181c0808b144c02b80dc807f0ce41e3400f96de0d840e484e906fa0c2419680730e2a144c02c874d11ca239c40b9189063a002c2a2854b00da00fc00d800f009a016a01fcec91f2e00fc80d4019803202ac025821506f9006600c806506fa0cb419c830916de01cc38a83610a2601643a688df11ca239c720881723120c7400580390036003c026858f0ee2022c6ce901921ca0e2402f805b011d003e02c801d008a01542a1829104aa0d6c0078189035500e6196833906122dbc7648f97203600e401fd06d1f3e01343fe801d21e60e7445d40398d6a01b2005c059003e3b247cb901b0072052c01f906d0c1601b402484dd0cce05a47e587db070e002a01fcb330169006606f803f16de0064037809480330ddc00c409580d602cc06b401981be00fc04a801901ad037e5b780cc81bb144c01b80590e9a013401992330025036e1d0804d003900de017801c800f001c22b80370fd9018620083c480630e84018400580c2001206cc8d70009000e002800301e1) (ReplayFast.packedGroup 4 0x140048007025616a41108227001a547434c8f670021003601b80e70202003407a4005801e085c002400f806e013401f8009001e091428a80d8801f00dc004800702560c4c00780830d72004ca658037000e04ac07a9255010d004e0018743075a18cc9eb400f806e064c004800702561d0c86380830d71002601b800702561d0c02680050a96004c0048193042e265c8638033140a08b46c74009806e004c003812b000a152c02680030e86013c05d8009001d004e01b800702560134001852b080202ec009874306ba144c2518059204e40b44c49024802700dc20080f501760fe4002804d10aa085ca5081ad013e2334289805700250046a8c80f4801f16948138d4b00ee14bc30686030245002e11a826902cd001e3b9801b006e002c0268773000e0874000854d001e08340a386b50609003e3b980848017001c10e80050a9a1dcc00d8269002e16e2003c037007a067c0038227048a088401a853d2872227c0d6800b001e098c3ae80a3016e03d2007c03701ce040404e80f4801700dc0038245006a14f4a1c88a324ca0fe444f81ad01a603d420085130c8603b2003c0370ee6001c053804d00a2173435c40098946144a003c007007a067c00495170289002600387730206006c14e40078d3200dc39b87730036013406486b51409))) (q (ReplayFast.packedGroup 2 0x2407a8441001a003e01b858f009a1ae450284cf22e9003601b9301062215fc2b5813d009a00542c780030b4a15145ec809b23ca144c38a84a31aa645d2004c0050d2e00dc003812b000a163c026957b01c204f435c8a05099e020c8ba843f0abd001601b8009000a087400682450106154435c400d806e) (q (ReplayFast.packedGroup 1 0x4ac00486cb01ea000c220800b125a038434b800e801700dc0048699000e04ac36580f5010e0014005856d00a5002601b800702560014abd813d01c2) (ReplayFast.packedGroup 0 0x2f006e000401b8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37607 : (runProg 6 (evenMask 217) (s37607,get4 s37607 0) p37607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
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
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h88 h91 h95 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7678 u88 88),(R u1 Z3 1)⟩,⟨(R Z773 u95 95),(R (R Z4920 u14 14) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u107 Z1815 107),(R Z6106 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6796,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z164,Z3688,Z164,Z164⟩,⟨Z1003,(R (R Z5123 u14 14) u78 78),Z1003,Z1003⟩,⟨(R Z1995 u104 104),(R Z6282 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R Z2757 u22 22),(R (R Z7060 u16 16) u95 95),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,⟨(R u91 Z1293 91),(R Z5381 u84 84),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2216 43),Z6440,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z7321 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z509,Z4532,Z509,Z509⟩,⟨(R u30 Z1467 30),Z5957,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2328 109),Z6640,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3238,Z7434,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7743 u95 95),(R u65 Z28 65)⟩,⟨(R Z826 u78 78),Z5011,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1862,Z6152,Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R Z6833 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u87 Z1071 87),(R (R Z5156 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2050,Z6322,Z2050,Z2050⟩,⟨Z2793,(R (R Z7176 u16 16) u88 88),Z2793,Z2793⟩⟩,⟨⟨Z363,(R (R (R Z4127 u14 14) u78 78) u84 84),Z363,Z363⟩,⟨(R u30 Z1324 30),(R Z5437 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2234 107),(R Z6480 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z2963 62),(R (R Z7345 u16 16) u95 95),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z568,Z4745,Z568,Z568⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5992,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6677,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7507 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R (R Z7802 u64 64) u95 95),(R u65 Z63 65)⟩,⟨(R Z906 u22 22),(R (R Z5067 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1892 45),(R Z6204 u95 95),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,(R Z6871 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5178 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2066,(R Z6354 u88 88),Z2066,Z2066⟩,⟨(R u87 Z2822 87),(R Z7251 u104 104),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4164 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1356 u94 94),Z5639,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6538 u95 95),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7371 u16 16) u95 95) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z607,Z4783,Z607,Z607⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),Z6032,(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,⟨(R Z2486 u104 104),(R Z6715 u16 16),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3372,(R (R Z7611 u64 64) u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7837 u104 104),(R u65 Z116 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R (R Z5091 u14 14) u22 22) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1966,(R Z6244 u16 16),Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z6930 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3860,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5342 u84 84),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2176,(R Z6402 u88 88),Z2176,Z2176⟩,⟨Z2856,(R Z7304 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z475,Z4224,Z475,Z475⟩,⟨Z1413,Z5764,Z1413,Z1413⟩,⟨(R u45 Z2311 45),(R Z6602 u95 95),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),(R Z7392 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4861,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,(R Z6072 u95 95),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z6769 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3418,(R (R Z7651 u64 64) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7682 u88 88),(R u1 Z9 1)⟩,⟨Z808,(R Z4939 u84 84),Z808,Z808⟩,⟨(R u107 Z1828 107),Z6114,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6808,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z174,Z3712,Z174,Z174⟩,⟨Z1007,(R (R Z5140 u14 14) u78 78),Z1007,Z1007⟩,⟨Z2017,(R (R Z6289 u16 16) u64 64),Z2017,Z2017⟩,⟨Z2773,(R Z7108 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z3980 u14 14) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1307,(R Z5385 u84 84),Z1307,Z1307⟩,⟨(R u43 Z2221 43),(R Z6452 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4552,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1473 30),(R Z5968 u16 16),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6654 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3260 u95 95),Z7448,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7756 u104 104),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5017,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,Z6160,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1082 87),(R (R Z5160 u14 14) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2054,Z6330,Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R Z7186 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z372,(R (R Z4137 u14 14) u78 78),Z372,Z372⟩,⟨Z1335,(R Z5484 u22 22),Z1335,Z1335⟩,⟨(R u107 Z2238 107),(R Z6488 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7349 u16 16),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4755 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1582,(R Z6006 u104 104),Z1582,Z1582⟩,⟨Z2435,Z6690,Z2435,Z2435⟩,⟨Z3321,Z7526,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R (R (R Z7807 u64 64) u95 95) u104 104),(R u65 Z67 65)⟩,⟨Z928,(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),Z928,Z928⟩,⟨(R u109 Z1930 109),Z6214,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R Z6880 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3823,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1193 87),(R (R Z5186 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2074,Z6364,Z2074,Z2074⟩,⟨(R u87 Z2832 87),(R Z7286 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4168 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1389 91),Z5719,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2272 107),(R Z6545 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u60 Z3067 60),(R (R Z7375 u16 16) u95 95),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z611,(R Z4792 u84 84),Z611,Z611⟩,⟨(R (R Z1677 u88 88) u94 94),Z6044,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u49 Z2495 49),(R Z6732 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3378,(R (R Z7622 u64 64) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7843,(R u65 Z126 65)⟩,⟨Z991,(R (R (R Z5095 u14 14) u22 22) u78 78),Z991,Z991⟩,⟨Z1975,(R Z6252 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R Z6976 u88 88) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z3864,Z309,Z309⟩,⟨Z1254,(R Z5364 u84 84),Z1254,Z1254⟩,⟨Z2197,Z6412,Z2197,Z2197⟩,⟨(R Z2865 u64 64),(R (R Z7308 u16 16) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4274 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u60 Z1429 60),Z5775,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R Z6610 u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),(R (R Z7396 u16 16) u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4904 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1772,(R Z6080 u104 104),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6774 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R (R Z7665 u88 88) u95 95),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7687 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z812,(R Z4947 u84 84),Z812,Z812⟩,⟨Z1847,(R Z6124 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z6819 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3722,Z182,Z182⟩,⟨Z1014,(R (R Z5144 u14 14) u78 78),Z1014,Z1014⟩,⟨Z2022,Z6298,Z2022,Z2022⟩,⟨(R Z2782 u126 126),(R (R Z7151 u64 64) u95 95),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4088,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1313 30),(R Z5397 u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2225 43),(R (R Z6464 u88 88) u95 95),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4592,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5976,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2356 109),(R Z6660 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3298,(R (R Z7478 u64 64) u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7761,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,Z6178,Z1883,Z1883⟩,⟨(R u113 Z2616 113),(R Z6847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,(R (R Z5166 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2058,Z6338,Z2058,Z2058⟩,⟨(R Z2813 u23 23),Z7197,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4148 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1342,Z5611,Z1342,Z1342⟩,⟨(R u43 Z2243 43),(R Z6502 u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7354 u16 16) u95 95),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z593,(R (R Z4760 u14 14) u78 78),Z593,Z593⟩,⟨Z1625,Z6014,Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6698 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3326,Z7557,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R (R Z7822 u64 64) u104 104),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1949,Z6222,Z1949,Z1949⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6895 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z277,Z3828,Z277,Z277⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R Z5200 u84 84),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6382,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R (R Z7295 u16 16) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4172 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1400 91),Z5731,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2299 45),Z6552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7383 u16 16) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z615,(R Z4798 u84 84),Z615,Z615⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6052,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6748 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3390,(R (R Z7637 u88 88) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z139,Z3674,(R Z7848 u64 64),Z139⟩,⟨Z995,(R (R (R Z5101 u14 14) u22 22) u78 78),Z995,Z995⟩,⟨Z1987,(R (R Z6262 u16 16) u95 95),Z1987,Z1987⟩,⟨(R u113 Z2726 113),(R Z7022 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3874,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1279,(R Z5369 u84 84),Z1279,Z1279⟩,⟨Z2203,Z6424,Z2203,Z2203⟩,⟨Z2871,(R Z7313 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z495,Z4436,Z495,Z495⟩,⟨(R u60 Z1433 60),Z5797,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2320 109),(R Z6620 u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7405 u104 104),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4910 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1779,Z6088,Z1779,Z1779⟩,⟨Z2522,(R (R Z6778 u16 16) u64 64),Z2522,Z2522⟩,⟨Z3460,(R Z7669 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,Z7723,(R u65 Z24 65)⟩,⟨Z822,Z4981,Z822,Z822⟩,⟨Z1856,(R Z6145 u104 104),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6825 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3738,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5150 u14 14) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z2044 u104 104),Z6310,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2787,(R Z7161 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z356,(R (R Z4123 u14 14) u78 78),Z356,Z356⟩,⟨(R u30 Z1319 30),(R Z5404 u84 84),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2229 107),(R (R Z6470 u88 88) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7340 u16 16) u88 88),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4628,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1518 u95 95),(R Z5984 u88 88),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6669 u64 64) u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7484,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R Z7765 u64 64),(R u1 Z43 1)⟩,⟨Z883,(R (R Z5063 u14 14) u78 78),Z883,Z883⟩,⟨Z1887,(R Z6188 u88 88),Z1887,Z1887⟩,⟨(R u60 Z2637 60),(R (R Z6862 u64 64) u95 95),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5172 u14 14) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2062,(R Z6346 u64 64),Z2062,Z2062⟩,⟨Z2818,(R Z7234 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z384,(R (R Z4152 u14 14) u78 78),Z384,Z384⟩,⟨Z1349,Z5626,Z1349,Z1349⟩,⟨(R u43 Z2247 43),Z6518,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7359 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z599,(R (R Z4764 u14 14) u78 78),Z599,Z599⟩,⟨(R u30 Z1636 30),Z6022,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2482 u104 104),(R Z6708 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3339,(R Z7576 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z7833 u104 104),(R u1 Z91 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5083 u14 14) u78 78) u84 84),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1959,(R Z6236 u16 16),Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R Z6921 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨Z1220,Z5241,Z1220,Z1220⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6390,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z7300 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z455,(R (R Z4188 u14 14) u78 78),Z455,Z455⟩,⟨(R (R u91 Z1409 91) u95 95),Z5756,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u45 Z2307 45),Z6562,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R (R Z7387 u16 16) u64 64) u104 104),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4853,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1749,Z6060,Z1749,Z1749⟩,⟨(R u113 Z2510 113),(R Z6765 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z7647 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨Z999,(R (R Z5119 u14 14) u78 78),Z999,Z999⟩,⟨(R Z1991 u104 104),(R Z6274 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u62 Z2742 62),(R Z7054 u16 16),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨Z1286,(R Z5375 u84 84),Z1286,Z1286⟩,⟨(R u43 Z2210 43),Z6432,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7317 u16 16),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z505,Z4454,Z505,Z505⟩,⟨(R u91 Z1445 91),Z5843,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2324 109),(R (R Z6628 u64 64) u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),(R (R Z7428 u88 88) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z751,(R (R Z4914 u14 14) u78 78),Z751,Z751⟩,⟨Z1784,Z6096,Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6787 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R (R Z7674 u88 88) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7679 u88 88),(R u1 Z4 1)⟩,⟨(R Z774 u95 95),(R Z4921 u84 84),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1818 107),(R Z6108 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6800 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z166,Z3694,Z166,Z166⟩,⟨Z1004,(R (R Z5126 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1996,(R Z6284 u16 16),Z1996,Z1996⟩,⟨Z2764,(R (R Z7062 u16 16) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z336 87),Z3885,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1296 91),(R Z5382 u84 84),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2217 43),Z6442,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2908 49),(R Z7322 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4536,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1468 30),Z5962,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2329,Z6646,Z2329,Z2329⟩,⟨Z3239,Z7442,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7748 u104 104),(R u65 Z29 65)⟩,⟨(R Z827 u78 78),Z5012,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1863,Z6154,Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z6840 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),(R (R Z5157 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2051,Z6324,Z2051,Z2051⟩,⟨Z2795,(R Z7178 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z365,(R (R (R Z4128 u14 14) u78 78) u84 84),Z365,Z365⟩,⟨(R u30 Z1325 30),(R Z5456 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2235 107),(R Z6482 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z2965 62),(R Z7346 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z579,(R (R Z4751 u14 14) u78 78),Z579,Z579⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),(R Z5998 u95 95),(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6678,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,(R Z7510 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,(R (R Z7803 u95 95) u104 104),(R u65 Z64 65)⟩,⟨(R Z908 u22 22),(R (R Z5068 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 Z1918 109),Z6206,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2648 60),(R Z6872 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3817,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1186 87),(R (R Z5179 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2067,(R Z6356 u88 88),Z2067,Z2067⟩,⟨(R u87 Z2823 87),Z7255,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4165 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1358 u94 94),Z5642,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6540 u95 95),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7372 u16 16) u95 95),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z608,(R Z4788 u84 84),Z608,Z608⟩,⟨(R (R Z1674 u94 94) u95 95),Z6034,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u49 Z2490 49),(R Z6719 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3373,(R Z7612 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R (R Z7839 u64 64) u104 104),(R u65 Z117 65)⟩,⟨(R u87 Z981 87),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1967,(R (R Z6246 u16 16) u88 88),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3861,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5344 u84 84),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2177,(R Z6404 u88 88),Z2177,Z2177⟩,⟨Z2859,(R Z7305 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z480 u14 14),Z4232,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1425,Z5767,Z1425,Z1425⟩,⟨(R u45 Z2312 45),(R Z6604 u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),(R Z7393 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4863,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,Z6074,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z6771 u16 16) u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3420,(R (R (R Z7661 u88 88) u95 95) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7683 u88 88),(R u1 Z12 1)⟩,⟨Z809,(R Z4941 u84 84),Z809,Z809⟩,⟨Z1833,Z6116,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3713,Z176,Z176⟩,⟨Z1008,(R (R Z5141 u14 14) u78 78),Z1008,Z1008⟩,⟨Z2018,(R (R Z6292 u16 16) u64 64),Z2018,Z2018⟩,⟨Z2776,(R (R Z7112 u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z343 87),Z4020,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1308 30),(R Z5390 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2222 43),(R Z6453 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4568,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1475 30),Z5970,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2334 45),(R Z6655 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3261 u95 95),Z7451,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R Z7757 u104 104),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5020,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,Z6162,Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z6844,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3764,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1083 87),(R (R Z5161 u14 14) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2055,Z6332,Z2055,Z2055⟩,⟨(R Z2810 u23 23),Z7191,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4138 u14 14) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1336,(R Z5487 u22 22),Z1336,Z1336⟩,⟨(R u107 Z2239 107),(R (R Z6490 u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7350 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4757 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1588,(R Z6008 u104 104),Z1588,Z1588⟩,⟨(R Z2456 u64 64),Z6692,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3322,(R Z7551 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R (R Z7811 u64 64) u95 95),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1931 109),Z6216,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u124 124),(R Z6883 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3825,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R Z5189 u14 14) u78 78),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2075,Z6374,Z2075,Z2075⟩,⟨(R u87 Z2833 87),(R Z7291 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4169 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1390 91),Z5721,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2273 107),(R Z6546 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7376 u16 16) u64 64) u95 95),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z612,(R Z4793 u84 84),Z612,Z612⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6046,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6736 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3380,(R Z7626 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,Z7844,(R u65 Z127 65)⟩,⟨Z992,(R (R (R Z5096 u14 14) u22 22) u78 78),Z992,Z992⟩,⟨Z1976,(R Z6253 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6977 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,⟨(R Z1275 u27 27),(R Z5365 u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2200,(R Z6418 u95 95),Z2200,Z2200⟩,⟨(R Z2866 u64 64),(R Z7309 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4312 u84 84),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1430,Z5779,Z1430,Z1430⟩,⟨(R u109 Z2316 109),(R Z6612 u95 95),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R (R Z7397 u16 16) u64 64),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨Z724,(R (R (R Z4905 u14 14) u78 78) u84 84),Z724,Z724⟩,⟨Z1774,Z6082,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z6775 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3436,(R (R (R Z7666 u64 64) u88 88) u95 95),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,Z7695,(R u65 Z21 65)⟩,⟨Z813,(R Z4951 u84 84),Z813,Z813⟩,⟨Z1849,Z6130,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6822 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨Z1015,(R (R Z5147 u14 14) u78 78),Z1015,Z1015⟩,⟨Z2035,Z6300,Z2035,Z2035⟩,⟨(R Z2784 u126 126),(R Z7152 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z348,Z4092,Z348,Z348⟩,⟨(R u30 Z1314 30),(R Z5398 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2226 107),(R Z6466 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4596,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5978,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2357 109),(R Z6662 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3299,Z7479,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R Z7762 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1884 u104 104),Z6182,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2617 113),(R Z6856 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5167 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2059,Z6340,Z2059,Z2059⟩,⟨Z2815,Z7200,Z2815,Z2815⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4149 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1343,Z5617,Z1343,Z1343⟩,⟨(R u43 Z2244 43),(R Z6504 u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R (R Z7356 u16 16) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z594,(R (R Z4761 u14 14) u78 78),Z594,Z594⟩,⟨(R u30 Z1626 30),Z6016,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6700 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3327,(R Z7560 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3619,(R Z7826 u64 64),Z87⟩,⟨Z934,(R (R (R Z5080 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨Z1950,Z6226,Z1950,Z1950⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6900 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z283,Z3829,Z283,Z283⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R Z5201 u84 84),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6384,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,(R Z7296 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4176 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1401 91),Z5732,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2300 45),Z6553,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7384 u16 16) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z616,Z4832,Z616,Z616⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6754,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R Z7641 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z7851 u64 64),Z141⟩,⟨Z996,(R (R Z5116 u14 14) u78 78),Z996,Z996⟩,⟨Z1988,(R (R Z6264 u16 16) u95 95),Z1988,Z1988⟩,⟨Z2731,(R (R Z7026 u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z324 u23 23),Z3875,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u91 Z1281 91),(R Z5372 u84 84),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2204,(R Z6426 u104 104),Z2204,Z2204⟩,⟨Z2877,(R (R Z7314 u16 16) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z499,Z4438,Z499,Z499⟩,⟨(R Z1434 u27 27),Z5818,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2321 109),(R Z6622 u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,Z7406,Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4911 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,Z6090,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6779,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,(R Z7671 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7726 u64 64),(R u65 Z25 65)⟩,⟨Z823,Z4985,Z823,Z823⟩,⟨Z1858,(R Z6146 u104 104),Z1858,Z1858⟩,⟨(R u49 Z2577 49),(R Z6827 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3739,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5151 u14 14) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2046 u104 104),Z6312,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2789,(R (R Z7162 u64 64) u104 104),Z2789,Z2789⟩⟩,⟨⟨Z357,(R (R Z4124 u14 14) u78 78),Z357,Z357⟩,⟨(R u30 Z1320 30),(R Z5408 u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2230 107),(R (R Z6472 u88 88) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7341 u16 16) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4733 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u30 Z1520 30),Z5986,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6670 u64 64) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7488 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R Z7768 u64 64),(R u1 Z44 1)⟩,⟨Z898,(R (R Z5064 u14 14) u78 78),Z898,Z898⟩,⟨(R Z1888 u104 104),Z6190,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u60 Z2643 60),(R Z6863 u104 104),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1144 u88 88),(R (R Z5173 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2063,(R Z6348 u64 64),Z2063,Z2063⟩,⟨Z2819,Z7238,Z2819,Z2819⟩⟩,⟨⟨Z390,(R (R Z4153 u14 14) u78 78),Z390,Z390⟩,⟨Z1353,Z5628,Z1353,Z1353⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6522,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u43 Z3016 43),(R Z7360 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z602,(R (R Z4767 u14 14) u78 78),Z602,Z602⟩,⟨(R (R Z1650 u16 16) u64 64),Z6024,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2483 u104 104),(R Z6710 u64 64),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3352,(R Z7587 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R Z7834 u104 104),(R u1 Z100 1)⟩,⟨(R Z959 u23 23),(R (R (R Z5084 u14 14) u78 78) u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R Z6238 u16 16),Z1962,Z1962⟩,⟨(R u49 Z2687 49),(R Z6922 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨Z1221,Z5259,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6392,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,(R (R Z7301 u16 16) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z459,(R Z4192 u84 84),Z459,Z459⟩,⟨(R u91 Z1410 91),Z5757,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2308 45),Z6564,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7388 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u45 Z633 45),Z4855,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1754,Z6062,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z6766 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3412,(R Z7648 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨Z1000,(R (R Z5120 u14 14) u78 78),Z1000,Z1000⟩,⟨(R Z1992 u104 104),(R Z6276 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2745 62),(R (R Z7056 u16 16) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u87 Z332 87),Z3881,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1287,(R Z5376 u84 84),Z1287,Z1287⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7318 u16 16),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u78 78),Z4456,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1451,Z5903,Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z6630 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),(R Z7429 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z752,(R (R Z4915 u14 14) u78 78),Z752,Z752⟩,⟨(R u43 Z1789 43),(R Z6098 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6788,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R (R Z7675 u88 88) u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7680 u88 88),(R u1 Z5 1)⟩,⟨(R Z775 u95 95),Z4927,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1819 107),Z6110,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6801,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z167,Z3707,Z167,Z167⟩,⟨Z1005,(R (R Z5138 u14 14) u78 78),Z1005,Z1005⟩,⟨Z2006,(R Z6286 u16 16),Z2006,Z2006⟩,⟨Z2770,(R Z7063 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z340 87),Z3886,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1299,(R Z5383 u84 84),Z1299,Z1299⟩,⟨(R u43 Z2218 43),Z6444,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2916,(R (R Z7324 u16 16) u95 95),Z2916,Z2916⟩⟩,⟨⟨(R Z511 u78 78),Z4537,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1469 30),Z5964,(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u45 Z2330 45),Z6648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,(R Z7443 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7754 u104 104),(R u65 Z30 65)⟩,⟨Z828,Z5013,Z828,Z828⟩,⟨Z1866,Z6156,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3761,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1076,(R (R Z5158 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2052,(R Z6326 u104 104),Z2052,Z2052⟩,⟨Z2801,(R (R Z7180 u16 16) u95 95),Z2801,Z2801⟩⟩,⟨⟨Z366,(R (R (R Z4130 u14 14) u22 22) u78 78),Z366,Z366⟩,⟨(R u30 Z1326 30),(R Z5477 u22 22),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2236 107),(R Z6484 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2982,(R (R Z7347 u16 16) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1575,(R Z6000 u95 95),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6682,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3318,(R (R Z7511 u64 64) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R (R Z7804 u95 95) u104 104),(R u65 Z65 65)⟩,⟨Z926,(R (R Z5069 u14 14) u78 78),Z926,Z926⟩,⟨(R u109 Z1924 109),Z6208,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,(R (R Z6873 u64 64) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z269 u14 14),Z3818,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1187 87),(R (R Z5182 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2068,Z6358,Z2068,Z2068⟩,⟨(R u87 Z2828 87),(R (R Z7282 u64 64) u104 104),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4166 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1359 u94 94),Z5709,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2269 107),Z6542,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7373 u16 16) u95 95),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z609,(R Z4789 u84 84),Z609,Z609⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),Z6036,(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,⟨(R u49 Z2491 49),Z6721,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3375,Z7613,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R (R Z7841 u64 64) u104 104),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1968,(R (R Z6248 u16 16) u88 88),Z1968,Z1968⟩,⟨(R u113 Z2713 113),(R Z6945 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3862,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1226 u23 23),(R Z5347 u84 84),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2178,Z6406,Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4270 u84 84),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u60 Z1426 60),Z5769,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R (R Z6606 u95 95) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),(R (R Z7394 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4864,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1770,Z6076,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z6772 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R (R Z7662 u88 88) u95 95),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R Z7684 u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z810,(R Z4942 u84 84),Z810,Z810⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z6812 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨Z1009,(R (R Z5142 u14 14) u78 78),Z1009,Z1009⟩,⟨Z2020,Z6294,Z2020,Z2020⟩,⟨Z2779,(R (R Z7117 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,⟨Z1309,(R Z5392 u84 84),Z1309,Z1309⟩,⟨(R u43 Z2223 43),(R Z6454 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2930 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4572,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,Z5972,Z1477,Z1477⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6657 u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3262 u95 95),(R Z7452 u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R (R Z7758 u64 64) u104 104),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z5023,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,(R Z6170 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2613 113),Z6845,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,(R (R Z5164 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2056,Z6334,Z2056,Z2056⟩,⟨(R Z2811 u23 23),Z7192,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4140 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1337,(R Z5494 u22 22),Z1337,Z1337⟩,⟨(R u107 Z2240 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7351 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4758 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),Z6010,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R Z2457 u16 16),Z6694,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3324,(R Z7552 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7818 u104 104),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1939,Z6218,Z1939,Z1939⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6885 u16 16),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3826,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R Z5197 u84 84),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2102,(R Z6378 u104 104),Z2102,Z2102⟩,⟨Z2834,(R Z7292 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4170 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1394 91),Z5724,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2275 107),(R Z6548 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7381 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z613,(R Z4794 u84 84),Z613,Z613⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6048,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),Z6738,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,(R Z7633 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R Z7845 u64 64),(R u65 Z128 65)⟩,⟨Z993,(R (R (R Z5097 u14 14) u22 22) u78 78),Z993,Z993⟩,⟨Z1979,(R Z6254 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨(R Z1276 u27 27),(R Z5366 u84 84),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2201,(R Z6420 u95 95),Z2201,Z2201⟩,⟨Z2867,(R Z7310 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z488,(R Z4320 u22 22),Z488,Z488⟩,⟨(R u60 Z1431 60),Z5789,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),(R Z6616 u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7399 u88 88),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z736,(R (R (R Z4906 u14 14) u22 22) u78 78),Z736,Z736⟩,⟨Z1775,Z6084,Z1775,Z1775⟩,⟨(R u113 Z2520 113),(R Z6776 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3437,(R (R Z7667 u88 88) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R (R Z7711 u64 64) u95 95),(R u65 Z22 65)⟩,⟨Z820,(R Z4960 u22 22),Z820,Z820⟩,⟨Z1850,Z6132,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z6823 u88 88) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3735,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1042,(R (R Z5148 u14 14) u78 78),Z1042,Z1042⟩,⟨Z2041,(R Z6304 u88 88),Z2041,Z2041⟩,⟨(R Z2785 u126 126),(R Z7158 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1317,(R Z5399 u84 84),Z1317,Z1317⟩,⟨(R u107 Z2227 107),(R Z6468 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R (R Z7338 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5980,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2360 109),(R Z6664 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3300,Z7481,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z7763,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5060 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1885 u104 104),Z6184,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2626,(R (R Z6857 u95 95) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z5168 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2060,Z6342,Z2060,Z2060⟩,⟨Z2816,(R Z7201 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z380,(R (R Z4150 u14 14) u78 78),Z380,Z380⟩,⟨Z1347,Z5619,Z1347,Z1347⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6508,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7357 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z596,(R (R Z4762 u14 14) u78 78),Z596,Z596⟩,⟨(R u30 Z1627 30),Z6018,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2477,Z6702,Z2477,Z2477⟩,⟨Z3328,(R Z7567 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7831 u64 64),Z88⟩,⟨Z936,(R (R (R Z5081 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨Z1955,Z6228,Z1955,Z1955⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6918 u16 16),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1218,(R Z5207 u84 84),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6386,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,(R Z7297 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4186 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u91 Z1407 91) u95 95),Z5734,(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u45 Z2301 45),Z6554,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R (R Z7385 u16 16) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z617,Z4850,Z617,Z617⟩,⟨Z1731,(R Z6056 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z6758 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3394,(R (R Z7644 u88 88) u95 95),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z149,Z3677,(R Z7852 u64 64),Z149⟩,⟨Z997,(R (R Z5117 u14 14) u78 78),Z997,Z997⟩,⟨Z1989,(R (R Z6270 u16 16) u104 104),Z1989,Z1989⟩,⟨Z2734,(R Z7030 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z328,Z3876,Z328,Z328⟩,⟨(R u91 Z1283 91),(R Z5373 u84 84),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2205,(R Z6428 u104 104),Z2205,Z2205⟩,⟨(R Z2887 u104 104),(R Z7315 u16 16),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z500,Z4440,Z500,Z500⟩,⟨(R u91 Z1440 91),Z5838,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2322 109),(R Z6624 u95 95),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3229,(R Z7410 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4912 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,Z6092,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z6781 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,(R (R Z7672 u64 64) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7728,(R u65 Z26 65)⟩,⟨(R Z824 u78 78),Z4986,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1859,(R Z6148 u104 104),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3756,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1068 u23 23),(R (R Z5152 u14 14) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2047 u104 104),(R Z6318 u95 95),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2790,(R Z7166 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z359,(R (R (R Z4125 u14 14) u78 78) u84 84),Z359,Z359⟩,⟨Z1321,(R Z5411 u84 84),Z1321,Z1321⟩,⟨(R u107 Z2232 107),(R Z6476 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4735 u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5989,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6674,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7502 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R (R Z7797 u95 95) u104 104),(R u1 Z45 1)⟩,⟨(R Z904 u22 22),(R (R Z5065 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1889 u104 104),Z6194,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u60 Z2645 60),(R Z6869 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5174 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2064,Z6350,Z2064,Z2064⟩,⟨(R u87 Z2820 87),Z7246,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4156 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1354 u94 94),Z5632,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2249 43),Z6526,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),(R (R Z7361 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z603,(R Z4768 u84 84),Z603,Z603⟩,⟨Z1670,(R Z6026 u64 64),Z1670,Z1670⟩,⟨Z2484,(R Z6712 u64 64),Z2484,Z2484⟩,⟨Z3353,Z7592,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R Z7835 u104 104),(R u1 Z101 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R (R Z5087 u14 14) u78 78) u84 84),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1964,(R Z6240 u16 16),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R (R Z6926 u16 16) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3858,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5269,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2155,Z6394,Z2155,Z2155⟩,⟨Z2852,(R Z7302 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z463,Z4214,Z463,Z463⟩,⟨(R (R u91 Z1411 91) u95 95),Z5761,(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u45 Z2309 45),(R Z6566 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),(R Z7390 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4859,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,Z6064,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3415,(R Z7649 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨Z1001,(R (R Z5121 u14 14) u78 78),Z1001,Z1001⟩,⟨(R Z1993 u104 104),(R Z6278 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u62 Z2748 62),(R Z7057 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨Z1290,(R Z5377 u84 84),Z1290,Z1290⟩,⟨(R u43 Z2213 43),Z6436,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7319 u16 16) u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u78 78),Z4516,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5954,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6634,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3236 u64 64),(R Z7432 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4916 u14 14) u78 78),Z755,Z755⟩,⟨(R u43 Z1802 43),(R Z6100 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R Z6792 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R (R Z7676 u88 88) u104 104),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R (R Z7681 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R Z776 u95 95),Z4936,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1827 107),Z6112,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z6805 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z172,Z3708,Z172,Z172⟩,⟨Z1006,(R (R Z5139 u14 14) u78 78),Z1006,Z1006⟩,⟨Z2008,(R Z6288 u16 16),Z2008,Z2008⟩,⟨Z2772,(R Z7094 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z341,(R (R Z3978 u14 14) u78 78),Z341,Z341⟩,⟨Z1305,(R Z5384 u84 84),Z1305,Z1305⟩,⟨(R u43 Z2219 43),(R Z6450 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u113 Z2921 113),(R Z7327 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4539,Z512,Z512⟩,⟨(R u30 Z1471 30),(R Z5966 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2331 45),(R Z6653 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R Z7447 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z7755 u104 104),(R u65 Z31 65)⟩,⟨(R Z829 u78 78),Z5015,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1867,Z6158,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z6842 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R (R Z5159 u14 14) u78 78),Z1077,Z1077⟩,⟨Z2053,(R Z6328 u104 104),Z2053,Z2053⟩,⟨Z2804,(R Z7183 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z369,(R (R (R Z4132 u14 14) u22 22) u78 78),Z369,Z369⟩,⟨Z1327,(R Z5482 u22 22),Z1327,Z1327⟩,⟨(R u107 Z2237 107),(R Z6486 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2992,(R Z7348 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4753 u14 14) u22 22) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1576,Z6002,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6684,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3319,(R Z7525 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R (R Z7806 u95 95) u104 104),(R u65 Z66 65)⟩,⟨Z927,(R (R Z5072 u14 14) u78 78),Z927,Z927⟩,⟨(R u109 Z1925 109),(R Z6210 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2660,(R Z6877 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z270 u22 22),Z3821,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1190 87),(R (R Z5183 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2069,Z6362,Z2069,Z2069⟩,⟨(R u87 Z2831 87),Z7285,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z406,(R (R Z4167 u14 14) u78 78),Z406,Z406⟩,⟨(R u91 Z1388 91),Z5711,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2270 107),Z6544,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u60 Z3061 60),(R (R Z7374 u16 16) u95 95),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z610,(R Z4791 u84 84),Z610,Z610⟩,⟨(R (R Z1676 u88 88) u95 95),(R Z6040 u16 16),(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,⟨(R u49 Z2492 49),(R Z6725 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3376,(R Z7618 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R (R Z7842 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z990,(R (R (R Z5094 u14 14) u22 22) u78 78),Z990,Z990⟩,⟨Z1969,(R Z6250 u16 16),Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z6958 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R Z1227 u22 22),(R Z5363 u84 84),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2195,Z6410,Z2195,Z2195⟩,⟨(R Z2864 u64 64),(R Z7307 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z483,(R Z4272 u84 84),Z483,Z483⟩,⟨(R u60 Z1428 60),Z5770,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),(R (R Z6608 u95 95) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z7395 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4870,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1771,(R Z6078 u104 104),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,(R (R Z7663 u88 88) u95 95),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R Z7686 u64 64) u88 88),(R u65 Z19 65)⟩,⟨Z811,(R Z4946 u84 84),Z811,Z811⟩,⟨Z1840,Z6120,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6813,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z1013,(R (R Z5143 u14 14) u78 78),Z1013,Z1013⟩,⟨Z2021,Z6296,Z2021,Z2021⟩,⟨(R Z2781 u126 126),Z7135,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4052 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1312 30),(R Z5396 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2224 43),(R Z6456 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7335 u16 16) u88 88) u95 95),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4588,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5974,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6658 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3263 u95 95),(R Z7474 u104 104),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,Z7759,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5042,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z6174,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6846,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z5165 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2057,Z6336,Z2057,Z2057⟩,⟨(R Z2812 u23 23),(R Z7196 u104 104),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4146 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1341,Z5600,Z1341,Z1341⟩,⟨(R u107 Z2241 107),Z6494,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u124 124),(R (R Z7352 u16 16) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z592,(R (R Z4759 u14 14) u78 78),Z592,Z592⟩,⟨(R (R Z1594 u23 23) u27 27),Z6012,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6696,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7556 u64 64) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z7821 u104 104),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1943,Z6220,Z1943,Z1943⟩,⟨(R Z2677 u84 84),(R Z6889 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z276,Z3827,Z276,Z276⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5198 u84 84),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6380 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7293 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4171 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1395 91),Z5726,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2277 107),Z6550,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7382 u16 16) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z614,(R Z4795 u84 84),Z614,Z614⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6050,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6742 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3388,(R (R Z7635 u88 88) u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7847 u64 64),(R u65 Z130 65)⟩,⟨Z994,(R (R (R Z5098 u14 14) u22 22) u78 78),Z994,Z994⟩,⟨Z1986,(R Z6256 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2725 113),(R (R Z7015 u64 64) u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3873,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1278 u27 27),(R Z5368 u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2202,Z6422,Z2202,Z2202⟩,⟨Z2868,(R (R Z7312 u16 16) u95 95),Z2868,Z2868⟩⟩,⟨⟨Z489,Z4434,Z489,Z489⟩,⟨(R u60 Z1432 60),Z5791,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),(R Z6618 u95 95),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 (R u30 Z3177 30) 62),Z7401,(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4908 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1778,Z6086,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6777 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3439,(R Z7668 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R (R Z7722 u64 64) u104 104),(R u65 Z23 65)⟩,⟨Z821,(R Z4961 u22 22),Z821,Z821⟩,⟨Z1853,(R Z6140 u95 95),Z1853,Z1853⟩,⟨Z2575,(R Z6824 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5149 u14 14) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z2043 u104 104),Z6306,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2786 u126 126),(R Z7159 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z354,(R (R Z4121 u14 14) u78 78),Z354,Z354⟩,⟨(R u30 Z1318 30),(R Z5402 u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2228 107),(R (R Z6469 u88 88) u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7339 u16 16) u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4624,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1517 u94 94),(R Z5982 u88 88),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2382,(R Z6666 u104 104),Z2382,Z2382⟩,⟨Z3310,(R Z7482 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,Z7764,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5062 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1886 u104 104),(R Z6186 u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2628,(R Z6858 u95 95),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5171 u14 14) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2061,Z6344,Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R (R Z7232 u88 88) u104 104),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z381,(R (R Z4151 u14 14) u78 78),Z381,Z381⟩,⟨Z1348,Z5625,Z1348,Z1348⟩,⟨(R u43 Z2246 43),Z6514,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7358 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z597,(R (R Z4763 u14 14) u78 78),Z597,Z597⟩,⟨Z1630,Z6020,Z1630,Z1630⟩,⟨Z2480,(R Z6706 u64 64),Z2480,Z2480⟩,⟨Z3337,(R Z7568 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z7832 u64 64),(R u1 Z89 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z5082 u14 14) u78 78) u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1956,(R Z6230 u64 64),Z1956,Z1956⟩,⟨Z2681,(R (R Z6920 u16 16) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z286,Z3831,Z286,Z286⟩,⟨Z1219,(R Z5214 u22 22),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6388,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R (R Z7299 u16 16) u95 95),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4187 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u91 Z1408 91) u95 95),Z5739,(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u45 Z2306 45),Z6558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7386 u16 16) u104 104),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z618,Z4852,Z618,Z618⟩,⟨Z1742,Z6058,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z6764 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R (R Z7646 u88 88) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z998,(R (R Z5118 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1990 u104 104),(R (R Z6272 u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u62 Z2736 62),(R Z7053 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u87 Z329 87),Z3878,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1284 91),(R Z5374 u84 84),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2206,Z6430,Z2206,Z2206⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7316 u16 16),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z501,Z4445,Z501,Z501⟩,⟨(R u91 Z1442 91),Z5839,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2323 109),(R (R Z6626 u64 64) u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R Z7424 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4913 u14 14) u78 78),Z750,Z750⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6783,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,(R (R Z7673 u88 88) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R (R Z7742 u95 95) u104 104),(R u65 Z27 65)⟩,⟨(R Z825 u78 78),Z5002,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1861,Z6150,Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6829,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3758,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1070 87),(R (R Z5153 u14 14) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2048,(R Z6320 u95 95),Z2048,Z2048⟩,⟨Z2792,(R Z7174 u16 16),Z2792,Z2792⟩⟩,⟨⟨Z360,(R (R (R Z4126 u14 14) u78 78) u84 84),Z360,Z360⟩,⟨Z1322,(R Z5432 u22 22),Z1322,Z1322⟩,⟨(R u107 Z2233 107),(R Z6478 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 Z2962 60),(R Z7343 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z565,Z4741,Z565,Z565⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5990,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6676,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3315 u124 124),(R (R Z7506 u88 88) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R Z7798 u95 95),(R u65 Z62 65)⟩,⟨(R Z905 u22 22),(R (R Z5066 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1890,(R Z6202 u95 95),Z1890,Z1890⟩,⟨(R u60 Z2646 60),(R Z6870 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z244,Z3814,Z244,Z244⟩,⟨(R Z1146 u94 94),(R (R Z5177 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2065,Z6352,Z2065,Z2065⟩,⟨Z2821,(R Z7247 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4160 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1355 u94 94),Z5638,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6532 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7370 u16 16) u95 95),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z605,Z4773,Z605,Z605⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),(R Z6028 u64 64),(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨(R Z2485 u104 104),Z6713,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3357,Z7595,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7836 u64 64) u104 104),(R u65 Z115 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1965,(R Z6242 u16 16),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z6927 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3859,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5321 u22 22) u84 84),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2175,(R Z6398 u64 64),Z2175,Z2175⟩,⟨Z2853,(R Z7303 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z474,Z4216,Z474,Z474⟩,⟨(R (R u91 Z1412 91) u95 95),Z5763,(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u45 Z2310 45),(R Z6568 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R (R Z7391 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4860,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R Z6070 u95 95),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z6768 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,(R Z7650 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z163,Z3686,Z163,Z163⟩,⟨Z1002,(R (R Z5122 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1994,(R Z6280 u16 16),Z1994,Z1994⟩,⟨(R u62 Z2751 62),(R Z7058 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u87 Z334 87),Z3883,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1292 91),(R Z5378 u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2214 43),Z6438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2893,(R (R Z7320 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z508 u78 78),Z4529,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1466,Z5956,Z1466,Z1466⟩,⟨(R u109 Z2327 109),Z6638,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3237,(R (R Z7433 u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z772,(R (R Z4917 u14 14) u78 78),Z772,Z772⟩,⟨Z1807,Z6102,Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R Z6794 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R (R (R Z7677 u64 64) u88 88) u104 104),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37607 ok37607)
