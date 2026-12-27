import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s42498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 130857722298476) (lf 57349)) (node (lf 7046766631) (lf 1144030866671910996) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9298059827641410191404) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 14161526846) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11342520455) (lf 3162467) (lf 11342520455) (lf 11342520455)) (node (lf 12819161231) (lf 927843783054671900) (lf 12819161231) (lf 12819161231)) (node (lf 14027448525) (lf 9298059835337991585850) (lf 14027448525) (lf 14027448525)) (node (lf 16175194319) (lf 6124958620587021942796) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722761) (lf 138551552344092) (lf 9597722761) (lf 9597722761)) (node (lf 171528109367348) (lf 7527082316872943042590) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810587) (lf 9298113888429124780108) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 882795697656070180) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399830) (lf 927848737702264884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 7527109343968265453608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1044951121959649300) (lf 1990887) (lf 1990887)) (node (lf 141304358904033) (lf 11140530214) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 774706000279355420) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323595) (lf 9372026947921477763116) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 2097247) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 167133284139052) (lf 954873077803057180) (lf 167133284139052) (lf 167133284139052)) (node (lf 16175079633) (lf 9372026955618059157562) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 882782497342423052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 918841536971112478) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078618) (lf 7600923336363444011038) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 9372081013107238862932) (lf 6241820749) (lf 6241820749)) (node (lf 16980599027) (lf 13154648132) (lf 16980599027) (lf 16980599027))) (node (node (lf 15101075617) (lf 1008908577555374138) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 8855337967672552390696) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 129757338665068) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 17181261866) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 900812289282998300) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132620) (lf 8855301945472603127860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 76974940848136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061900174174208146) (lf 1080980466318344220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098999269653364932) (lf 8265069192104676802624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587536) (lf 1071944681774759950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147925125) (lf 878300894658461736) (lf 12147925125) (lf 12147925125)) (node (lf 17114341567) (lf 8265069173412979130398) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 14161084424) (lf 1040479) (lf 1040479)) (node (lf 141304224768237) (lf 1062977066146562152) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 9298239969427482083368) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1044957720103157796) (lf 7449944167) (lf 7449944167)) (node (lf 3293455) (lf 16375513144) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 1080958476085461020) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 9298167918430513791028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 747672308692598792) (lf 1957999) (lf 1957999))) (node (node (lf 1215988393071165446) (lf 105564055535644) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702322573477) (lf 8264898036627138740254) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 8855355999663247949896) (lf 1827015) (lf 1827015)) (node (lf 13724936101521842143284) (lf 93468420816916) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2080595979) (lf 878304193461829676) (lf 2080595979) (lf 2080595979)) (node (lf 12953567392) (lf 7527046293573482151976) (lf 12953567392) (lf 12953567392)) (node (lf 1153045214564942032) (lf 950340894765252622) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884494345342271550) (lf 936838887815708708) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1384615) (lf 927853686511222860) (lf 1384615) (lf 1384615)) (node (lf 128107132035209) (lf 8264979109117012951084) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 1004417077522071594) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 134153170223166) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 17181868148) (lf 155659)) (node (lf 3825541157) (lf 1080987068958376032) (lf 3825541157) (lf 3825541157)) (node (lf 59928551710733) (lf 9298077842039919706156) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 14161674320) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342520453) (lf 3178857) (lf 11342520453) (lf 11342520453)) (node (lf 104465014505614) (lf 1135009369000722460) (lf 104465014505614) (lf 104465014505614)) (node (lf 132506252353743) (lf 9298077849736501100602) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 738678309214519308) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026924169) (lf 878294296917508126) (lf 14026924169) (lf 14026924169)) (node (lf 67624193450027) (lf 9297969747952281223198) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728715) (lf 9371954907919625748556) (lf 1728715) (lf 1728715)) (node (lf 17181868264) (lf 91270202982438) (lf 17181868264) (lf 17181868264))) (node (node (lf 105014032031887) (lf 1008905279020490804) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 8855274917277769089064) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 122606553661476) (lf 1925315) (lf 1925315)) (node (lf 141304224686305) (lf 114360350015526) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 900806791724777500) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301381) (lf 7527109350565335220276) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 1062972121565462608) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 11289668610479358230546) (lf 1144024264971190300) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728707) (lf 7822320312737077985344) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 114358605185036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 1008893184392323102) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 9298023791147809767454) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 9372081028500401651824) (lf 6241755165) (lf 6241755165)) (node (lf 17114816747) (lf 15973220462) (lf 17114816747) (lf 17114816747))) (node (node (lf 352291) (lf 1080971125435793466) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 8855355982071061905448) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 950350791846445092) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 130853829984306) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 15772115115) (lf 1008898681950502940) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806735) (lf 8265042163909842763828) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 78074452492296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864371) (lf 1135030259721961500) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 8265096213702441074752) (lf 729171) (lf 729171)) (node (lf 1990771) (lf 8781388847497343172622) (lf 1990771) (lf 1990771))) (node (node (lf 2080563219) (lf 878307491728326696) (lf 2080563219) (lf 2080563219)) (node (lf 17114325179) (lf 9298113863140357341214) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 1062965519663857672) (lf 2089183) (lf 2089183)) (node (lf 139104664527069) (lf 140753327358060) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499013) (lf 1080969474624847936) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135164195684672269221896) (lf 7084360466799689891884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 116009617260582) (lf 15638257863) (lf 15638257863)) (node (lf 3375389) (lf 936856480001851448) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 864790088797028380) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 9372080995515052818484) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 93467615510536) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480971) (lf 112161125400604) (lf 10671480971) (lf 10671480971)) (node (lf 134152566751396) (lf 6641602572536254922782) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288969) (lf 8265096218100487585864) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 107762072190996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 878307491996762156) (lf 12550660251) (lf 12550660251)) (node (lf 140750441922720) (lf 8855211866882985787432) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 14966439950) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 104464611000356) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503532199) (lf 1080976073842098252) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249747592) (lf 7379562415175108132908) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257833) (lf 679992) (lf 15638257833) (lf 15638257833)) (node (lf 3162407) (lf 129755526299716) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1153052359644790852) (lf 1204357)) (node (lf 57728185999397) (lf 1144037463741677664) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 8265096202707324796972) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 15839420524) (lf 16846266603) (lf 16846266603))) (node (node (lf 1384585) (lf 3342697) (lf 1384585) (lf 1384585)) (node (lf 130854635749518) (lf 927847081589604380) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178579145) (lf 8265096210403906191418) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 90169349013516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027071629) (lf 810734798842003486) (lf 14027071629) (lf 14027071629)) (node (lf 105015911276715) (lf 7527109338470707314718) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 8855446074954330406990) (lf 1663131) (lf 1663131)) (node (lf 2097384) (lf 11409817642) (lf 2097384) (lf 2097384))) (node (node (lf 999903581552459918) (lf 864793393975787578) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907571875973) (lf 7527136365566029725736) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 14161281080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 17181229094) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1008893184392282140) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 8855274923874838855732) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630956) (lf 1071984269629177960) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 1080976068271767580) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 9371846814931498893376) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 134149814779916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190509573) (lf 1080953531370700830) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823216705567) (lf 9298059819944828796958) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980386013) (lf 116009215262728) (lf 16980386013) (lf 16980386013)) (node (lf 9372081034555501134010) (lf 140750240350270) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1400995) (lf 1144016568389754938) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 9371873823335123632168) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 116009483042852) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 8781695112063214223410) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 810742494416699420) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465358) (lf 9371864822732938641460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 1044923083607834632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 1144052852273938460) (lf 31339638464533) (lf 31339638464533)) (node (lf 974931) (lf 8855446067257749012544) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 1310868) (lf 1008898686447255592) (lf 1310868) (lf 1310868)) (node (lf 1564831) (lf 9371954882630858309662) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 122606285062156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153060609606910172) (lf 7674593222366639472676) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8412490009117514285188) (lf 1135014321366990912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1004417077253636134) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 140751447654456) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989884648439812) (lf 3318163) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129753983303820) (lf 954862082686615580) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 104462731952136) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892706439) (lf 116561319460892) (lf 13892706439) (lf 13892706439)) (node (lf 12819259559) (lf 7822194193255813709854) (lf 12819259559) (lf 12819259559)) (node (lf 1007691) (lf 9371954905720602493000) (lf 1007691) (lf 1007691)) (node (lf 16980549845) (lf 17181081620) (lf 16980549845) (lf 16980549845))) (node (node (lf 1279038238836817932) (lf 1080971124496269356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 7379508369780556333096) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 140752454795278) (lf 942183) (lf 942183)) (node (lf 1148555359906676926) (lf 129753378816036) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15503515783) (lf 1135020368882270286) (lf 15503515783) (lf 15503515783)) (node (lf 99740291179273090748661770) (lf 8265006130714777223212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388457) (lf 122608297689144) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326247) (lf 127557308317776) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3227961) (lf 1153052360450097232) (lf 1204359)) (node (lf 7046766601) (lf 1144052852273938467) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947084) (lf 8855446056262632734764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 16376291444) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 7583834153) (lf 1135012667535654940) (lf 7583834153) (lf 7583834153)) (node (lf 16174948557) (lf 8855446063959214129210) (lf 16174948557) (lf 16174948557)) (node (lf 7584211053) (lf 8781388846397831544844) (lf 7584211053) (lf 7584211053))) (node (node (lf 114359947870348) (lf 878304192522305566) (lf 114359947870348) (lf 114359947870348)) (node (lf 102816351084699) (lf 9297996769550045495326) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 9298167936022699835476) (lf 6510321749) (lf 6510321749)) (node (lf 8389615675) (lf 114359947362360) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953329823) (lf 927848738104918074) (lf 12953329823) (lf 12953329823)) (node (lf 7822338331541218279556) (lf 8855301938875533361192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 116011228725310) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 127554758180906) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 774711497837576220) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629901) (lf 7527136372163099492404) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 140753327775852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 1080977167783411740) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 8855355995265201438784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 1153051256375050252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981059645083369476) (lf 1144003926154002462) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581247) (lf 8855355976573503766558) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471756) (lf 1004396184519131144) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1711436586065756252) (lf 1044949473497514064) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 88253503491431971867082756) (lf 918839888039215168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 9371900844932887904296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 950363985986175012) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 13959299128) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 918828887084204060) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 8855392017465150701620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 7231862342004387381256) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 94568939094044) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363446580124630417428) (lf 7084306415907579953182) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 581655) (lf 9372026958916594040896) (lf 581655) (lf 581655)) (node (lf 68727329415253) (lf 8781532962685419290638) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 1144021519011135528) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 6641602578033813061672) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 14161117196) (lf 141302345474257) (lf 141302345474257)) (node (lf 69826975227967) (lf 93469494558756) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1324080283297005574) (lf 927851487487967304) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595147913) (lf 7084387488397454164012) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040680) (lf 140752454991910) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 107764890763326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728839172) (lf 3473761) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 16040419495) (lf 1144013269854748700) (lf 16040419495) (lf 16040419495)) (node (lf 12396716465226540220488) (lf 9371810782835944980538) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192058063) (lf 129751499767816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671480971) (lf 131952334995484) (lf 10671480971) (lf 10671480971)) (node (lf 1556646) (lf 9371720695450234617886) (lf 1556646) (lf 1556646)) (node (lf 1827037) (lf 8855365009061525962828) (lf 1827037) (lf 1827037)) (node (lf 16443416757) (lf 747687708834709540) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164980977407000588) (lf 1144021519279570988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 9297969753449839362088) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 14161182740) (lf 1990885) (lf 1990885)) (node (lf 141304359002305) (lf 7674728330355460833316) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 22542605918217) (lf 1008922871206674499) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 7527172396562072010796) (lf 15772278987) (lf 15772278987)) (node (lf 16175145161) (lf 127558314950712) (lf 16175145161) (lf 16175145161)) (node (lf 3260715) (lf 17181573200) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 134156257230956) (lf 90117)) (node (lf 31338833174537) (lf 1080987063388209187) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162635) (lf 9371846803936382615596) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 14966833214) (lf 1925227) (lf 1925227))) (node (node (lf 13490004103) (lf 3228003) (lf 13490004103) (lf 13490004103)) (node (lf 16040583335) (lf 954865381221548060) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573321) (lf 9371846811632964010042) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 78074720927756) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805698701) (lf 139651063988252) (lf 10805698701) (lf 10805698701)) (node (lf 171527639564328) (lf 7822230222052832739358) (lf 171527639564328) (lf 171527639564328)) (node (lf 1827019) (lf 9371900864724097204300) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 1044925284241702948) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777399822) (lf 954870335466537012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 7600896320263237877800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1044957719029415956) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 936839987327336486) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 810734797835190300) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 9372080991117006307372) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 2097375) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3342703) (lf 2885902347) (lf 2885902347)) (node (lf 167133284139048) (lf 1008916274136809500) (lf 167133284139048) (lf 167133284139048)) (node (lf 8855446076609906966728) (lf 9372080998813587701818) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584194665) (lf 936825693676175372) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 927848736225869854) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 7822284265248361283614) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369941) (lf 9298240000213807661152) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 13959954512) (lf 16980599019) (lf 16980599019))) (node (node (lf 15101075617) (lf 1008913531397734458) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 9371846801737359360040) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 130856850292846) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 11945836594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 918826688060915740) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 9298023803242437673012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 7231754255613330292744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1135023662652096540) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 8855365002464456196160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837136) (lf 6125057700878335901710) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295408773) (lf 837761900606865448) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117023) (lf 8855364983772758523934) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 14966390792) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 1071984265401319528) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 9372026945722454507560) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1071972720797663268) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 2097208) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 1135001672419213340) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9371954894725486215220) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 91268592222216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1216014781350232070) (lf 107215269134364) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 134702322573461) (lf 8855193846986918133790) (lf 134702322573461) (lf 134702322573461)) (node (lf 14899888326) (lf 7822347338732888768584) (lf 14899888326) (lf 14899888326)) (node (lf 16980549875) (lf 97866467393556) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959676955) (lf 864785690750451747) (lf 3959676955) (lf 3959676955)) (node (lf 17181450430) (lf 7600833269868454576168) (lf 17181450430) (lf 17181450430)) (node (lf 1013431976714698912) (lf 122606285078542) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 115457101795695841518534718) (lf 1044925280483213348) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342766215) (lf 954875282128011340) (lf 11342766215) (lf 11342766215)) (node (lf 1044949476249747652) (lf 8855274919476792344620) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789404873) (lf 1044957720505810986) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260709) (lf 17181425726) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 7674728344649111994430) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 1135030264486920288) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162629) (lf 9371864818334892130348) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 14966980688) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490004101) (lf 3211625) (lf 13490004101) (lf 13490004101)) (node (lf 130854635782310) (lf 1144016568389681180) (lf 130854635782310) (lf 130854635782310)) (node (lf 15101206735) (lf 9371864826031473524794) (lf 15101206735) (lf 15101206735)) (node (lf 17114718439) (lf 10738565132) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071631) (lf 774708756708950046) (lf 14027071631) (lf 14027071631)) (node (lf 11585104751532957909018) (lf 9371756724247253647390) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 9372026965513663807564) (lf 2056403) (lf 2056403)) (node (lf 17181868264) (lf 11141382182) (lf 17181868264) (lf 17181868264))) (node (node (lf 999887088878043278) (lf 1008913530995081268) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 112713432342661) (lf 9297996775047603634216) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 122606687879206) (lf 1925283) (lf 1925283)) (node (lf 141304224555201) (lf 127554489745446) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 918821190502694940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323589) (lf 7600896326860307644468) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 140752455336016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 11289920812058490978322) (lf 927853678659469340) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 8265042170506912530496) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 127552744914956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 945853788618653843) (lf 1008895937332641822) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35738356244511) (lf 9371810767442782191646) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 14966587475) (lf 8389369885) (lf 8389369885)) (node (lf 17114816699) (lf 16375873652) (lf 17114816699) (lf 17114816699))) (node (node (lf 417827) (lf 1135014320964337722) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 9371864816135868874792) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1004393987374891044) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 134152364916786) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022219) (lf 1080956277062172700) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028197556239) (lf 9371846808334429126708) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 8781289765007005958152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 3408255) (lf 11610988683) (lf 11610988683)) (node (lf 29140480991253) (lf 1144037459110920220) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 8855392024062220468288) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 91268994875406) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563207) (lf 918841537642201128) (lf 2080563207) (lf 2080563207)) (node (lf 12819325087) (lf 9371900839435329765406) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 1062972116733624328) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345131228) (lf 140753461575790) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 1080969471201927232) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527523827993837576) (lf 7379508371979579588652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 122606687027238) (lf 15638257831) (lf 15638257831)) (node (lf 3391773) (lf 1062957271447273528) (lf 3391773) (lf 3391773)))) (node (node (node (lf 891803995215036551) (lf 3391835) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 95119165653132) (lf 900818886352863260) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 9127264264) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1171595) (lf 112163272884252) (lf 1171595) (lf 1171595)) (node (lf 134152566751380) (lf 6862963501421172195358) (lf 134152566751380) (lf 134152566751380)) (node (lf 761931) (lf 8855392028460266979400) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 114359142055956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627475) (lf 918841537910636588) (lf 12550627475) (lf 12550627475)) (node (lf 17181450400) (lf 9297933724652820332584) (lf 17181450400) (lf 17181450400)) (node (lf 876645) (lf 1004417075643023374) (lf 876645) (lf 876645)) (node (lf 1153061709118554334) (lf 107763145932836) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1368199) (lf 1144026468625399884) (lf 1368199) (lf 1368199)) (node (lf 1044949476249731208) (lf 7527136367765052981292) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608430249) (lf 1728568) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211559) (lf 130855037943876) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1153049061915164752) (lf 1335429)) (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 8855392013067104190508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 15839518828) (lf 15906726091) (lf 15906726091))) (node (node (lf 1646729) (lf 3178861) (lf 1646729) (lf 1646729)) (node (lf 4362444841) (lf 954868679756480540) (lf 4362444841) (lf 4362444841)) (node (lf 14027432137) (lf 8855392020763685584954) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 7231862344203410636812) (lf 1974385) (lf 1974385))) (node (node (lf 14027071625) (lf 878300893987373086) (lf 14027071625) (lf 14027071625)) (node (lf 105015911276699) (lf 7822257243650597011486) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056347) (lf 9371954909019137376334) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 11946688562) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 878307492936286266) (lf 1319071) (lf 1319071)) (node (lf 125908377247941) (lf 7600923341861002149928) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 14966587448) (lf 1876069) (lf 1876069)) (node (lf 9482770506746634698944) (lf 11408965674) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 10994520700901422022666) (lf 1080950779503951900) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960629957) (lf 9297996781644673400884) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1099005867393450088) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 1135019264605519900) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632900) (lf 7600977398250670227520) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 17181016076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 1080971123556745246) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575611) (lf 9371846796239801221150) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 1004392885984198664) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 936856485370658884) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 1144021520219095098) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 8265096200508301541416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 122606552809508) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 8781713126461723738162) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3490127) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251149) (lf 837764092583575580) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 8265069185507607035956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 140748226887688) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 89620801110044) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864357) (lf 6346436652957855711262) (lf 64325255864357) (lf 64325255864357)) (node (lf 679959) (lf 9298167925027583557696) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 127552879132686) (lf 16846315699) (lf 16846315699))) (node (node (lf 1212552) (lf 1008913530189774888) (lf 1212552) (lf 1212552)) (node (lf 2089151) (lf 9298239963929923944478) (lf 2089151) (lf 2089151)) (node (lf 1585320401457348696) (lf 1004392886252634124) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 8560036937906308562980) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412526037914533249156) (lf 1144019869408149568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514274869385) (lf 8855247897879028072492) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 1044957720237375526) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3522845) (lf 1062977062656868408) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205152082650513412) (lf 3375457) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129753983254668) (lf 1008905279020367900) (lf 129753983254668) (lf 129753983254668)) (node (lf 62127843418185) (lf 8265006138411358617658) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 107761266884616) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302671) (lf 123156241842204) (lf 1302671) (lf 1302671)) (node (lf 12752142502) (lf 8264916051025648255006) (lf 12752142502) (lf 12752142502)) (node (lf 614427) (lf 9372026963314640552008) (lf 614427) (lf 614427)) (node (lf 16980549813) (lf 8707908119275567382548) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164980977407000588) (lf 1135001675037114412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 7822230227550390878248) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 950349691261059092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067261) (lf 130852890460196) (lf 17249067261) (lf 17249067261))) (node (node (lf 1384489) (lf 1144027568137027662) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8855301941074556616748) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 116012436029496) (lf 15638241481) (lf 15638241481)) (node (lf 3162411) (lf 129756331606096) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 1153052362060709992) (lf 1597575)) (node (lf 57728185999369) (lf 1144052852273938499) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939107644646129676) (lf 9298167914032467279916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 16376389748) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 167130062749736) (lf 1144019866924613660) (lf 167130062749736) (lf 167130062749736)) (node (lf 132506252353737) (lf 9298167921729048674362) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 91268860657676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114359947870344) (lf 864780749256523806) (lf 114359947870344) (lf 114359947870344)) (node (lf 138001260109995) (lf 9371783745845017919518) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (node (lf 8523833459) (lf 127554087092280) (lf 8523833459) (lf 8523833459))) (node (node (lf 15100813471) (lf 954865386523361338) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 9298023796645367906344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 122608298491966) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 129753781469226) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 810740295393411100) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 7600923348458071916596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 140753462091886) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308986035) (lf 1135020364117164060) (lf 16308986035) (lf 16308986035)) (node (lf 134705007206597) (lf 9298077853035035983936) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347153) (lf 1153052355886694412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147925139) (lf 1144021518340046878) (lf 12147925139) (lf 12147925139)) (node (lf 12953575583) (lf 9298077834343338311710) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 950357387037261832) (lf 1826911) (lf 1826911)) (node (lf 1711436586065690716) (lf 1062963872007028816) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88255274414894044227608610) (lf 918841539252813888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 8855446054063609479208) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1004407181514620964) (lf 15369543845) (lf 15369543845)) (node (lf 3326221) (lf 15570108472) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 927836086473162780) (lf 3020201997) (lf 3020201997)) (node (lf 8191291231262545068174) (lf 9298113875234985246772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 8560027915313891016712) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 107213926793244) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 7527028273677414498334) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974871) (lf 9372081002112122585152) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 8781695092272004923406) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080612379) (lf 810742501865848876) (lf 2080612379) (lf 2080612379)) (node (lf 4362592313) (lf 6862963506918730334248) (lf 4362592313) (lf 4362592313)) (node (lf 123709890896033) (lf 14966423564) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902529118) (lf 97867541135396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1324114368224616482) (lf 1008916280780783688) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107132035269) (lf 7379535393577343860780) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 14161362986) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522847) (lf 114361960628286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 12819193999) (lf 864793387331960860) (lf 12819193999) (lf 12819193999)) (node (lf 12396716473473078771784) (lf 7822320309438543102010) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194343) (lf 130851011411976) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480967) (lf 131948912074780) (lf 10671480967) (lf 10671480967)) (node (lf 12752142502) (lf 6862999530218191224862) (lf 12752142502) (lf 12752142502)) (node (lf 1810643) (lf 9298086866831360507980) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 765702107344224292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279072873654419468) (lf 837768490630152227) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 55531042054213) (lf 9371756729744811786280) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876163) (lf 14966489108) (lf 1876163) (lf 1876163)) (node (lf 17249067249) (lf 8781532974780047196196) (lf 17249067249) (lf 17249067249))) (node (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 7822320301741961707564) (lf 13893197963) (lf 13893197963)) (node (lf 16175145129) (lf 129756532932664) (lf 16175145129) (lf 16175145129)) (node (lf 3309867) (lf 129757942218856) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 17181802604) (lf 90119)) (node (lf 57728185999399) (lf 1080987066810892384) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 7822338316140471222316) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 14161576004) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040386703) (lf 1008908577555300380) (lf 16040386703) (lf 16040386703)) (node (lf 132505178595529) (lf 7822338323837052616762) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718443) (lf 8781289767206029213708) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026924173) (lf 756691601501478942) (lf 14026924173) (lf 14026924173)) (node (lf 1531963) (lf 8264952079822667284510) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 8855446073854818779212) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 1071946882005975076) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777367054) (lf 1008905279020367907) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 7822257249148155150376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1062965520469164052) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 1044926379994841126) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 92919873962120) (lf 837756396002066460) (lf 92919873962120) (lf 92919873962120)) (node (lf 112713566560397) (lf 7084387492795500675124) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722662957) (lf 1004417078864248894) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5033517067) (lf 3375473) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667114024) (lf 1080973869248479260) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 696403) (lf 7527172407557188288576) (lf 696403) (lf 696403)) (node (lf 7584194641) (lf 1062926485121597452) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 954852741804097566) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 8265006123018195828766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 9372026976508780085344) (lf 6241820701) (lf 6241820701)) (node (lf 16980598971) (lf 15570567272) (lf 16980598971) (lf 16980598971))) (node (node (lf 303139) (lf 1080966172666970147) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 7822338313941447966760) (lf 6912811079) (lf 6912811079)) (node (lf 7852564517) (lf 134155385176180) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 104465550524466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498123) (lf 927833887449874460) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854109071898083468) (lf 9371810779537410097204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 6051171642093026263048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797121271134789642) (lf 3539325) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339638579237) (lf 1144030862041055260) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 9298086860234290741312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011731804368) (lf 7231862345302922264590) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295670933) (lf 878304193193394216) (lf 14295670933) (lf 14295670933)) (node (lf 1564859) (lf 8265096195010743402526) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 1004417075240370184) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 140753058922600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 9372080988917983051816) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1099000915631702052) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 936853181466918968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1144008871808172060) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 9298239976024551850036) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 8560036922513145774088) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1216014782356905994) (lf 109962102112284) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 134702322458773) (lf 9297915704756752678942) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 8265069196502723313736) (lf 6510288981) (lf 6510288981)) (node (lf 16443662549) (lf 9932570644) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 864785697394393132) (lf 10671579283) (lf 10671579283)) (node (lf 140750441922720) (lf 7822194198753371848744) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564941984) (lf 1004392886386851854) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 1071946878650089508) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503532199) (lf 954875284275494988) (lf 15503532199) (lf 15503532199)) (node (lf 936859236700815496) (lf 9297996777246626889772) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789404841) (lf 1099000916034355242) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 114362363281476) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1153035866970128452) (lf 1106053)) (node (lf 7046766629) (lf 1144037459110920227) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 7822347323339725979692) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 15570985064) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342520453) (lf 3228009) (lf 11342520453) (lf 11342520453)) (node (lf 130853293572238) (lf 900825483422728220) (lf 130853293572238) (lf 130853293572238)) (node (lf 16174948559) (lf 7822347331036307374138) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 936836692819181580) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805682313) (lf 878296495940796446) (lf 10805682313) (lf 10805682313)) (node (lf 11585104751532957843482) (lf 7084387480700872769566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728667) (lf 9372081008709192351820) (lf 1728667) (lf 1728667)) (node (lf 2097396) (lf 1044926383753330726) (lf 2097396) (lf 2097396))) (node (node (lf 999903581619609754) (lf 1080971125033140276) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377215173) (lf 9371783751342576058408) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 122606956314666) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 129753513033766) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 927828389891653660) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724033677) (lf 7822257255745224917044) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 1062977070374420584) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 954875276826345500) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 8855337980866691924032) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 129751768203276) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 1008893184392585246) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 7822320294045380313118) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 950340894362599432) (lf 15101305045) (lf 15101305045)) (node (lf 16846315707) (lf 2097312) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 1144016568389681187) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 8265069178910537269288) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 1004396186398179364) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 17181327410) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 1134999473395925020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 7822338320538517733428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 738678308946083848) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 64324987412517) (lf 1135039055815114780) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 9298113881832055013440) (lf 974937) (lf 974937)) (node (lf 7986896947) (lf 7231871352502177021966) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805747849) (lf 927848736896958504) (lf 10805747849) (lf 10805747849)) (node (lf 17114325179) (lf 8855446048566051340318) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1099000913752653832) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 747687701855387684) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6641602578041397330052) (lf 1080971125838446656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485877768) (lf 7527082324569524437036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 14161330214) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 1062963868517138488) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 129753983303844) (lf 918833285130780700) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434569) (lf 7527136375461634375738) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573198) (lf 1044909887320424456) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 13892706443) (lf 113262784528412) (lf 13892706443) (lf 13892706443)) (node (lf 1098977826827436180) (lf 7084324430306089467934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 9371900862525073948744) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 129752305074196) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550627467) (lf 927848737165393964) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 9371720700947792756776) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1044957718626762766) (lf 942181) (lf 942181)) (node (lf 1153061709118423230) (lf 114360215797796) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1892519) (lf 954876383787122766) (lf 1892519) (lf 1892519)) (node (lf 1663051) (lf 7600923344060025405484) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1826872) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 134153572876356) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 8781713142954398154832) (lf 1597573)) (node (lf 3825541129) (lf 1144046257687216240) (lf 3825541129) (lf 3825541129)) (node (lf 100344237589254090412032012) (lf 9298113870836938735660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 15973638254) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490266249) (lf 3195245) (lf 13490266249) (lf 13490266249)) (node (lf 7583670313) (lf 1008911876090232860) (lf 7583670313) (lf 7583670313)) (node (lf 132506252353741) (lf 9298113878533520130106) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 7674584201973245181964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87970460827784) (lf 837756396002107422) (lf 87970460827784) (lf 87970460827784)) (node (lf 105015911211163) (lf 8264979101420431556638) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 9372026966613175435342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 1310776) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953329823) (lf 900827140340645946) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 7822284270745919422504) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1728672) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380184383522) (lf 1134993975837704220) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 121509793800333) (lf 9371783757939645825076) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 1071986467847127148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 1144026463994478620) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762089264516544363790356) (lf 7822338327135587500096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363537) (lf 1153029266142167052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46732801122309) (lf 1134996726899245086) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575611) (lf 7822338308443889827870) (lf 12953575611) (lf 12953575611)) (node (lf 16980353237) (lf 950350789967396872) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 1062957274937262148) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 900825489529700416) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8855392010868080934952) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 14161313828) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 12751192120) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 864785690750451740) (lf 7315234859) (lf 7315234859)) (node (lf 114912858267791) (lf 9371873829932193398836) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167116) (lf 6125057697579801018376) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758734477) (lf 92369915805724) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864341) (lf 6641584558137745408030) (lf 64325255864341) (lf 64325255864341)) (node (lf 778263) (lf 9371954901322555981888) (lf 778263) (lf 778263)) (node (lf 1126034063570387122) (lf 129751902421006) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1310856) (lf 1080971124227833896) (lf 1310856) (lf 1310856)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 1004393985764278284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153060609204256988) (lf 1153012775078117412) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8412526040113556504708) (lf 1144021520621748288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 9297969755648862617644) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1071984262045827128) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819194023) (lf 1080962874132037660) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192781) (lf 8855301948771138011194) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 114358336749576) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892837519) (lf 123158389325852) (lf 13892837519) (lf 13892837519)) (node (lf 1556658) (lf 8855211861385427648542) (lf 1556658) (lf 1556658)) (node (lf 1007643) (lf 9372081006510169096264) (lf 1007643) (lf 1007643)) (node (lf 16443547861) (lf 8781695095570539806740) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279072873654468628) (lf 1135014320024813612) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 141304359002353) (lf 134151425392676) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2751782949) (lf 1008922871206674467) (lf 2751782949) (lf 2751782949)) (node (lf 15772262603) (lf 9298023798844391161900) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 122609505796152) (lf 15638241449) (lf 15638241449)) (node (lf 3195179) (lf 130855843250256) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 9371954890327439704108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 2097235) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3162479) (lf 2885787659) (lf 2885787659)) (node (lf 1369155863667114024) (lf 918844280247222300) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 15101206729) (lf 9371954898024021098554) (lf 15101206729) (lf 15101206729)) (node (lf 7584211049) (lf 93467883945996) (lf 7584211049) (lf 7584211049))) (node (node (lf 114359947853960) (lf 878307491057238046) (lf 114359947853960) (lf 114359947853960)) (node (lf 855786745484361882) (lf 7379562407478526738462) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 9298239993616737894484) (lf 8389402717) (lf 8389402717)) (node (lf 8523833403) (lf 129753110380600) (lf 8523833403) (lf 8523833403))) (node (node (lf 1581217) (lf 954870335869190202) (lf 1581217) (lf 1581217)) (node (lf 8412670170696942895236) (lf 9371810772940340330536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 116012436684880) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 130853293113386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 837761893560287260) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 7822284277342989189172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 5239505895649074839560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 1144027563506122780) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 9371864829330008408128) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419314385) (lf 738678309348737038) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408787) (lf 774711505823563816) (lf 14295408787) (lf 14295408787)) (node (lf 17114341567) (lf 9371864810638310735902) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 116007603994632) (lf 794719) (lf 794719)) (node (lf 1711436585663037532) (lf 1071971071261786192) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 9298167911833444024360) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1004417077119418404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162383) (lf 15838576696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79187223900077411688054791) (lf 3391829) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7315234853) (lf 954857684640038940) (lf 7315234853) (lf 7315234853)) (node (lf 8781650092566125297806) (lf 9371900851529957670964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 8781388844198808289288) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789794827) (lf 102265520603164) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363716796102272647188) (lf 7600815249972386922526) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038938879508502) (lf 7600977402648716738632) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329169461) (lf 10738630676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 878300894926897196) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028280) (lf 7084324435803647606824) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345474209) (lf 1044957718492545036) (lf 141302345474209) (lf 141302345474209)) (node (lf 14093884496544902398014) (lf 11006312484) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144904496058220550) (lf 1135017070347386952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 7527109346167288709164) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960348811304) (lf 14966669354) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178789) (lf 127556100358206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 11342520455) (lf 11342520455)) (node (lf 16040583339) (lf 900822184887795740) (lf 16040583339) (lf 16040583339)) (node (lf 114912858317001) (lf 8265042167208377647162) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 17180983304) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892706439) (lf 131954482479132) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542185) (lf 7084360459103108497438) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 8265096220299510841420) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 90170691354660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 837768491234181172) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 7084387486198430908456) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876131) (lf 950363984912433172) (lf 1876131) (lf 1876131)) (node (lf 17249067233) (lf 8781587017975575740452) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825541159) (lf 1080980471888609364) (lf 3825541159) (lf 3825541159)) (node (lf 15772246155) (lf 8265042159511796252716) (lf 15772246155) (lf 15772246155)) (node (lf 132506789159081) (lf 130856044576824) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326251) (lf 130857453863016) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 17181818990) (lf 155655)) (node (lf 57727112241161) (lf 1080987063388209219) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 8265060173910305767468) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 14966882372) (lf 7315742795) (lf 7315742795))) (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 16040583311) (lf 1080966172666970140) (lf 16040583311) (lf 16040583311)) (node (lf 14027448521) (lf 8855355991966666555450) (lf 14027448521) (lf 14027448521)) (node (lf 16040943823) (lf 81373255860236) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805698697) (lf 756691603313459230) (lf 10805698697) (lf 10805698697)) (node (lf 34638576115755) (lf 8855247890182446678046) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 9298167931624653324364) (lf 1826971) (lf 1826971)) (node (lf 17248985321) (lf 140748495519780) (lf 17248985321) (lf 17248985321))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 8264979106917989695528) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1062972117538930708) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 107763280150566) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 864777994168942620) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871693) (lf 7379535397975390371892) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 1062972120760156228) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1135017065582231580) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 7600959383852160712768) (lf 1745107) (lf 1745107)) (node (lf 7584161873) (lf 107761535320076) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013707411) (lf 954870333990141982) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 8855301933377975222302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 9372081019704308629600) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 15839002732) (lf 17114816755) (lf 17114816755))) (node (node (lf 319523) (lf 1080966172667043898) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 8265060171711282511912) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 17181696160) (lf 6778560549) (lf 6778560549)) (node (lf 3358983) (lf 129754318340146) (lf 3358983) (lf 3358983)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 12550758539) (lf 954855485616750620) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 7822320306140008218676) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 6124958618387998687240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 1080987063388209180) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098995421161226388) (lf 9371873836529263165504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153054011597586640) (lf 7674584203072756809742) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 954862087049461892) (lf 864783498371137576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325087) (lf 8855392005370522796062) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 1044951121154342920) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 1071986464424575084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229469349) (lf 1080969471201902627) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 6862999537914772619308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 140751649669156) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 140750239547448) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 837768490630152220) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 9372026952319524274228) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 1153012773199069192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1216014782356905990) (lf 109964249595932) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 99517749035156) (lf 9371702681051725103134) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973385289) (lf 8855365006862502707272) (lf 5973385289) (lf 5973385289)) (node (lf 16443662517) (lf 104463537258516) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671579275) (lf 864785690951942188) (lf 10671579275) (lf 10671579275)) (node (lf 140750441922720) (lf 8264916056523206393896) (lf 140750441922720) (lf 140750441922720)) (node (lf 1153045214564843680) (lf 14161133582) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358985919) (lf 140748494667812) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 11342766215) (lf 1008918479804039244) (lf 11342766215) (lf 11342766215)) (node (lf 1044945627757707400) (lf 9371783753541599313964) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 14161428530) (lf 15638257865) (lf 15638257865)) (node (lf 3326245) (lf 127556503011396) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1153051260133146692) (lf 1138821)) (node (lf 31338833158153) (lf 1144037459110920259) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 9298086849239174463532) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 15571083368) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 3309929) (lf 13490004101) (lf 13490004101)) (node (lf 130854635782286) (lf 918839882200645660) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085556937) (lf 9298086856935755857978) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 6125057699778824273932) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026907785) (lf 810734797835231262) (lf 14026907785) (lf 14026907785)) (node (lf 11585104749883086422042) (lf 7379535385880762466334) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056395) (lf 8855392031758801862734) (lf 2056395) (lf 2056395)) (node (lf 1999080) (lf 93469226237994) (lf 1999080) (lf 1999080))) (node (node (lf 999903581619609742) (lf 1144021519816441908) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111478853765) (lf 7379562412976084877352) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 10738098232) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 130853024677926) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 127554691563656) (lf 954849988058529820) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960662733) (lf 8264979113515059462196) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623630630988) (lf 1071984268823871592) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403045515) (lf 3228021) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 1008918473160097820) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 9298059838636526469184) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 130851279847436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190509587) (lf 1008913529518686238) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956063) (lf 8265042151815214858270) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1004384089891045384) (lf 15101305037) (lf 15101305037)) (node (lf 16846250171) (lf 936853186835775550) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1144016570873266234) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 8855364989270316662824) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 90165523972132) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 8707908135768241799218) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1144006672784883740) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 8265060178308352278580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 10738532360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 1144046255204073500) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 9371900858127027437632) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 107761669537806) (lf 16846332147) (lf 16846332147))) (node (node (lf 10738630792) (lf 954870334661230632) (lf 10738630792) (lf 10738630792)) (node (lf 140200551866527) (lf 9298167906335885885470) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 1004380791624548364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153060609606975708) (lf 91270471270436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8412526040113757855906) (lf 1135012670153392192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485861384) (lf 7822230229749414133804) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 14966636582) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 1098992666072973368) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292462395396) (lf 3539291) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062944631225090188) (lf 927840484519739420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 7600923351756606799930) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541540430) (lf 140746615619592) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1171591) (lf 116559171977244) (lf 1171591) (lf 1171591)) (node (lf 134152566636692) (lf 7527046288075924013086) (lf 134152566636692) (lf 134152566636692)) (node (lf 761883) (lf 8855446071655795523656) (lf 761883) (lf 761883)) (node (lf 16980549861) (lf 134150351650836) (lf 16980549861) (lf 16980549861))) (node (node (lf 837756402512576650) (lf 1008900885470511148) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 614467) (lf 7084360464600666636328) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1062972117136277518) (lf 876647) (lf 876647)) (node (lf 1153061708313116862) (lf 127554355527716) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15503515783) (lf 1008919579315667022) (lf 15503515783) (lf 15503515783)) (node (lf 5302231115) (lf 7822284272944942678060) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 116011227922488) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 17181474884) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1153051260938453072) (lf 1138823)) (node (lf 7046897705) (lf 1144046259834699888) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 9371900847131911159852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 15973736558) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490266249) (lf 3244397) (lf 13490266249) (lf 13490266249)) (node (lf 7583834157) (lf 1080969471201902620) (lf 7583834157) (lf 7583834157)) (node (lf 15101206733) (lf 9371900854828492554298) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 8560027917512914272268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358739894408) (lf 837756396606275614) (lf 114358739894408) (lf 114358739894408)) (node (lf 138001528610987) (lf 8855274911780210950174) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 107762877497400) (lf 8389615723) (lf 8389615723))) (node (node (lf 15100813471) (lf 918841538850160698) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1826976) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 114360618450986) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 1144001175226662940) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886822541) (lf 7379562419573154644020) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 1099008066416705644) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602810945683) (lf 1008919572671741980) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 8265060184905422045248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 1153035863212032012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836931262867980292) (lf 1135014319085289502) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117051) (lf 8265060166213724373022) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980353229) (lf 1004393985495842824) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756268) (lf 140750643003460) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 9298113868637915480104) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 14966620196) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 13153894456) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 900814488306286620) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 8265096207105371308084) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167084) (lf 90169080578056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552835717) (lf 107213658325020) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 6862945487022662680606) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 9298239982621621616704) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 10738630792) (lf 1135014319756378152) (lf 10738630792) (lf 10738630792)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 1004396184787566604) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 765702100364902436) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 9371756731943835041836) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 1071972720931880998) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 1071986461069115448) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989886728839174) (lf 3440993) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11476983951) (lf 1135006070465789980) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192777) (lf 9298023806540972556346) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 127552476479496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695887) (lf 131948911812636) (lf 1695887) (lf 1695887)) (node (lf 1458342) (lf 9297933719155262193694) (lf 1458342) (lf 1458342)) (node (lf 104576584825608356753915930) (lf 8265069198701746569292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443547829) (lf 8781713109969049321492) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279072873654468620) (lf 1144008874291871788) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 8855247895680004816936) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 116008409301012) (lf 1925349) (lf 1925349)) (node (lf 141304359002337) (lf 17181212708) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 31338833174565) (lf 1008922875703066708) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 9371810775139363586092) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 127557509644344) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244331) (lf 134154378182736) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 756691601501437980) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 9298239971626505338924) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 2097363) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3244399) (lf 5033271307) (lf 5033271307)) (node (lf 167133283975208) (lf 927851479636181020) (lf 167133283975208) (lf 167133283975208)) (node (lf 16174948553) (lf 9298239979323086733370) (lf 16174948553) (lf 16174948553)) (node (lf 7584211025) (lf 9395699724) (lf 7584211025) (lf 7584211025))) (node (node (lf 1204243) (lf 900827138461597726) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 7527136360068471586846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321693) (lf 9372026969911710318676) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 12751994942) (lf 17114833147) (lf 17114833147))) (node (node (lf 1843361) (lf 1008908577555300387) (lf 1843361) (lf 1843361)) (node (lf 8412670172895966150788) (lf 7527172394363048755240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 122609506451536) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 134151828045866) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 864783491727163420) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 8265006135112823734324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 6051162634893771505672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213598867) (lf 1008922871206674460) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837160) (lf 10738581518) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136283283) (lf 878296496611885096) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575583) (lf 7822347315643144585246) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 122604673761288) (lf 778319) (lf 778319)) (node (lf 141304224768245) (lf 140751448309840) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 88255274414891845003001860) (lf 954868685058244672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 9371954888128416448552) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 1044951123033391140) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 15972810808) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 1008900880973791260) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125265038) (lf 8855446060660679245876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007367613317292) (lf 1153011673687425032) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43432789794823) (lf 107214866432028) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517816152213) (lf 7822176178857304195102) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 8265060189303468556360) (lf 1728711) (lf 1728711)) (node (lf 13724904574675183108148) (lf 90169885884436) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080595987) (lf 837764099630121004) (lf 2080595987) (lf 2080595987)) (node (lf 141300197744801) (lf 7379472340983537303592) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 1071979316256817164) (lf 141302345375905) (lf 141302345375905)) (node (lf 14093884496544365527102) (lf 855774093315080228) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 1144024269602144328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 7822257251347178405932) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 1004410480452206634) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3195173) (lf 129755123646526) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490004103) (lf 3539297) (lf 13490004103) (lf 13490004103)) (node (lf 16040419471) (lf 918836583665713180) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 8855337977568157040698) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 6051171644292049518604) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892837519) (lf 138549404860444) (lf 13892837519) (lf 13892837519)) (node (lf 1405158271937314856) (lf 7379508364282998194206) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056413) (lf 8855392030659290234956) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 11007164452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960965571011592206) (lf 878304193998700596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 7379535391378320605224) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 950367283447365652) (lf 1925351) (lf 1925351)) (node (lf 17249067201) (lf 1153035864822644772) (lf 17249067201) (lf 17249067201))) (node (node (lf 2751782921) (lf 1144030864524427348) (lf 2751782921) (lf 2751782921)) (node (lf 8634004080183119200394) (lf 8855337969871575646252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638012073) (lf 17181696056) (lf 15638012073) (lf 15638012073)) (node (lf 3178801) (lf 17181769832) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p42498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15542a98463099e1334274875d0eb62d7c194866120462b4c0ad817f01b6112481b8b62a2cf129c0ad81750aaa04b423b847509862d7c1c38b60a2a314b48a851658eba231c464882706b943ee5ae916316ce158c2b290fb118e232445d910b0a4e125c5b050fb96ba0cbc2a190fb09162d8a8b1c32f0a86458628e910b227222f426688bf10ea154a8afc6e50efe0cf4388876d0ede171c289911ca2bb1514888515b874e0fa28acc8bf1179455e2a1832b02c606028aac8c110be12da8a9c875203d45463c88564a29f218c8a6c87d11861ce2894ca39229a1e4429284a502b644a425b84e716be068424e8566a29b1e4429284a5025a06842b281570ace14bc036846316c21c442ea83e116be139c1bc84b322970f3c8a4c85d117e20fa8a3c739208a407a895c12d2255451642e88bf10ea13942a085250aa5217e45a885ea26b0cbc89a51438a4a44fa8a0c19716cd44fe252913d89ca12dc89dd04d203d44e62a0871522161d7445e9137917e232a89ac5410a4a129436b815b22662dac3798b59026605d43e587cd117e22d43eb885f0302133c25b51338a821c54898d10b117a22fc3eb88cb225f060426d875c866f1cac2a4877f066e1db2896c4b72253217c45a87cd02e944963bf893d127e1c4488f912916ce4494569912b832a0542894c5490342159c2b2815707c213fc30091278b8e1daa892c5430a4a448e27291218e72154c822d0451179447e2a485e10b221ca4338876aa23b129c37a86170b21446e36b8738a2331b8c3778590a207440c51c47d990fa1f62881c54302b6147c0a8812d02ea1f2c45f87d710ea407c2a98b65099e440c88bc329030144562a58151025a05145b2852522222d9c80f904702e9444e45f87caa22314c43c28564a21f0d3417a510d86ba1f544648826a2171c5439c5109808616bc0e851078faa441646487c8a20705140a1893d039a3bfc78a814516b2050c09e84a7127a24fc169815505ea0be403080271b2e3cac87c90730da21bd425e859120a605b41fe85148cbf151432f51018df21c3287fc167031906f601e81bca1fb14cc1c384c2a1f71e343c2877d16d22dac5b686630e2a1d7a3f4c0730fd222dc3d450f98ba2138a87bc72b0ed943d602380d8a1e708fc2c850f18b521962877c6150156099c1265069a0d21f7a876c7df1172200414d50eb81661452874c1b321d11fd630590e683bb016c0d287f503ba15a42b781bb21ba439a3fac1a50fd21fac45b88b90fba1fd40dd856b21cd43a609382e320e5439e0508236a1cb14b426250e38bfe1c3a870c36d08220e1286fc515203a109406c50dda0f61f7241cc8711071436e84d87dca1b3036486bc4270872145286ac3a907d1434e21a8514a1a30eac01350cf86da12c41c150cd813602fa865c6930ca943262d58600a18f1aac3004619809e18623cac7f30f2a4212862c803111b22cc44650c38c1e195a860c16d02d6009a17fc2ff0fd11ed645c87b485ff1e5440b82fea17f14dc3a741db834e17140ed50bd83c208b285dc16b064142e63f488b7216f1ffc14d47978f2e002a85ac5b50cad42ce2e090b18d3a1762857c8af1166225a856d08705450e7e1b88437073d42ae1b685a309620e12854c5350989429e21984230a29429628784408eab202445987f68e9b1d3427f875480cf019c27150a386e20e7a850c06909c522c62e38600906f20dc45088b08c6318c414e909fa0d222523cdc09d046e1fdc3cd8809055542763da90699172200244dc1ad20d11e8e3d1889aa13722dc3f45099835a01442dd81d2a12f224c31950958fd21e5444485d88fdb1e6c3f65093a11e1824848c7fd110f15cc3d18886a11f182411a508d8caa422e30886130a29422614e90878fd222dc3ff41f18b22009c0f882f8a10b1ffc14f50838fd6202e45c87f48553048c154479d8f3a202a403c807116e205a840d07b0f6541fe1b880510b760e6a83ec37100a216ec1ce47c7834e076a3d0c1390f421f1a83dc8b70fe5111630a8658800f06ac00382aa887f111427e843ea0f30fdc220507791321ee643887b8a0eb1edc41ac8b3106941ce36882c0a0e306b402885bb03a141be44b87e191661f82836c5a100720702835c61f016a0932834c5b90da20b0400881d491071e6c4418572a0cf18cc3f988b71125197e29685628cb7196c2bb865ea0cb06a402d81dca0c723243ea504f80b2413a830c0b50a29210e4558842a0bf151424e8562a0bb151482dc4a709c541662a2878d0ac940de2a39036a0af0f4427150558c2e1a42829c72f0e5a1642813d027032241460b38026a09f170c0ef461986e212fc2db839e8c2f186430b8514a09b21d42efc8bf10b917762ef85690bb9412e42f88b50f99412628f81730aa2411e3e59045917e21d2821c3ef0829214e2a484e28f4b1e9442950418342289a81fc14502a5135626d84d50eb940f62a383a707e611f422d503b8e4a40e611d8322a06f0e9c22f5035874e1514241845aa0671514247852f0ac140c63928752a05f0fcc21d502d8a921cac3b8902b84fe0c8a814c75d0fb221f4468431f82ba0c2a18ec31f0a260c72813c165032118ee31d864d0b21409631e864f0b21408e0b4818ca0431a6c34b8ffaa03f14f427285190aa5407605480ad0a293a4e0d281bc9c873a4c01a802f1c853a4e749802b1cb1) (q (ReplayFast.packedGroup 6 0xede2a4915f236a28e487d877d16ce1dcc5b583b703262b4c0ad877b16d22d6c38c832b23463c728dcc5490e560d3c3b8515fa1f61df45b383b70a7a1dcc5b5851d22be155443a88bf0f9621cc464881d14720d948dc8b5b02ba1c640ba812d23762d940998b5903260bac56982a706560c2a8ddc4a7237546e687d915f0ed215248dc8ad302d203cc0c851bd8742138a8ddc533098946e687d877d16ce0edc29e877316d614742aa8875117e1f2c51c893d02b605d409682f502a60ab4043811316b207348d9cfb905a23db28afd0fb0efa2d9c3bd8b6908de457a5afc4a709890ede87d877316d61df45b3851d0a7a1dec5b48365076e46cc80f855516ca11d423b84a716c22d7c29991b7870e13028d9c54923662d6c8dac72b069a1dc28d9c875117e22f45b587190e761a6479451b189020fcc21e4f1d8a3a14f443988bb0aaa1a9439d4f178b52195a1dbd0fb0ed219843be8b670ef62da43b98b6b14720edc8af851d0a7a0d94237855510e621d443d8877119222fc43e88b5109a1f2c45688410e1e1754354862706b62d8478b8f2e96c702e40bb43b796d6198428e853d16d21a143478b6308de3c642aa887310ea21ec43b88c9117e21f445a884d0f9622f44568841076e189c3518b611e2f124c5af83a309d20f34226845300da13cc06d8177017204521dbcf1916d22dac78e873b0d52196c32b85b309e2124c78b844d076e2d7a8d7c6270e7946b625384c0a35721f443d50f18c1e1aac87851a982ba05d28d2c5d50e1d467e2a483570cfe1dba8c9c5310e9d447e2f6911ea18f171c2d490c6a24b1dcc38650fb86ca1c321b3c3531fc50d968d28ad30a860d945b6919f0e3e2dac3958b5b224a2d741b386d7033e28e45b390fb232622f445f87d710ea455c8d3c4cf0aa546960c98366a347232440e830b054e0d4c17a519f9472467c8d18b65127a1bd437284a706ca2db449f83530a921dc417c90f90d0a16428d1c36516da1dcc5b5877d16ce147436b84a5203e139443a88bf10ba22f425b916f02662d6c5ac910f855a443a8cfc36516da15248cf876ca3433eb47bb82c51f85467e1b2835316d9467637286f523371a143458590a3330d4c3b651978dce1bdc2c851958cfe1daa8c9c7130e7145163bd85490dc61bbc38f9144a24b0d9c892819515a544968928a38a2bf1a3c5b15125a24a2d9437c86f122be2daa892c36516da0cdc5ad90fb02c60d9c36b81a116ce1394896812d02662d6437986e70dee2dac38c9124a25b1294896515f86ca2db4399877f0a9224f449f833d0eda13fc367915f0e2216ac3805151855a0c721b3d15106520d945b6919316ba1dfc1b35193a2a246461ad8f14a2df1c6439c5161855a0c828a8c36516da3cb478f87070ef61da47928b69229b1a7479451458ed619c433b8590a2671504899513d919221ca897c541225d44d62a5833b031944ce2a98873119244be3ea88c7225d448e2a09160a1f714942958b650de22daa1b2ca3921f62d6c36b912316b20d945ae832d22662d942528525026644d48a18ad316ce152c0cb911116d6442c89c88c3099a21f443184b6a26743ec5ad832d02ba1c7436b86f116d614ac88588bb1192207418f82a705ea44c41a88ad2a26314ac8994365a1f62d6c51c815d0e3a150436b836516ca1bc45b5852b227a2b4c1989130a28315148a8513d8a5606540a8812d22dd44ae43e87d102e944a60b380e903150d9687d8b5b1472448c5ac815d0e3a150436b85250266450443e88c322562dac3c3912915a6065419d8364a25328e429284a50dae44a45b384e5228a12da895ca390a4a1ce2891d0fb16b628e40ae871d0a821b5c37986f916d62d94291913d16ba44ac569912922462d9a895c5230a8244ac8a69141894a1f44431886d02f212dc25c84f7080e13942738b6116ce2d7c3c89032a27b1be45b284a521f62d6c3798b6b0a461bdc0ae871d0dae24f4196910b227222ec46184cd119221f440e8863061612dc153812d02a60b9c02181d0a1f74504569913d16ba43ec5b291351471463e80f918d86ba21ec43e882aa27b44f451c51858bf21c4289bd13710b9460e19a8364a27b450456990fb16ca1b5c8c19185227a462e0968150a31321cc8c3c8c9118d44f687d913d16c9461687d8b650dae06845b384e50a4a129480f8875117e217425b8133066645fc5ac518396ce44a62a29128a27b149425286d7227945f629b86470ea145068ba914121f62d9436b917d16b246061a3917f855a0bd28beca3922f704cc8a15175868e152c811516990e6407a87dc6d70de22dac38a90fb09f2145c2968a3916ce1ce445e88bf0fae21d4465917515a6064c8b451758e2a1ce445e88bf119621d43eb916316ba06748b450fb8de22dac36b917502b205a45698a390a5643ec899819d16b945d68ba90fb8de22dac87d8b670a3a1c5436b8a390e7222f445f87d710ea232c6cb9168a2eb06748ba5179849216428bac6f116d643ec5b3851d0dea1b9425385410dae24f449f8b5d2216458c45e8ad3117e152c1a3887509c6154c2748b5f0752414c2c885150c3e0c8a87dc6f116d61b5c2a28a3922e22d748ba90fb15a645de1a39022a2eb14ac0cb8ad302b644ce1979132a2e707b417d51718a8a06848a8516f82ea45343e8516d86720bd28b5c8bf0fae21d446591698a82) (ReplayFast.packedGroup 6 0x1f563c1870c8eb3147c26ec15b0a860cbc8d3920a898b259488a890b02b62fc42a184c511921f544b28365179213749078bf30eb2133c27284e902fe2fbc5f480db094e1bc429a90a90286363c38784c1039a0f6c82b83df1b7a083c6a247599216056c5f88bc9241e2fcc4b3890b02b62fc42a1851f1792154c43a88bf10ba3d7c3878877116a21043e592111216056c5f4875907420e8c5f6854709c6129c5f78867826605d2262c51f0f9221cc80f8bef094e1bc426244dd9792242c5f8815b241e2fcc43384dd23de2fda433c4e509d22fbc5f484a70de214d426091b70e1e415c1ed8beb08ea37d226ec90b02b62fc45e4920f17e6137426c886712cf11bc6c780f717d9219e5f8851f1792242c2a1855310ea22fc42e8f5f0e1e21dc45a88410f96056c90887598baa242c0ad8be9079a01b48e844dd97e2147c48585430aa621d445f885d1ebe1c3c2ea8def06520be40f68877116a210443d887d115a1f2c43988c90faa056c9078bf312c6259c182836502fe036c6c784dd09ae1d6438287030d5248445f48601079a164c2d7820b21263d9413c8f5689bb2fc4485815b241e2fcc28f85430aa621cc46487d502fe036c6c78875117e21747af8877116a21043e5886709b9363e23a847708de2fac5f4903d17d9137648585431b1e1c3c17c81ed02b6484430085af17d217541b291d509ba0f341058daea423024c8e8d1d102a547561d08365076a0e8c3008bed0b5e151c2718df31b62044c1058d3c9b1f363c6c98d91237a13727afc6f123aa12945f74def92162fc428f85430aa621dc45a884110ea22fc42e88731192231c3ea815b241e2fcc1b2818109a6136426d91d50ec21c3c33185d517da0d142a382f91bde138c0f683a717d2180423b85af079a082c7af520f8a3e1e0c388870d0bf21b5c3788be917de13a4906520185d24804175520d826644b23cfc00b10e21e7a5b3c6ff16cd482e17e835ca41316a42c851178a86445a903c32f06b9445e26d911705e9481625f83ea898b14d40ba812d098943de2a490f6a40721d445f87cb02ed480602681d0a3ff03dc81a486390fa218a426c8c9109947f639286f30e9d47ee2e38690a25f1e2489751f989ea13b40ba51f7825a04cc8548c10a3eb0b3c0ba50a9894e42a28dbc4a7236d43f625390fc915322ac45451f38a6e191c3a551f18bc21c228eac6d70de247545f751ef8e4a0d248f351eb871a13028f3c5490ee61db28f2c4a70a6a1bfc262490ba3ce47941b2890b222a2ba417e91eb05322bd288ac2ad0de60bac17491150e1d47b625386f10a6a46da8f5c7831f8547a6379870ca1531bc485451df8f061b0a5b3c4a70a6a2d9a074c54b0326062c0aa815101d2477a8f3caed23cb05a4392834b0646476c13b82f8a3c71e0c8be51e18a6e1d428efc13b231144362a1910ca3bb129c5b3502d869205a481691daa053150481451658a8245928edc54b02d206428ecc3f30a29369629e851d0e2a369287dc7d110fa230a814d02903011de62a4877921f5475e27f85010641475609984b6a3a703bc08d50f7869243da8e8c12d02e947060498154a313021c03d8026903f22fc40f516b894a0de42595167814e009a897c54509361582416c82f1059442646788519156214287fc6470932110287dc71f0ed9408e37f85350e9d36963ae91890aa51e2e3c58b6a96db152c1a7902296d714c42b24b67828a13125acd05316b1153e27484770a9d2d7607a903c96b712ac28a4b59868a0c8419182bb22f12b4e2e586009473123422f44958a5e12542b0493f8f221c3249ec3791e650d965ae819d06c90ede2d781ce86cb2d7487d878716d61e445b38a39127e2b4c0ad851f076e2db41b2893d02aa0544020812d220a2d6c8e690ff055a36946c98b59039a0b4c6c4510582b61c541988175220a44ba87fc3b716da1c5428f817522d61f2a49fcb5d127a24fc0a88155008243fa881c175220a231a87fc54b067643fc02f818ea1ff152c19d913521fe05940134b6981ee40f25b2c2a705e92d7687d8b5d14720edc5b68365127a1c3c8818ad3065e056c5b28b6b0e2a14ac898912f1192209c3e4835d02ea04b416a815316b244241774b6582b60edc5b6832f0a821e143c18b6716d2147c8e08b5b0e3a44bc89988c909ca1f244398b650a6a459a8e0c3b716da0cbc1b2893d068a0bd415691c116b1469e413882b119221f43ea887b234e06028e0cfe11f6a0b541698ee723823da288ac5af02820742881c19316ba28e41db8b6d22062dac38a852b222a2b4c197815b225e23243e49177a31605d2872c4a721c944565ae83b716da152c8bb8b5b065a0d4478f5103a1f61e145b3911522062b4a3edc82f0fb5473e15691cd868a0bd288aca390a9645dc5ad815d06ca24f40aa8151222a01045ac81cd23973c5479582d31dfd472629784970ac5471e1ae871d02c6209c464912ea38b22fc45e873aa387209c41588c910fa1f5443d818109de154a8e0c04d039944368868180915f22cc45743b786ca0edc5ae91bf8efe1c321a1c54906860634289876ca27b44f43ea51b58e521c9c2c851a389561c9c36a4b618b5218021dbc36521f61dcc3bd877d16d62da45b3853d0a3a28e41db8b610c4e11d42aa8875117e1f2c42488bd0e761cf427a84f102ea104c096837709622d948afc4a7098d))) (q (ReplayFast.packedGroup 6 0x152c894485d87b2138a247c85d033e123a5fed11b0e1d1fce36e8dee891f13143f9885d24562fcc5fa848f17d6196c313905f093a13f45fe8f3aa4571e348c252298e2a1504252852b0e6a22f491488bf096e232c266875a891f1514297848f0ac548a638a852b229d258e2a286610cc62fb41d3848308b213f42b1485d8fe613145f7896310ba489e09691f78126054a816c7151b1e1ce242ecbf109ca2fd4295853d0aa621d445f885d0f96129425b8bfb17b247dc890902d15d9448629591fe92c72fc42628bf517de1fcc272852b0a7a154c43a88bf117a17e44b1877b17ee1c54912912092c7489c0998bc90bf21394295853d0aa621d445f88bd12ca25a43858daf0dae258a913c5f909ca14ac29e855310ea22fc42e84a5096e489636b870ea43b1dec5fb4bfb8a5646a23f9cbef0fe6067c5fd4bcb8dba2f2a5fdcbef06ca2fa42628bf50fe648645f985d70a8a25a490e84010c4e0de432d8f4117f63cd290ed1c917d537be252852b1bdd486e43188c2a433067c7b244958a8a12527b2c78d0a8a12842b347f397e22fa427384c517ea14ac1b287f317e6175c43d847710ea21dc45f88b50f9622f44208f6517b2057438c81750e761ce409681330962189c36b8bc9078e2fac1d182ef17da41c42408fe49ecb13145fa87f31eca1b745e4910f23ed2db62958b6d02a22bb4908c12d23ff056c0ba51f78f26363a7b2c4c517ea2fa45f8852b09ce21ec43a88bf10ba129425b81331792443c7b251958b5e18027b2cbf50a562fa42738bf110f621d445f88bd12c7442c5fb47f397e214f45f484e7094a13145fa852b12c61a4c2a9887310ea232445f881d10d21f2c45e8f6517b2057438c84f702ea1ce439d8177025a04cc36b86db0c0e027c2048bc90c66224c17588b7054e1fcc11b830e9ecb3d945fb91558ef643da896c715224314ac39c4f65898a2fd45f48f650dba473c5e44f65898a2fd438a8bf109ce14ac29e91209bdf1ce409991549b5f1c3438886e7223d363e36b870c980745241e34bfda3fe11a45f64bfb8b5a0e5a5e5c52b241921ee29e85528f3705140a846cd88d625ba1dbc1ad076d131690b8365225a1e6c262890b05323062262d12d0f3613141b2887b05fa2f2c7b28b671b5e1b34272829918252f2e5e5836497b71c8c390859090f744b43cd84c506ca2f2c43d8dae97970a645f149778a02144c3a94961916a21023cdc783232a1e6a4afc64124211e6e3cd895d8bf21e0c388487b865a257a3cdc365098a44b43cd887b0f0625742a28531094215824aec15d17fa47a43868bd10de247dc60884e712b921ee4858be08f371e0c43d879b05fa258436691e917ad258627284e917f62d9c5e5479b8f0621ec4b0879b12be300c57c84e923d237bc5eb496182ba147c1968c0309d247a43868d8f17ad1e6e4b084e90d9a25e44bb879a92c3300c4afc71d0d9a13348b2487b8a3e14f43c18be717b613a42a9887b10fa20ac4af82fd23d22f1a4afc96112be0d74197879b15d51f4e41787d2a25f14c489752118c6a1642463c8c90a82231c3ae4b6b8a8a2daa3cdd211241d1b360ae851f0a7a1c74196855310e621d443d88c9117e21f440e88c70f9620ac185830d0eba1d7c8d48177241606ac09186cd0c161e6a404c8b31011485e38f835323cd48563c191958e3e15248ca512d898a2f640ae92152432152438f87730ed6486c5f885310e1a1b5c37986f10dde1d445e48bef0c1e196490b8525206644b42738be8a43748643b984c517b2057428f870d0dae1bcc3788bc917de485c90d521997ee48642628bd9242a2fcc1b2922315da147c38e819317a648748e08be8a447147c38e922182ba0cc4899d133243f133c2669028a43b150427484770bae153c4398877119222d446388410eba135c1e6806d02a9485690a921992162fc290ac51f0f0613145ec815d24322fa42fc92151792485c38486d70de22fbc90dc4e52259486628f815d09d21c3436b86f30de22f245f7912d242f04b409990a917dd4856379870aa4271e0c8f452118932064c2a580f3031605940b39189029e43d408a520f832641462a580f30236062c03d808702ca41428ccc71f0a9246628e8c5490cfa1daa260c1930a960d54260511581721062888c0d3004d12d625284b49b7b152c29881970ac92f4e0c9854b06521306079818e871b13048db838d0cb12f3e27185c90c012f36330903692df0e8c1e644c5898a242e2a2819f22211d660cf905e898b242c26283650eb225bc5e6911517a12f368fb82fd02b647bc60e832f2416443441484db117e45943e591f892bb1b5c3788c1112b714948964759898a242c1b2895d09ca13a43ac91d523a2256c5e78bcb0e1a1c3c2538535215246dc0a184c10f062f340e683db07be415c5e984751b7a35141078df4a3ab1bcc3788bce8eb30bf43ac91ef1806305c25386f10a6a46dc260870f18160f6c82b85f91bea11d4610495d921613141b291ef1bde257438687831eca47461569115212706b41744f6585322f4a4aec51f0a861b5c37986f10dc61bbc4ad895d179e450c2528553025a21d40a88153117e04340898093010e21745e5839d09660de45e68537087e10f43a2863b0a12140c7afc7111eaf17242714def8a3e056c3ac8d8f0e1a1e0c6d7c2991841363e36b86f1241a305a4b3c379078d) (q (ReplayFast.packedGroup 6 0x4b5e2dd90a2a5ab214443c52d388ce4932963cbf117de295424780970a32139443d88750bbe054c09692c7096d4b46345868522314b3e3078658a59b143c3a9441586ee1052965c851119e1d828a5c3790a42452c25a52c980960e6a90ed18510824872963c6d721c54b164b083c8a5871bc48d652c18a1e110a95fc1e90ba54af642587cea57717fc2fa839aa5731cac3b652b797b6145295ac5d507cd4ace2fb90a2a5630fd42c852af86a2496a956c2b10da94aae278875aa55313d43ae52a7848e0c8a952c77723314a8e18d8514a5431a3c22e529f879e45268a484b2a53b0e9c22d529ba3e24a665ed874ea52f0fdc21e444f8746113a94ac04507314a4e2d88656a5230fd428a528f812a17f408e811b07d6012c946c0a701b14a2e3c68566a50b14c4942528991a21f640c252878f1a1582942c7850ac14a0e07b845ca50303dc08d527f8d021172826d04d096549f625a85df10ea21ea93dc379096a104c4258860a4f3198c9378bf6a4ef12d42ef88750aa1300e2908379180612d23d2c44d0d521e9445652758e2a1d72939c5fb0e1d49c68fc8738a4df0d5c8f3526d855e04aa935c5b7073549a61d18452a0d33a4c83482a4a4cf0fbc22752658b363a4a931c551209a12da434c79f10d149862d6839aa4bf14ac8b7525d83c20a4292dc1e105f149660f382f8a4af02ac06c52558c4e1aa2929c0510b760752928c71f0ed9493e38f876aa49b0fbc226524b85be087c17b5249855a0bca8d7c51f0dae1bc48d78bf4a48f1c3c1bb85d5078d491620984f10e75490e8d69241809e0e6a91fc6f10e1d002e00580c2a47b03cc1a3523b8dea48360ea822ea387078417951a78efa43da8a3c4210a2944fe331844ca23b17fc1f551058b5a0e5a005c00b0f6d439e3f287b90191438636b8734a11f010402284c2a0db018c271504f872646b2824c12d22bd41062d88708a04f14b42b04daf8c461cea51cc70707be46b2420c73310812326372911c917f1dec6d7438d894e0e3245cc525241922de28e9146916b14ac88248b38a7a470a455c53d234d228e2a59026914314f4824489d8a3244fa44ac547147106f62d381bc9123069c87348858b3e4382154c1ab05512206103904e90fb06a48474871834a41b2417c1972081060e2a1818283b3069c0ec45578a7a155a155c1ab055508de0d48236846706a41194235835208d211cc1a904710e061b6838087070db41c1438586da0e120ddc1a5037507060d281c0889f14fc22744b7894a12da259c4a5096512e625284b88aab14f42aa475d8a821d720c3c543030d05fe2a1817e830b150c0c2475f8a821d7a3adc5410eb51d8e2a0876288a714fc229444d8a7e1132228c53f08a106fe0d281be837306940dc4823905e208a40ac82f1029211643e88448fa321f43e8400b9166002a3d6c8b30f59206645988188f2f22e43cb4833917220ca3e1c8b90f851f7e45c87de90df22e444a484b9156212a408c8b510211e6645f8798909322fc424480f917e203a3d3c8c90f4d0176464805c903b232440e4825904a228a436c8251121216641288589077209441d485790e2215a3e0c8710f811ebe43887ae8f8b22843e24573916e15ca435c8b711391ef645b87bc8ae722042b94869910a15ca27bc86f09ed211643684f68f4f21a427b479990d613da1f8c84507e101763d3805c80171e6400551db8b86077e0d381de8a9f14f42a741818a8606022a8c53d0aa146de29991b68ec315043b045538a6a154a893c549224d47262a291c88f1715143c550ab807642aa3fac1a90fe941ce0d9907291370b8444d41d5835a07520e9c1ad03a50e5e1b88396873b0dc41ce46d589561b52095c4ad0255073e0d681ce83a306b40e841cd835a07322b2c5450ac9158e2a285628ac315142b044c3894e130a1ffc37507fd0e661b8839887370dc41cd445b8a8e116a2b3c5450acd0ece1b983b2849b06c4126445d8a8e117222cc54708b1117e2a3845e88c3151c23047718a921dc23b5c5490ed50b060d982c0831f152c0c7418b8a96062a0c6c54b03191db62a4876c8edf15243b74347868e476a8f3c71f23cd1de619e8778a1df06c4877506b836241aa91cc5f90e1d447e39487270cee447c8cb870aa46f0d440c8c54b032148d61d484e2a45f0fbc209522d87e611028f5c783223717e43844553894e1bec8f544c7898e123c25387cb0aa62fb23e5c547074e138a2a9c48f17e2131c2628bf50aa614f4295922d15da056c0498153025a05d43e587d1117e21f443a88c30aaa2104237911b17ed48b626388bd83264702420c7570e2a1e4c39c85f92449154e2538e230e22138c2fc83d5074e2fcc7fc846f17d9131e24784a70aa62f2437c8145098e41c41774553898a0b0c5fa8bf117d213a4295853d245a154c43b88b5108221d445f88bd0f96123c253896506ca48bc0c98aed02b605d4096815300da021c0e692310e721c545fb85490ef6138c5f99233874211dc2eb83cca4630b5416b8f5c97fb1c545fe522f898a2fd424784a70a5625944b48d9702a20554271812d027a050c0318175004e056c6f78aeca45b2fa4274853d098a2fd4295855310ea22fc45e848f094e13145fa852b12ca25a471187110e1a138c2e486d70dea1b943008739223e44a638a8bf6a2371dec5f9505f82a2055409e91889bdf) (ReplayFast.packedGroup 6 0x4d0e0d4825103794d068048fad059a3dda463c8c70aa14cfe2da826903a94cf607a818aa6770de425a5339a436442a99bc0a104654cd619a9038a66708ec135480b90162002998c15d0a5605da997c3a7090a0fa28ffc51f23fd4cb637e874ca65705740bb502f8c8e40ba463c8c710e54ca63e88820a64f14dc323843a902b12dc432881505b54c962fc83e2a23f1db488f876ea647444c5fd53178a4a4c5c80f53218932045a98fc2bb055a1c0298ec0b1004d0fc644183f0a63703fc23053198e2a1fca85ac61521694c5e43a911323fd4c5634086c4a6270b1c185530f88fe1172985c37708794b7e3c78bc8a5671e3c8c2528f8a32154293dc5c7236949e6123927183d6009a91dc7110e521c9c2e385ab0b2148a63c391e8a253058c198871d22653cd62da8bf7809207520e3c1c7044d17de2f585f70b212fd62d88bf38c1e16425f7c33306c52fb683a838097d709241914be9a36a1db25ecc62714b12f2619c836296d720ec3f34aed8d121a0c2c84a558b660e6a247c133180503ee07d923b22ba123c91d80fb0a5a295482c8bf294ab2fd493c8beb24761a4c4b2c6270cb63c9a4b1c15b03011e061d984e2891f48ec07d8bef0f0215945b5852f17ea29545f5848f24e2258c5e486dd201218647f7837920562fa24b1d27101f648ec3c085650a5e2fac5b58bf50ace2fbc0a084a1093a2fcc32d8be90732189c1bc900e8f0348ec07d915d24f22fac5f7923b17ea258c5768a55091e0544096896517922f643c049659bde25924b1cbf524f22fac5f7923b01f64b7c0968a5517da2f2436e878109ce2fa43be878d17ee2fcc4b1862724511e0636e852101f61fcc25b871510be2fdc46087810e7a189c5f94bed97de49e45fa92df14aa123c09680fb028244a45f6927b17d20e645f58bf5247603ec79a878d17e53cd61bc86930c4e196c79a527b8906025c1d383e525660fa2894ca5502b62fac91d83ef24f644a45ecc4e717b22fa293dcbeb08c611a42328bf3251e2fa2894c5430a42129407d930b17d20de493d84b50c4e216c5f987a70f0244a2985d23b17b125a638c87a692cb25944b4813b02822954013848f25c302040aa527981f648ec8e4527182a248ee0cf80faa43b16dc1cb52118f1a4bb2906c30b104623128dcc77d0e1903ee93c809101f605525f8d1ff208e21ea5ecc09702a9154e8d5887a81f746e452a8bf10a3e03ec5f484e910f621d4889812d25c10d3e37887d481f746e40a680fb02862f6452a84c516ce0d3c2a985fd241946e65ec90a901f52f665ec8bf497fb1cac3b84bd997e214745ec8be909d221ec43a915924f20d3c2fd92e917fa2fda5ecd279012e0d3c5f8851d14aa054c09692e10fa2230c90e422b83c208aa1c9c3a708b10d3e07d8bd914aa0d3c26281430a6a1bc48d6839325761c3a1c9cbf317e203ec52a851f23722fa42a7887712c211dc274834f0a6a1bc48d68377094e48445768393247548465f98bf117b2295428f91b917d2153c43a9113242148ee2a5815500da46f41e4439381f62f640a1834f16ce14d437891ad072607545f98bf114aa147c8dc8be90a9e21dc4b08875222611dc2748377098a04b4253814d23fe2bb42a5822f0baa46f41e351b981f60d3c3788a5521c613125ecc0fb21520d3a263c09702a50d3e5f980fb17e22fd428e834f17b204b40a2814314aa2f24263902b17d2153c43a911322b246e436b9270a3733f0c38790090bea0b4c0ea8f76a35f444c8ac9270a05717fc3884bd994aa0d3c5f88bf317ea147407d930b17d2153c43a915917b22fac8d7870c97b314cc8dd84c30dea1be41ca8bc903aa3bc47e182d11eed0d3e5f88bf317ea147407d8793261e2954263923b17d2153c43a911314aa04b40ba8bfb02b2056c5ec8aed0e560d3c8dc902b032148ee0a181450bfe025c91d90e2a61f05445f98bf117ea147452a930b17d2153c43c88a910ee258443a9159109211dc27480fb261e2fac31391af16be457c38784fd06ee175420983c70d520fbc1d0866117da1184988c10b08b14c3e52a84c701f646ec38391bb0df21bd429984c3072a0754986c091045d4c2e2638bf117e62fd428e80fb21fa438c5f58475235e4c2646191ab0aa94c1e0408152a60b0fbc3d353038c8e1264363530180960e6297fc51108814bf602592fb8b6e0e720b3c3a3249903ee0b38bf101f64b7a97cc51909ca11c41bc9276a5ef03c401352f58bf61c2a979c39d0b66110207dcbef203e21d42ef8bef0a3204b427284b70dae2954939848e81f303e407d8026a5e311fc1f9927ea5df4b043a952ed8bf61c42817c47f205d425e2b99096a5d7181c3d352e98ef61c42972c68111294b1e0f1806aa4f3131c52a4b6d8122055a0b3cb6d25ca2fc49638be917e62fbc28c896512d2153c43a911302a204b452a848f23fe2bb40aa8081008249e407f818b02ce0494013524f8ee6493a5b6cbf1258e2fa45f992e517ea2fbc28c854f10ea177c272911314aa054409684b717f6363c5ec8b6d0f254b9e0488154a5cb2fbc9638be917e213945f984770a32154443a92df025a295488992e1a3fe4b82971c2bb0da94b860c98aeca5bf295424792dd8122054a93ccbf1258e2fa45f9847717de139428c855110e621344b2896917da0e8c93c845301b60d4445152db8bea164296cd1190e1d)))) (q (q (ReplayFast.packedGroup 6 0x35522c9c5c303be016c13f8d4e81470024a1b824f0586164c3ef88010145164e0dd85a11c25028e12780a30b260a723f1c6930a8e152430d82790d2209fc2df85c70f8a1a8c6b794431ba91f166e994431ad9164e34985470a92384c70b86a30c361a442e38e0e814708d401cce1704fa380a004d437049e0b0c6ad8d750012099c01c80a28707373c13a8e028147028c14f86991a95028e08780a2846b0d6c6f6403984ce0b0c6ba824f0072028e14f869f0d3238a201cc2c3049e00bc0dc87e50f5e099c6ba8039076a041414f80730d32015c6b74039849e03541c14009858650dc6ad8d75284e093c13680390fba1f9484d907b10721ebc0048e070b4e00f405182350b260ef470584310705164e1c0840107060a7c039869f000a378429dc60b046d0e0e2a3854509460c26349829e846b01b427083b507ca0444082807300ae358a051c24f1c0e00f42d386231aea028c127830901aa08d2184c24f053d08d62a385450d261a7c2518de11a8a1fd40808d6a8147381c1da838307021294290853b1bba182c3fa8235046e001405280a3287a0a7c34f8419108e1e9c1848e031ad20a046e7400980720b0c02584370b660e6c1da85931bbe002201cc2c3037200e40dd40098b66012c21b839b1a9a182c1cf82c30fba1f8c83d87c5046e000c00481451a5d164e16183b51bbe3534305802f0b2643740dc4ddf8b361a742e0938b0375164e1da82c3005e06e43f287e70f5e21b42c9859b1b0f1a746c1c5c10bb5164e2c98d4d9bc60f6c6f08d398d3e0a7a2c9c3b5046e04e600280728013012c21b839f073612bc0048d3907be378a004c237001204e201cc5a50b36169c2c98029005e00e47038437073634bc30c8e3327ba3532697cd2f07be360a6bac1a5049e200c3ff87e120f606f40dc81bb000600bc01c85930ad6166c2d285a11b0e099c11b8ddf1aea379421b84bf269d361e6c38e2ca88f016ca1e544580c2009a71bcb7d15ae389e1978b8c9b0f352c6c38e371c4e12fc9f7544380b6077aa20d09b03b150fe2e385470a92183c3558690a10b426c842543d8b8a077aa04c0a1281150ee34993f2a87318fc2c85437a84e36da8edc05b23b550d62e286992805509ea138d5aa8671c4438685e1232d50c616f8152a7bf1be49ef528f89ca4a3aa17c6f30ea550b62838505055a0c92a15c4d70eb9509e6cb810d284d50a69118a44a84f365c13481c30396044406a84e102a605149a783e51c26350c7058e07077a102c5cf5425972e2e4c2338b90a8471eb4401542183be176ca0fc86d0fe15076050880b90160a6a6fcc035037137066e08df9041a36caa0dc2d11ee9370610482171b81506601b838120ea0302a0bc251282b00bc749506f8b42503c8378632a8231704a085413813a5022a08c59b2716503e01a8e92a81b41fc1cd8045045d502e1ee907ea813182c14f880b901608daa02c05b2809501e14f909d018550162e19403853e421c0ef54018ad215bc31953ff80e64ff641d87b0a7f7027411b53f98f220daa9fbc19f23914fd64f289e3004d33e60d08150868f03fc1a34ce7833a0d82670cce719c211ac67c4cdd88ea337266fc46908da337a66ec46f08ee3372673c46708e2339a9f9c60f0ca94b0e29a92c2a7e319e41d68458a56f14dc95b53ef87be16b4022839ca7bf05148dd93df22bd41062d49040a7db13a42358550a7d704940578026a74b13a49d253e989d2155a9f3c4cb09b2154489e8180a7cb11bc33193e30eb6133426b855125aa11329f1c8cf11a221448d5844d099615429f0c0870286053a8c6c51f231a21ea9efc70f02a64f7602285ad07be0e6a9edc6150b6a099432c4f439e8e1a8c7a153d984c6012406c53d7821a044c21e53d584ca4eca72dd3d51ec63d4c1018e5aa7ab4f540fb820f1cc94f5673681f91f094f4e4548878a7a314d429b90a2a79f16cc2db874ca79b083410082191ca94f2e7bb825b1d654f267cc82511edd4f1e7b7825b1d554f16010801501b14f0e2da81d0a4c7139493153c1860e3e829dfc19503191e2e0d0878aa77b16e40e753bb9eda096c75453b9809207329dbc15d1171480e901855090270b6c8958812a76b00740a353b38b6a073a9d8c047028d4ebe29480bd02f14eb69b08e9282f714b42b2417182e213bc0bd53ab8a3615429d4c04d00a2130a9a2d34510e94e9e2f2867b0d894e9628e8550a74713fc2808322a743127c2fe83e8a73f0fec013539d88ba14440c8539b808e012c261539980fa03bc08a53978b5208a29cac1e305114e4e07580ef004d4e46044938f80fa009a99fc049267d4e369298228a717176c9c4c86d0fcd4dc60cc9370a70f1c7446353858a1e10ea078c3af01e2116a9c1c59b1d26436c0ef535d812a4d729c0c6dd11394dfe5b58380a6fb08ec138537b8a6e194c3a853798bb601cc9bbc7af111d4dd61f78450a6e708ec18e513f88e60fbc1d1913ea6e30cfc079818ea6df12742b3536d8c921d329b5c6270e321cea9b4c5870cb14d9e42288c2a29f453c25b5365849a09fc9b1c7290ee14d863f087b6a6bf18b439d535d8bfa4d6e24f83eaa6af4d5c128825b1d394d5e9ab8f58a6b3094412e8f9aa6af094c7485355809a4d4e2dc81d4a6a31924136534f809e428a9a6c4ed10f54d2e1ea84e2a693146425b534788e6452a9a2c8490831) (q (ReplayFast.packedGroup 6 0xd412d820906ca37e43f287b9018610040488117244208bc2ff84a2a2db356c1ac916d03ba0024938934f0d7a16bc08b9361844648a29a7c70f05c20bda938c1dd001249c414186c102264cd66ec870ea4e31af42d7821f022e48a602181d0a2db0d640ee800922da4884914800905e236840488364a4530d6400481dd22da48840a682e6a443045c69986bd045e0d928b6cdb704c2384a8b0c2351c0540e63d7806e9c531ebc3f24e1b8afe19626ecc2e502a5373e3de80e29b97094ca094d718a0e141481c49d3847a009a004c9d31b96002438782e122d900264e9833900120be25b0c3ef0e2a4f92004c0091b9650c417a4009801207cc4e983630f1e372c0e585cb0c021c1c1b081c92452141427c806114720bd495682af05be35c430083df021a041c5b0827127e60a3a6e5c9d3001237046998d3f86720d8c1b08707029a0bba699cd3f042a08246994d3f9b66082c69f4d7b8a0a140c33a86209ae306b411f823d04c609940f8837109f2140c2218d7b1ab6386c7098d711c0d274e6cb89d30012372c7118dd9029a37b46e78e0305e21c1c1754dcf801207f46e74de3a87e1ac40ee4dd9801237b410a8d429ba30b7c17b4dcb9bda085c70749d38a0e14141949039046a274a6c4c027047a09aa6b7c23d24e1274e6dd83290012152c4e9891b1add274e1948dbb13a60cc44c88dbb065200246b7c2f905ea07ac1578d6f1b2608246c482df02a135be28385031ade054c0a08027047a03ac06580b69adf141c2818d6e93a7002428385030a92274c6cb8ded05ea08541578d431adf04346b74dbb8a92152c4c989d5066224725b0c50309f2035421e844307c212645b04dab8fba41ec3fa4da19b4236ac1048dca9b4307f40fa8db29ae312c420893f49a6f182411b4bb1827649b25d6cd8b03fa364a1c1c38303ea07fc69943839a6e082c6d5435f8c0a18ca01cc5070a0a4582004c35f001202e401c838304d6070c0e581c9035a1414283933506b2093c7018ddd013a141c281880b0c062ec45d6435f8072388c1af8d96976303ac05b4383870600e4004824f1ae20d641618dbb176236826ddcde31b752ec61ac827b04ea09f41af8bb09b430d846c4827b04ea09f46fc8d631b1638a46d14d71870600e41ac824f04ca380c13d827504fa2ec41af8d631b42362c6e88da291af235c8c44bb19c7635c46ec90b9288d0e0e11e823f0a0a141c01c9335001202e41c19221176209ca910c329070608fc0d8854b269e2424910534fa69e0ca41c1823f03621524198895924414d3e01c83290a0a141c99a8383047e06c44a2922185ea0be415881ed0b22436e2d88e2d8b521c3a5d8c1b10392072c5d6c3290a962ec47168909175938b61948549066225645d64bb1865225145d6c2f5055e0ac40f84b838a8e15242a2854b175a2b745c1942917610e0e194803903860d8471683829c6f0ed4719c401094538b613b810704490e0e00481c3017209cc0f083829a5f0ed42514383844e50fc14840399a5e08d401c80090172093c161826b1c0609f413d8e171b6e35a41c18df91c53436ca234d2f9a5e00e40488de583c208926f1d0ed1bf134be01c8009017209ac11d8d2e9bc307941134ddf89d232a26eac51d2251374e9b080be9aeb15242a287450f2500e601c942d047600e26b6c7b9017d357e38a91329a5f2df42a28b970a922e742a58ad9244628fa01cc1c31aaa380c00480b90392070c6af8d55035a141c28185451ada49b46ba80391ba6365c0a9807b020e02dc0138d2f2446254a6e9c5450a92292452791290a3a146c28c8a4d1486291c37f91ba8073093c132827b00720e0c7098d691ba3016ca1a4d758a0e49b40e181ad001202e4281854b1212365c0a98d6f820e462411e80b69adb152c00480b90392070c6af81ad0a0e140c16f82f71a9a09d40f681eb016e09c46b689091add35b628282df05ca1b5409681c3039206b42a48d6d12b235be09d80269adb15146b689531492409445a8bbc9adb488c89488d70a3a40945264d6b8a3244a26afc1c31aaa28f40e18549171a151c5c1854b15ae15145c380090172141427c851f02b644cc38a8b8b16ce2e1480f887320c6461c0c084db0ec2198c5c4864904e21d4c17082f504ea0bda6aac5490a9638dc2a4854b1aaa2b646aec331173935562a4854b06560cb45734d4d85020bda6a5c29d100635163f687c69a5f15244ac918902a51f8e29587192441164e02b806e86130164a1e41bb8fbe200414f40a3814208da004d437284e093c1618009014600bc0dc87dd0fbe426c40081bb061209cc6af943f0b263572184d427286e002405182c3049e00bc0dc87dd21361f7c40081bb04ce0c223e2c05903bd077628285490a8a13e40ee43098a0a15242a284f905360a7c1ac86930fc638ec0eed42f0f2506ee03681a5049e09b413581bb1c2e50fc11481dd0c1e50fc2a38549053e1a4c34885bf0f8a22043538dd10222362a0eed43f00da093c2a384e10a8a0a7c06a8103020a0fa46cf8cdd19be2eb20ddc3091c2d028e0049437284e0b0c051826d04d6093c70b81bb287e383a0ddcd430b3606ec3ef88010612043c080859b03761f7c400829f0d4e37846b581dd1ba10c2630785470a92173c184869081470024a1b824f0586028c1338d5f287e35742cd81bb0fba426c2c9c59304f2) (ReplayFast.packedGroup 6 0x53fe1319354a5af014496b54fda79e0e5aa7dc04d03a553e604a822ca9ef013497b54f583860bbaa79c127058103f607e806aa9e3439493592daa6d315e49b454ef8c2a093220ec1ad036209aa20bc41709d61072a76c1c304d549861ed9260a9d707ac17d54e9824e0bd2a73c5b503a553963478bfca9c7185432a54e18afe1952a6fc62d184153761d5808507cd536e134865aa9b3009c7ebc1eb05f13f4e7e9869d1fad535e2db94d58096428aa69c1e1051153462bc85870ca925a62a18968a99f0eac1f454cd88ce4eaa97bc5b503a9100e20187a681db03b497b54cb81ee046293cc1b112ae49e2a64c62304e1531e0f4822ca98b16e40e954c3875e1182a60c71f0ea152fe11d828ea97b0ce47f154bb891a52e63409282a96f151c1d3905aa96b08ec14554b38d02117aa3dd04522dd1216242947aa9630ea42e954af8e324d7aa56c6390b2135be1488d6f051d52ae2338cc2918f1c544635413874e504a826c47106f241342a853638b624fcc9b18654a95318b439b493d88e224f20f8c249048e07c2a53c5b90ea54e1e1989386a94b0a6414b8364a947527c79354a18c4e1cdaa4fd0050abe3fcaa4ec3452491526e0e18224a93309342bb81d4a92f52442338a9ea92b032c0688026a92704f40a7549188ca11c455b548f81de07aca43548d856604aa963c0ef07564b1aa45c1b3035e0bdaa44cee71fb212c47f05487875601aaa42c32f065a2beaa41c5ad2145520640f830aa8ff12942908798a29323bc478802680f345241e3407780ee000403c496982c625a292dc35324b524d649a8937004d51f607b929d890e4a72a3dc681206d51e61a8818ea8ef122c2b1533b8a424cea837c26120dd50161009404a6d7149c9b5536581624d929a3c4e7268d452e273914a9807139c60148b78dba22daa3ac33924b5506e12993fa99c333746704cdf88de337a931c51924c5505e1059416a7b30b54a0d513182b644c289ec5b7227906f605593d8834b06940de4885806e221293bc4e50a3249da9aac2e526a951ce3929022a8e30ad48d1546f854e0c3c1188270a62f04cc98b546d8e2a0cbc899544d8616208440f87d9119651329cfc45f08ba0ebc9cf546b834205eaa34c46b07461132a33d0630a861c648ab816309a61e9aa32c06307a60ecaa31cbcb09ea1fcaa30c19302aa37bc8c4545f8e3a4f927edcfdb06b63ee2a2ecfbd1d3e10447db545b8de61d32a2cc78f06d5515e7de900305a63dc21b0c33506c151560488600a29f1b748a754538a5a46b24b8c96d12f2198c4b854518efe1c42a16c4932859513e24f942c9cb74f3472d544d82c6512e19894498eba50de26d8180862b0c5428a543589ce22e2a18c7250ea150be2a48fbe93c311fc993498386e24b0c4c149d988c64c9499389d793ae119c23889d893af278423589d6a64f0dc41ba9326a85b0dc41b9809307c94c961b8837326493efe254837309c53ea637991249ee73ea47df82c51ee550a64f589df06f22802a13c1c305d1504e07683fb08b5500e3bd876aa7874fcc32a86110ed54b6e29684c2a47707848b6c34505f144f625f839c9c0717a496d473d8efa46e43b7923b0ed91cde39b84ed0e79378e0a992210e1d368e2aa913d030534fe69f83391b1534fe0048d3f1b46496c1b24dad873a10ea6d1cd8b27ea35345d68da3007243ba5d6cbad1bb9368e19a90ee9a7f34cc6c58d3f1b810e7e02585b3073d362e6c58db70012077407d8d8b27ea09446a68ddd21de0d1401c4d9b8cf619d42c84d8b9b164b746c582df1b19364e215907e9b1b078417b4d8b801235d46b481d09aeb16e42d7870e9ad3013402181529acb18842c841dda39e07726aacd9306b6366a6a7c05b280522060d38880975b09446db4b83802603620eecd971c462e0c1ac81dd03c22eb4081810d051a378c1164b839aaa07740f082f7055e06cc5d6800909c202ac13d824d1b2e1624086806b044a012401341dd83ba2e0a6a6ce1304ba36da5c1cd971aca35545d682f71a9a0a0c6b48e1702222e0c2248e0a83bb07746cb8bad021a1c3c171815283bb365c71183591aaa2eb40048de31aa2077487786b71aea0ba41788103051907760048bad1aa2388c1ac81dd0d7a378c6cb8d55175a002428184f90e0e17b42fc82e905de0bc40238103051a0514055839d1a9d35966cb8bad001235946a8810d1a6535966e0804903a216e43874d5780924f0a6aacd550012380c1498d569aab0d64701925b1aa9358e8cb870e9aa316bc02481d09a9f10ec06c4bada2da35a46a88bad22da45846a781071b5a054a6a8cbad22da358c6a88d9306b6094c6cd827b1b192eb68b682351aca358c6a88d9b1b160a045d64d8b84f60a1c1408d8d1b46362c30585c527f635166a287f69acb08d48b68d69020e054c7018d651b5b0b7c6a64d65820e00246998365050208926abc5490a96355c57c832b17cd355e197832d15d5354e13d83249a9f353c12d8d6504a609ec6d64d4f9a9e354c128827b1aad4fd66ad825b1b6d4e2e3d687f6a2db45b4711495192a625448c45361812242f299ac5490a8a49c62fd8792a44316bc9b0516d9b2e458406d8359001245b491081ad0b6a49c42da8009266a010c04881d0a69f0b9438752718d6e35d49b0815305be492c90052219bda036c6ad809b00120b0c2a385451b6e))) (q (ReplayFast.packedGroup 6 0x1e02b37c71f0a621ddc3a7566d9b361afa452c8a5115a21348d585550aae13ac265844ca55714fc28d930488a7129c255870088a3114c22884d7255551de07a9477033614040c5566b8d025822b34c5870581599e1e18380accb099497b40e981d20594a3056638ef64bb23f9c4e70fe5598636e914fa29e597e2669138acbb147c43d565b82c60cac0c14185865e0612b2cc71f0ee61a3c3b55657ac82054aac7d1b52ac145168a2958eacab17cc2f391b4a43f058c38e921f0aad06168c390630309594e28e8554abf71474afd504f8dea413a963c095258d51de0cd9476a69313949a4560b82d6582aafec4e52bf94cee273933a91af235446b546d8a3a51b24a8c09112a14fe60d193f8a23f1dec88f448f89ce123a94fc4e7253d59462f38708ac9f0fd4310547b8a3a51ecaa8564d85c2592e3688700ac931e1cb23c6f10e19512e0b1918720c61c74a255645865e198cb1c55e98a9257a26a9cd530641590e2f6870eac834fbc022839d0b6e1c3a0c2c183030a13d426a563f8e1e58f635e86b7087d58ee2f383a907c51a363468460ac73418c8c3875f0ec213d4a1b534d8b721c02459c32f104e20ac459918723564d3426a563784e2539c135563584be3a42a8dc6dd2a3558ce3318b92ac6316bc02681d4ac5f179c388562d8b621c02b15c2b905e958a6396872f2c4f380c387562586ea0dc422156238e2a1ceab10c68f2c112b4e2d7821f15a5587e2fd930cac3b17ec85e561b8e2a1d7aaefc247016d571eaef95c71959577e23b95de908321048c256198bf20faab0bd393022d58562f9870eabe30d4cad1956096b30d14af88b588ccf16d40e1865881bb03743338868a827121ca0942f38bde58520f8c34503c24e4c11282f3045a0a2415d85af03e158562f18590ac270fdc05b56118a3a1ceab07c14d045958363f0940eac170ae4095560981ee1204b03c3f308b958163298752ac0710fc22084bf2599580638c95ff8a3a5544822873aabfb146425955fb8e3257e6314873aabef01b40a955f589221b02987c3f3261d47662a391d8872b0e5426155f3809a0892af8c1ed052157be2ed83812bdb20cc44555eb8d1e343a9b2d365051557a61f9868916b716448298b5aabcf17f483855e5875a2252af1c3a725c9578607b8894a1ff14dc87f52c588d64b149f655c788ee571aaefc46f194d57760aa815100da04b49a352cb8cc64b2c9264bf18a3e2fc2aedd3171995576623a94aaabaf175435452a7a1824a9c01355d58276053aae9c663152145ce1a291728eeb1c7c3ba917caba302e40b855cf81ee55125e6c48717995736142822cab97407406c55c988ee11d465255c788d6330aae2c5b32145570e3ba871f23a156868b295a106b9570611295bf824e56f60268146a27b013c89e55bb854e0bdaadcc4770aad56de116924b044956d613f86c0ab670a7c843d08703b156c641287f09c4f0cac71355af825a46a2ad6d4bf098949ae261926b16bd56ae1d193e910e6213496954bf868a52faad4c32b065e2a2aab2c53701aa194cab255a788d62ae2a46c13b2919569611d8288a737050c9cd55a3836606bc17d55a19052444c8fc559f91560d72acec32b065e320aacdc6ff21c9558e1569562ab331ba49715597868a3c7aacac1ff0611564e8319156a91f01fca475591836606c418e558f8eea1c7c8f952e581ee4b92ac6c84310f1562e0968bfaab13192c139558781e24302ac2c3a308ca0f22ac1d29d198156062d985b1235955fe09691feaafb14ac316957121f61cea20ac3ef082955ee2bf865699c7338c23b846b1a1d338e675846f19c54c2e8d588630aa212cc231930aaaf3148c8a755778b16195a0dfc02f037d55d65618aa706f22acaa90cc812a423222a46c16b29194bce979843caae314a4ab85573a94a2f041498c1eaae302f40bb556f854e0c2aab6c32b231955ae03d9495023155a60b1944caacf126421f47a182461e82422c845104151a61f69468aacb0fcc2408440aa5f54bc43a54df8c4e537a3d0c7a11019558e1a29372aa3718a439b47358826546c39a539b871e423c9cd93a900a5059e2328166aac3466ca8f555f86a60be2aaed099087d556e3f6943caab3127432f5557a13209ba962d2c510ed55562c886372aa70fd41248620aaa3147443d554f8cfe547aaa6c68f2a3d552e16d88110f9949162939244aa9343ec0bb4f07893e1b1a729ce5304163c1aaa3c627158d499e2339266a9cb0d24a725545868a4972aa1cd1b16ce318aaa0c4ab09c554fe8478152aa7b0d245fe553b8b660e5aa9cc52726bd1bf637e86eb0b2154de3f687b6aa6b11cc4b3511584da09ac3119114aa5b41fca96839a87ff187c1ff553384620c32a98d51b083543461b990d0aa5f456439b552d8b6609b2a95c6230e6d54a60f0949caa4f4e6ca7855258cc24932a91c7b50f5554861bc8c94aa3f0d4c3b8551d8c56106279ccf33220a3ce2a8dc3770dae514aa8cc48b0cbd545e1a9876eaa2b09447bb55138e2a1c6463c547f87de51faa57c527295d544644080590fd1526e0f0949aaa1f1bf4375919aaa1b0ec42e9550b868a0a4237dc6fb0c821d4a81bc487206d5106a2087a8aa1302541f45507aa0e31cc1978c9caa0f0cac1988cd4aa0b0124a6255039eba3e8c1658ee4a41b48348b755018a1a138aa70c57529c1) (q (ReplayFast.packedGroup 6 0x49eab33c0312ccd5dae1068f84aed3080c73157678926110293dc76f24f61db2bb2c04f07314cbe2fc932ea5374b0c3788535279e4a6abb1c19f0acd126e24d9026aec316a43558656aebf015c1e1807326ee1772baec2551e215d6e2169260a1bf012c86f57598b5a4b2203ac02d00e91b8639986e0aeaf177444787af00ed50860fd85c300b6508284ac5c300b64252baac5c321295d4e0228a54aea3161c380574f9d16094c788574dabda1772ba5c5870cb95d2644687f6ace307acb38574783365cea07cc0f911455d163dc80c2ae8741c48af574183265ceab9fc7730e2158e61979638a053134c268902889ab232c3eb871d09aa455ab9ec1a106d15a060ae9680a31b0cb48c64b6b96d60692b9dc0f328f1432638890c90e195ce6892871f249e1dcc37187110ea2183c70157378e3a1d7a459c8b3251d5cd634c86a31c5d5cce39092acae6308ec9be8103051d4d7e295935eae5f147c8d452b98efa4ae2884d109249954c63e787d31096231439d873709e254c227ad57109ea54e2951c31925455cb637c91baae5714d428a572982b651b287dd0fb22595c9e8318962ae4b05d4b91c7c92226461c43a875d099a21ea0b4c1692e43064c0c6571f8292201ab8ec15b065e05dc3e49063230e258c26d9274ae375524885408d811a054ab8cc6f923b94b46968924eae2f21d4889957eae2b45bc45d88c320c646ac8ab84cf2aa15c4e2d687088717144428084930716034c21e52ef8a6e194c977571187e640f41d3843d02020f92a7dc5b929f55aee27183d902a9599e2cc9666a0cb171430596ba9123426c83d90650ade2242b87c3d90c01425684a81de9db73b6c76c83c31c95390e0188e42ad7316a432a435786ae03fcb5c48078592201ab86c70d24e21c3ab85c7110e1a16acb25570982760542b83d35704d603eab82d42f13a943ae835861521d6093297ac6f325e95c0e57f837916055c0625582c0aaf7104c34a83c6a6b341d4063532d8aea55ea1ebc3d700c60eca0dfc5a5037d48c60d781b105194086197815b0e2a45947e0c4db22193e8e0cf92e69eb33d648108ff10d2a3fca7accff51ffa1a848004f4fa6b23dc412a8f588407083c1018f4e9dcb3f0477242cd859a0b241698f5a859b3d741668fa29f8348c47e046418c824cb28dfc7110b5646fab7fc15305f201ec0499670adfb056c5e588672b27133cac987c890cf149443356fb8b22414c37396f9856a1b52403c303100e5b0a130c5a104c2503ab7bc84d230e4934b7ac4d70eb557e629595f8ade711d42aa569582a205540208146a63f0bd438687110b564c7a1a0c7010e1d0cee1a08362832b0cec0ca53ab89d211c4a579045a08a4eaa89ac78706c506560ca9135031f5a540c7544d8e3a058c198944c99f3151449f8791034233e49cd85670e22055487484fb269616ac7ab82f704421802b78c719063d5bbe3c192eca8b719243c1945aaddb55fc0a84553899a154ab75c32d06b94aa633f92a8add3070c7018226adcf17a438856e582b655c2948d2910b215b8e06d9478a5531deca8b521f86a61cf2906c719241922ce22888729047209c45988ab230e133495444f7a43e512c43941218bc21c4205dc32b07de14a40ad85430f4e13dc3cc87c90fb6208c42781772352596c8ab830d02ce00cc05d812101be1fd43cf87faadc3190c2c852c589d20e8c96256dfa11e49aaa78c52d211e53c2b6ec1cb0ca209bcb6dc0cf01ae009a8c8d1911e3d5b6614e88030fda511ab6bc3350499359625484ab0a12142c6b256d59dba3cac16a8f148d2f168c34b56d38b5a0e72051c60901455b4620583bd0701433e1ed8396906f093c32c46978962433c41b86e088f31a5c2248478ad9f3c7c1838f10ad9b15fc30054d58b5a5352b65c64b087d21c616b8870ad9317140fa8d4e9f5709949104f759dfe07d478542cb85963b7c7ba82cf1eb50b2e1658ee3059a3bba165c2d705963eaab63c69906bd5b1634b835ead871b2c1554e29806238a403956c181421fd407187c10ff55afe007823d03a15af63f887fd2d77077c0028236ad731dc42898190ad6f12742b04565833e1592b46d0d1004e020c1f240f581ea1234b4656b582aa518408496b382ca062ab58c6270a561c5489f91c5109d4e6e0d08564a52f024c299838721fa124c9cd83e5027a43440669296826f048c09b56af9eee3bc41658facad5b39f41e18feead5716dc96452cb88d24b2ab54c12502dd5a9e28c851b0a3e2ab2b52c19d23815a8e0d681af044938a671481a4ad43444cb4fc8750aa94d162939344acef42640e985af07cd368e0ad8da2a68b0fbc2338627268a1552b39d6732ced5a762cc83c32d3701dc9fe8380ad33539c13881ccad2f411c5fd4343832a1dfc1a1569582aa054402f804127d55a4e02196918b5e074ab47c4ad094e051a809c69f0d3a404ab46cdef0316046c0b29188a9f70b94a7d568b80ae5a260158072ad0f16542e183c50d42176ab42c59911020e0441987eaaceb1f4c0b85635acea58d2b41c61d0499367e7d58f75058a3f026cecd9d1b3e1452b40c873103a2d941854451909a461c228567fa03e411492f4f7f9fa208247bf567d89861c02b3dc20d281d59e604d80c29ec73d8c1008f4cacef3bf410b8f02aceb097412d8eacac6b58d47b85673841a082478d5671a1f2) (ReplayFast.packedGroup 6 0x2fe24f3cfa104aa40124eec49901aa5b2a4edd2db26aa514a4e8c4e520992606235846f11ce513c47e493590e65332166c2cd1b3d1b7eb9686df060a00e44c094750672067449a878f06d124d62c680250b0615ec0a882f523820b0417186010e1d006e1b88015004a008400d8927258624d2476c8ed11ea14ac292890093331a4c0ce85830af63efca3a91c112a618044ed85d71c6123b628e88ec86d706743c3836a930327141b8898113a24b0c4e085192eee24748949704930327144c089bb285a26dc274846b11c6266428e855110ea444cac581509333064c48e87e32e0926064e2851d060a0fbc471815d133226040c994cd123a21cc831896909a6258c6dd8fbe93331c644e284c909d24aac4db88bb289e4dac4e6498193020fbc28e94cd10e625a46958fbe867f0cfc9df4981aeee247236fd72d0dbd253638c852b26622fec39d8033013a030c8408d368dbf5ddc4c086df007212a41b98999129a214c508494d8e3a0fbc0b1853f13ba2404293894c93bb1c741f781630a7e14844a649998dbe279c36f83050b1a00944cc8a091f7e07741608d8d0532254a4ccd77713021b7c47a837106ea12a41b98499264e282c29588531f7e284427c843d01725c724c0c6df2e5a24ba36fc0392eee1b7c1b884a906e6260449b92c3124e407c4399187133224cc4ec885312752766196893e93331e0c9768fbf23d224246ff82fd1225260601c97770dbe2604a1789d893030cac01c97770dbe13dc894846f133214644c049d986560c142c6802512463efc0ee82c1131e36344ac82fd231d1b7e38c851d285e27641958163226622ac36f835d099e554443988751f7e20748ac81dd061645bc164898e93b350bc38c837112760cb489186d71f7e13e40ee91ad122622dc49346df8a3a1c641958163221a455c3eb9063103e45644398f1d06160c3439d916f203e155436582c90c1209542ce84670dbe42bc31949bd88ce4aac439965291db147c28c88ec933300e4235846313b24c944ee498186e227f49618a12929b0cb426a90290f3112563c68494927f1c74331875e92470dc450092c3143924061b88a0b258627ea476c371002a0094010801b22924b0c4804039ae6623b401c89bd06e212a41b988531f7e5ddc4f981dd12462604b94931713e24b0c4f64039927e1e1c01c8bef133100e649f87870e1a1b5c4a689ed2e5a27bc272803913024edc476496d84465a4a49fc94d13da00e44c089f10af61634380893f13de1394a3188ec807300e44cc9777124625b44f897331baa50bc4f9496daeee248c4768039133225344f685250de61de449f89f3225227ba01cc33300723efa4a6c371129a215637c8854929b45c44cc8333130200542bd8fbf247635c44a681d312da06dc6db5171a2e227bc1b892c313e20cec4f98dd52eee248a19dc77f06755dde2a58fbeae6727bcb96c5451f7d5bae285850509c51b3627c84fb1ead19be27486cc8cdb19b42b7866eac9b0cac650562b8a6a46b22b0c52f0ac152b632294acaae714c42b041bf85a606fa997c5b92c994c4e13d836287e31824a0d43a587460e941f8529b84da1aac72d5201a356594a8b4d29b06e24b0a849d551099a49d279cd0932401308e0d385c5110d307e7ab870e9837198cb7b4c159216066a607c78523d13026375973298031c74ab44be5a8961f248d44bd58a6215923c4c5310f1215925b6c51108752bde15d82f494c70e844294855828a457a428d62b2d29066e42a819b18362db460084e910a22bdc0a88a63025a2fc25b6c85523812146428937101f525ceb1c916890ab067407d885194c630244288bd5184521465f2819b10a2306c60f851f10aa25cc57b88750326444c8d48299025a2db41b24bd58336306c28f897310fe20b443a911310e62074ab98bd518122f940ae91a9065a1c7498996ea9813066c79c8c1a92e7066c60d8973203e21ec2aa8c1509d230040499297181211d42338c1f265e303aab9c97512e603a457b819b18363ce442a5141828a5cb279ccf39247a2bda79cca630a3e056c79c88ab068a5dfc1ae4f39865e308c428925b2ae521565f28a630a3e488c42a8c2310a255ca42ac85525ce1f24889819320c621d457b88cf90f6133c8ab48558122054c09691a914c521464ba89730ef6598c45f836517aa1f6e17e8fc28337067c5318965239230241da819b01f61e44bbc91412eed066e4b28f65183e472460484730cb60ed4bc1877d1846066c3ed8c0f0916197c79d8c1506f21a8c79c47db8746198c89f92cb10aa214426d87db119e258c3af8af70e3a5df2bc1d1c9181225941da817b182a5dde1bc97771e6d5e0609681568337066c1968be4a57303fca3c419b86524ae4611819b22ea2bdc19780fb0f220da20cdc19b03462bdc07d832f234e308abbfd23b22fe0d9417e8bd492cb47044b253678efa3cb25ffc4690c4e1c54b1186632dee22ea5fcd36726d525967b28bff22ba30049fb896517f15df68ba8be4aef74d9c39d5779a2823052bbbd765252a055abbac48b2ec55dce9d49352aee306bc0d6822680f3139c1bc8465074601e2883c15b23fe441c0c0536981a65b4a817c537205d3c3678682111df13e0e19c83689ec34da47c181f51ec14da610481fd1ea145e68bc828e864f092419350bf8e4242fc9b4576f8b020b0417a576d8b56))))) (q (q (q (ReplayFast.packedGroup 6 0x6144394d2b9a563ad4806840f201d34ae6959017081a3ae2695c40b08223ada5b0cea316c23a925ffcee527b23b7c1698eee97f332bc1bc8ccc96c3102c7504b59876a295218bc60b0612420c11b4315862e0c5250ec7930e0e1d4a509c3bb1241208e1cb921d2e251a5e1978822807700ec34b4a1180625a124f5c0312d3913de19584f6924300f449045938056164a4f4c52b2c4527863c1916880f3148403c49df934645124ebc59f2da1275612d967a93a3146c4e849578b4e255a051c2550145273613290b4837f083c0df49bb8c1e5d824dbc06d1c8526ae396959887ff09a46ab40b5816a0ffa4d4c533209d268e4f0801a81bb199406e4841a56621024ccc6832bd1265e9188b58932b13949854993a46235ba4c6c5352c0526062a6949692ff0354ac4497989d256e24bac095274125c603e91d292b314b4a9346fb8a6a1bea4abc03d070925562e587108d0f1a1c310494ba04a25160f682f8926b1cb497149218b4e4dfc0d24919809610dc1f48a54921b168474943958a660e52481c903121a085c10a8e64921b240c73082191f09240e0fe81ff040239b247ec8fd03ea07f47b148fd91fa0824bb548fd9e9a085c7a948eb8aee5d42471cf3b08223cca46fc5a12829235e7a186990d3a3d02459c7ed03b12286749856928851b7e1da83b28b13147c6d14583a6d625321abc68f06ad114606a864b0932277436093ef022d002e04d80df0015104e3478770866b1f244334183a35a0b94261401bae5a006a01cc15b0305006e00d8039285e284201cc01b066a27143ab80390b12160c209878f14121a44331801b1331104e00d8757007216242c1841314121a4446f441380360cd44e286df1346067446b4369a226219a19ac01b2eee24bc19786df13460d147df923b03ba37c44a982fd131500962938bfe80375ddc00d402188ce146c26684d70aa24b54926401b80421b7c01c85890b060da400d89e9132e11bca17869113d6198c012887308a2036ca5f954512d60a544a540258aaa147c475401b80420da4a17801b0dbe00944d48a17066a273419bc19d06c10cd619783451f7e48ec0ee8df112aa0bf44c640258b12160c348803900361b7c0128413066e119c28d837106e61554ad588731142591414b89b313be25e44718627066a248a450c4670a361554439884d26ea036cad5837106e6264c4db88e30c5652fc07d43378af61624233851b06e20dcc31186550e664b0c45088a50d5217542aa88732c8a0cdc47e48a186e20dcc4ea892313de277c459829907ce02544ac44138af616242c186910072119c28d83ef0dbe0dc41b98663136627542aa88751092228431186550cb2104c961942911660f8c1f38109297d228601c866313aa1534233837106e6228450e87930c4e405c7a484a302260f9c459c2990bfe2562450c03908ce146c2aa887510921b7c33189b307de1ccc49189ef13be0cd44b8862b083202f4481433589ca4df405c890302b6489c45040258b12160c348801b004a22cc19a85890af60dac32a43359206056c36f89b3066a00e4233851b0aaa21d488985890b061a44ab889712e620d82459c5890b061a44012857b0072119c1b88373116656ac32a8a1d13be189c471d015114a3d1c35481132569009601c84670a361b7c471866311661554439845101b626ac00a8025066a0a3c14894bf2a8a49e414a89749167153401c846706e20dcc3c388a51e96404480c81130222128c75d84112bae0f9a19bc09307cd006e2c48583126600e449086df12320cdc48e801b285e1a4200dc4672a7a24ec4718663003622cc06d8297297e243246fc6631c763efa19bc93300721b7c48c8333066e24ec4719135126d0da601c86df0042513c4eb92df06d2513c00a857b11be26dc4dd84e91f7e533491d8877068a25244b0917f03a634cc6e0891f80da17544b748df9f7e0d148b0436993263efc48f836911bd247e0ee897f25da251417e8dfe92134fa4b1c887291fb26dc4e0816725aa4a3a476c4e902ce213449a48e78a360fbc9f196f70eb621cc266855091c7146c5b048d78f1e460a1b4c77b0f0626cc4d597292eee2462010c0210a9a1b7c01c942d132a13a423588df11da154443a91132eee255cabf89188043153401c942f11da2424a168fbf123e260448188e727da21cc01088e3065e591447e8499068a3892010cfbf09f20dc400a8025004215ec199819d02aa51d48bf969511ae074c8d68dc10e0e0da248fc909285e247a4abcfbf09f20dc41ba815127ae054a48fcfbf09f20dc400a8375004a15ec1a2923b22fe074c673891f27ae054c0a392c31a6625644a4972912ad247e00a857b03a63efc27c8371004a369cb4a91ad0e0e59cc6aa89489213153491e88ed0072284c5fc837106ea50b47df815525ce247c27c806d121213a423593ed087a21dc24c89611266175c4b74bf9942648f401c8375285a3efc0aa891f09f21414283810f08d63672509d42f247a24ec01c819d142650b47df8111123e11ac7054a138a9a23b41b8801506ea009448e942d1f7e247c27c81dd08d64fa49eb844310ea054c3119159028e588c9618936941714cc2614369833a0da24fec0d50ca64df24f9c12d0dae27c62958bfb0fa623148b749ef88de4a3c43b896110ea212428c84e907460fbc1bc957b2b5527b638c853f07de) (q (ReplayFast.packedGroup 6 0x2e7c8388d791c2a38342da89d31c0a00cc34e81d10ba6010c13b8d412ebe359a5f9d09d053d2e7e12f8e1091334afc4e945e5817213ec2f285091846110c0e084a71132088c7088d791c0a10445d284b11c321c1c70f48998172179461181c1062e38446a08e151c0a097c015859f082234b444b88990f5a1ee46ea45e5838201546ed81b10172142425584a909f618544e982651f562fcc2f282f30d7241c421e8d411c0a38241de840d173d2fce70f80551bb64f6c20089cd13a6172c7d581c1062e129c3a28dcd1a8235e470a8e190056565402c87eb0fde20cc3d790ab17e507060e081fd1bd507060e08dcc9a5b1a6430284110c6530160d884ab095230123cec79d1b7e085c6d8479d841208346fb41c1838236d41048dea838307040f980551bb606c405c8509094e13ec3ce89d302a634b411e96bf20e216e42218e111c32381412f8e609a5b12a425680432889308e28484a709f64b5c83e83db0881274e0d884ab095218542da85908f3b172c3ce8215043237da3cec5cb0f3a351c10b8d3c8f3b15d40f980551bb606c425484ad008601844e981d083830b0c02a8ddb03820c5c0f9879d1a5a08546bb479d836202e4286850b0a1212a425684fb00860184013827704ea091c11e96bf0ee206446be90710b6a36143ce844304be2f745778331181507060d884ab0952129c3658d7304b608341058d811a5a09dc2e593ef1ac235fc04d85a703821f943dc80c30f3a301630a920897eb08048ed4bf380e63a8c70248198f7220323cfc2012a6e476a3cecd85082235fa18bc0550552376a183c25b1b690aa613c81a984fa0be202ac05503660aa418b85cf1bd60c1c17781a904a60b0c6da879d1c210c1e15483170b9e01540d98231017212ac25482e1060e378a18bc0b900aa06cc15482310f3e0b846f1831704e11e7e05c8deb00aa06cc154825304620b0c177826b103238c4383879e9033089c47e83648f3f094c6e38e390f3b301486e83f08d9700d40198d72862f38c43874301894e137cae2953b008a0fa202ac0551bcd0aa602a8de705520c041708253013a08c42538dcd1c2a38646f581fd0f3e0c5c7068d410d964fbc70242a98602094c04e82c30552370c6d88da90a7607f42e28d448553094c01a879d0fba301415481b88f3b094c04e909b20f614ec6fe8dd70412506c2b787c6860335e402a8de705860c043ce8253013a38546f58db50a764374602479d85c23862180c1af046212ac25484a70ff20c0470685cb043e16bc3658d650b22381496b863f20e10c0602a87f90066379c129809d05862fcc29d87f70fc22064180879d1b610c061788253058630146dc835b06012fce0d78253013a12ac2548dfd1b8638bc60285cb0fba41ec11b86030c1216442d48e348ff31b5c8d2479f8b2e38546f5853b2e92170410b90b08f3b16940e0430783962fcc13842a983ea372202ac055036a0a9c17341a9895612a45fa40559b6a0aa418380550f3a56ea02acdeb04a6027429d87f70fda01546e681fd03b5015604e82530a761fec33082a9060e308c0e581c900aa172c70682170ff101560d6809d046206a405c850d0a1212ac25484a7095a16446b2863f2b8a35e47008e050066048c1b6879f00aa3d240134c239846094c1b28217042a38349108d40984707cc10f8e0d0ff31a746e5479d9c020a0c70a42a984a602741618d7905521e743fc8232980b00d410481b89063093c0e886e1809a054a365c6e106ee02e42d78ddb0a12129c27d82531062110c3658c231a92104469a81d1180a01342588d2c9a6b02e41384c238172376c1298271017213ec1bb85090886129c0e88365009a08546bb8e611bf522be84080c28d971b846f88ddb0b5e087c6a081f30b460db40d684ab09521b2c2e385910c06373402c941b110b22cc3fb48318dc2168c1b681ad1c6220c46f886cb843e07cc6ed8253013a3854305853b0ffa22146968d3505be308c3658d3a910b094c04e83171b9920c66f586e11be220c416f8d7890631b840d68e311bb637c412988311a820d9401b809d058638547728de70a760c5c20686cb0fee373470488090f5a172c0038e65076a01ca418c2151a811b862d18ddb013a0b0c0d692210446093c4428e311e8212c44188401081a3854704853b07c21ae473287f729c222bc3704831813a42ac418907b0a7638527a0c8850b460db47a0840d2442093c1118ddb013a06a47a1860b0a761fdc6bc8e0905be0f846f38e650d9616fc4414f49850202da7a1c1ad1c6238527a0c8852442088c01b8ddb013a3b960d68e31049e168c1b685af035212ac2548d791c2a0b7c3058de7046e1b2c3fb883511060e042df83b5295a1802442d221049e376c4428d7905be3b92777c14d1b29221670884b1013a2214418907b1a6d3b9617b85af035a172c6b28ebb85060bd241cc8391132223ca0085da9d731a4ca6d4eb788024b5a75ad09b2b293a9625384ad2b793a8e1da907c9d430114ae24e6d8b3607ec2e185da9ccb16a435c86009c63171c7184e61896210446024a1187862842721c05903b138c625584a90b522fca712c05700e537c609681529bab030c002806e9b8340fc83e4dbb8b8a511c6d3d5b10cd5368e3f787c101c5367e0158d9d80b256540ff90390fdd35c683f94fb235935be273916a9aaf04b499d4d55a03e) (ReplayFast.packedGroup 6 0x9cc135958129c5211e05a8314830741fc0c147358cc61c54293862707de5bdc42388bb0e6924fe198893e9ae34ea46b894c516bd2dae29791d892af2dac4ab500d88e2403233cc6792bc950a60249690a7b311c49f453d7a2321d329e0c11b007e04629dfd6a710f54e7688c87d486970d2c9ce53b5881e2d829d0c0f107e64dd29cec68127394e5e8b893b0a5d74bac7b64d799af23eb28f5c6472586013c8f58a54a6ff4bdc9a9874ca6f308048ed5375801a005c06c536780b2170c9bc51dba15a476a011c3250a22008c8605329ab9a045a993c37500454c9627e8501016d4c2e1298f989c5f0f0c7175183a3063e827b3cb83051539be7378f67042a397a737c20b1cdd4c2607187c110094bae1288f96a5c73bfc1288f10a57f54547d052b586e60dd422c801aa5673a7c12f8fbca1770acc85d52ab8cf6178c362528f8156443293cc0ab049949563748590a49b1c9415a86eb0da948268eb874e8a4314846b751d397061afa7c9cf5d04a23e4a8d7c6c30b8e1b1a374c5350e421ba43a7402386e6008c00d41dba15a076a5c1c6810036366a00fc01f1705469629f947e9f3f3ac41298f9ea307094c7594ddd8a1e4fc45ed4d5b9bba094c6ad4e9d9d3a460c1298eaca3073e6c74ec25f04aa3a728b8c01d002203628b5c4a72e552f5e2c78bd7004d0bee15e82fa97af0af436a4bc797a22f5c5288bc724462ba2011c48d08b5004e0098023028d45a60909161a2321c328a2d68f09c544d600c800d028d448685596a8a23711cc1bc8416a21b00fc06c50dd808648849a9870aa1b314d492997732c55433ebb991aca16b04a40b750b1802204a486c4e6f841239ba857d0f91eae23f2855c00f276942762f09118a12f1b8c37785fb2cd9420e2dc8bf69e37087c1db4f0d80860732784ca31255e29223c0c0190f013bf6345953c840b08147868f08840b081478d81f71e0508160fd82051df9412e29785629f4b413c7d291cb21d2412a7d2cfa5209f3c5478982c505920b1c7958eff29f63b72826cbab1786189c5e2504b9e2a3bfc1688edca08b1c947f0c5372c093e967b496d520e600447304f69809a53cc2bc81d29dcf3ed47b48fa505a60b447f090e91dcd3e967da8f69058a3e9281cc3670ed940a615694eaa02b14cc8d650118926194c21f40098b5218042bf86cd0b92195c9eb80090a12138a807c59d212d20ae19792750e061c1426887150a8214ac0ad913110565c743eb91590f3227a4303859d04be102484b482b82b620aa7c2c51d26d611d4984494d881225327b1c80728f53d4e23a92548e2f1c5c975873a9e9b461c8d590929e9759c417b4f49a03a43d27a1d2a915e93d060b1832b2b3d3b963bd911a9d6f380c3854ea38a5646ba746d04b2675398617094c486bf1a541af4e398b3e00dc1c04e358b36084c7494e1b8aea386a717c2071bf5386637186d49bfb14dc2204dfb805654426fbc2b70da9379e29991d89bc714cc91648e391c63a325f4c01b17d21a42016c05911020f1401687e88f2b09543ca80a29baf147cb5081709bab1c9c8cd876e9b9305744b191070fae0b1ca404dc7929a0c3a6e1c15d0a56552492f4dbf97fe53cc1664db9ad9e3c4a6d8cfe327823eb26d4c1af03620a2a6c2c7c9099e5c9a6c0c03d20d135fe23a904526d534eea7d8d3a8b0757ec2c14d7d89ca2f2a6b9c62719a134f60d685bb20fa48d42c847a182461bd438447679afa1c32091c5ad0b5646b2019c12300661e84b6143679ae60d9c3b38d3c9afb16ac3884d79858e3bc26bbcbfb26525bc26b9c3291a79351e6a3870e9ac31c3c0a98d4792da2ffa69ecd3d05e935161428f909a7b1c9c395850f0a161524a79835302a2054c089810725425bfa69dd0990b7259f2606c04d2d21302e14c8ae4980b16d49cb4aef84da3d3c0cd4899895a5c02183c19f26ce0c1c0cf89652432305439993f70cb6302c61094df08e6528a183d219060e1b5c60a97471f465294530913115e90c1e7d18365060e067c4b2921927ee5d1c0a8815515ea2bbc387812d00da175c239914b27ba514c57843078bca04b460a870f0e1a46e42ea878d033e25940aa806d27ee01ec9ee9453060e232c889912114c229749a38a58860f17544b28899065e305438a83b524ea1d7c26d84cd09ae1984602846309160f34183883d2296418c4b18a58980b15142b184fb09fa1b342719283076522666108c17268e302a415c32f0d9750dc93a45e5833e05422dfc3fb2bbd154e34c89e889531c74196831786ba45942a9882a860f304c6068663182d07060e081ed0bca34ec02a8ddb0c2a06c425584a90b2216c417741c19b9a16fc16181c10bca1b2c183889903721f7484d831703b61f1c2e18e2e8b7f01546ed85e51a7630142e585bf058607043658307113206e43ee909b0f8e373269dc1c111320c5c69e8e111a8a34ec6a38d498822381269dc4a71a8e10042078d3b1c11351e83786051c29351634c8e149a7b38440e083070bca0b0c365889903721f7c40083172e6a0a7a69dc5ad219d34d61ee9294913317946da4307860e179618b80551bb6137c2f28d351a7622645cf4d3b9a6a17940e0831700aa376c26f88991a7534d62f281c1062e01546ed8d3506ca099469dc4a71c22385470697350c0a17042ca85d9111621bc69686331d6e381269ac4df049e))) (q (ReplayFast.packedGroup 6 0x260ca8333067643fc4e08c1700122d1c5a4895719ff0ca417c81e119c70a6456f49578a3e23c467f4009832a0ccc19d889b0a923efca4590ff1382093c60b815d0a3e3d0419588cf235205dc06a812d02a247dc0a99641010e0244089843f0ca218fc6e481c10012214c387919721f20eb417b8ce305c23f947b089569b930c140e98dc905322dcc1a98ee69b93316417e8bb49383305c6658ccd164627044df889b0a9237248bb832905ea0be415782b103da48042858729236a465c38785f32c4259c2900c1eb0ee257c413c96dca2ef147c478887b0a9e133c6549227220d372666687191996057428f8367187a3724194877105f21a3c13c8cbf166a11bcb4f4dc98e32147c478887b0aaa153c267846f1952372465f8deb0f95304e609925b2949304e609829324b62ed287fc19506660cec90b889a982f305c44d504789fe143c21e4c178a921deca458fbf0e22277c87f870d230a22fc2f6867d08a65c2c7a548cf8f92444c8318875119d2f7e13f811691372f7c44d9177182e2d1c14b8af0982f488c68f8297182d226e1828bdf22ee226c823920105262bc2900d2230526305a44dc5fb1b1a0244387889b045d46fe3c19302a08f2b7c9118bb897bf411c5ef50118122526a5efc51f22ee1534808879317be1c3436b916f1176230c83191ab0fa221ec5fd84cf09d204b48ab91f716594046a4580d50a6e194cab29625237e124c8088dfd0a12140c1fa923520ae4b628dfc51f19c6155443a9113235204b40a881530226590421f51779646488c667504781aa12643259047012617e408b95b504e1411e4ee907d12fd371e2fd809126521b025efcd2124462d221b5c78317bd0cee19d836a989b313439d475b90e621d440e911322b2371a1b5c19506664b7c1b59371033a1d6c28f96a528ea05540a8964100da04b48bb92231a3e34846768bfb208e153a8bbc15d0a3e2d245a38b2d15be13a42a785d708ee21d443b911322b225840bc873b12de02e43118b3f090210fa888c09328a931ee38e832d2d012036ba2880c989b09641874bdf97be143c8f14bdfa60617e462649fdaade0baa478c87310ea207488988efa2b200ca3adc71d0e323482199c1950eb62a0c1998a932476291c4778299158123be1a282f903da23bc47882f5057632d415c81eb152645fc538923b148e0bf46b089fd2292297406992b286671d6c1998a828eb706543ad911118f62f7c64b8c9322ee31c2171c2e30e1d45de92d911e97bf324c5ef8c70a23f0a645c24c8d9b1e44b25efd11f17be5d045894bdf8a3e5ca4b1c8c95052e21cc5ef85552aca11bc6464c7b9926147c0ce93712d4a2c4c63d854f10ea444cb76511f8cc2198cb048c8ca2234aa43ad8195192e4444589899b133a340a888d1110a3e056cb94832f192a44cc38991e2a2234b7c63850ff917e0d9ca014d038932483a3adc3330eb6065491e8d029ae3473c1a2815129d25a52681cb23124e24941a291cf1a062d1c14c8adf03e307848e18091057207c4af981529ac303341fb816d01d6577a681cb2313fa2bc491d829315bd33fe2a78555165a11bc5b48b3e996b18dcb70475b86661d6c0ca49fd81aa08ec1a2966b19fe192c4ee801b2386024413780512b460ae40f8475b8eb60d1491d948b22fe0bd417c82b903d65a544fe970b196a1524395953d285e588413c92a706460e2c286967099fb0354328826e996b153465a879319fe33f462e972918b533f617e8fb505260cbc60b49fd868a0be40f682f50576522c91d815b0a3e47bc4fe8cfd0f92444c83188752cba133c0c0832f1a032ee414c8d1e99fb14dc0bb8175017204b48fb81530226021cb2092f3087e0dd431d49fd934633f23adc15b0a3e48ec5ca875b22aa58846658cbf08de155443a8877222625840ba812d23ee054c654806d13c91d6e2a6834522fe0bd461e815b0a3e333c4fe8ccd2e161c543c9966b197e2ab43eb8875119659742aa84cf099a05fc224875a955b444c8ac8aac99ff08ec32580d52aae27724fec34505f207b491d8b95138226fc4fe80fb19fa0a546654cfd8f0625749ce930307ea313265acbb72e522ee2642c60f04dd31363238537093243fc9b4843a974b277484c897e88c3118400d4333866645fc17a82b9033a5a5259ad11322b205dc39d80b929912ab60ba910b025a1b5c6b049e58bae19ba4f1d20111851dfe31f823f04e10d8643a965c86870334888433d885a09ca0cac343032a32d41b08c85067a340c1968d0119fa1c7455696a702ba5c8c8bb41958efe2cd44f289e303291dfe6808cfd067a340c1b08c8524462ab21b0c361196a0d0c5d2917516690d861b08343833a32d45d2819316690cf61a18b35189a32d4a28877f13ca278c8df833d24f50d0e67f8343196933fe4f289e306aa35c467f877b223e40e26b8c299286d3406680944f196a0ce4b9e4d01a89e1e4465a4ba5955a513c67e8c4d1a06488c6428ba519fe0d14b948d01065e1e0c8bf923b1ae23f1a5d2d44f19fa31346819223190a48ec14c8ba4989b313467f829929013136a4b9663174a278c4f288bf189a0bf4a278cfd0a3a3d04a3f5497a42a3402a40d25b174951fe8aa8c8480670574b78852b24be2fec99891f50065513e7d18ba50532486467f5437a55e2e926b8cba505fa31324abc9571ed9060e0c18d70a85b) (q (ReplayFast.packedGroup 6 0xdbe0cf8545117906ae4d7819f263e14942528c8f0a821c544d2815d065a054409691a913e235dc3e487d30db21b6c0d5881d230e1e9c462830d24ea0dbc4f48717014a1c1412a90911a6d2696642819f27ee3e8c0a88155238204b40368b7f162e26944d38c8718fe20ac89b933a96ff33cc89886d705321c3c5c08b7f0baa4d1a679cb1115ae50e45874c8f8eb64c7c4d78c85033e4fdc2928fa302a205548e0812d00da528c0ad81750f9a217c647939d1a164cec6794c8f99164cec6414c85833e151425788bda8ee0cee19d81512d2a22f425681271e9526be98f875b135e32141ac879325e6323c38686d726d235fc5a953698e221c342d586d70e3a0cb4ab48d89054e04b46c682f723ee25543004d7f969e227414c812d25ba2b92647d2f30a4a12bc64f8c9b1632139480f897310e621d43308663030a177c3868c8f01b61b5cb0490372a4212ca642c9af0eb60d643c9931f25e632341968c851afe0d643c98b4d1b1e448a642cc8d065a0a64642870d0dae27c4891812d25ba2b82646cc8d1aff363c8984c8d962a407c43a9159191926be3ad931f0a4a26bc6518d271a52407c43a9113235204b414c92dd178926be3ad83590f264c7c4d792f31afe34946c7967e9aff1d6c29294e92dfa0cac9ce812d026204bc9b4932b1afe4b74a75c299177d35fe272901f1afe203443a54e98a4a2d4480f887522b2363c8b752f383263cb24d7c525095e32744d989af19424f0c80f8c3510ea0774074911322b22c6c0ad91ff02ee04b4388870d017205448fb815325ba1b5c08990c9010e52843668f571916142497954df916a512c26a8131025e22ec3cc880d081227a2642c32d0e2a14948989021273a250eab4812f100d0916a4d80890386078415882af12864e4c9c88245190a0a322a9d187118a154c3af54a3a9462d52a66c5250dba597c98c531f895e532498f4b3b9a5234345e2943919e92cc65a98b3b15ca50e459854c9833e35c2a5ed063230e1b2a428d17f10a1528e59e8ae728722cca99cd339096d525e7de835b1fbd4c7e3ad931ea91f5c2c17a531f86b21e4c2578345263d52061b3954ea44f489c8ff547f8bfa3c1aa3ac60d061950e62eb9346901b1c640ad85430a4a129440f91590f325bc4186916f0e76027cb618259101919463289438a8ab1baca38500b8f7e402aa28c3a308ca300aa27cfe306b63f0a046c141011950de1aa82f89dbb3b7479084b11e5512e629295fd097204cc582536384da50a4138532984da541413853238a92522c7df88be8eb74aa43ad519ba69659c26c2c15b1b091d6e3b7875a9b0b219c6c288b89e871a3c00d919a8d43382470686a11c2133f609986dd13e131361a991909287380cb74870f03ca465a3adc75b1286313490b84c119fa0d9c272932909ca1524292951f06a61a3c17a889910f64c5cb7f887518ca30c4096932299fb0d9c2a4834d2a7a1a3c00d948b05ea0be415c82bb03d609e48cd92a70646021c28681532ce204b42f9922511393136260910f1f5213942a4852510f621cc43a881d22264564a458fbf06a633f417a82a7189a056c8ff8177025a05440a98113020e50da626cb53162e3d0c38c933102ba31324a1c75b09822d344a18c9926c6317cb7e92171a454d8e7d4925b19fa2eec1498c189287056c87b834d0ee6348c8878c5f0266219c36e87cd1022496c17a8bbb054e0bf416d420583264abc074815102aa15f42c281af035a04b488882052352250a6d7cb05185e36260ad852502ea564c4ad4cfd86a60bd415782f903d615247df948b292a33f40a082df1b1133f61a982f505620abc17c81eb0a923efca45815102a6021c0839189132608f48cd8d75292a33f25b8c7190f921f4c40e88c51b5e51ba3adc75b16e1402e33780e296e31524388948b1f7e0d4cbb6870c8eb74d8c3b9829909821524292925b29163efc1a982f5054e1d6c0ad900b09ca21ec43a911323fe05dc096815102a647dc0898107286e4c5c5b884771fb550de0a9808706a6152415781c12dfe1a3c9cf500b82b60a6429284af170e2ef41958719273a5bc4906812d103a12c40a8815323ee22ec08996410e761a94805475b85320a5c2928ad715ca2b840ae8f850e3213943ad887aa6c70a5c14c87732a7a1a3c00d834d0e56496ca4582f505f20d9415c82bb03d609e4a4a95611aea33f667e826f1c5b4d8c716540395c22b9456a93c382664e029b4c7c922261f4c40e8829118a5bc41ae936922dd4e76195815b02ea27c46bb87c92226418c414915706ba05249b4c299100d1dbe3be876e8ac3125c2b0532996a6518c58348a3969e518c582476f86a61dbc347801b2b461cf21c5d72101e6523c1c588a291df207c47753038716430296fc47508e233aa96cc62b03350c9e82983270b212d965b2830ea56741049e1523582b60574589520f817a375a900c50f0a220c8227ad159222613d28bbc4fd0a1e1d3a87fc0bd2a393d86a6991c3293608f415793909dcf0574ab84ddd88fe40bc9e78ddc9b93171c3884d799f7a09747ae4c178f9222ec40f80329827142cb3849c1866252f24abcfc31de235e416a90732011226e19c8ce68677152ca458fbf01d10026ba0800886671da4794400986760ccc0ca889b182e43fc0048c130a3e333466580fb0e3257e446191ab0fa2153c5fd92271951) (ReplayFast.packedGroup 6 0x283631b9566867724e41718c9d0e3207747df948b02b6129419d8d092afa2dc4096815102a6283c50691f7020e044c0438cf10176344c340927f273e14445d84b718a4a46a46c487cd0dae217c91c933b19e10cee19d948b095e59ac06a89dd16e204b40a991f72c812dc60ad81dd0a4a46a46c48b710dae0bd417b81ed04ea0a0c61842e38bf6363417192dc96ef1d6c00a97411272149425784a516362d5c5a8815d0e3214f480f887310ea1e9c889915917f64cc48b7873b025a02e436b8409167a31fc91c965692732ddc392878312724a1429887110d721d4249ccb7724261e0c386895d0dae24e40ad895109ca1e0c38686d72916484c45c895b131e04b48b481512c16092e0a9807b020e043404391892182092c50ac3fd016d2546631943519e124e65a88b7724261c943c1893912762c2c8b481330c6a343429b895123e60fd423186d7088228549a44d0d82661e0c59e92f9230a2cca5bbc4af239e2ddc5bdc78d068a523a5bbd1cf1a1a2ddc693931718d12dde8e78d0d2916056c29284af1ae248ec1a282f505f20a9c15c81eb1ac61394aa893c310ea263c88991ff025a054c8fb806d09e646245bb8c551ac24b141bc8b7a9ac7318c5df81330dba219c17e954a9a1b2d5c68691cf161534369e1921916a1203639d84091019201e403830a99e72d3c1b48b148c831e0c379945b055a190479c4c9f81b611724a8c4e50a4a1544931927710ea1b5c1bb911312a1323e5c183752636006a0cbc1971e59096612c894c966b057440f953316690e9620483a5042a0f2a63fd63f0e1930c691c870f2ce217b435b8d6498431b5ca954c1d87e611fc9f8930f0ce6358a5bdcd091a1a4f0c6284b7799ea312c9e18cf08fe71c543f94a1782663a340b849518a6e191c4a891f2942b219405c967492a3143cae88442896b0cb4a664369865a35da19dcc1d05262efa102c087012204348c482412c6d05962a5819328c20cec0b2933c8357057438e832d096a46a20c5c5cd20a900560d5890b031606ac3ad8a15040a5d044a88369203e21d4889801524464c5c61840158a4a2c5c00a8b0686d30d645a68c992a0e317c0ad836909a925461ac8951203e21cc43a9113068a48ec50b8973262e06143308b7701b60a4cad64a17960e2b8c433815920760a4c57a4951969a317c0ad832f10ce444c91d882924162eea102ca15239e08140ee8525142e407c4398875103a444c7df8b7b244647fc5f2812d171225441498be296f707747df8b1702ba1c7419691a926560c34096825312a22bd250bc359169a3264504950702b6512c26a871d0f92207c1868be523524cac12984c5025a2542102ca170a4a407c43a91130409285e5048a0501d12856692901f10ea444c2928a1518ce04cc98b91a916aa48f46504a15942a285c0748b5523fe04b44a88be513fb30841498bc292831c4417a82f9113207840f6934b2191206e09382f6896b04b44fe418b8356242c25a89410eb631fc257818b1366407c43a91130eb6206c0ae886716f6488c14c8ad496f70a645bd481b8eb6322440d8c8499130a645c6481ba62e206a0c5c4af0027064c079818b02ca004a63fc525095e5d044d994eb16fe2b74099829916e926ce04881e11b1a57040a94015826646a2009c1930026054400a814692a31bcc387948b136525060d582c3096a1d6c4a08951103631fa643c35105ea0be415780f983d603e259dc1411675206e80f8875222621cc831852502b60cbcb22818502ee463c4b1809b0532052c18180e30f82206a63fc525203e21d488982050de60774a458fbf0e1e2f9463f8c87025a26ce0a88153020e26ca643d01f10ea444c29291a9190b0a6456b4c7fa94a2f9604881e1170356dc96e420583ba3efc10249519282407c43a911312a247fc09686f303ba0d64a458fbf02a21c3c96e8153020e26cc14b84c493670bbc17581cb055e44448c481ed170125464a0901f10ea444c2928951163646a409692dd06dd2546102819302a256bc4d9494186b22504a8386f303ba2544a458fbf0e1e2f9414b89a697cb1494257901115ba04b40a88b3b23ee054c17782eb2da601ec08381cb055e5224013911105e22e0611e85c705192b760ad817505321f24a258b86934f541c5f084c512df1c744d3495192a2254e14b8c1c92a34044a7549419282254414b8af292a340445bf4941832637bc0aa9709053225422dfc07b02a912d60d5875b095e48f4a458345239e48ec42882f505f20aec15c81eb12de12d44a99317053252944a085be92a70a641a28953294a16fea4a894b26f912d61ac8b7f203e21d488985df053212d2279c0f7010e04348c490c10b7d12d6272852515aa04cc43391f902e212d40ac84f301720ddc81d93e5098a2b7405e8b3115b52dfe14c8ae092df1494a7584e5203e21d443b911312c20dbc0ad931723fe05dc4c78b7b025a02e40a991f700da021c08391891896430412380b708ee175c4b783fb18a92cee0e482ee966314dc8d849e9ae062c024d7cc9f1a521c749578b53134f55a44d2c2a71b19250e19691312042250c45a45538e2a1f243e98552917b194421f844107124ac238bc29917890dbe14c8ae683571d6c29284af263e26bc9fb819f03563e8c0a8815506de4704096806d16762cc45f28c9f19122e2ca1c8c808027054400996b520a1)))) (q (q (ReplayFast.packedGroup 6 0xcbc29284af130e262c388870d22d225742ea86d718920dac6278d6f00f2216c6299063091a19cc1fc8c9f007109660ee809f262e5ca480f8873030a25cc91d825916f10e96a45870d126a1c3c2f685e10d6e1644121936284b3036c3308293297e066a04fc32f02b6027c6c28867299a1b5c889870f105217ec1ae82fd1779027e0ad85410d2614942528c61130a2624898871520425c7441586d70db21b6c46588cd24721c3c88991590f32258462485d50bf605d4b118607013e139c5ba84b10749077625781dd04b21e0c4ae870d0dae0ecc80f914310ea04cc2ef84b906d627a21d9c1dd04b21e0c38686e30dae1c442f6812112ba0c0c1e5948b0a8214942528b05162a24bc59783b30266057438e916912be2f6c27382a7096e0bd417b885b050609d43d383ed0c4109662928451203e21d4889825902664f0c8d48b1884b3407c43a9159222621cc40e85410a4a129457d8b09290a057438e830d2656588c12c87a688a32c1458a84b5169d0f2e2928ae115ae2b540ae871d065a04ccb9243038bf6363438786d129e64b720eec4af03ba0c0c3c1895d0e1a1b5c8e682a705725a541b5921d0766450c096813302a627a45808aff022640321d9c525160a2cbc09982fd09ce2052181d48b07662d3c584893702660bf48a1918f0dae1c3449a870f0bda1784181859087671ccc1d9912d118646ac431901f0972228c1bb84e7165e17e4049935a8767522c38a86930a4a1b5c36e86d90e1a24d491c870f1222243c4898b0515fe17542f685e109ca407c2c8887310ea21dc301918722b22584b118303231e1d74149821509ae1c141e683cb0816403a181c70f0d6e1ac42f0832905f209246bd87d483bb077418187830e1a4bb436b8ae122f62b52181cb4f1612500c09985fb244a450a0eec7332476500a02ac0152432473c161833b002a1494171921306060cbc1d9857300aa44a44b9901f0cc221cc0c280db203e21cc831896309b221dc4b0887522261394257918f23fe085c10a8293025a066c8fb8451190254841e54055858615cc9098525094a326c38e832f02b607742a095692896135415387c9103e1e6417a82f723524cac18683ed05060a04096805502a2054c8fb9671022611722b9c32f02b615043498525094a44c438a90210dae5c7410b82152472537c8989729065e056c292899f134231f441584e711962334468911312c21f640ba8963096213641e543b3867614941d98b8b22522ef21d9c33b2e521c544a18b8686070054ba091cf06760c0c171880d03ba150429284a50ae62c645a7815d0e3a407cb91817710e646a440e91870f4e04b4185875f07da05440a991f703820a9c330807b020e044c27182f708ba17441d945738e2a0b8c40685410d26149425285730f7e139480f918f22465c8c6d2887310ea21dc10b82150dae1b6414984d70e0a20748c3915912c248e43af96230c0a20fc0ae9331061a25343d3483f922e2454587900f06f20f2a3dfc1dd1f7e522c58a88170f7e048438694330dae1b9c33a89f1052604b4579815102a652b408986c2902f48e44f991f68f7f2c540ae81dd1f7e522c2928b2f09ce1efc38786d7225a256c6e1920d118604b40e082a710c605440a982f71ade041cb388c1d166d1efe59784e7162a057438a85410a4a12bc25285d50bda1af435886b705262bcc3df8397166e0de440b883f042a0f2cac283a12bc22d0241fc15d0e2a150429284a5107a20fc3d3911322b24cc42049622902f0d747e58fc90806209a3dfc9dd01aa114483e827b04dd15ce0ee8fbf2916149417a82f9056215cc80f912318f61b5c646870f0bda17843df457385ea3c7c15782a703ba3efc58a8cf302ba04b4906829302a61b5c5798107010e1c3438786b113250c0e00a97410676473c171880d0586150429284a515ae24144838ae515c2057438e84e5231a407c8918da5060621cc36c86db0e0a205c40e87a728ea15ca406c1dd1f7e522c194832d05ea0be458a8ad716320ac40f6901f191a21d48ac912d0dae1c3c2f687bf8b221c3c35887bf047e1f5614780f718611efe1498aea8eb711c44b3433bae8200543ad833b2432522c49c84af0f7e056c3ea878312ba048438687110dae1b8c2ea895109ca22e44ad898f189604b48b4895f02a2054c089836b23be3144339807918a91f563ea880d0656056c2929317203e233c634887310ea05dc38c881d166a0c341298bc6901b349cb7e8c628fab328c64e93c318691efe49c8b1b16162d440ae8133278613944ad8b570dae1f5219dc0152426005490c833a8f2f149425283791ade4a7c42d88650f4e1f4c202817686771d6c00a974112722ddc171833b09ca056c292901f10e621d443b9063222625848ff8177025a04c409791f702a601b43df8ca3143628645e28cf52ada455cb2d814b0136085c3cb900a8f7f12bc80f8875222647fc09691f702a659040a8811300da056c2928177017204bc098887712c24564439906309ca0b0c5068a0f12c600e40a5809b0f7e519c38c880c8f7f26c44d68c8319161e5c1bc95850f7e038a507c32b2b3a322c238837906b63f22506d567184231fa19dc1dd12723efca458525095e3274693833b0e1a1c448c294330dae17546788d89025a05440a9806d021a4fbc5068d091ade0de442d8865253e519c3e984052661) (q (ReplayFast.packedGroup 6 0x522c1a4925b06a6547c17a82f90d1e09e48ce88a32ce25bfc3878579252e04b47b493f323fe4d8c7a78aef119e2f8c25a8bdc85b70d6441587930a3e129c4878b0716aa2d4c303870d0e222c5c36b890724760d1488590c915c60bd446091f705fa0a9c408812d05b5243e253948b0e1a1c4437288a7120e432445c84b51815241e7118f5691734a5c14c8ada914f024491d815329e6363225ac51f096920ae415893116a624cc58383670a92129c1a4925b06a6547c17c8b1715c61a3c0ae871905fa2d0cb388de9252e26f459c482b86ce522ca178549094e496c1a9951f05f21a3c8ce88a704f259c48db870f29a24d8ca52439582860e523eac4f3097222e448387d518be20ac69147d5897213cc45c890706b21e4c3ea8d2718c20cbc4878c9b1f861c7417e9569134a2ef2487d23b068a2ef417e8fc68fab0d6445c879309e612e4483870d0dae056c295913118c6243c64e95071f861f549ce490fa47653aa483c3590f262d34386829915c248ec6c690e925b922e627981b5097222e44838c5f140a28241a48c990656243a488c7190a564b740968b3513e235dc41482c906b9243e92d83530fb22eea483c4b9036a13cc45c8905120e318464d832b24b60d4c3ec8bbc920f14ac25c81b509e622e4482948b285e0d9c2a484a724b60d4ca8f82f505f21a14347919d04f259c4b7f870f252e04b47b496b9273a3d3c1368be0920b50bca45834891732d3492d8b7e86930d24a9e82f505f20aec45148a785f2228e2a484a70d1e46747a196152ce113c635487a5114e13c48e2482b9406281c4158d24907f0d4c41f951e90cb04b49ce483fab463d0a407c6e50dea0b62279d3df03690d86a3882d99e8654f20dac4b9002a228c41f88650a3e06d416c8361120e32548948d2086c315243bd83672e16461470f91d11e950b665a492a9120906d6432851f22aa06d416c8c5b1a420cbc34b835d05fa2edc0488153025a09be8ff9107222609ba16cd1552e52317491d8bb905fa4554500948b00120d146b882f905ea07ac15382b905b204b48fb815319da044c27984711be637d4b3842d9a3fe1f34889881110ea0b6cb2e86d709d248e4676426f899e0d820dad48b22aa002428f8b49124e2c0c5a5871524762b7c17e831706520be417a81ed03d60a9c15c82bb1172155443a91592c4606d427a912d0c4604b457886d702a608eca4a870f12da09ba0dac51f0aaa21d440789270012483c6eb8af1017252b411d81b505b122e62388467165a578c59f486598ae27d44fc8d19168a1a4c4158d1b0a9245543bd83671922474470f970b102e3d2a415c52b02b64084898882b05aa440a41fc015114612e4432851f0012243c41f88b9192a316c8948f411a420bf492d8bb6921f002428f890f1692347423a855510ea444c8ff8299025a4b745db490f8012147c48797291222347ca9e834905ea214415c8913025a05340a391ff009e444c43a855508c6119c96f8d0f122b0e9c1f249138cc247dc67588ed2bd5244628f835908ea155443a887922b222a4a5086d70e1a1c3c3c985d52a7a19847a9490f8012147c5a384750c4e155443a911322b21cec14c91f915be04b496e4865802a12e45a28d191a2e14ac48788651921243e68b88efa4762112451c4b9002a228c8e788ef2646241c5a48c9524463482483c9052e52325c195881711e233b4274965c920b2c4c3038b4a91df473c5a28d1913f632444fb832b117e346c468d44b182e1352451c0150972473c451851f001220fc45c8d1d192a44a4690925b05322eda45cd72911a2324c45c925b192d2346004851f119e2fec19588f1025a15548fb92de917300247c2911e907f20fc5a448a3802a473c25c8b451a32324468b852b10cb4e7409692dd108b0a645d9483f968e3e1458941b5836a09ba40ac78325e9203685480f9827a050c1a880f905f11f6617e8fb48fab0b1c90647bf966a2f423cbcf5d041639aa38dc14302a51b6e8d18f428ce7129c4d4853320a64a422a5d0550b9a138a25cd747097200542a54573865a147c38e97232351152e2b9853f8a9614fa303c7150a3e0cb44789723212623bc4654573a47a181c3398573001119ce4cd899d02c9181e4fd89f702c915ce1a88529065a1c74b91932b080205742a08c7b05ea4efc2aa82a709921014422830a897313042a58015097214fe0c98def29163efc82f44b9940227fc0b244b588ea155443a911310924564a5086d70c4e12d439d44b788b6006a25ad24523f20ddc82444518de244921e5c12d0dae46ea1d9c4932c750df68db860086f7422c32b433b89425d8a12cc01b272505fe267817e83bb14fc98240558dae274200ac0152432015204fc27505e9015602a833b2e82005429281dd02b60cbc12c809f076644a44b9901f226621cc43a871b20c606142ef89630296052498b878312fa25ec386895d0dae309cafe8d6f06fa0ddc1bd8c2901ba40bc61543b383ba027c3c1832f0796077404f878302b615042578c2f0e3a1c44386895d0baa1b5c6248daf025a054c036836b0f2e313a04fc525013e5ca489493171865096619d80152e8201540ee8259076625cc80f866110e6061406d8783095e522c38681210dae1b8c8e69143057204b4b4a815302264c9c4af91de876709643c181dd065e0ecc1e5cd8f1b090ece12c878303ba) (ReplayFast.packedGroup 6 0x2ecb6042058f061c3436b9169239a0a9c15c969506d606542948813025a092a0d5c033097200540d58205215204b4228831f064e08d41e3826f065e328426e923b13f90f1e854812d0de208d4387851f23fe09bc889832f10ea0a642aa897908ea0f1c2ff923b19050f1e5d591ed17450c9e29a86f10e1e048c22890a9258604b4253832716aa2c1c2b98b1709ba436457a923b15c60bf40db8db30693415c5e743278de21c3c854845125860ddc09683270ae60d2464285d50bfe078458782f909d211dc4bc832910e621d443b9187222625848fc942b078d0d26854812d06b214d4378870f0246137491d84c5069212d430085cb22d912d6a4588b8864f1bc4387851f215204b41938b1b2352444c43a836f12f217fc599432789ba0a5c57c431f8356081422890a9025a0c7c25a8d2518be0cbc19382fd177648ec4b78c98896b081437881ab063e0d6422890a9025a4b0c25384b509e6541c3df832705320a5c4d3860721322e1c56e8c010a520a9c16282c9174e0bdc6e291ed2aca59c2303c6f10e1a42a41ac84510a6a1c3c091948b2586013c1b886068f7f114429a86f10e1e048c38690a92586013c4a994eb29160dc41ac8607a57617a43298bdb143913ce26e923b294912d6aa184b5065e1374617871d2ad20a641538d8d16e9137629a86f10e1e048ca4592c306e242a44d59045206249042f39024896b0a5c5e8431fa15204b45a68451096a2c5426e91a90a522cdc5a88b150e3a0cb414c829715c22bcc6c682a72aca0c7c5a0881f1196276226ecb51162a1c74196815d0f9220741858299054e363457044b5969a48ec5bf420589ba12d428f81ab242e081462c8d1f065e44a434b835d19260bf491d8bb4840b06ac25a84dd242e002428f84750aaa21d4889820523fe04b496e8d012252447a102c00902b6147c23a855510ea444cab8948b06b20a648ff812d02a24b740a9960b098a253c10244dd83562d1c14c89b315bd12d668b8b45242e346c19788ef19221c74ab482a7053236345d9434988ea483a193c15b1f8256820d5d3df035508d628f88cf235106ae11a92170a3e1bcc5f281ab239e3404894911f19250b6e14c8bb88357002428f8b47169611d42aa887310ea207488991cf03562c4a11ad3df242e1bcc68b8b451a362114197952919221c74ab48297054e509c60841b5855a52741a281af064d05fe3c98f2c806700541ac81b505b60d242798235006612d40bf851f0d2e44a4b94832f114612fca45835d105230cc17e8b8a896b228c25f948b09ba20a419784b50c0e2ef464d82fd238d181e197815b0a56408455682fd09aa2e1a25ac32f18c22dd4617852b0e2a135414987be860712fca45815123ee054cb05808700f6043408391892182090499280b707ee49aa0f4c8a3126a1c3c91c85e10d621adc82985910486181a0bfc51f114612fca45815b06060244b8685fb045e4b7411686e5025a04f40a1935503d2079c2c88175004e525486082430f92444c1fe906310ea02dc43d80db02fd00ce1a484dd0066522c25f88a31052147c0ad87d511560d7425a8c6905fa2f1225ac51f096a0bf45c6881711e2220c5d144b5896a30d2414c345105512d628f881711e212d23eac8a3097e522c194832b05f207b44158b8d0526513c5f38ba519161f543728591295a08fc99447d586521c3c91c86bd2b3a11c47ed4033914612fca45815b18c6349c5df82fd108214ac45184bf29160d744138829103a444c8ac803302ea327409687d502a121061ac83292a0e20ae3ea9190896b21ec2748c4a846b005425c81b505b613cc41584b509ba08d40a8812d0ae646441a28fa515f5181e310964f09fa0c5e9218b5e846b12fc41584b50a3e228ca45823509ba1f5430384a9062e1c5458c46079082181c58482fd15c9210656b82fd15f51f561a282f9114e0bd211ac4bf1146522c2538329065a0be417a81e103da1f54a428ad7046a0bf41498aeb174a2c4442091f721d248e2420cb0f108259c225fc01b0a8e3efa25ac51f06922c2c25f8ae705fa227c43f882d06ba0ca425a9190913f21ec2aa84e908c62ccc04985f923ee481491c44bf86922d5c28f83592e1a4b7436b84bf025a4d747518b3310ea220e274887a896b0bd417c8b57161624ec451948b094e07840f68ae705fa12d43ea8b1b174a37b440b8b3d2ce22ccc420c471091a3ee2415c8a329160d245828b4f16a224bc26e8ae105fa2104194832d120e0be417a8b1520be07b415d80eb1055210638a852b125e24a4496948b0d2645941ae87050e06209c414881d230e444c8ac80330ebe588c8968841162a1814311859d0dae2cbc44189350e1a1c3c44f86bd0bc2414c2c88661068a554c3358fc508ca2cda483c92f06520cb417c82f5162a229e0f687d585720aec3ea882a91471bd4b21482b970645e23eac1070e364e4a26ed23b060512d61498af8889f11942274349a9021dec88042db836a12e400a835909e61f5416d83490f26147ca45870d0e221b9437a88a7096a20ac6948c6509ba2f02415c4a72e52241c6338bc30c020bf4a5b92971bfe3454685934b08ce3f4225ac4b50a3e129c48391110c02054ca5b9297025a47fc88988750aaa11d42378cfa896b129cb9484b5120e180494b829917550d2627983670a92005425c81b50faa0b6c28f84a7285e))) (q (ReplayFast.packedGroup 6 0x32f40a8815523822e74043914519620e8423985d7091e00cc66741e78dba068687d886681f311a439a40bb81f202ec0d081e70f0e387c711937112562c1449796490e221c343b384e31ebe2d143718bdb026640949bd8ef1200a2cdc30c8fef06f2102c59783d51ff1068607c80bb002a270c59289c502ca27144e1880c81771ccc00a8545182a14c43c292850f1636f457e891d1656246c05d8b230a4a04cc0d08b0d0e3a46a438687c90dae461c9db84cd09ce1d7458e8329225e25020d0c72528621d3c70f863d1ebe446207cc01501f203ec0d081e7a6e22bca0d0c0f90336005407d879128d64e6c0d0850112ca0cfc5748af90fe62bc207cc1e7114e03e49b88b05169e2c5419c82f505f207840f688b919fa2d1245cc899117213e4271819d02aa0544a2c90e929e61c3c2bc970e917306740aa815128b243a4a7991ad0e1e15e41ef860081f300546698c3f13862c944e28c7301f233f466440f986a20be40f682f5255e03e40a98d470dae1bd437290731b86164400880b9047e58da453c1e7066e0054ba08b2483cf079c45380152e8e2c3457e8b2910a233f45914851833e00ca0f3c34503ce067c42848ab8dba44b2453c1a128b233e244fcc410dba332a432ce9f04b63d72422c34504764dcc81d82bb204a4ca44bb41f1868a07c233ed4551dfa14dc31d90312a1e19f437e48418c9657d2415c24f04a2094c77f8f351d1520a652a8272902f46ec83f434b891a0d2a409c41120091f56ab5811a8f7f32d421d476387da327a3a5c12d12b11cf623388e68e5b17143354717a56a4e7a125c0cd049519f63979552869703fc1a5435f8b2a0d7a33bc2072d0d08161b982048ce30b7c7b44635805e38d2303c4111c71179639696f88af700c44eb45738b3627522a9c89b152513ce025975a81bf19dc338867d0036164206ec0df01b913562939530898b564495344b98a32265225ac59b2841118685f874c889f0cc426a43fd890e5c421fcd0531b3655521e3c16b21824e4c0f18290871f11246dd436fa4a6276a1b4c93505b10c9e09e960a863f5c7c18542db86a23f8a125c49920f109161fb90fd070e124409e968c84870fbc227423589d25542102c57b0b1a323a0d5c37306ea11820bbcdd50ed9014e37890a90a6a1e0c39291eb0e9500ce01c879b0cbe05440aa81b520ba0be417b83d7068a1604a79401580664864019801502ee1bc436b93df0972014c0d58243065e44c46328205046a522c2a28fbf243e1bc44d74243a91615147df921f0de24f7c029815b1a52319c295820519420cac11a86d71b1a0a9c90641ab802a05dc37886d700664f7c25c8053035644c41028fa305322de411ac19f1f4908161a281e785f206d629684a70a8a1d6401c9670835700cc00a948b0a8a3efc0bb921f0de212e40d587171f4600ca0d5d48b0a8a3efc90f86e50dae014c0ad81ab1f4608144f88c88835715147df948b068a48ec17c81ed03d606d410281aa836b1514121417780661c3c00a852d0246514c82e83d121ca050c0bb41ab8a561ccc0ba87d3118a1cdc14c904c82e3079c17b414b868a568c0a540538356014c05d8b5280a706ac9ef8933126206d437286f5243e2d5436b912d11861f442968545040a1b5c2958733126624c44f8817102ea2c5c05c8159247634ec02941b5835614b4253854521ca514c8dc870f025a050c5aa81231eae415c1cd8601046a363458b82a706d106ae0da81ab0de23e8c60542438ce60e5486042359f7e522c49a8673218249640f3831305ed06d60d581b5040b04b42f241b58dea1b9436b948b0a8a3efc90f852b0e664f7c29689f1036a44b446187d102e205d405c81591f4634ec6428053894e0d1417a82f9057207b40f5859120a614541fe83f9004e59c40a1908f071e014a0dacb1b24760dba0d5c5450a5a129c87294530e1e050c091905702ef4fdc1cd414b926a0d14a4e902903da43040da40bb8f0a591a01cc19f2a310056019890b002a12e401980390176052c68e94c90ede32546908c0105320a9c6c68bb68297005401984b9007202eca64814b19261dbc4688d1e829700cc00a819f0532052c4d98fa516e5052e2958033002a0a645f2819f170a21940a840bb8a8a3efca458329065e1cf417c8d1f03c20b6a01ccb4716921dbc67f80bb162600e414c829716062b7c4888306817748ec671403996962c4c19692350a5624944938299052e154c56f8af102ee02e41228d8c806700cc0d587832c8e00cc0d587830972005401c851f001210040a5948b0e1a4bb4090895d0dc6487410280bb065e1a5c137835d025a0bf40a88153129e044c086895f1a5502ee90a895d0f064bb4a45814b0072002428f873312462ee4676916905fa13a423885512e2e02ea102c0330356005425c92150f061c34371895d02424bb4a45814b02b600e4004851f2426260c62e8c4722d2257c89484e9185a597443a91132ae2475412193288297484c3c18b0325da1f6c56f4039a4261e0c399890118ae2d144fb89f913ea056c90a8d1b0e1a4bb48b4895d17661c8c31a8ce905fa081464880bb025a43a401c82f505ee14a413a81950cea593a05dc63512ba05440a9810d2c820daca2e819480731c7417e87830e1a1b5c197815b02ea204c14987c9054e418c40e9187222e0dac4b18039061a1d8c0ca84d30296) (q (ReplayFast.packedGroup 6 0x23c62d4860f250a1952477c197017222e442887330a621c943a78751182a16c4222c4452305239e44f840d200a3a847f748d1847602e4119826b006e502c7f748cf9c4a4e2c99b48b99cfa065c455c02b0467093c182823b1f4202741199081017d229e05c900504e61044406489f881e10447fc83dd1fdd066681381991ff1212e13f8ed69047172c8ca480da0fe3fba3c8ced711223e4222ac8811cf90b6e04a935d0bfa4e320ccc40f081a20320cbc455032e2a143c884551e5a066454a919f05b5204ea028f908f2311540cb87909023574c54d47cfad5a3ffa3e6cfef10263aca3c8c45502fa2b1c7968199152a0a6478442db95960cb416d477999be33942398cf688ab115419d845517922a54557871125da17e47e18a4915460bf4539910110462afa22ac45517aa1de23c5d5a914f60cc454d47798ef211545578a9523d21c3453986f11f860bf455f8a492056208c55147798f221de422a878b150a2704565479188aa1e2c51847798ef211565e487cf10961f3c70f8e2310222d445928b4f162a2d3459b87cd0e2a00943c8832d11762d04802918729c21d7c33087110f96138cb5c90c9165e18540f08473051a11547fc4811946628dc5158a35004a5dd451647cf90ce1f3c3c388108e971d2c66947cf90ce2b245578a850f9e2b1a411c37910463fba433c19f1e59212e5198a2b109628d20dbc65b036e4012428c65b0fa24012425c62710234acc802480da00a54ec7f747f38a4e588a3ebc7f30fae593466c47f3964e2d541968b168faf0cbc1988c748fa31f445308ab10c5a2b323e8c7d1182a18ac55947d18c522f623e7c44d15951f365a7936b166d1e465a68627166d06de0db8d2325b2341a3c3cac92a8e2aba3b3d0810a751d2e6b98cb68e6b1a8c2ca9754836f06dc60c8627180d1b2e2bc85870cad187630e87308a7f0054294852b197513560cf91c088370fbc33184690835123e38e91a5119624fa226d36b289622ea20dc5410f32213c46596f508990dbe295971a8673093c81887532d063d3a19ad75d1e4d0b76745825b1dfd079e127836f0a5a409c0bd8561094204440bc41b78c5218b468241a183fe3d52009c89b002506764aa90c882f3093c0ce41658af25d2a019d253219d004e0d081790066005461f8013196e059459281b7002a3324099815b275e1f3442f933b1956079c669833518e62574668923b052a2e5a0dbc015196e079c6698015196e056c854812d275e1f3c425813d2586013c1bb86f1017a14a44e289c3069e3344315870f083616b41f683ef2726560c9204165802a30fc65b81e719a602f44e289c3049e4abc5cb81b702ca064c6f793e121b2036474841e7802a1c549af88c30fa25d04b728b248027068400a8013164a056c0f38537187e27144e1817900660ce46648133066a219c63987cd102248ec1a28b9705ea0be40db82a7057607b416e863b0dae40c219cc1a1002a004c59281e7187e05e4019824f21b20e5485486f1027a0ce4639950718020a9c1664339938627146b0834529b10b3e24083f32b0e4762009c53f0025079e0d08015187e05e46698339164a056c0f381a1002a270c1ca8339164a056c669852b187e27140bc89a9155a1f5c46582cf064e1b2c19482f903da07ac82984c4859f0054167433982f2068400a8cd3187e14fc66493191156133445d918717a649d20d0c3390f16068219cc03312160ce219fc7850ac10ce6127801527ee486432d830310a2067c19c8c39017a3ab48b896948673093c0cf8fa302aa0544b4a8fbd1e1a049c7b882c51f4d0cde09393b086070c0c314862b19750c0e66b862d19710676b1a93572b0211120bcc033033a05e400a81e9913633520bcc89b121607a400a8c4502b6336c2958303199e04cc36e81790fa62314a8d94a919b2125465e4303802a336c29581e902b6093c296819f20b2336431493f70eb232f432d84d51d5a1d2c0bc41e9802a02f49fb8cbc833b00540ce8b5126e233520cec89b002a5d1c59540bb84760d14ad294d303da2112019c03301760ce417a82f9113207840f6819d28b205440aa8f8329e643a409385790e1e5a543008a3909f25aea05dc337006700cc05d801501f630fc66a8303199207a4639833582b60cd20f4c1e9002a27144e1834505f207b491d8844860707a4854812d0de24b0c00a8cd502b613746399507069e1c3ca258c010b5a1f2415381751b1a0bdc29485cb196e47b430041e9802a335461f815b19a607a40f3c1e7199107a600a8cd319aa07a438686d7225a22ec19f801519aa1c3436b912d11861f44295830283d3005461f8cd319aa1e4c0f482cf98e6541c45a944b180222ec167912c83d3005429589c5138607a219fd44b18e507a60f486d7225a230c3e8830382b605d409683028067242c0194335a8960cd2019c0bb006606863c8946b0672523a019c0150066214461e93f7033e48647d191c1187205440aa8c4116de30dc096833e8067005401981a110a23334099921919ae4fdc0cf8fa3238232ec0aa8b9b195e0cfe03694388343056c00a852b034212543c691850e1a1b5c0f3912d1176230ca2587d102ea04b40a994f116f631c20d0c15b10a24fdc38a852b0342079c0ca8627033e1cec19f815083430054665889f03410cfe461812d225500ce90c801519b215149fb819f1f46) (ReplayFast.packedGroup 6 0x3ffc4ca857292a7008c2a681a3123a4f2c7598e7d1eee082c01785a9132a06940dc8fef248224b677882d11f85247673e88cf020a3b5c48e896f1ffd247602b88cf1fde3ddc10586b912ce128c1278267088e06947d087dd0142373a480c4111fde0f6c83f41a392a63acc802802304be068c7fc840f12021b0c363891d27ba3fbc2cf892d08d61a04555491d92a63acc802825f03463fe42078a5904e6240436385af0d8639f408b802b050a03247c887b703fe20d4521857b038a17f41cd8fee8347068c2f78e7c84c31acc15f41a388c6254c759900504be09840d183b5123a3fbc1ed8fff043220364ad89431dad068e4a98eb3200a068c40642619d6600ac802825f1eee082c13089958fca1ee48668ed712b7042c796495391e239f403190051cfa254c0de8fa113ce241c7fc86a50f2a3b5c4ca82851f2201644ad829f076a200c3ff87ad20f601cc0018d36932b40147fc86a500461b0c558846701ee2ae24a9ce7d200a3ddc017820b04ba237c3f287af120e254c1da8950832f065c7c8498f8d4e476a4c5cfa1257e50224c4d3430fba41ec3fa898782023b5a4c2ce7d1fde5ab44be49838d5e4b3a4bec0310b3225ee71293771b0d21461058e2900ae21424b7cf770b3639f402b820b005e3fbcb568e251c521ea43d892bf213621b45fa8d8712d73e4413c900692cf3ddc2d486b909e619649678fef0c2a401c2d38fa1257e36aca0b49118fba0014133907b1221259610b8fc292c7102c490495ba0fe22e47f7803127fe15ea4acc5c30bb621b4b5e472dab2a56c4396495584ee3e424a9cff9117225467128850929f1a546c1488d853e200c3ff888d20f608dc2b5856f0bb5253601587b91281250e01590cd2a4638924a0c7af027202fa0b6ceb31ff224fc127918324424f6c7ff86c502da09fc04d8ed6927f103401b892d019215ac2cc87b31ffe41ec7d5893ba7f63e8249cc09b02d924de803884b1f4124ce2b989318fca1ee4866892f82123b5a496c037081a2fb4064492b806e4d641c04929843222343d68d8700e63894803892780b224966a28ed692470ed448e90050b6a06b401b83771ff20fac20680c90f6e1ecc41a907b070215ac2d1900927f63e8430a93db04ca19742f185fd12d61bf49ea491d806e097c208860720ea032248bceb3006e3ddc9e5820b034a38a43f280051ad9244e13f9006922314ec7d0490f81362fd402d8da2912b00dc22288950f6e1ecc41a907b121e3ffc2cc83bb0701243e3558fab200e23d67d0809d0a7523be7bb81a511cf08247e148d1813a00dc44a816d0f663ffc83d82bf0a76401a44ac445019117be0898f2c857f171c1119194836f3acc0158f772796082c2d393ad0191068e7fc802b0046153412f859f082203243db87b30f7620d43de87a32cce34b47ff90070d66128c22384571dae015c04d80e2833308646e58fa100560f0c2cc8d8726ce223c7c887af2d16065e13b8ed682db0eec20685992831022e12786348047065c0b688f5155e23cc0cc81b70046068c04a807f0116040452490c1057e0ffc7bb820d1ffe17bc3558996857f127c7fc90051e0e102c9ee8fee834706dc011849f033205b447988f5032e39f40d188950bfa4d74362839f0b66012c48c860f07520eac2c8905321821ba432e8267292a0afc192489594920ffc33cc20b1eed068e73e81b7004605b4a3f8a4900c708547e14023836e06640b688f3155e23d40cb8aa30346043c080803f1ff2524433c88ab14aa3fbc1dd8fff0b521aac82988950e2e018c8b88267295a0afc01148ab9ff24014363840b1155233e2d992c8834739f40cc816d1546068c45cc3c5077a3ffc455d7591fdd06de0cc816d11e62abc47a8197158e06dc4838ff90d4a1a9c234869f115640147ff8ab7200e01fc04585a90b8e504c9f98027259e414c81282bf1c3122ae73e81b7076a05b45638199032e0c1435286a70d3e40147ff90070b524b3c127826704d23e847bb820b005e233c428ced70467040c79641b782da2b1c0cc8aaf154611cc0d1c9071ff106660b68aaf032e3acc0cc81a3012a227c5249005036e2b1c24f8ff9081a3fbc9ee8fff0d8a08341008f771f2241c484c828304ca45420dbca4905322fbc54a41a383323acc0b68aaf032e06dc24f8ff9022e10347f7885114be460c9e581a325ae51cc92941b79d6639f4015816d155e065c5638233036d0666759816d155e065c55181991156297c8c193cb04be010c83f90052cca3fbc30a85b506f21974a398abe915705b455784451ff223440cb4445881e103480297531fdd06de52f862b23064f2c9ed9004833305b45518eb31cfa06dc0cc8a5f2796097c83f90051fde5ab41de8fff0d723fe20dbc16d15463acc5578197158e214452f81b70c56401422293cf0b521f3a428c8ab1cf905b619d816c834709fc36186c5049216a432e419991723aca0b6c8ef02da0664b5b936f093a025429681a3021a3fe475988e715622a3c14c8a4282db23bc0cb8e1f1c46214439985310e4a1d3c60a87510b621964845861502da44348c1419991de066475988f1821a3cb20ccc8ef032e23447fc819912022ac480286a70d3e3ffc478900691df23bc0cf936e9203103c3528ab091df39f44778eb31202241e0888f2c9203409c7fc93011fde0ef455286a70d3e1a947ff9007200a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3f6907b07e23e841b68ff90d4a500413c8f9103fe510c42540759ff2401480386c32d8a56541af856d0b3a3e447ff90090b96087ca7d94c51cc218047e18ef105863eb41da8215000e01d21b6c40104be065c80381a784fe3b5c02b82791f22068e0ff81d8832f5b1caca835f0b3e16747c88fff1fde402410f805107b6531437c92fa826f40140b68e7d0346093c4f380ab06da3fe409b861b04f2093413e8f91034e3ffc440941f0ced04de73e836d1ff21a940118401200e181409b907103e60f047ff8595078a253c444888f2136215caca8479032d0f060f9821f1f225654396909b08921ffc76b82a3070b09eca27436d815639f40118401085a3fbc09b90070c3609e4126827d1f2228447ff81a78b5e49245fb41379fde167c73e8023080204dc7ff82192d5a599caf6894e826f181434c80310b3e0db401184010b5e35445fb821f05863e440d395950b8a1fac3f8888710de1f0c41988250c5e0e041c286690e661b641e084af0a46402499c932f026e3eb20d1d00503463fe435281b714c21b0c363816d1aa207cc22b84451f421e541438ed6834740140b68e7d004610042168fef0b3e06dc0d18fff0d460864b5688392ccd068e80281a3200e35440f9821f1f2201642228fa108ae0a1c76b88850145115ea27836301f51116055861b049a09f45f7944f01f506de06a8022834710b47f780310b3e01240d684012d8e224c44b909b20f620d4aca83812cce3e441da8fff0b96087c2d794291aa21804067826308fe3e8400d80a31dae21f40328281004e0abc6d8416d9cfa008c2008f77005e082c0b681a31d664f2c0db8fef019210ac3db87b30f723fe43f087ed20f62014a0a85690ad634e4803893b04fe09e476b94431f21068e7bb820b005e100421884371ff23fbc2d383bd12420e0495f883b0f6238940398ed700b225520b6c023080240147bb85a104ba39f4017820b121a1f9c3d196c7200e1f7483d909b03463b5c02b80a302da3e820d1cf7704ba39f4105802f121a1f7484d82851c863e420b6c27903b23e42011c0230346178c2da8043088a05b404a81d082db178c3c88457034611141da8eb302da3ffc7fc86a7049e09947d0809d12ca2232222c7911d66115c7fc816d1ffe178c011907f088a3fbc1dd8a9c88af17bc011416d8bc6008c0d18fab24424f747d0824f04d23fbc75984571ff205b41da889511a1115e0d185e3004648841348eb327ba3fbc01b83e108ad178e01181a31eee178c7fc87911d664f2c01a88511fde4f74ba98fff076a1a9c2b9820d28221f943f390070f7221b48668e6d124921467bb8035081a0324406c7b70fc223ba3c8c8f10045178e7bb8023021e3acc9e580350bc60f844998ffe8bc73ddc01181a3021e3acc01a93cb2ea63fbc49888ee8b4b00bc6e98634804739f40d180230b4a2144759880d1ff222e42f18fff07d60864353837125ae456c1f483a90f22245c488861523051e4645c83b5049e25344b745e39cfa16944288eb3101a3fe445c81a30b6a06b408b879121e24ad448e91830c2a4f6c058865d0bfa178c17994ef17b64ecc13d82b50dfa482248ec80d1ff2068c3c890f1200e1a7c73e85a510a23acc45c892314c2579c7f747919cfa16944288eb3101a3fe445c802b034616d40d6824f04ca1e444918fa10f663fbc04e907b06e24b5c29d90070d56171c9f986e9204922e683f8fef081a0ef454e480d9cfa2144759802b0b4a068c45c83b5123a3ffc10c849f27b6460c40649298c323bc248eceb3034616d40d686b927b63e848c1809d017e1ecc83d93fb0a76180c80385c7090e2fa41a98690917339f44288eb30056068c2d285b520fe3fbc22b8fff2d5a166449487b70f22260c80381998d3a06623c8c24f04ca02fc04e8fa088af3acc0d180230a9a1ae49ed84a31f42460c04e80bf0f6641ec29d9007218e115c0f9821f0f2121462d28e7d034606f41348049267e0ffc7d093c5251a3b5c42889071ff222e41f5891925ae0ea448b860f0c221b1481194da922f16d40d692550cb9244652c846714b522e6878821f200e3e4434f860b08921cb2428c5a5034609a402480d9015a39f401189071ff222e454e8475130252ec55245a59cfa3ddc1058911076a214475993cb122e25347f787e5281e16946fc48519cfa244448e83b51eee21447ff83eb009625041279257257d2506105802f128218d2428c91d1ff23ddc10581a3004616a4428824f257e007c8b89375278a02ac30a80270cb2012c9ae95e3125b290c2338a4490a30ed47bb820b005e21447f78941282a06e42d2c5a52012186449649418fca1ebc4a8491d876a3ddc105802f0346247475993cb122e3fbc1ed8fff0b3615cc49487e50f6e250248ecf77041600bc0828ed71c4a1ea43d587b121361f7c436891d1ffe166c31a8bf51b0e25ac95f491d9eee082c27989671fde093c0d249119cfa3ddc105891d1ff2244475993cb12a63ffc1e28573129a1f924a9d3cb1d663ddc105802312a62a744a6847512df201414f49538416008c2388477148617ec5584911923a3fe473e802311722a7423a8981154a4c5448e8ff91cfa22e40118a9d08ea2a944c08f77041629040d186ab200e244495f95cf21dd24460d188cf1fde082c52b81a5122238a248ece7d1eee00bc0d180230a9a247475993cb12a6) (q (ReplayFast.packedGroup 6 0x8747c892211ffe4bdc0d689cd0b3a3acc2f18ed70892243a2f1c05f0162009ca77816b05661c9413d83208b3b527487740c7a00e100470f8e231eee4f2c95f84371fde00f42d380c71ffe08341dd83812bda361a063c439084e43bc18a80c702020a42063c5a90362018413b80c6818302647fc90070d3e04dc03a8023080203042f18fff0c5e3e84305859d086e0ffc7f781f3043a0eec2cc89591f2118be04c90070182178c36281371ff21a7c1328a608bc704dc03a802308023eac9108fa104d216763058eb327f602742ce87fa818302647fc8137004610047bb80c11ffe08340b6c16d1d6610dc5098fee81833ddc04c8ff9200e1a7c0608ed70bc65b247c845e381323fe47bb80c11dae04dc2d490070d3e178c473898a8bc701d403081af200e3b5c04c8ff908921a7c95a81370046100413a8fe3018e3acc04d80c50f661ee43de886b100a0394336832f0541031e01f90ef2182265a060c0991ff2401c34f813700ea008c20080c11f2207d42f18eb3086e031c7f789891f41178e01a8bf30191031e133827b08ad030680380750046100413b8fa102023acc01a862e813304dc03a8023080210ac2188fef1d6600dc2f180430b6a02641279183244207447ff821d1f22031c803827f1dae026c0608bf4818f01d42f181370b6a010c04c824f03a208747c881f3004610c4759842b1fde00dc20080c71dae026c33bd447018354dc06040c780ea178c09b85b50086026412781d125ee008c2189183016254a4a774099826e178c2da8075004610c4759842b1fde00dc2008099200e1abc30782611ffe19dc7d0809d018e1edc3d987ed20f608dc2b786d91f2208043e346d9835a173c141848117d119de03a85e30132401c1308fff026e16d4021802308623acc2158fef006e099413f81d11dae0874866879f1f21026609b85e30b6a01d4021802308623acc2158fef006e10bc21084011c3e388c3178fa10c2a3eac1328fff03a21a740f98457062a093404c94068c5f02743b380c68bc704dc011843108563fbc9e5880d0bc6401c09b802308624f2c759842b1fde00dc20090cd018e3b5c04e856c8bc704dc011843127963ddc759842b1fde00dc20088ef0fba1f9484d87b9219a031c76b8005013a3e8413b8f9103ea50f22d1c1071e5916763dc80c48adb09fc7d04445871e261a09bc1370e2106de131827d08ad04de09b81ad00ea008c2d79221036e09c422285c704c2186c21f837127de164423cc6e50e1911160db813700ea088c2d780231c3e388c80384450d8610fc1ef8bce888b401434c8075026e488412782230b5e008c2228f910b8a042476b81991a9d11161f085cb093218020dbc075026e06dc910426187c209820ccc1fd1f8505b601a90e70ae504de80281371ff21a940118f7704ba1684200816d1f2207d40cc9007070a3b5c13f8fa10c1218cc449889720f61f8469b800312190e163528d4f053e427ca00419983ea09742d096c51126225c84d87e1287a0004486416da00a04dc7fc86a51eee09742d08023080205b414282791dae3e843049067014505b680281371ff21a947bb825d0d8605b413b826d14c105b68038ff900463b5cb038449157104de8028f770046100409b8eb304e605b47c881991ffe1a8c106906f0c0a182480382791f4105b601a825d0b42008c20081f5121a1f743f287e720f61ee43d183f102d9066603a8f7704ba0884473836482db4334b638936826f043c03ac023080239f40b68075026e06647fc81a71d66460c1c28fff04320f142228ed704ee37ec7c844458056026cb45952301810e1673e802302da01d409b824f03323fe40d38eb30056460c20084451f2201640ff8385200e09fc76b809b018222cc3db438583fe008c0d38eb30056100434f95950fd6426c3da87ff01820a8c04d83851dad111630a85b5035a172c10f856d1e365afc83892b529de09d42c882b52402475c21e41a7880210dc1ff8fef03e60ef40d38fff0d4e0db6ba696668333093c2da81ad0046100421584311fde3acc8c180310c2a066480386af04fe3b5c02b809b01821edc3d988350f7a599c7ff85c701c6111c13e8be88333008c2188eb308563fbc018842f03323ffc35c836d1b3a3e421b6c6151e2e16d410f8f1b2d7e47f4a77413780ea05b473e8023080204dc7fc836d1d6600ac06487b70f661fb43d6907b088a11e47ff8219078a5a244a1892688f3008c0b680751cfa04dc1b68eb30056100406487b70fda1ecc83d844508f23e849fd856f0ada3e4402c81ff03bd15b635585c70c1e16d40d68285043e431c23fd03d08fb0a0c5f4447980ea008c0b68e7d026e0db4759802b080203243db87ed0f6641ec5ef84459d6639f480395951f2223d41e0c277022d0db673e81371ff2008c200843704d20ffc7f783bd034e0fac52b41a7806207cc10f8f9100b201cc3d487ab213620cc1c0856903bd04de0118401085610c47f78eb3006203243db87b30fda20d483d96671ffe04dc7c8805903fe565480381a71f424fec2b781de826f10c4759842b1fde06b420085cb043e39941da847d0702006c2b585a327f640247d08615232e4f5203ac16d1cfa008c2009005026e3acc015825f01921edc3d987bb10121fb43d6907b0f460fc47d0836d087e16ec02880751d66097c0158023080203243dd87a30f66) (ReplayFast.packedGroup 6 0x401c7fc861b0b4606dc2798fef004600544258f768b47093cb6b83628b2b168c22ad3131dad0a1e0118015200a00040f98fa113ce18241438eb3013a202a143c9e7004600547c89005000207cc1438fff0d461b6443e89871cf90a1e2ca826d1f22279c0b68023002a401400081f3044639f41b1873508aa3b5c14390068b2b279c7d08f91200a00042ca86a51ff21acc0f987348b2b1824011801503e60a742d188030ffe200476b87e10fda41ec4378101014e08dc73e800511be077c7bb94010092100406c416d9f22401400081f302da3ffc2e186a30b2a3acc12f8023002a352a2cac16d1ffe40143518023002a3e4400081f30b2a04048ed8ed68b2b05b47ff90050d4616547c8800103e639f402c97548db340143518023002a279c41c416d80460054802800103e617fc0b68699200e1b64759825f01f609cc138822304fe39f476b802b053620043da96790802229a36cd00502da1a947fc8699200e00042fa85e90bf607cc42b86d90e6a1aca36cc1bd0c36120436c86908e6b008c00a90051f42279c304941c82db00042fd8023002a3e4480281f305a605b4759825f01f609cc1118e7d00b200ac15288030f5a01ba0b6c5ff004600542fd8cad1f2240140f985a30e6a3b5c1118e7d0f8a09fc08290071ff21814235816c8f8b016401180150f89215e2798fef00460054802800103e63ddc12e884ba1da06923e2c9e7210e0a7239ad0051f22168c76b8023002a07cc7bb825d01f609b439a81011cf91cd612e8023002a115448945a3804600540f9805b210e0a8a23fd0ad2b29102e44890b687e3167c205863286db0f0c1b64385878a5d5a0ccc71f26f500067c881991ffe0e1400090050d4650142d18ed680033e440cc8fff070a080480283f1049e279c12f90711d663fbc08781bd1ff2100400043f1840240143518023002a3ddc12e836504e60a7440181010fda2fd476b43859cfa080402c8735200906667c883f1200a008c0cc847f1cfa0e143e286a50d323fe413090068f8b00545e48b98870b11fc73e900510a20fc40cc83651eee09cc1c285d9821e3fe21c2c8510d4a2eec1c283b507be258c7f743858d4a2e840808471070a3b5a23fc3f1004606648028851002a176423f8ff908aa401c10183b507b63fbc3e28eb30fd64ff430347c588fe3fe400a885103320d941318fa10c125074359c1051dad11fe0cc8851002a1a9423f82a5200e200c10187ad076a01da2ecd00510a2008c0cc80151eee43b446f44558d3211fa1f8d0050d261acc7ff86c70d7e170c2ca8201212a176476b8889213641ec22a827f021e3e841f88eb28d67401401180150bf221440cc83650f8a39f442b86b31ff222147598271081e0e1442548859ff240140808ed7070a100445547c58bf20664428869308fe401c3598ff9054a200c40087e10fda20d443788df0af63ddc7f7907f080250043e2487da1122fd242bd00510a21a4c01180150d86401cb6c892e90a3093c12f825d1d6635447bb483b8086531241cd0891101204e0868f26901b14045b647eb80b25a223e3c7bb0ea11f0e27f90a48f7713fc96047918a024bfa3b3cb99002a292a169ccd1002a2b1a162c42521a5080e2d788b083f30b4c7fb41f783ee5da47c041f783ee07e41018f5c83ef395c0fb8e6a8437086c7f383c51ce5086e1dd83bd1ced084e1098f5b058e3b7a109c2c505a23b8a107c20f1ede395c10d8f5c841f084c10782111ced084e7dd82131cd51d3e2e1859b0bb24e24a07472d84fa05da36cc68f003606c413e927a8cef41fc6f1907c8c5f0ac417b409981360262064c04900a2110a062c0c5000603220e0c1c11ab1178e302838e8b3b41ec832447fa112565222bc4571cee08547dd44578432085c7354445876a0e6a184c3c312f908861da83bd2eb23fa20b6c5c51b4e0c2209bc1b120a65a0a063c1111e4d03065088fee813300ac33b407580ae038a011c023080201d409b80991ff2030406380430b6a05b47ff86a70442093c0e881f3043a3e440008fef086e460c13f8ed717ea426c3ff82a304fa513a000c5c30d4e16641dd8000844302647fc816d1ffe1a9c06380c1026e01d4011840104423acc2228fa1013a03143dc880512ca0a7a222c5b50086099413f81d11dae087440942218d4e100421b83ff1fde07cc10e859907763e442e180018bb62224445909b1066077c000838082db031c06080991ff204dc03a92210446093c13490c71d660ed41ef893f1fdd031e06080991ff204dc0118f77018e3ffc353816d27964afc13c827f086e3e4476b8fef077612d20b6cf77018e3ffc10680991ff204dc011840102d9031e7bb81370182183c04c80231c3e388c2d485c70d56031c12793cb257e26ec13f8427087243bc0d883150e4a2fa43a7845b06e64462063c02300ea04dc06082211f2207d420080c71f421114759803501921edc3d987e120f63a4c2b5941a888b08847c881f5086e3fbc0d287dd0fbe22444008ed7050e513c14d42218d56171c2d4860f035e0884863828508fd031e0608137004610040638eb3006a03243db87e10fda09fc76b82791f2207d445040c79c3e388c213843921de099c18a8456818302647fc813700ea008c80392b50d3e030412780c7008616d491081d10d8a07cc10e8f910b3a3e848c1860b088916762da804303a2))) (q (ReplayFast.packedGroup 6 0x31c2051c6270fe5022e31388cb00e345643f940638a461c54b304023a436148200dc45d09fa158a000c001003601c47c88285200e2f2473e8023002a545c0318b99173a03dcb1940719792008c00a801b1cfa07fc5cb8b990002256c7fc846f01ee2e4a000c01b179239f4011801500023b5c02b807101163ffc10c8b990d3a401c30782790b9e028c2da83ff08fa3acc8c18691088e1cb2045ce7d00c6022c7fc807100362f24011801500022e645cb869f08de045c80386071725022e00d80010b5201c42e586011dae39f4031801b1cfa008c00a80010b42030c24987af07fe4f6c4029183053501c673e8ed700ae006c5e48023002a00047c881ff173201c47ff8bf50d4e1a742e187ef1ff2401c0ef87af049e1acc21883ff259e3ddc2d9802f2d5a01ca038ce7d1f2207fc5e48023002a006c76b89471292015c00085a906be183c2e390c700e209f41c0860917d1006e388801b03e6022c10f8fc304ee3ddc5e48e7d0046005495f970721da00bc00081a5037206fc7f782d1201210dc494408b800216a40458ff9003607cc5e48e7d004600547c88667200e069c07d856d00b2008c00a80010536077c40187ff0ad215bc3f0907b282e506c7bb82691d65022e4ad801b979239f401180150002006c7ff808b1ff21a9c1e28cd1195a045c1f58437123232e41d394aa8117006c7ff8e7d1dae015c0f98bc90046005400080c1200e1a744c285c119a20a8c2d9842b10061ffc3f0907b0f7a21ac0458fa10c16028411c866924460382060c0c11cfa3b5c13c85cf0002183c02b81f3014616d425b844708fa1a42060c01b1ffe39f476b805703e6008c00a80011f2230148ed898f0b861a747fc81df200e093c06092ce803707cc00d81e106bd030e00080a30c2a16a4061843104ce1962061cf77005e015c01180151d664f2c04d829b0e5a200c40084470f5a1ed42d08e3301850d7e76b9007000216a473e8057004600547c894470cce17143f78ff903be1ebc3e0824f0b420d7c30a86590862164c759435f80023e8420580a108621b6200dce7d1dae07cc00d8f91043e09e4051cf77004600547d092bf283a0a6c2b584548037171c000860f0b5239f476b805703e6006c1af807103621de42c880a3137501c62e380010c1e008c00a8fa1081601c412792bf137606b4230407183be15bca0e401b8b8e000430785a91cfa015c0f98381094606c43bc89bb21e214dc218842b00e22cc400d477980460054000824f04ce09940ef829b1d663ddc2b4960d1005128e0f98001081612dc21884a28e6b0994838408b800218549ed865901163dda396c09b26120a6a25bc023002a00047d080a101c61ef43ff829b230612dc95f46d981c6128e22384a283bf42e40ef46b3849e39f475993cb2d1641c4b56460986be183c81e83a708b64b3c9f983e522ee1824378839f08390e061da81ff0046005400083db0b423fbc3d487ab0f5e00c484d8833100a510c14d8569049e0e0420090f0834f0004127827f259e4afc0d391828183100421580c08ccf1a7c23f45a1876a0f6c71280311fdd12de21885a08817008c00a8fa12306102a10dc21b096d18c62ba86308c1344648bb46078c1e181c2e781af0c12431a318c57f0cb904fe09f91e48c13121c1af9160832f065c2388467194d11f62e781af0d1e11f2230c5b5267e11842c8436386c623ca303c60f2d7203544dd45a38d1e006c0d8872c8b43199c99f44f399c233bc68284651a21118637e8460896f3fc473a83c31fc9100e5ed86d520490dce66e877886db094c7544363802a270a1afc37306ea12da150cdb504b6356214ece871d4e12c475841b783fa08047dd41979956119466040a38dc61182038d1192531000600081e100e2000413a800100e2028c1b18279036e098c759824f0046005480290070d32065c5cc82a11006200441a886f053a3ffc10c835f1cfa100444f88a6853b388c70f85cb0b5e18041da860720ae3fba0dbc023002a40148038699032e2e6413b80fb1dae214412f8fff1d6608640de8e7d2c12043c66184491ff1065e80290070d32008c00a86bf0d86214407d82631d660a8440188010fda21bc0db8e7d032e100448040a38146078400040a39eee401412e8071000209e4803869904ae0d9413980b901462eec011851f04ba0d942d08279200e181434c80151c3a388414e86310476200c4008b890fc221bc0ae87192662370c43896c70f92100c6eb40a3a00a168412e8279200e1a6401180150145095e4738f7681471afc36184f31b023fba038d00500023e841b6869304ae1a9435186991ff23ffc8038261043e080c1428e7d076a0f6c76b80571fde028c01887f70f5a01c212bc36d1f42008c00a900500023ddc12b826d0d3203ec803828306c5115640187e1282d0db65e4800103c23e840118015200a00044f3836d050a3b5c051907b0ffe0a821b6c36d004600544f380fb04e23f0c01180151c46387c00084551732085c10a8fff1cfa172c2d7859590ba180222ac9070d850db601180151f4240147bb825704da03ea143c40106d906de4b6811302a20b94386416da26a4c1a000c0011f2205b414381b7200a3acc22a825f004600540f9805b210e0a6a0dbcf91200a06dc0f98f911ffe1a8c2ca8ed7020208b22cac023002a476a0dbc0ab200a07cc2ca86990d4a) (q (ReplayFast.packedGroup 6 0x60402983470712294c07a8a2102c60d1c45f834b033651b4a3d8a650dae1dec386434b94a623643ba878313c229943c096a7225103d61a384ef14c2236c46c80f4868f294c52d8911105a11ac2378a5714c217e41a383fd28f620e45324347a37e066a029c18101f6014c0cd834b14ca0d1c52d891107fa20b6272898b130d0ff62358a570e2a236c46c955110e6461c3af844907160614510434781f60604029819b06960e2445f955110fe20b44398a65104e14742a683471312288452883fd125e261a45fc4e92bc6295a1c4ca6108ea11dc52c8b6914ad0d2e0c0834b29ca296a1a5c46b08de295c53085f925d1014e46c838914c2014cae189df1221014e1c48a6100a6261c3c1834b14b62444235864711ea295a1a5d01f10e629941fe834b14410ff62318973030a198406d90372c0e295c2388a588713118c46d88d908de11d423b84ef14b6296452b8a210a6e0fcc1c991ed01e20ff4330898726060e244b9899914c91dd6ae187751221201e28e8f4089df11bc23a847714b629645ae8a5686cb454413c9248830306045328365242e066a1b2c0fb030229942778a512ca621fc416835d05fa496c1b244ef898228847d4819b2ca621cc43a9063103a45647d4819b0a3a236446d88bf14c2443c529915702c61c648b781490532201c7a0418183025d04510418181f613dc52991cf0eae153407d8a51118e136c266855710e621d443f906322b220b4ba08a2109ee060452984ef068a48ec4cd8988918f03ec4cb88c7033629442ab8873230e1d7438e8a53068a48ec4cdc36505fa3f1c14c878314c1265e07d8a510eae153446c84cb09ca13a44c38a57252e5d0452c8a21296e146c27b818f14b6155452992cb10ea29848ac80531311231e28e88c6860f0c1c07d4995913603ea4c9c715116d262e52d88d908d6244494b8a56931303ec0cd910b06ba1b5c17e870d0e1e49c41b24987913603ec00a8a5c930b0b4c315897d996e0054557496f802a2aaa4a3c9c9002a23e246ac947002a23524b5d0a90b022d9c0f682f7128a0d14a79496795b2005450f4965a026406c353901892c707b417b440f9d223dc42078f6c92b7050c854495984f2240a2f8d2530932559c36385f117ed1cb67a1872c902f0b8440b495786fa1c3a4aac1432a7d0df64d4837c92a728f48948a4e8767035429983b284b303dc12c49518a3a357a4a7c5e9298d253628585051eae2f6a4a5d099275253148d648e78a42239c97c43418b0217a41a04949810a533a4a1c2ef024e0ba2477c8ef24bd250639590c1064524feb28902492773c8c3538f24926f1444280843d04d210ea498c9311c9a08647814933809e20a20d0c93304160682499ce5f03ea399a19ec42b067924c6106820b1ca124be0a286f91226438c40cc2ef10320baa40bc2df102e457a40cc2df2e850aaeb3c8819055524a620784052ef5249e23a8f5327a6594a480c475120124964a2958e879721441e5947a917b183c34843b3870e46dc1d984930dca22f2491c32919cd24861398271039643ca48ed4ad039607245c18591035608fc7b3827103d6459a48bd03f011a4e3a48ac13325f11efe6ba82ee848b12442998387236e091437287be9227051437c8855228241fc177490fa85e22fa1abc3572ce1243610b8fb8920f129c6f3490193c6028a47ac5f91e0d23ce2438914905341fc41443498b5a0d22359c0d50d6523c615882f491df1b5c474c2a705d5239e36b812d05dd1cb6a9e872c902b11a460d474f83f61d3a1bac4e72a6909161ba82448f0320548be44f38a0e1e021b9c37309e5060e296818291bf00ac866430984320c221afc89b06bd23465b390d8919f10dc46748b98e4238621e3cda9078d22ce3c1909686e30dc469e48abab46252a453d48b190d227e1618956803b007485848978586351a0d5c1ab132509161ca8244902b268c6ee438b86a20e2a103c20726cd1e06256878081eb064c07a4641902a19022c6c58d17ad08161028d02805b081c016489585863e92449c2012129223e2f296268e5f1cbc5f5488da6ae53bcb1a46b38ca209ca05ec0bd1dce18ac35944ed8a8e59ac972848d297603dc26f84fd0a1e04649e095ca831f0cbc276418d831e0632443ca37002a2caa442c43521bd21f600a8a8a90e3209cb11486f89321b0c36285e11969209e45d8f4d11851a5e5928015146113b6413869720c6461c27784ed2891215e66d801515a12146b4b95509097488c59348398dae3b9241ac30b099e05247b148338526292a408c4e51bbd0d8616c86e706c1202e38787f386a6568c2f996550fa91f8631392448fab20fc37392ac8f8b491c80a47ad802a2b223ccc4a50a461e62396c3530e591de629389ec8e5b07849b2925c8db30de42328f328d674af488d40238a4e008a334c14d2dbd199ebb2929502a5067691d8345033a0be2304c16314f50a6e00a829a8c0f2aec00a8cc48b43335c00a8acc8adf2ca400a8a348adb204454b456b99b632ec63b8cd7199a33140df8b288ad3522ca2282f680471b74011910a896f04ec09544a39b1a292a247c497087d11f6239918b229511869c987d488ab14b4b8c440b854e51321c0c9b9002a23a21afcb23002a28ba11cc0151449077e58e8015145106fe0b1848e83730d0c21f41a782b62c32061cad91aba2df2060cb230662) (ReplayFast.packedGroup 6 0x74612781d0839b093c0e644cd8c72014a259c64b00a5128e127865a88c3093c32e40d9849e0362126c24f049911563278052880b191402941cb8396014a135c26b00a50f2612786568197032c02940d181a2014a120c24100a50e368e78c7486ff22d4a25944d025a22ec477434b9fc2014a169c65300a50b26813852d21521bc496186e923261d3402787230856295449f838c846b07b44d3417982f250b402941dd95820054665417d82c205f4485819f27ee16844a3823519b22a5c65c87150a7e004c22a970901d2332c59384a502b605540a88087012604b4656933b10b6217c0ee88c119864d7c245846100a508d600a8acf046a008c4334235921616849fb80151562149c38a8947033e1154b8480e9158216fc51984a5065e0544096814109aa009c552976506f2139c99d885b10c2217c8c3884311821d74a9c84d700a60554065956300da2a1c1e48969080a3a9a06ac0d500a506e64908052836b336400a8ace82fb4fe40b0c89b05a5057eab18052826b0d1426280dd868a3f5a02ec5230dba0cbc38a914e8047226c46d818d02fa15343c2877d0b42004c02e8acf033e472401c91c115622b040118aa480bb1684567805d27ee2ac202ecab90e2a2a5c19788fb11ee236c2a1852707de06d456084a50dba442c89c88bb1186136c26684d70e0a1c0c8c387a712d2218cabc875f02c2057c54384b3025a04d4332834506fe054c43482f901ba01b40eb805c836b14b40cf8fa3036a1d9c4a58f7482fb226c0c6817d0ee606e400a82d30b42236c0ad8d7d1996129c1b3948b10a60e8411a84e9195a47dc3e5812d198609bc8ff83290f921dc442692970cc24b4c65c4235802a0b4c2d0815b1afa332cb2e8875222647fc0968153120a31d4a3d86d7112d06e616985a10a3a236c54b81b915822414543816306560d2c7a087190dae0b2417e830b1496208487191ab046a2a920dcc2d30a3a236ca4588b72702139480f86dd0e3204b443a8a870bbe45640a891f72c1612cc39b8153154a0ddc311811300f627440dc8ab082fb226c169948b031a1e4c0be80530fae2a5c567818f09461374560901f10e6061406d80ba89472a5c567832f11b62a1ca26835d054e0bf425147d79136063400a851f19b244a463a87d709ba332a3ebd31711b505f616988db02fa42a43eb80152bb51f5e54b829325ba292a0bec24f05a604b40be8a970526292c048883882fb236c0be80150a3e09bc8ff93170fae444c665887512d614d4378923b0aaa1c3c091837d0c0232e4a5b95d8831b0634ba08a2591362c9a47cc18d06a3226c54b418d944a0054519801511f20d440c64a25802a064c5194a21938a1c3a50dcddb04a236d250cce2321ad1966897865889630ab4174429d9f3e0a741298ee109623e5232cd0330cb1167684d859c94270a7412f8eed1fd212c48014a119fe609747b644bf9e4e097477f414b897e052a4a6c4bf12990ece25f83b2927f12fc49f4921897e2482507c4bf2db5249625f8924941b12fcac74917897e245a122c4bf0489247625f891c8fe712fc3f9488f897e223a405c4bf10151ace25f86b2831b12fc0c6486f897e21ba2b4c4bf0ad1118625f8460880712fc2014137897e04da167c4bf059d282625f9432817712fc05d467d897e19f2422c4bf108907c625f81f0878f12fc1e343f9897e0fe2328c4bf0ca1281e25f8c86914f12fc45343a5897e0e92339c4bf0ce5281625f9302940712fc7b0438b897e0e2a1a1c4bf0685280625f93d693ff12fc84e49fd897e32d2459c4bf116527ee25f8eb682ef12fc0bb48ab897e22aa4fcc4bf2959257e25f895e93ef12fc9c849f5897e5ce2076c4bf01d927b625f919c8dfb12fc37e40e9897e03a24f4c4bf2dd1131625f84c493c712fcb7d49df897e5a32179c4bf05e5276e25f956093b312fcb0b49d7897e58a24eac4bf16b5272625f9494938b12fc70149c1897e4ada4dec4bf27d526e625f90c08bef12fc2fb49b3897e4b424d8c4bf15d926be25f905e935b12fc5ed49a7897e465a4d2c4bf2311268e25f9118919312fc46449a1897e46d24cfc4bf20a518ee25f863a933b12fc8124591897e1642013c4bf004d20e60f088389337056c90149418afa55da415c4bf128106e625f81b884e709cc415423b8476014a4ccc2c3002507e60fc8f6c8f0f2c7c00a8a2a8e971e1c44d80150e95265e1da8600932b571c6558cc108da33424c5d0f905ed26262d8964a8bbb0a8c86285dc930f09dc08a4539897a14e2324c64900a5237600a88dc92474d4402948d3802a234a20ec1b1035a10749ab805284db09b47a78052922317ec11348f5a08a014a46dc8db1136310246dc01514e9236627f9384918f12fc0d8931c917f4ecc0e680490f7d21fe87494f30da61d4a41cc22d2c620892416c27f0f7d20aeb1a80528f7f3a74138c27100a51e0636e89d08eeb3c541648f2a89df099c92b43fdaeba3c9c4158f1087130fd4845843a86971474b8a434786c20cce37b87be860f0d148a841c78562470a0cdc49f2c3106060c7920682970ab41748d75029503ee1998f2c81eb17d40e3405380a600544ca405380a60ca407a8ce701f503d607a8a6500a60cbc1968a21247a294a07ac05311b623642608a2101ea03ec1958a5322aa07c4a528a6081eb248c029c89b00a60c1c52f405381f6)))) (q (q (ReplayFast.packedGroup 6 0x29bc8ae8785250a0b242b0810b14e229b40df82970176299a37dc01514e6122c9424245802a29e4ba08a2329160d641228add02c64864539912928da146453b89e114e1091600a8245243229ca122c01514f25d0400a8a23065e522c5948873203e29c41228ae101b6133c4f08a76899f554484984cf2511091680f8a710cc21a0433d8a6f0df629dc28e871527da1cf4535824514d91beea4587250df626ac5c14b2ba52e29b2570c01515c12ca600a974114460614b1c80db0cc22b86aa28ae10f952c9e3b9924f224a372434189a2960b146cb7949d7a916275a581c58f16091ee64a18b028d37096c3dc45c18d3617023adc4e90eb52b3e2bb8ace95a3522c5684245a91609124c7c201131d2c96b4c8844963f17a46f04b1b8d3e372a40cc03110311b4e077939486cb0d141b2461d8da61872032c1af00c921169ab826a8da30d14ac8899f06421cbc15d8590836706cc368859088ab522c422440388aa100a05dc15f01750076256801c92bf464c3a691f10e42257a58cc95f135a1d4258bc99d03712a7e6538015153d2c566ed82551c212c4e31e884b087d01ae035802696230b7c3324b0f92fe41f442f4b0ba1322234325843e96132abc31c85771b59187618d861c960f36d412e8e10918f017c4634b05934e1792581cdbf057a0b32580ce7904ba395a17dc2fb118d2bfe4e48264942b16d450a40a785a610fa032c0a700ca009a57dc0590fd25652192c9b906492be64a789a295eb221480a4af384fe0462578d4fb1076054a163caf10d321a8c77a8fb1058e3f52578cfd315e20b1c779869d1ded2bc67d7869d1f652bbe7bd83c31cb92bb64d087708f7300d42d3840d034a41a43f280150f720312575cdd31d252ba600a800919912b9e217914695cb1b44b3e42d185a20b5c7e749b3802a5d046368cbd24461e1a4aec69308ea11bc4b7895c88db265400a846c92bb57642378cb290e3010c6ba81d48eab07842ff94f886d354f44f6836886d714741978870861704f401341499366449202ac783187a25741b5870d186e015461c40a58e32058c195851d09ca407cb00947b10e6418c40e946722ae0c2c18680a502925b0c3aa8d36920f129c29989070a2a51a45374ae38dae1f12570c29314752b7e80f8a7095bb299c00a8c2495b7186c1264a8598e600545424ad78b6a0f2256ac5b5155911b656a8ab708da2a8a56ac47708de2a7a568c4ab14412b3e2bf83f513812b1e29b863d03a22364a534abb8bf61b0250ac5af0d81212e2da81d1096517062cc83bb0b8257ba40cc5990786081a40bc23d016d1966ac0846086df44ecafe435da03e1b74a9741b58df2206417582ef0bfe205a0bec89b036a0d7454b836f18ea05f4ba0884a86df0d741c68a9700260d741c68c41152e196466b81b5128e1534ba093c30f262c9c665815b033a1c3419387112c5e17cc36b86e523ee03742c8836f0286009c4dc8249017203ac50a465986ba0e346208a9715761b5c3788ccb0266196255dc38d00461c3232cc35d199622740be438d836a0d7454b9741164e05f4911838c86bb06d44a3801502fa19641ae8abb150e00540748a332252145c28c971915812aee0da8659239e0d72525c6f311f30ab417582e9009a052a32cc015065a0cbc543923d14650d760da817d0cb200541ae818f11f1196646d801505fa292c011870d25ba1b5c0969123113a2b34b238ac085931e14164424f849e1962557c24f24f12ab612790c282cb093c0b24941849e250245fc24f117d223612793b88e5b093c44645f1849e1cb21d9c24f0be1014e1d98052926724cc0294937926e014a497c24f125d283e50780529033093c40c433d867a014a48ec91d00a520a641480528c63093c3184885849e2212276c24f09d91ace35980529557093c99644038806014a549c24f251d2a2e1279228833306640294a75849e43c2365c24f0d950b6e12782da8067093c01948d1849e23424c1c24f130504de12781368fa3093c3e840bb8176014a422c84500a52106420805294cb53d402944dd89ba014a530d4ed00a51946328805294bf4db4029437b849e0dea52ecb3b00a50e961d2805294b74d8c0294a59a652014a501ca0300a5295e9bd805294a7093cae54a51849e4a3251cc24f26fd28de12793968eff1dfc029401f849e007a51acba500a528c612793a0945f093c70d4a2b849e3d22514c24f210527e612790dc803b093c00e49e9849e43aa4eec24f1e2d272612794ee915722ac02949bba536014a4cec9f900a50ede12783b692ff2774029493f849e4b3a490c24f137523ee12790de91ef093c92948efa22a014a460d2ef00a522d612793bc912f27a40294869849e5a0a433d4b500a52186b1b805290bf25fc0294843849e4d4a41cc24f252520869be80528faf4ccc02947cba97e014a3e4d37300a51c16a4d80528e0754b402946e9849e4bda332c24f29ed06ae0d580528cbb2724029465b849e526232bd46f00a5194e12792208c9f093c6a8464b849e4eca322c24f26a918fe12790f48c7b093c8384639849e41aa2a1d03b00a514fe4ce80528a4718fc02944d58c7a014a134c26900a507160e280528393072402941d5849e0752131c26300a5099e133805281af035c029426584ca014a11fc23f00a508f611e8052819f033c02941c38386014a0e7c24f039d) (q (ReplayFast.packedGroup 6 0x21422080ab004d0b9603f80cf094e4fbc1728152819f033c399807f094e16ec25581c30e02438a108c171019e1ccc03f84a725ae16ec0d684ab0422070c1a08650842301fc067873309be288c10889cd13a6174c3568e1e85cb01fc47b8dd102e301fc10f821d00a2054c9a7968e819f129c03f85bb095605c406793ef0ad20b946ec87008ad301fc25393ef0c8a054a172c07f094e4b5c285870714ad033e0b8807f00a2129c96b81ad0a1212b426f884107d20b942f582d31bfa283c06789491cc215a22f5c4df07d201fc04b863c85cb01fc25392d705ca258c31e42e580fe16ec25584a710824b5c0d6889b05ca0e7c35085eb0b410b960b8807f0b7612ac253870105ca0702420c171094e01fc2dd84ab1082297c38048419082297e172807f094e4b5c21681c09083129c03f92d707ba10b40d688f721321dfc57c45eb970621020b8c1710e1d0ab61cf81c0842301fc31e8a230bd6274a0b8c07f02e212ac15684a727de08440a942ad80fe0ab487190989447129c6ed8b15073e297a4b1c4df092654220b8c4a700fe4b5c0b88a23035a12ac4b186509447129c03f92d702e206b417a82f7144609d43df4a2385ee12b40f58a0e82e301fc02881ad095a18f45118b15173e05c46ac4a2380fe18f425392d709be0e7c2158a5f1bb6274c2f5950882e302ac0b880268f2b32ec138c015156501fe5348a6d05be01fc5398deb0c46072c0d684ab04e2085c0fe8e0d1b9a172c2c88ebb047e3592138ca7714e629a403f81c3113629b41728a2304e22e443139239173109c653b83b5144629a403f81c314e637ac311801506b63814700859f0f2a09c45358d591256026c13d8d668f2b365400a82630206376c5218d670c4e1e5253bca6914da01fc0e18a771bd6226c53c8b9b002a293253cc2151dde350253bca6914da0b7c17b850b14d229b403f82e509f61d4c0d684ab0a7e137c2e58a7694e729a453682df05ea0bdc53982751bb529ce6f58a6914da0b7c03f804d076a06b426f8e1104d229cc53bceef07cd29ce11882f705ea143428484ad1c620a0405b85691c0a35646a08e151ace00dc04e82150a764e2c71243e39bd635646e68e151c1207f458d407f80fe29b41f18779173e35621f1ca6914da0f8c26f83e705be087417b43e394d229b402685af2496074203fca6d009a06b426f83e3162a02ac03f8105021e01ac1f38a71843e193a1f1c4df14e20f9c08783e294e329b43bc8a23035a137c3298e310bfa087c1f293db020a0a32536ca6d00fe04446ca407f835a12b426f83e507c6194c03f865c94db07045344a6b9a923562534ca6b10e229ac4b6804314d206b42568a6d0b72114c41d871129ba1d140138a6f847a1efa536ca6b12da1c3a535cea502a529a602484df14d20f9c2ff967694d3025c0248d7503a5299e6ed8a5f84a63562511c4930a12137c27d843b087a0f941f1865304d12786755869d1d5d26ae8208460924f1a747fa49079196250c09382cd00a90db61b68f9685db0bb4165805486f722cc845837b106e1d0486b48cb85de2ffc02a48b38e8e10e42514789824e009a3bec097073917062568125214d084616f94f280d7137c256806a807b00f410885c08ef316d402681d08e7b18542da84608df706fc534452b8df64afa1acc6b904e507c60df801314d1015644d81bf00aa14ac5344055913606fc534974115fa0154a459481188a488c56e823b03e2310c3c1864906b2296452f41f18476226c0df9481188a29a4ba08afd02b6147ca458d5f065207c41d2894515ee267452c434388ce48ba02ac89b037e522c1a1873d187e278402a473d8f120d0e0df889b14d20d0c2a6852ba902004a1a1d481037e226c5348c3f2e822bf40ad8c430a56522c6228d5f22521c541948add2afa07c461c849916160bd44a28af7057203744fe834304e51bee4f3933f23051b4e13c826c86b31e0c32488b30e99091630a8836837f02ec0df948111b506fe05d8015048a29cc0df92a514ed06fe00a81bf01761a3c537824514e65d0451183590efa469c2b08add14da058c70e8778848b00540df86fb14e2091453686d314ce0a5c06a80bb29161a2c11d834d10420c7415d86508da75d0405d801514460a5c0cc80a514ed06663b98198848b005437d8a710a3202ec0df974106b20914439884d0cc2288ca4584750da62b7419581631f0a4f9c53b92d3164e29ba369c015037e091423a82970df629c428c8875109202eca458015053228ec347823b069a29bc36983ef1056071447746fb802a02ec0df86612916114453b86fb14da249c2ea89ed0e1d1bee00a80bb08a229dc2a481bf2e82091443b896110ea4564439884d0cc20d9c511948b13521bec5358477120e056439e836914cd1cf6274851d065645bc9f38ae2848b522c80f8979160a29c45958a6a837f02ec1b3951e81770054ba08a2314f2091446d80bb037e29ac23b8979121213dc439866114ce061406d82970f9506fe05d8015037e21cc56f8015048a236c05d81bf10e62c1453686fba9164a5a0dfd741048a236c00a8a7914460614b22963901b62f3453740bb802a29cc12288db14f202ec330866314de03dc245819f003502ee00a8a79017629dc38a8a73048a236cba08a23065e1d7c465915927ee028c53640bb802a29cc12288db14f25d04511948b0df6) (ReplayFast.packedGroup 6 0xf4422861503de20e435686b70d7616c423093f5083a4c841f58277009e108c21980ef137a52c44ea41ef8c8a00f43a293ca807b19142d8804703de00f43a18749071228bc41b83f90c2a2eb45294539815602a45d68a1b21ad0e2601e87490e861d140f78645257e06c40668389095a049450c43898aca2694000403d83de011c322803d0946250441c8a5f175a286c9758437087218441c4901d024a009c95f8a1b175a226c3838f9320da4f2410b822f0d4e1d9a0f7c5390c8a07bc95f4539808e00f432384ee87f312ac50d81b10c2a16420f7c6450e8a00f45d68a1b0a7207bc1fc45398e8a184431b8a2b0f1a14e21fcc745007a19142d88461084e286c21c8bad0d6e011c3c783f90b22269c36786e515c6051a1fcc1af2ee223f446a41ef8afe16142c085b108c210e42138645007a286c5d680470ef607bc1fc8701203a1454092802687f316142c081ef008e03342c283f8807b011c2d881b10c2a2d2455780ab08c210dc21884270872243c35b86ad007a16040f783f9804e049c8b9403d88022abc0d8804707f206cc32289a70dca01540a38f7302d627547058db71c0e383c01e8dec921f06c45578047121e0fe40d98953134e051c0b58e2313a9254e32286ed23420152487c1b10b0219ec43741ef83de2cca442c53522d6362c0198bac8eeb1aec35786b9021e15ee7f78ed71ffe401c1848e7c87fb044497141cd83aa23dc7f3933f1ff601240e681f30eea3fc41fe8103021a3b4c10d8e77006215ec9fe8e248eeb07540888f2487fb01240e681f311ee0754514933f035a0ff40558f251e4e1a8c46d888512e2009cb6a8775024e3c4a442cf211e4a04140878a731c9e09e44878f0a864316ac09b81b306411a86836815285d30b3435040198bf217842f685fb29162c6432788cb120e04b4023870d0d7a1e3c3c6877b1a9a09b458380ab004e41b45808019028e18fc51880e92ce20ba458482f9165a145c1948a4912ce09bc4a942e9a91617941fc40198bc217b405581370bf6193c46580472916241c01382e900aa0b3400c831915ea18fa174c0ab008e0ba431f9015110a0c64453816e963309cc2f685fb15d70744026865302a528e66648cbf08ce065251bd0a72b8926ae02c95b292bf4b549ec48eba02a051a39ac03515d518e631c88f70192110c055865a8afb15343b780128ad316042bc89ad0695126e4d382b105d1093e2be858b0caa29a20f3ca43148a29340128a4e82cb1e14386948b02ca079c24d8785049e2d340078a3904e5093e377948b02ca079c24d87850a62151430a8743049e2d1c0e782a1033a27a224dd2850f0a02ac24d87350dde1854218883689374a143c2874d232610c48208a2f1359079e3c2852a82cb522c3c6816512be1bbc29886e302422c620b2cb4f0f1a1254a45856902ca18c40f385b30b221854422839f0936233a0f3c4950ad205945a7878d11d621144d581e72c5926ae24a9453146e232a475c4950ad21e3430a89aa8ad32d3c136827311d6011c025856891d702ac24a80d88ad32d3c3c692db119623ac2508569235e17b40d98840969f1e3490883b7116a1c225a6c7850e692d2e30a8b4913ba1c3a5a4c5b113011cd62988734968f5b9c4d149818c2a0f220cbc197002a26025a2d31717292d0e6628cbb19a623b46574b41955e09ca072c0e5000a039a59fc6a50d463fc259ecffb0d3a400259dc4b7004d2ce69858eaa93c32784129869d1f392cde793825f1d152cd616f95be96671adc356950d13f90c6e877831b21ad2cbe28985070a1a140418c89e890d31cac4344b2d842a35e2579caf30d812cae97081428dd3010c3744b298d6a2f7a593cb61081a4ed47e54993949a291c4c98a4e921f00c41e195108c6723448554609921e5202038c07110e9069e304815d034d18263048a268617053408c414382860c2a2cfc59f082218cc83b80c483ab01242d781d495bf2b7c84c4019802e0064b34824c962b04949d84af98db654f2571c1250a2924d649a859095c31a5c23a87868dc31b84b484adf8bfe41f246dc05511b52b1e759825f20092a5e1b3954c93131d144c44833802a0a5c4194a798a6600ca53bc0b320c129ce7908f291c9e3c941848ebe94932e5c00a8a4894db054c32982ee94af295c16987ba8763522c37286f520b60ec42c84a6b800a38a243fd03110fd29a60d681b104d9297e21884a294472a5c547846915211f4618180150fa10d861a6959106c21bdc2bb888f0ede53941a6959106c21bdc8aa815f0e1e35d42f985a92c6a0444508899508da0a4c3b349d381da530c01349cf981214fa4b1c1790e8a09ca4a4c777298123fe0618e2712cd1c5e07687169083084c17380548e6b1d44398c72510d11c0639f87308d8f012456346a185d201522f5c00f03a115a625086c68427084ca8143e38c36183c136434191fe00544e742e59dd23bac2068e86855b18b480242118102009a067c01503be2aa44b98aa2810b226c638407f80fe021417283df019e01fc0429099094e0ab410842e5810a01fc10887351bb6129c96b81ad0c7a12ac328842b073e137c1f48e310b960f8a108c07f094e021431e821101aa4b5a108c07f010a129c96b850909f6308c22083dd02e3054c067d4fb0e1d02160b8807f00a2129c96b81ad0a1212b427d8211019e288c172822d07ba))) (q (ReplayFast.packedGroup 6 0xa7c322883881cb3c9c7fd80e51cf2038476a81131fe6263c7de835b04fa3f7a072c0e11daa2fd43f787af04023c9c07280e78b263ab2072c0e11daa2fd43f8886d0402170c0888ff3005a1a9c1e28eed096a176c7b8859729fe400a070c0e5200a3c9c0838e7902063ab401587bf1fe603847f483bd023d038679381071cf2040c756802b0f7e06040708f2702061efc0738f2702061efc13986771d5a041c73c8ff300d21a7c0b083890d3e00ac0ff847f15f60054ad340e19e4e040c3df80b1020e39e4756802b04e63fcc034855d0376038483f8401088209dc30f8f8d03fe09fc800869f0b0a05f4a9e824c81c33ab47f98fe9087e0ef420680e1153906ee79381071cf2040c756802b0f7e06061da811f84ee09fc7c6900103fe2bea073c27f2001038600a889b194901d600a8a9c80d3047c73c80691fd2081c7f983bd006206ec18582ab1daa038403a900481c339e402b8fe91fe60ef401886931ff60fac36082191c4a0a0c13c867f0f523f7c7cd8ba30f7a02840e6832f01c101d602b86930d62400422485651c4a1ea43d887af0f7a21ac42c880501ce01d4336847b054602840c0835b0ce63e6a155c207023e06ec3a48384840f01a47f4811f1cf221c48028ffb0d6a40041848ed501cb042c7934069823e39e436482ab03760c2c0728e111c261974034878f10063dc4103826c9007416c96b478f818e0aaa32ec04b035e197413680ab004e241c30c96ab29ae210424f84bb02521b0487c88c88cbb06bc31e907f2132197424f82af1d761b02364c5f91031159610a8fbc8557047c0dd82ab070b0f043df42ab81ca127c83f8272823f047c0fac1131e4d047e0fa81bb035e03947f986c10b964f747f488131d5a09cc3df840d006e010c50a865312da09d413b823f0b2206ac16182af1daa1b2408f82ab1f4d07d60dd827910261efa0ddcf8d0aca39e440980e51f1a159473c81bb1fd24f747fd82010b860c2c34982730c7a353c1c241bb9f1a06ec7fd85651cf207d476a8101020e042457987be83eb1664349889283773e342b28e7901ca1a4c3c78f7104da09cc0fa8a93037606923c7c8711f1a159473c878f10263ab23c7c6531fe61a4c2068037200a1ac4800858503fb07f47de4585a80e0a7c002955b100515960ff830b01ca1a4c2c28565076a1e3c7f4907f10323fec1e28ff3121f031c139481981ca41fcbac82728f1f1a4c40c83bd1ff621c47f9458580b200c40178fe91ee218f4ad945658aca54447fd456595f61e3a185c30b0bf63fea185c30b04e6204c2ea85651daa0c2c139826d0156039473c82290b0a09e480083091fd21fae02580d88b0b0c2c7b8802f03e61a4c0dd92648acb0c2c3a4827286170c2c2c28ffa8617159473c830b0f7e3ab40f980e50bfa087c83f8f8d1fd221c47f98117077a09fc3f590011d6a1ea2438c6bd200916162b28e7906161efc07285d5045a09dc76a8117093e401483f8b290b09159618587bf1d5a03943498095043a088c83f8f8d1ff63fa42b293791daa09fc08486c08acb0054793810702263b5449c8ff2870b3b540838f26861707cc349830b102639e479381110aca3fcc1c28ffa86170c2c3f4c8131cf10c2e3f48ffb0d2621c47f4881906163e32438c8710fd20394349907f076a17767fd81f30bb90c2e3f48ffb121e04148028ed50d6a0c2a487c0310fd23fec1e1887103e61a4c36081cd050a3b52438c7e910ca3e347de835b1e4e3f7c08882830d81219603681d7045920e62cb90028fd307cc07285fd0ca6087cbac8e791f1a3fa402c8031200a1ac435e90011fe656541de87e88f1f400435890048b0b3fa4185c3092001073615194231c49039624c90051fe607347b885851cf200bc185826d0416081c35880e50e93040c79340e5a0021a4c76a8057089201bc3d487af21361ef44358805288e039433682a31f1a0cbc339c2751fbd0c2e0e68272840f00bc7f986931ff61b041e2859b040e0c2a2c2c1cd054b204c13941cd8b0a0a940e645858802161473c86730c7a3fa4ab3864f1ff608644f546738b0a39e424c8ff3200a10040f98673039a1cb47f483bd13d601dc7fd87a90d62087c84d90012b2a3e32396c499035a034c0668dc10bfa0fa4263813b21a119ce2c2900509321efc5948aba8b0b0244021849910262c4a152c97f054a16147fd914127dd161606a87bf09321a4c2ea86c104fe3b54a02830a854b03543df8499200a39e499095b5054a1a4c358827720023e348429594854b07fc1c441cd89323fcc2008693039a035451a8ead03e6024473c85651ff60f1403b87ab0f5e1ed440280c5002a0a922b2c1f30d26087c4d58f8c839b126420088f710e22c2c7f495671cf207cc4f581cc83b707f40ed44bd84f21efa1c4c2771f190c2e13c8f8c83df09cc35b93ca807b226c18583b5227a191401e88450c2a07bc41c93cb0d6e1aec2b2821a8617191401e88450c2a07bc41c93cb0d7616c423083890e5a02c418593208713191401e88450c2a07bc41c93cb0d7616c423093f5083a0e2489e8585097a10f428886e50ce607b48b64585871200f432288450c2a07bc41c93cb0d6e4f1c43285850e9208bc10b8a41002a2e3a3a4c645007a211415093f5083a0104123906d291a009a2c2c03d0c8a4f2c4c491cc8acb053416e43898c8a00f49e580930c8a) (q (ReplayFast.packedGroup 6 0xcd20ebc1d71fe507964e2894f1605076e12f802a83b30974015418180561a8c0c041d784be3aa20e3c629005506ee0e385f08303097c75540c7809a18cc32d40bb935a18ec8f0404791360074379870d003a1bcc4a188452916031c00e826d030210c405d877302fa1e143a086f305de011c29c8027146211b49754181886e10c43a086f31a7e14dc38785e705de18ec02384ab203a277a00ec181003a05f405dc64704d900760dd884504da034c34980bb018e19343a28741086e2eb450d837b003a23ac5ff41cd908a10c413640bb839a236c44d8181018e2114136843125d602ec61f847708de4b8c61b8c3b020640f20e6c89b030215340f841bba57e031a00ec01d024a0b2a0c0c845018e09b438f853924de193450d854921ae47bc136871f216a4afc3a291a3107d052e5be8015147903861788840818f0b4c13640c38676031c9e580e1257e2a4c0d0811f0186226c0a58111020a06020a5ca4927964afc05580d900962a4c3628ff907d61a040a54181a796038495f8a930156036402587750235047e07092bf0c2a16a423086ab018e4f2c87781b1015618fc4ff811e829750940cb80151485047e176831104660a42063c0c327964afc8778615036203840a585a90b96047c2c882bb018d052e95f827704f24f2c362810f0af6039624f88ce81874f2c95f90ef0c2a06c407080c301ca09dc13c81e5023e16cc2d487750d8903968778615036203949d38a93180a047e230924d0b21039635c80e481874f2c06186b903c203960878228818703849e592bf0156185402a80c30c7e4e9c07282790d8a060446540e5a7964afc87793a700aa030c59780e10da22a4c60240e1896618dc32193cb257e388c70f8427086210e40d890ef01ce03849d389d502d603940d880ab03c6009c023884081cb0384072822481c312cc9e592bf1c46387c07380e1018d039625993cb257e388c70f80e721de06c405584390862109c321863701ca473c06340e7965e0c6a072d3a713aa05ac4fb40e189664f2c95f91cf21dd031e02a864b01874d0401e96ae80ef20a43e6406f8a622522034c35b03b5016e47881b8805b0ed489e402b80564004016827300b61a7c037405b805a09cc136802b2002038476a8069054a39e403b890f1fe6112444d805b0186330c81b9607044232b202dc02d00b6243c7f981f304e609b4015900101c23b540348f8d052217146a7838f0c062abc1a6817c818709d4a4b4077805a3dc402d82a51cf200bc0f98273005640040708ed51ff6166c4bd83c500df031c7f9405b805a09cc7b8802b2002038476a806900b63fec106890f1fe611245d7903708ba581c5d084fd17520f142388e7902c204342b1405b805a09cc015805b102639e4063900101c23b540348ff308922ebc81b960704422e8202dc02d04e63dc410587e8805b0384015802d1f1a0a340fe80e11daa00ac80094470fde1ebc02d869f167a3fcc03b809903ea01ba04cc64f04c501de7f98223018e01be73c80e101ce3b5202dc0e11daa00ac800944721361ffc3f787c100b617146a782a300de01dc756809b01c611247f9809910ca07d473c409981c23b54015900100b6511c3f787c11d5a026c07184491fe6111c00a87af00d2194c73c81152d160264a4f8e3680ef1fc441280e11daa00ac80080691e4e04447f9817d08921d5c336406f81c23b540159001288e426c3ff82a30b8a353c0348832805b00b4037807703c201a444d876680ef3ab40708ed500564004034869f167a3fcc10f85af10460ed41f08e7915d601dcb45406f8056400403481f300de1a7c59e8ff310460f84061406f83e601a403788231ff6085c7de406f8056038481b806f03ea030e2b28e7880df00ac80080e11daa01a47f984491136330c00a8ab8805b00b47fd806f04321fa2037c02b005a2cf47fd80e11daa400403780c301ca39e41848fe903c218f2072c069021e08747f98ba10c7a0eec7f440c3805600b459e806f1ff640040708ed500d240dc0f0863d175e3fa422483091fe6043c73c406f805640040708ed504c650247cd402d805640040348e111c26087c2d785cb0c02226c01687670d3e4d2c7f9402d9c22384c072402b80d23844709802b1f1a00b4037821f04f20a0c10187bf1fbe0124a14889b200a030c072cfbd042a217473c40c38e0e3ef41ad87f30296229c061406f80563e341418fdf00de0d6c7de406f9ff600ac7c68f2700de39e413c87bf02223fcc1e286a70432226c03485dd173101be08684bc805b00ac3698f8c80573c9c0708ed500b600b40898e7903fe510401681111d5a044c73c802b03fe038476a805b00dd01de3d587af0f6a201414d88de805b00b407080691c22384c03b811704e6217415f40779fe600b40708ed5021a39e40ff80e501aa088408f8f7104c63e6c44887a900ed047e0ff805b005e01cc3d487ab21361f7c45040e5821a39e40ff889b03ae01a4072811f044a1d9a08fc26d021a39e41f18b4103fe226c0168297023e40120c0c5ab0365047e0eb82250e0e12c4a2b8b6e81cb043473c802d03aa3ef40728297058607fc0708ed500b60bfc0ec40e5805a075444d80e103ae01a40be868506c22abc1448769200900b60708ed51ff62fd42e182010fe2426c43687ff01ca1efc1368f27021a044473c8ff3005a0f143538eed0bb6) (ReplayFast.packedGroup 6 0x4c3c0a5844909323fe2185c4e50e2a554443a91592a72057a17fc6410f06000a0bac015155105a644d8cab002a2a8a0a5c89b153d022e44d8175002a0bfc52781690296022c439944b06150c6e50386f314b9022e44d831b02d2052c0ba801505fe293c0458a492e82259c80f9129148e146c1a7896b0de2255c521431b913605d400a82ff149e05a40a5808b1492293428e912906175d0450f4169913605d400a82ff149e48f44b3832f02d229341a2830b1fc61e0c4194169868a0c2c0ba8015063605a450f431b913605d400a82ff149e022c524916306d61b5c311883300321c3a185c89b02ea005417f808b14922354185815f14760bb44c9430b868a057c4a2845485ff05d400a82ff242e293217fc89b25521d9c0ba84c1011620cc524801505fe291423788d52ca621cc43a9063103a21348ac830b0e560d34188953d04761984191850d0636290c53192d28637226c0ba801514764aa4419823b0116292406a882110c2188c1ca835d148d0c2e44d808b149214744b3817502960cac0b188070e32455c18f916e85ff226c954876702ea00540458a4929ca59640a58a4d1f0a5884521417585fe485c44d8b9b11aa022c5248a3f2e822b6417f86090ece0c2c43a9159222621cc40e815b02ea2e542728bcb16de0c440a587190b060d4c5b2431191361cac1a6834706c242ec0a085bf098905d644d8b9b11aa022c52482ff0c121d9c185887522b205d45c8936b120a2df20bac89b173623540458a49147e5d0456c82ff0c121d9c18588752226056c28f9297171e13a40ba83cb025a2df440791ba8617226c80f8b0512f22e545c89297171d0c2638c9113103e45642c1830e85ff226c045974115b2292451f851f173a44a45be88d5239e2dbc5a282eda39a0ae41a2894505960b5c09a80870e350b5e44d84ff133e228c3c987a085971c944ad81348117242c9fb808a85930c1c3148b4b0055022e44d808b002a2e6c1648b9105ae067c9458767004a2e4ca3b82cb15b10b5e44d82c90116005424e848b09422e3c5c996b10ecd0b2e44d808b02b60b2400a8b9b0e2a1d5c2a689992afa2dbc0af82d68593226c04580150ede2e72045c89b011614c446a878524320b2452382ed14860b2cb5b8a4085db0cfc04542cb876a10041bc94fd1fdd022e3b792190115079e11d947d068a143c28883228117226c51f8a4f03ce51dc4b3832f149a1c543b380f727ee290c16590370cc2022c3af42cb83ce122c17682cb033e532a176c89b0ece29340f393f7148651dc4b38a4f05af11340a542cb913628fc41980d10ece079c9fb8a431482122c11d8703059600e452342cb88e60a961bc8fe483cf4fdc44d81e70ecd0a1e35b86b9057d095e1e18eaa845f00fc021827281bf09cc32181b10e4e037c3bd886e81c31aec52f403d81c20bc401e4213934e1c2a014c003005208ec135826d0d5a084c08087ca842700a411d826d00061ab413587cb02060552014d61f0052225402a402991365d04001878310be520402a80290d761adc20284cd045e021c086814d0122024c414870f04261b5c22982a715ca06cc27c8517215e052c4b388ff02c651349068bc4845f226c001820f0f1a5204117870f1492259c47f8153025a1864137819b04362902014c89b2e82000c3c68783290209cc13680cb021a0344b0f8153025a00a4194827503ee0bdc524814b12ce0a9ca26826f149d00a617a82f929e643a430e81eb0b19000e01492ed0006076451a4003800617b4a4585e100520a1c13988450c2a16441ac85f900aa1a4c12b8eb31ff24f2c7bb869b1fde441449986e505963bc2143c00325da00a41438257113600542fc80b900aa2e3c5c882a505ae285c5ca42d78942409a152c89b0a522924ba0847109d2266c4b342879136000c2f085f925da00a4a40948b054a29045218a4f2432292428d93d903b221d41439159205a2932152c2a50fb60152152c89b25da28fc0148679000617e473e889b151a2a3c19d810f152a11c47fc42878c92248c11f8a00800700a40ec889b050e12cc97680290d260cec7ff8f77041a29241528fa10006401c34086af1ff2509400a892c850f00a414342cb85ae4022001c59b21662224445907b0fbe14ec0019264854b166c1338eb30ae61d3c3f38f9110da09e48599006850f3ffc7bb859b0d2609b435f827904fe3e444498ed680534bb41438029054a1afc34982cb14b21c2a165c27904fe3ffc7c894051dad0a96014828700aa17ec52d8c0d2d2208ec008889e80530a1c97694e7008600a484c826504d21a4c7598fa11fde027415286ab0d72401c7fc853b081a22ba152ce7d1ffe1f3c10c9756850f27e447b82cb0c9607cc2fd96ef0d263fbc73e8fff050e0a92165c52b158e06f41d9888c857f3fbc73e83bd1ff10aae13c822c854b14ac39e80c285471abc3df41838cbe060c250810f02f10a7e09d815280eb226cae4847508ee01d2119c89b132a11b400a8aa5157211ac0b04221951235ac561420b844216e410591830f7e1d1444d91830f261efc56b87290d9620fa105c2210b72082c54580010442082c2dc81cf0de608842dc820b15162734383889b08ae06043b34221a796211413987451691082e32292dc840f3f247e6841116c107f6420803d807a0ba20ecc0c303b107d62bb96cc83b307647bb41f187fe))))) (q (q (q (ReplayFast.packedGroup 6 0x271a2aec89b139514ee44d88e08a73226c48d452b9136270a294c89b1979145e44d8cb28a0f226c61c44f9913632e2262c89b196d130644d8a90896b226c65f44b19136330a254c89b198d11fe44d8c6e88f7226c590446d91363302229c89b199d113644d8cc88873226c4df44119136334a1f5c89b19990f1644d8cba8767226c53d43b1913631b21cac89b13210e2644d8a94870b226c547436b91362a621aec89b15350d5e44d8c4286ab226c61f434f91361e4a1a3c89b144d0cfe44d8b228677226c586433991362bf2196c89b18890c8e44d8c78863f226c63b4317913631d217fc489250d0ba672b82511cd10a9e0d781ad043b396c114808a840b0ad4192417782ee006a0fec13d0a66050c507907881bf037c280850d0a0e144c09b81fd086e10ac102884501662cbc4f4816b134a27640278840840b07f431b842b026e23dc31e85fb0e2249cc35686f9134e41f41d490d5043a174a0fec0df03fa1e44139849111ee16ec028892f073907f606f82a7011607f41368137040a09fc17f4205826e081417442ff809609b4054850707c62b6c13c816b1372269472d948700320ec4b6942e983fa037c216826d01521b0436182ff2d520c6438382e885ff09b417f831910810bfe85a8840854f07f413682a705fe043413c822485ff10b455d42a7897e07f631e88f701be02a4216804b026e2aec33a81fd155e05ac4dc8917258e41f20fec63d11ee0cd4086872c826f29a421b841c81bf04dc06f81fd085618dc15386b7083a0c5c17f431b9c8239a458d8e7a862f23dc93986f9134e41f404a90d485ff037c0fe82a70d6e4c32153c1fd01860a9c8c2907c854f23dc0fe84330856037c0d691dd0dda4e9c4fe41fd8932037c09b8dc681bf04dc31e80df085609ca06fc1370c7a037c9fa82730542429a06fc1370c7a21143e1864701be18740fe424b8d6e047a09bc435085a10dc153824b05fe18f418b826d026e0b2e33d82ca862f18f421a8437049616dc136833910d2187417442ff886e10b417f85bb0b5a09b4360827912210bfe21a843704960a9c216831704da0bfc09b4317886e10d4153842d11ee14142858a690bf61b0430b870f0df2269c97e85cd12e90bfe33d8aba8597178436042a7886e0a9c583807f894e01fc83e42a7886e109421a85151136362c47b8d4c8437024c00d41df934e1c3a0dfc21b03770fac00d419191362a0400a8c6e82ff13f4287875082ef3d1479f83bb1e6d05d604b801a80df59bc03787770b6205da0b4c2950115052e47e808a82471f3c35d821a81eb1efc42285b50ca900ce1aa8549286e00cc3b8850b06ad00cea1b828506aa15240c8850d06ad006e01982a7002a2a94153801b002a2394304401b803605d415340e98c4e00aa067c0f50375018e19581630e32201c14c8f1d20c6207441a915680670a9c00a801b15520a64012d25b0115006e067801b004a45740b4402591360b2c019889b004a006c153801514fa1bec6b5831e8067009406792e71129009644d8063054e005437d801b019e009429a86f1258642a4818804f14aa23d401991ca80c7292c00d4025819e35c200dc89b054e006c067917503be0cbcacb401b913603a40678757054e0054553812302fe0a9c00a8aa114fa0a9c1968015154a033c0a88155025a010403181bf2e120a9c196801511ca033c9fb8a9d26d6009445d814b230e122c07697370cc2006a091c89b054e005406789130df6048c7d1889481d31a4c06780e911b63d94091c2a7002a0c5c53e40e991360a9c00a8a7d11ca033c4898aa11e5a1e340b48d6b01d2077a067c2a7002a048c53e80cf05fe2a9491d83098532022a067c0cf054e00540918a7d11360d1400a923b239e022c3ec86fa819f226c1538015024629f40678169065e5d1c0ef40cf91360a9c3ab854d019e1e4c0ce4123854e005438e832d033e05a41848aa502462a9c78e88272c22461c34c97368613226c153819f002a0c2437d82c9062f226c153801502d20cb43ab8aa70a3a448c25486d705fa5c34045430991360a9c0cf8169002a244c5508d6b0326077a091c19f11360a9c00a88e502d2048c5b38aa11ad6077c14b831a82470a9c349801511ca0c24550853512d61bc4854870f029a048c300894d062e379453c834a8613226c0b48d6b05975d040ef42c98f06484c00142a791360a9c3b7854d151a004c1538c0f11360b2458e9747054d0b2644d8caf054e1534546815b0ede32c438a8999186e0b2cabe8ca5092a0dfc65682c918d50b2e44d82a70ede32c4546889b02be0dfc63542a791365d040ef8169151a0a9c65882cb0612000c8e791e918d61f8c6574309913605a41538cb12e82077c546922318d60674165c89b054e32c4ba081df02d22a341848793244631ac8e68a4b057230dc165931719510c2644d8169151a5d040ef89b50f061dec6578cb1244631ac8e78c3705da4f0c65442a7913626d43048cad151a5d040ef815b02d205241a98caf05ea0a9c1918ca91022407ca318875186e45fc1848c6a86470d4c17c8549094e244c54b9670863f2d9c55040cfa39e033a185c3452321033e44d8015019e1dec55486fb05fe2a9c0b48715116e2a8447282ec819f000c87b8015019e440455040cf913605a417f8015154e2aa42729551061621cc54e918103be033c0c2866101b6) (q (ReplayFast.packedGroup 6 0x20dc4ee85371a8200043a089e90bfe223c4e286d511ee2cbc5988ae7046639d2019c615106e073c33e81690719002e2d48615083a002c00d8033022e09dc05889c90166031c4ee85ff0bce18ec58181cf03ee022a08fd6b70001031e005801b0c2a00cc08b80b1139203bc20e82770166281413d80df2c7a07bc95585fd05e62c2c19085e4816716a430a8837048a17f47c881ff011500ce2d486b9092620da005c5a90c2a002c08b86b9106e125c00086150d7227743a085a9106e125c1058421083a047c12680b300660a5404585e915a227042bd93f5018e4b7208fc5a9083a185441b820b13ba14dc0198295011627142f4888f0daa2cbc4ea93f50cca4b72005c677076a002c08e827f01ee09dc0cf867301be1adc83f811e8cf33fe434f90068cef16a430a8677024620da33bc3b50016185433b8495250a277233bc3b5001609fc07b8277024619ce1198f891fea367c754400b816227242d48615083a1ae408589dd106e14dc39884970842002c1058295011627142f486d5165e365c4ea46038a6e1cc43a945e388561ae435d85e28923124400d45e389221f3c00d45cd8eca0d3a2e1c6a30055169e34c86a31ff90c067278f2507863c8216dc25f1c8102d608b866d0b660c04058861508c203dc39887450e8e02d42d381170cda02c44e48615083a43542c885e50daa0b6c0e7831927ea14522d3d07f04391626116808a8acb398c73d8e750bc6392227cc2730b6207721f8c6bb069d0d963b8834e83f7170c0fd938283e307c497142458d6e16a4122420387e20434045845709f200ac08882030d620d94011420387e20434045845709f200ac08882030bf2157601185578d4a1572101c55707e204340458457013250a42d7804909f200ac08881030aca080c01145658116115c53485e11aca15ec1469671053e1c5a2aec6991fe9155e1f8808b021a134a27cc3ff09a71e5c10a82091cad0fc604583f107fe12c21f8c08b07e2112e79282171e290fc6015844b1c9e043c79186a50046022c3588f2907e20264258ceff04123c521f8c02b0c0a043c79186a502023afc19a8f1101aa1fd49ee87fd1e421e8c1f8444b8116103610a8f1488135c2401443a7877a3daa0dbc1b71f150e2e13680ab01b108067dd82011f01080e10188230d3239ec0ff8f8e86cb1a941a8cfb9042a39d2143cf231e420eec7924123850e048a18bce7b1fd60f0c7fe430d9cc63e1c1e18f8a855b127c00d429b9fd6103475741dd84e6538c422418d874e006a0b0c0df096504c60d285a70fbe1cd4400829a814b11ec00a8a2c80ef3e547cb83bd077639a47cc86530d6e09b2011c17d00461dcc0be802300ee4942037c17d0c06008c1a9806e80470634011860302fa0c44052835102fa1dbc0b08023017613e42d08527062e4f7c0ee84a5203e139443988752c0225a48898409266102960118131002a05f43b7816100460b0c2d080bb09f2180c80f887522b202941888a86814b52bc0524131a7be077203bc35302f9008e2d080bb09f205f41b3802302621dbc959876b00020ab43308093010e03ec08680768263008c7f1817d06ce0ca43b640bb82fa1dbc019c03306a25d04512800b02c210043018093252e19242728df117e100ce00a80331466002c301838a806700540198a87061a05f2019c015017600cc56040bb8016180c94b403382c205f480f84e5017621ca005c161001605f400a801b09d204c44398033150e0c3687b910f004504c60b0817d203e55440ee84510b4100ce0be8033001600545198161003613a405dc603103a04c42d0871f224a5cfc3b986e30dde449c05d41318656058c38c95ff061a188c12a8231025f03543df400b89a60d440b0801b09d205f40198a252cba21cc426844b0d1e12c42e6926902fa1a3c25883530d161a141a8860323ce168400580232071002e1d1816109d2597443b896110ea444c2ae85650802269c1b287c5062e19244289331025e04c4096800b14da1c3a269c35102fa54f418b817d02c2006c27485492a3e0d4cb10850b0e3e1684428812d2dfd112e0b0801b09d205f401985490cc219dc2698351144a112c2c483292a3e588428ecc1305f1112e1a881612cba21d40ad817d0cc254f418b915906a2058429e951f2c421c4c38f84b10b42112c428925f0f3204b436b91bb03b9134e33b8161003613a40be8033002a28cc2ab88730cc205848318673002a05f4a9e8a8722ae134c0be86612a7a2a1ca8f96210e3e2ae42d0844b0a3a25a2339c01502fa596c339467782fa58841194673aa7a2a1a27ccab1002a13e2244cabd002a12a2103cb27040d0bfe24482ff09fa52e2336c82d0d81197644d8a388cb7226c44241979136065a32ac89b15c1069e44d81a68c97226c5a1464991362ba2321c89b0fa1190644d879486c3226c1b0463f9136288a1a0c89b068118de44d86fa8c67226c42b461d91362a1230bc89b0f0d181e44d869683bb226c0ee438d91360e32301c89b128d17c644d895c8bbb226c4d945db91362b722e6c89b13290d8e44d83628b8b226c4be45b9913626122d5c89b110d168644d85a08adb226c2b645979136181a2b5c89b0ad515be44d856e8b27226c5fc40c1913603021c0c89b0701163644d878a8607226c1814585913628722c1c89b2a2515ee44d8d8a8ae7226c99a45659136) (ReplayFast.packedGroup 6 0x48c22e803113be04942634031846639d47f28ff51f1200c46ce4123835a2b542e3863b02462c4445c41058016002401d933f0af616d402480ab023e00044598e4f1e4236541bd851314a610c479183bd01cf470400d403b801200ec0df811125c6002401d81bf0222041410e827914e500ee055811f0002002c0c487450e8200244598203004600ec0d882450862073c073943f1c161a7c70b41cf9c1238c434f8e1481cf109c069861521de06c42d480e721ae0c541678af923f60f1a01dc00b0b5202ac08f80010312002450d8bad008e0dec53a851107fa0624023811f0156008c975803b00360e4c0dac5f10b8a11a40cdc46d002a2ada0c4c0090156047c00082030016297c0df911d0bea006c4c0803a823f02ac0058009023e04448ae8a5e823f002400580ab023e22cc0cf856282471d1431d82eb056a42d208fc5612ae6128a01dc2e925d600ec1de82511ed502ae005812300df066c00d400b8016008c00480770016062408f802b14d2155c59f85c700de02acbac85ad27ee1c1c0c0834e83135d8c00040ab80ee00240158b3f0aae29a412a86a514223e5c0ea80ab06222b6a0c0c9ad0311047e03b8009001600ac08f82030056008c2ff8b3e827f00ac5088255037a3e5a08fc001206655cc321400b80ee002400580df027e0afc0ec811f003504fe03b800b01be06fc004820326ba01ba005c0770012002c09f86c30d8217f4101413f801204fc136800b04f207dc0c0935d0115060605587ea827f002c03b8009023e4b5c81f88f6823f06fc9ae864e8017002408f800b03b206f44f3411f809641fc1c54077801204440aa406f801600ac0378e750d4a008a037c02b0036097403783a7142101be004801b0056095401d80ab040629a40ea807700de155a03bc00b004501be30d81e515b501a64348731069d00ee7ca83bd1f2d002e0048203001612642fd81be80171a4c00d8009040607cc015800b0d7a1ac412e825500ee00ec0378fe51fd63dac302821f1f6e3e1c034838f1fb209ec767406f80120ef40de8a10807709740f98e57043e15940818e4e801700240df810502221ad45394009801600ac16d803b00de006c08f8ac70012097c35e82571d4d002609f800b007600ac011862903021eec1058189202a00243d684108013002c015862900de18ac00d803b09d20a5c1b597410ade00245f8812d1425062629b87528303002c59b8193001600ac01186290c560604037813f0b72006c274803b04e6185c468819503120e1498b8bf10a0e04b43798a1283130a5c011418184e20c0a09fc11f0076002c015848f0942190c3c28ac6823f01bc00d803b001600ac16d81d7077a097c753406f801609cc01d806f037e16bc08f85fd1061047e005806f022e1efc015827f0ab901be24f8023001609cc037811f076e060208fc00b00561efc2ff811e80df124c005802b0c5601bc0ca849f093a0ed401d82db04e61efc0c4813f1426013416f81d10b5e169c13c82f6827f002c015862b0c4a000416d86d7027e1c1c22b413f827e2e9a0c4c02b0c56189424e8493093e0ed40f990e30dae16e409fc36f00625a6a037c00b005618ac314849300761be4b1586408077002c01582730f7e18f401d806f093e0f6c011811f8556169a037c03b001609cc31e87bf0056045c13f8557004617f4336403b801609cc3df802b20fe037c01d849700de045c13f85568077002c139907f20fa14cc06f88f704164772005c00b108a00ec0c48d930312006c005813f1672073c1e1811e8313002c01d849f092621142da8983027e2ce44f08022827f00ec09f800b1ab6299c9a5413f8076002c09f810b2e9d04fe005803b0d72211456985b5027e22c4146413f80761ae4005884515a604fc1c685b5083a17a44fa828d0c1e1a44240893e827f00ec35c800b108a16d45338d5b083a128c49089dd15561b2c2178497090218440fa908b00020d3c10f877109e60a34057818905b205ba01dc00b1ab6211420e8117064200ec2f1813f00a223dc129907d0536277430881b50b82096214dc84511a241f2129c13f00160c8442285ff0c7904fe0058845027e006c88e877902a500ee01d83210016178c251413f86da073c1de811f9c82094c734403b864229d4005836d027e00ec00d811f03e60c6c1de81cf9d4e094c7ca411f80760c8400588450b6a047c35b81ce823f28bc300403b827e0c8453a800b06da21141da84ff117e1de416191e50bc60e3408f87071f3e0a740ca829b05ca23cc01d45e38d6e460a01dc73306da4a1401d865d1d4e3e541498b1a89ff17fc190438d8a621d1c000413f8016045c422841d00a223dc96b813f04b10c860058845037e42f431e40c783c21622059c4ff0c2226b432c400b8c2a002c05980c7037e045c2d98277016203bc41b898113921cc419081ef043a15ec47b432180fe0a820f7c41d214e087402889b8818f02cc00580c703de082c38742f3841e0874126c1e1011507be24b87850945031e0598001092e4f6c9e540b3801602cc063849f0bc6073e00d81d920fe048a063c11704fe1b12059c00b0d7606fc08b80df04ee02d2005c00b01661adc73e40b3801616a430a88370166125c08b8e7500de09fc34f8e7a816718544ee800b1a82350c2d488370a6e390412d8e57083a0004105874113d200cc6a186150b52))) (q (ReplayFast.packedGroup 6 0xe22024c0490a6a14dc05e92d70152033c0c18187003606741dd81d783b63a9a0cec1db1d55061e04980088307012429b80bd001206f40868334819f02f4061c6530011012605e87470a6e01240679182809302f42da8537015214c427e804914a20b242318023127e11740da40bd815214c429b84fd017a060c3a393cb0206030c01181b5253a01d20c1c0bd04e604fe0868008817b12fc05484630a6214dc3a380c327964afc5498023250206d203ac01b00ea11cc2e240a9815204fc05e8009022602e459b413f815202e409f40bd830602a405c81d6815302a40c38537017a02a20c3c5d90011060e3a38ff8827f14dc3a391832796033e16493da817b1d1c05e8a93001102f609f8111066902a67458eb30e8e01de0eb805b822601da01cd063230e1d7c3ae866109b613440c387630f4d009605480150072009431984112e8215bc28f9129063e0d040c7805b078a02f40499297239a054c0048b35066e1f5a05ec0a9002a00e4012863308225d042b7851f22520c7c6b08341031e473417682b92e1626941a78009161d016e0548015068200e4012863308225d042b7851f22520c7c02d859708ce0fbc06780bd0035033e05480150072104428f855510ea21241a080250c665d042b79129063e024c8e682ed02a6002459a823b11dd016e05480150072009431984112e8215bc28f9129063e03dc02d83c5019e006c242947d0b420fb4582847510ea212487f81e6819f02a400a80392e8215bc1a080250c66104428f9129063e016c1e280bd802a104417691cf07d624541ab405b8152005401c80250c661044ba0856f0a3e44a418f966b16d20d3c0ce4039804a016c2d080bd007203dc81a84fd0eb102f60c18596807302f42cb819f0152005401c80cf1ae20c7a067c0bd0b2e51dc2b7848b0036016c2d080250c6602a400a833127ee0f1401c819f07d6158c27e80f72506116c33083a12e6e4b9c466808b12c2175c1ba40bd80b61684012818280b702a417f878d0b2e48ac00a8495078a006c23284a11ff1009602d8367015200543b7841106a65204a8f954d0b4219842cb846f114a02f400d864b004a19842eb86a9052a188c06a84bd05f102f63b780a9002a104428f805b06ce55342cb94810b4211bc2aa887522265d04913856e80b70d0402d835311e2249437b880a80b708141a980bd0a92588402d851d0ee1016e00d80bd0b4258842cb80a9002a1dbc208851f09d221ec439884d08ee198493480db0d1621e44548341019e022c2eb86a9052a188c06a805a819f280c0f080ce817b02a400a83c527be02a400a876f0822006c2d084770a3e13a443d887712c221d42ef83eb0b264be4096910f11ce0c7c05e81c30116175cafb83ce8307067c0c1418fa93a079418341838d26111c05480152e7647249738155031e024c0c1856a831f47246b881552ab2060e2968182815302a41b5818f061502a611a856f0152063c54492a90c663d945648d6b15861e6c31b81f5112902a62d0836b061202a40c78f2d1f460d3a054c36b044e165c2d0876f159208d42b7846f048a02a4544424586a6063c1b5832b1e5e36640aa8853128a0f5a11ac18f2e75089e113818f189a0daa113c5a1031e084c0c7848b2392197c2b18ab309fa51f400d957508e6199c799422183c2070c1008897163e126a10bc4830035084e1a78f2c831f084c0cf818f01225874005418f833e2b240c7801b011608842cb821708ee11c4566966b1565085e045819f1592084c319836b032615bc0c78217003508860cf8ac9042618cc1b581930ade063c00d846b042f13dc48493e915121984439818501b60a4c3e5418f832615bc1098633033e1d54564808b031e4f7c8e78220831f084c319836b033e2b240c7832f241618da109c213032615ba109c36b0682496c1a9808b040a16843b78945159202a4544832b0fb218dc9ef88f11586283437b83331aea202c096829700364be4359864081530d4c17c82f524b6022c8e7872b05760ae431b883f015204d417e8d751f260344135420586821822100c23f007906de1008217036d080e151828c83eb17ec9b041e591f2092411a41d59d2e39fc5fa8e8e81fb0ebc07e41cf835e000c0f6870b04261bdc2c384cd23a5065e0e5840504d9062613a862e82fb2bfc2f58264829716444cf820481c31c1c179403d8b0e15fc2bb858b141a052c1f1884502020a3414781e1007a0384101871081c315fc2c5858704da267429f817d0ca2211404581010c260f8c2bb810f0c0211741ec80e109c615141a781b51efd03862bf858b0b0e09b44ce81cf02f900f6136857f0aee0fe45d6803d09c605f4b87884504da1c4438793c90e8a038435392ea82973794269808a824717242e3845e823f3cec34c8f3c820b089c0a540e584e602ce07280b31601039603680088167043425f40ad876a065c232819a8157146493e40a984f209d43b840318b4e00aa005c34f00010026004800b0062012c21b88cf0b660e7c253801f01b213bc05480ad01ca02ac27083a907a202cc47d84bb0e1d03962518a2f135a196a055c009001600c446780ab12ea24643278203018502ae004800b01ca00c201dc3e7003500c60828193001602ac0118009020a04440df803b035a073c99f857b0092047c00088b30b6a0dec2898a530152144453881030406) (q (ReplayFast.packedGroup 6 0x21dc4b0879b010a0bfc1b584990902008c4f2847e86d7076c69a83791e410bfe10d8079028a18743cd808706d60bfc042436b80f2187410d8f2308ee11ac011966b03210bfe0ed825f127901e60a2821b0122022c1b7808700da0bfc250848b092e008c23f81db0f3601b40428d35268e01e409686d71db90bfe2b1865f0a5e02140ed825f0db2064417f847d004505161b5819f02a2086c048808b06d6067c1b7801500da04b40a28a831eca008c9a391c903b50dbe2eb836d9eca008a1b5c07b010e06e41b580272e1206e4043807b06d6009c09d82af012249b428884ad0af6022c10d81070226262c14c802324fe1b7c271436b8122086c043836b020e044c086814d0c3a005404582990526008c11e9325108a1efc0cb884b088a076c2618471054a2a0a1b5c091011603ac14c82931e5a008c0658119047a1aec3df41f583ea138a0a7c21b029d0d5e44e80ab0dae0ddc16c434b8c12008a1a1c0d5087d0d0610d811a867702f42b1433589020cc607b81168657034c0c6801a81ff03fc91b43278036520c12e425b831a116a098c25b0261062e270818a8647522c5104321803e100a18fc01f139d02ae27280aa83e307c4ba7418184fe060218dc5370f8d0c5636787008623146c1a143098b162b3a183d59110550c0e00f8a5c85db09fc4c6417d8b6a05f2174c73d04c90b9600f856885bf007c4c042dd803e295a053c01f014d0b6e00f8ad485b3007c46042d7803e2ab2169c01f06050b3e13f8dfc8587007c4ee42bf803e1f2215ac01f0a850ace00f853e8557007c1e442a3803e23d2150c27f23c10a7600f84a28537007c1a54297803e18c214ac01f09a909fe00f82d284e30ed41cb426b876a0e7212fc3b50731006e1f4801a84bb0f9400d425987b6006a12bc3dd003509561c3801a84a7124c00d4251890e006a124c3d30035091e1e8801a848b17f400d42398bf2006a11ac391003508ce2f3801a845f17cc00d422787aa006a105c3df003508161f0801a8107020c00d408f811e006a0fac3ab003507be1d4801a83cb522c2c841db8762005453f41d984720cea0ebc529002a2ad20e8c87d064506f64698538837323741ca419d80fe0dc20ccca69037105de00f845482d7007c4554135875a1a32034ce530d7a24c2029c51f0a9e014c00d404182ca15340b58009068a5644020806922aa0bb2034c177064e05a43868135048e01a20bbc3452b22203c1764041a11e011402085010a66457c39786f508c208ba0b5c34502ca153411d87c9057205a61a293a32b2225544a2813501ba20ac16b4165803e13720a5c9b12a7904fe14f802682574f9c3ad40d38bfe006a066d7410c2d02f624e801a81630b240124097803e066204acb3f0055024e96b86f10126025402892bb2131025696b80510b764f445af809320fe06b400f82df012a1d4c2f38402812b41fc04985bb035a0252049d23f25ad01de30c870e8093011402485bb25ae41fc9e88b67012e252a03ad1b31dd501269ee8049247e3a82024c0930092522c94a85350cd226ba024c01f008f08f413640338e821f0a00fc07500ee007c35b80c303b1007e0238075003e030c422401f808e01dc024803305424fd400f89e90e824f2a00fc01f00ee011c03a85a90c2a107405889e30b96171ca8540b180ee011c01980750b52185420e8165041624d49fa82a11ead007e00f8107001100ce03b80750b5202c4023841d006605f205ac9b92116052a058c0750186011c9e58091044a01dc023884527ea0124150874113d201d42d48615106e107413b85cb022e164421092a3117101d600f813f003e016c03b80b1108a4fd402482a1019a4f2c3a089e9017a006c9e393bb0776033c03a811704ee03dc07781ef016a0dca067cea704b63daa03ac01f020e02c49dd80cd279602f4422810504f21e0c01182332c0e01d2066c0b10f0a4f2a05ec0b101260bca058c0770b6a089c00440958bce26b203bc04700ee02c4139809503c902ee061827280ef011c13980bb003e006c83f81d700ee030c0ce40b18176011c3df827314d2007c02487530e62003c05e81d70162006c03b819d0b5e26b42f481d080ef0eec03b4095812a0022058c01f008e1efc02487530e62016c3df80b10126045a05ec7210e4616ec1cd863d135a17dc04a94c68177011c3df8273009202ec3a990310a1e1eec31c976716ce41f205dc7bf04e629a405d861f017a559c247820a817b107c06788f70c7a1bac37e80950bee435205dc2730092110cbb380ce808f04fc00fc01f066a007c0fa8047037a12fa023c009003e03940fa80d3019a29a408786c713ee025419a80e50c06076c32280cf101a04aa00fc1f5001202f40668647008e2724398801f095a05ac6cb90d6803f02ec066801f13ee05a2023c0bd0c9a00241138046817b07d4004810f007e036427780bd0b6a0ffc04a8653281a05dc3a2870e817b01245d68a1b203a1d0495f401f817a007a0facb3705ba08146ca81f52e9d089e0488a8a840b15ec374800883eb07d416e80490e4a002412385b5083a010c54586e9273227dc4dc82b32176354c08c8ae727b613b442341f58c2a0b742da841d009227a40be87210e821d0c4fd41e7930e08720f2c6f31169076e1708842830f175c045418392de145a067d07d0dfe23da05ec1ad0362011a054c4c108de) (ReplayFast.packedGroup 6 0x54295815d135207648dd813d1352496c1a983690e1e5dbc1be41d9802a14ac37289da82bb1d2c01594d106ce0d4c716883e82b7004c5b3834f2201014e00a8041089a14ac304899927be0d52020c05300ea010401291cf019b48ec1a2894502ed01060208015019a114cba0833f02b610e432487330e2a2544abe8329239e48ec8e6823b291e251415d834f133a29641d240cd808219242008015087218241a691ef00462ff401294e5160a1a1425a8875268a13d405c823b01e9014eba0801500a6192419f84392446114c3048023160a21d48ac936b242e0092029c15d0a3e522c02986090592009438c82ff03b22fec998812d017203341a8887310ea20748ac925f2c221b5c31187bf068608c48fa830e86a314f4aa88555099224a2066c0cd2446075a0ecc2c9004a444c3e98875118a554492f84e90dae08e43874053a9160c1401181d9004a007c22890a9025a5cbc889887500a62c142ee41d980460c1428f82ff06a2444c43a89790aaa2c140da85dd0d1e07621a8c2ff0e32008c182851f17f604b41a8915f09861b5c27e8739118646ac2aa8b0508c606d42ee80f725410d4617f87190e66008c28f8351005657fc39d85b309d2230c9f991ab0aaa07640da43518046129c18286270bba0d4c42993df02a62514a32836708250d0e02a87bf046223a418742ff808201d41e584e904aa40544f98a0a82e7407c43a91130a3e05cc05c8356850316d45454275836a3c8a0c7c18f00e908562da82df04c90826215844483e3171c4cb41ab81a6022a08fc26d086e2112050c00701150196a9e8074800f0284258844b12da001c6e88150800f112c03280a103e6001c04cc96d0ca6172c04c8fab04ea23c40cc400783e6112c03280a11b2a047c0038f10823f25b42bd86530b9616bc0d782b1055e0bc448e859480d3057c03a40658896172c034826d0b5206bc0f9811f00ca046c01e8591108a00fc03081f10356001c15e80cb004d06ae78782091df50196225806904da16a442281f303e2172c0d7828105fe00f42c882bd01a2019208fc44b00d209b42d4884503e6172c08786b9132e0944699919b1a6208546c840698896172c0f9827700d2045408c82d5040901a608f8277035601a408d41ab868609e413a826704ee043c01f81ab08961b0c3838906823f0d0c13c82670046134c087811f0d4a1a7c7a34343889612fc30a82c384960b0a199c48d00450c767ac831c85eb0d1403a40a1881a393a003c2ff05020a0c0f881ed209e3c4c78a8ebf08963ca410a82090142182c3fa8e4f1dfe1fdc3fd87fd0b5e20243e08825000e0bd43df40079e520ffc087802b1e46155c224866b01c615c4003431d8d82008a17fcdb9063a01d217ac119040a1ae44cb42d584e60d642d4899685a30634128825c855b0ccc3ea42a5a4fe008a149c239004506eeb0e802282c312443608161037509be4d884588163586c058422d81a607840ba822c84bf15dc0ef41d981ee0762103c29d005507e631186290685076e0f784e283b30634128845e83a31adc4b68272838b189c20b41b9892e49820a2c2d51f6d048615681ba81830ab401140858d02008a03ac07503f218740dc81450326076406080db01d603bc0908153002a04b40a18bf109ca0212090c1d90c3a06e41d981c502a6008c0a192a9150635540e840c79f6e39ac7dd83c30075030603a81f9001205140c981210182031c73e8fc31dae015c10a95b3011607847c840c780ea07e400481450326048406080230c3a031c08b80d52c3a076c045845706a211c411c40c187660764004861d037206440e88153025a47fc5f8826f2226139443a80c100a62c140ed4121828a01d40fc8121038b1a4c00481b90322002c14c815301161c140f08de51b1a53ccb0781c5166a43a496182e5257506461a9925b05ea022c269867102a50486011814500ea00240fc861d0372048408b80d503b6081c238846703220634a5942079cea3b441a88057011656cc0f08f888243044406381210e1a000c3738b16818f1af422b80c7011507e60cf814580ea055203cc0f3023501d604880790bb601d4089889480eb051403a819f209501d60fc814500f2176c048808b0c3a225410d8087012204340a6807529ce557203ac29300ea09cc23b84b3004507e60a280910116086c03683b303f2067c083861d05fe13a4ac6965c83f301e42ed80911129051603c85db0122022c10d808703b6051430e819f06de158c32f85670a62097c01281f90afa0eca0fcc01515061b741bc8fed0e0e3f9a0a2c1db00f2176c048808b043611c40a282fd03f20a940438091029a2c9403a817d2132081a152c1db08e23c8a0fcc21b03b611c40868f22828b086c27481db0a3611c42a8887522260eccba081a716c6076c03c85db04360ecc48a80852e820764274851b08e2154443a91590122021c0a282a50c46539c16886d722be07e40a68f1885a34b0c39b8024854b0244471814d04e620ec8af414588e213a422290990b6e16cc20782d117e101e6048808b0436021c0368145076601e40cf81070226043430e84e92cba21d443b896105fe076c1528b67004a13d442a84450aea15e42d98198854b11c4042825f05490bfe27482ff03220fcc978845b2466008a17fc46b121a19ba03cc14507660244045821b00da01e430e84e92cba)))) (q (q (ReplayFast.packedGroup 6 0x10439287230e3e0c5405a80d5063502d60208725016e41cc00885b70de209aa020c0b700821bc405b85b7003e09ac0088051016a41ca020c0b702560104874412b816e0a8438391e3004614dc13f801f2916035422183f513461efc07e88d70226054a07ec5cf0351039613f801f01aa09ca05bc2a30536141444c80b709c6089c38740b78a6e09fc43f8b5f29160b9415182c10022007c05b826b01c902de0068637054602dc2d787b8816f007c05b85bb01cb035416c40cd8592008a05bc27f003e0cf42de40b584760072020c34505690036020857d001902ae0478014811b07d40134083895a138a020c00d033e0102037c557005501b61a68074808303c40204055869a0c1a020c0090e0a028200bc0f3023100560418026802708ec03a400dae82003402084af002600548e682b9043600240a9823b27622cd44224015a39e004e009802500ea0154036806f06fe01d4037801502a6005c0c881e880df004c0128041002a054c09689f117f61b74889915306a901b6006821a80ab003400980250082181c2728851025a086c0a9404d81a61c3a00bc041025a02ac1bb800d043601bc02084e5025a004c012885100ea003410d948b016e0d84005400d801a01540118477002e002404680f0802f005400b804109ce004c0129463019a141c0068055004611dc80f8875109202d4036837701ca054c00a8041002600942739463001a407c43a884900aa008c23b8017016a522c257812d226a214444e80750dae08ec3df88450b6a013459a81d313ae0c92072c0250122021c0458b25000e08ec089807503f25802036c04109ce003480f8055004611dc43b8961015604b40a9806d0122061c1e740cd801a015401184770082407c43a91591092004c01283790fc102d605c80d50a0e0de40e24017801a015401184770082407c43a911300260094a4580b7011a005c05c933100d1005e0068055004611dca4580b7011a005c04880cd14c1005e02a80230116175c05a8153001a015401184770082139ca4580b7011a004c00b8024819b003402a802308ee0104273948b016e02340098025047601d46f88850816b003402a802308ee0104273901f291602dc046857b10ee2584036807b010e041c1e6812b237902360098025001218a40868091022600ac14093ba80ab01042738013004a518c02a857b291602dc171808b011a053408680cd016a07042ba8a8b215d0336006804109ce004c012946300aa522c05b808d021a0534954815f0082407c439881d2e82139c0098025002a01d40d385832c0251ec31186d70cae0baa046c04109ce004c012946300aa00340048153002f04b44288068801b033400a804109ce004c012946306aa15ec295808d0116005c0a6800d016a15d42bf8a8b01ca42bc161879c816b02d4329825f151502d617780e5134e185401e400d819a005c0a6800d011a022c00a804109ce004c012946306aa15ec29580fd0392072c083810d025604cc0a087bf02ae523405a9325004d055e00980150082139c012946306aa15ec046808b019a005c006852b01fa0724083810d025604cc0c986070396053403a837f03d226841564141847a08fc01389a70b220adc17541339eae43e40db412b895a14242868817004d03f60a6808b0af60bbc17382010dee06cc85784ad01fa009c11e80cb108903f60a6803f0381005e046808b002a01042738013004a518c1aa8009002e03860a081c91cde03841774017802a01042738013004a518c1aa829f00120034046808b0a56009c11e80cb01d621143df81170396005c22b806b8d72172c4cb401792060a3410181f0801b01ec00481eb002a01042738013004a518c1aa8153025a0234045857b0a5603f4481846d0baa51442628017001a03bc06a806b022e3d5c24c82d51aea265a046c0150082139c009802528c60d54046812b0102078c5c0412b802a01042738013004a518c1aa812b0122002411e80cb14c104ae00a804109ce004c012946306aa14ac0138091053d033600a804109ce004c012946306aa14ac05bc5bf016e0334078c0910141033607580090196045205bd709004e050404381568027485c02080f12e82004c2bd801f002a1bcca4580b7019a0a8c14d81a70a1605cc09682ef0396307c0c040cd82be177205bc0cd0592008c0788041203e1494009948b0de621ccba0853d094a005403a81a70e1e175409591290e3a106c23d87a707da02dc18f82330b92171c09a93112bb902de00986f30e1e0c0ca458977176202da095c0130de603c4164802308ea1c3c60480152e82069c1818041203e1494a45887712c221cc426857b0b5604ac4bb8bb1016e12a409989ef045d04ce076801f129a1d4c27d86cd09c616441d0823f2a4a1882095c5d518120c7c0b58233065204aa078c0130de60c0c00a81e90a56473c50380750c0e03c40f6840b05ed03c68e780750de60c0c00a852b140e1c740d3870f18120b24011801f00821494252831f12ee2ec405b846d0836131406a8198816f03b44bb801f016d03b627e92cc816f03b405b89d3004e07ac07882f901fa098413e826c816f08f406580b6819b292c009c0410a4a005400981332e820d5419c832d22520332009c0130082407c43a91132e5e0336066807480a735c403a4041802a0104226805302b611440ad93df06ce) (q (ReplayFast.packedGroup 6 0x12c06a94d48097003c00b827301022112020c24d001e005c045806f0082047c13d80ae8083005c037821d001e01dc055827b0102045c0258445048a0102055c21d00ee2114146804b088a091408180f70046197c13a408184ce09ec08b406f801e01dc02280ab002e01bc422823d083a003c03b8201008a020440d8210810314cc5af82f7163e06ca037c00f00ee005c10080f9086e04dc00782f700de0204507406f857a01bc2c840f9808a003c03b80ab888a05d2053c04b008a02361e0884480ef16cc2d6831c802345d403a400f801e095c12c80170456022c00b800f04ae0964107400f802e003c0888113067a09cc00883590d76073c10e4011822209cc053804f0021011e5ff82ef030d003e00b800f008e012c4224047814e09b2008c2730b6601dc8548270801f003c02380230022029c00b833d04e649840554047801e005c204400f802e003c0258045008e0d640f34047801e0114025808d002e0cf408a80f71a5d003e0d8800f002e029c013833d04e6498408781eb0439003e00780a7002e011a05ac01704e5029e2d98208811b005c04684a100460cf402480b504e609b406881b90222029a05bc17301ad02d60468017067a128429885b3088a09c4008804b009e2114872959b12c6061c05a96ae811b023425080228157043c053c21d04f2235a046c693002e125c046844504e2012c2968178811b005c2d985ad04e609b4018810f00ff09e410e4077888a012c0ee405181fa04a407c8156809b02dc353869f1ff900ce4b28022805b38ac34f8e3a802f005c84c8077009a00cc1298091005a054a019c017213249cc00b909900ee013420f8429085a10ac053803300fe06b43878adf12da1efc8dd813d00020d3c2b9836714ee14545958193047605ba026c08d002e42640268017213201dc092808d0b7601440d6826b0a6646ec0fe8081015601fc03380ae824b02340538077002e16ec0288033213201fc0d68269096610cc211804d04d646ec387870d12da15cc1a7811700ce0d9c4de8514811b16ec02880170066426403f81ad011a09a4092826b15be05b49a6817500361b3c08b84e102a626f451b412580ee023429185bb002e426437281e50122253a057c0d5022d02ae28180d50881023603b80510b7602ac13585330dca035404640ab802e426403b8051006601fc12a817501a64d3400d86cf09c205540a98147024a0b14b07831d050a045a053d3f700ed0236037844107ea079203bc0172132014495d8017213216ec028844500ee029a019c0330125005e04692d70df216ec02884450af601fc04b4015802e03cc06596b3002a046a04bc70f048e138a046c5bb00a206dc046857b00fe0924271408d838602340b884950af601fc1a4408d83860234a7d8152811b0234289812f0156095403f8001015e025c123870e815f15ec03f81ad05ca0c240ce408d81aa04bc04680510af601fc0fa857b035a0a7c01383f70a2a02bc1298116825f16ec02881b6815716ec0288161038601444258491025e02aa0dbd14104d504be097826317bd058681f826a815708e40b0408d886610d453785bb00a214cc135857b00fe06b4055813b011902ae2dd80510a6609ac28081ad02a602ac25b80510af601fc0d682af0d42009a0c8ce7107863f62054c02b1d063b3c3028190801b00340544199801a1cd20c8c00d0b3d062e006863e830f003431b4181801a16920bfc00d125505ce006858c82d700348a4415f801a43320aec00d105d056e006853a817f003405f40c5801a03120abc00d098105060068abe826700341c4412b801a2b12094c00d0709049e006855281fb00341ae40e5801a2b2a06bc00d068d02de4938ff0812f214c1a7406f8596008c03785c7012901be165804180de008a019c2c9003b0074019812b0dde010494280970a6e09fc05b85090a06143c28883f302fe161429b827f01c902de854853704fe007c167843b01ae09ac053c17502a500ce00e948b0266007c01980d72d1e02dc00e8041012e14dc13f86f10e7e1c1c58a91d9014e10ec28180e589c6062c18e40a7884a00b428a817509c2006a019c04104fe522c05382cf0a12140c1fa80ed134600b40ed401d801a18dc0209285012e14dc13f948b0116039405b80fd05da029c019922d215644d484c804f0b0a009c00e812702ae00aa07ec00d01ca18dc020853704fe03f414d887f11b2426416640fd801a039400f80d72d1e02dc0458637012e14dc13f86f10e7e1c1ca828337162a00ac00e91d902ad02de020827f29160a843a6872311b2268c01680b681cb010413f801f291642a407282a10e9a1c8c3e188d90dde268c06b826b016d03960209285012e008c29b827f2916039405382cf006642641fa80ed0b0a00744d180fd1eb10396020827f01ca541484c88d9053503960068637008209fc00e8bff0e0e0c74064c27902090106006827f003e010406481410c6e04a404582c90046039413194fb1076426416e870712b20b1a0abc1571ee609e447e4157801a008c2b6869505fa3eea0a0c12b04fe007c06a82d9213209ca099c2e505361c8c191412b85361c8ca4582e5144104a60208d8c819309fc00f812e816f07bcb7540418082094a05ac23b20e5010605b853704fe522c0208511025241cc18c8313003a0324a6292591371010605b827f003e) (ReplayFast.packedGroup 6 0xd920a5c14b00e9015602a80748353074401141218242008a0d3c69309f105f6182817c83471a4c0ee40f58d2603d2005c6930015065e0cb802283430c2c03a419d9082008a001c003004500a60148022803300640114191860a069a0c5c693049d05fe349818a82f34864011417786b2008a0b9ca09004505c6182912082df2c5c01140dd81ba01d20b2c16500e90586349829c828f2bdc03a413d8f9201d209bd17f00e90006349800082630c140b9412f8d260b4a092c17700e9047e91d807481f72e0c01140f98d264232071c9bb0045037e4ce802281ab1a4cb5c40d380ea455401140cf8f9601d2064c2bf00e9031eaa28074818b1a4ca7040c3a21e01d205dc69327b502d68f7807481670ad403a40af8e4a01d2055c72b00e9029e2668022812f1dec01140958d7a008a044c6bb0045020e35a802281031ac4011407d8d5a008a03bc6ab004501ae33a802280cf17ec01140618cf6008a02fc5e10045016e3618022808b17b4011403d8d6e008a018c2bb00e900b615c8074803b1a4c1a7400d801a1264016801f003a035400786f305b100b60228031007a003424c8023005a015e8a68f24805b00b420e80570a920094018803d001a1264011849704a619846ca8f251e5a03ec2e686a3005610ac57383011e4201f404483bf137201d4b009191026500b6006802d01a9015e018800d0932125c1094045811600c401e844a8063015c02d8045001a094c24c80230062175c0458497007a070c00e808080af016c022800d04a6126401180310bae022c088841d092e120401e81130216003c0e1801d00ae0854210842f0c4600943e7806100be1da4345828903c61b7c38786d713da031c39b835b118604cc25c812680af170c0114031808a016c006800f0222042c089803d0932094c2318401004639dc7558ed31fce0ee4062809b00ae1edc3d987ed20f61ef401887bf1f32188c3fa80e3046e18343d2403180ae008c132803104f2068c7c5404580b60034007810b0226044401e84990046094c10e81cd04f201841078eab1da63dbc0228fe680b7016c00640618d3a0c5a02fc7cf0ed206447ee403d80d600f406a877f083a0034240849904a6009403385c723f6018413981cd05aa16a411e85a304f21c1c11280470112017a030c06b004a019c330803d01aa175400684990046125c240825308c601dc3df86230d5222b48d593a503360e8c03087a480ef003424c806b004a019c12985af03e2087c0d4406b807a003400780d509320b64379801c80cf00f406a800d001e126424b80670f76547c399834f00d5019e399800d0932125c03383f100d717bc00040678b5200f406a841d001a094c03385e906a62bb2033c5a900d6557a030c4eb09e100f6061800d007a09cc016c10f00110036006800900c2019c00680df087e00b40488281278e4eec06783bb0435019e030800d01be00b40334061804600340168095009a0b6c03080770d4e4f1a03bc02d00460254006804d05ae16cc033c009021a019a030c02d001a00249dd810d12750036016840101aa0184259827f00460134041801704ca06fc03b808d069e1da4347800d1fca3fc47cb8ea90b3202740bf85d70122022a006c00d0d4e3f741ad8fba811b3ffc3538ff880ef00b406a80610966008c0418017126e025c823804d0a8a14bc3b7807681070134064884481030d3c388407796d6152a033c0a1050e05d2025c21b04b900b603b80d5005a012c048808d0449012e03b80d5005a211411e841d00ce16a4259808b0102012c10d807b132e009c2e485cb1b42020a040c08b005a01dc06a8087009702340fb402d9ad201dc06a806704ca005c49b8081005a012a040c0eb2c25012e06a841d04ca2c942bd8017012e012c8238937004e020417084b6812f13ec284843c81030354592857b00960202016c07701aa107403385230966008c13f822301a617a44e28117066a12ac07786df09c650fc2b9802c8103107459280271bee3d5c328407780ce030c01ec5a904960aac16f803c80cf018403380b301860182033c0bb00c3035405a843e80bf47ec2e385a3132e1c1c03e87890db5012e8368067022d011604d81308083090403a4033801e005c020805f006601140538e5a8067003c02f831d002e025c040804b0a8a15242bd803300520d3a025c04100be005c47e81ed001e01dc04b8017040206bc02584df0ba2018204bc05f0082005c107408184fe0122037c6c500450186271824928ca111407b960680bf005c020800f00ee017c037806103ee003c03b804100be01bc0308017040204dc0f9820b27de129c04085911b423d5a040c58110be265a030c017040204dc08f823d001e172c13b8591015e01849f78027027a1b948dd406f80be003c03b8041002e08049ee90a3088a129c119806f035e164437280171a66025a037c05f001e01dc22290a3094e4f74020801707060684383809680bf01040078017008a013c05381a10e0e011a025d5410b2101060078077008236a412688670116012c00b820105160a44112804527de231c02f89430f72061a02fc5e90b221c1c23c404b849a010414582911b52003c03b801704020c7410e804500be012c25984450492174c17d85908097003c02540338d8a00ca025c04d00450106126800f00ee0104045804b008a1df2025c017043a))) (q (q (ReplayFast.packedGroup 6 0x19a08dc1390331041600f8015004903a62ea91bd1805000e0e68002816f02dc001405780ae000a046c08d000501460748002801b0034028800281f7070400140f9800600340b4404d809a000a07ac00d0372000a079c1b7000503be0068326812700340494049801a0122075c003001a069a071c67900050386001800d0345037e00680f50005002e005800281b3000c00681b480c7018c00140d58006003432a40d3800600340c540cd800600340bf40c7960a000a062c00d02c2000a060c901000502ee00685c48173205400140a38146000a000c001000502b600683808153000c006812e814f0dd4001409f9ea6000a04cc003001a03e204bc9ef0005025600680d50005023eb228002811325e400140878006003406240858006003475c4083a8be000a040c003001a50ea03ec003001a02ea03dd36b000501e689f800280ef1a7400140718532000a037c663000501ae313800280cf0034865800280c300340ca405f88e6000a02ec6a70005016e23a800280871aa4001403f88ee000a013c00d0251007600e8002804700340eb4019801a185a00ac00d000605840e3400985ea04f2001c009012e000c7964009801a006400a8009008605e41b185c50046036c00180f701d603bc0cd80270486524c42781410bbe5e0499d4019801a008c0848009008605e42e280031e4603dc0564015810e000c0aa40098006030400a808f023a00240684015808605e41b1802301d603bc013804302f200fc30380e5002a000c10d94932baa053c0a088db025a017400c403f81e6008e021800300460db40724023800651e402181790c0e00340bc8003000e022c037802303360ccc04282a50232046c1fd803f01b200cc03382868047003400a81790b8a0cbc0018007011601bc23283a30046198479181e100b6113c38e8163103e54cc1464023a212008a02dc003018e0bd40418f308087003400a80030086075c02d818300c2017c30b8007011601bc235890909ee01aa02fc06100bd01be00180c102ea046a030c0db01e6003402181d7002a185c197806e80b703dc199800301e2046a021c00300860ccc02d811b000e3c8c045847102e9016e07b804380c2010c00a80a509120cbc02d80db00df061443984cf0031016e0018015000e022c28d912900b611c4484806b8cc2031a030c0032e75017e00194788087119c28d800300be036c01e80c10436047405c80610aa2132c933884f0086212420a4061807a119c28d887310ea2134424926720860e841bb804a80bf000c02d804100be043c0aa405f81e20452020c4e9023202e4020405b800603041a04041a7b221dc4b08875109221cc42684710a360fbc01e81670832036c33086230236247c18e403d92be090a014c00d16b10056006815b0252000c1b680cd02660094014801501ae06440aa821b06964f6407e80b1297a21ca00ac00d0252000c1b68133005200f400a93d910e6213402092b902ad010600681292dc6090a00ac003018201e40ad808f002900f6066802500124eac10d4029801a000c1b680cd004a04cc09480d301fa00a43168155043601c49ec402980060db4099800d02b604a40aa809100f6086c0438151025a01a497c81270286032c0208b248007000c01e8069005101164e8812680870a4c090403d807a000e0018008807b00f40358003008a00f402f805b043a00a4369807d04f20a0c021405f808a0444007806104e5011600180290386022c481803d00520ac402f8003008a044404f87be80bf000c00b81be808b005c030403d800600a40048045054e00f407d8197039601fa01ec05f000601141538009005201bc18e811102de000c004831d022200cc09081ed007901be0048033037e018609080890f9d017e0018045054e0024014810b020605bc030805b806606fa022c029000600240228103083a017c0b74045800600a4004807700060024014805f00ce022c03781110206032c02281af035a06c40719230808b002402f804501be03ec2c8805b047e1c1c146828f05e207ac09d82ea80df10740b7406b80ce00a4001858f0012022c03580eb01de038409f406b8006002401485870b1e01dc037806b0196045a03bc0d1039205dc08b406b80521b9c2c782b1255a0bdc289806a80df00a404a817280d707ac59d4043856236c201ec317061a1624054940503fe39da014c003007a002401481bb15e21c3a01ec003001200a403386e0803303340124003801a044c0868107019a000c00c803d008607b4030828d063a0ba414b8028808700f408681070226000c00c80cd00d60c740378845051a010c0f08b2480df003417486150e1e16c40d9814d033900f6089810d000600f4035c07d00dd00f6006810d020e107408980030032063c18e803d052e07b4110828d02fa041201ec10d020e1074089800300320c7401e8845051a078414080a703bd00f60868107083a044c00180190c2a077a00cc41d007a02040d4805f0e0e019c13987bf003202640b781890521000e20e806b00ce01dc02d8003014e18541408844800705cc001407780ee01be15487be80d7000c037870b00d601844d341cf84ce2f7a0e2c81b038907363b4801c838b522c013413b8276009a05bc693117902c618280b6804702c401141c18d26265a0b4c6931a5d01d60b4807483731a4c10341b78d26) (ReplayFast.packedGroup 6 0x1402f800b08c60074018c21b02390076003801900060014005873300be4644035802b010e0cec27e84630ace00c401a8769016d002e0cf8002800b00ec003801d001600543998005006a013403885a9012a038430a808b043e00da01ac0150e66021401a804c800b002c00e87330102183c2d48ff1037e001406f810d01e1007600a873300b1002e00e8019007a01ec38c88bb0016006400a800f0006151429387330abe044c2ad81111c3a38847f78eb31c3e1f3c20385a90f4e056404c400b800e000c00a87331e5a156401e800f01a6002c2a2974100e2022c02b8d95044216a438381870132514c0b896d4807b000c0cf81a1000d007605e800280171ccc04380030016122c05b400b8ede000e00c800b0e6601ac01580030b520254040861101c603cc1a9801c806f3fd47cb8fe51d523e2404e80370b3a1ecc05f4003800e1ccc005804d011a000c00e8fdb0d1e0362005c019000e002c01f806b00561ccc01e80670c2a021c00a82010082021408a80f700e203e40d54041821e0814422822301f5002e00c806b00561ccc01e80670c220204089951f001500fe399803d007e044c005801900d600ac39980670c220204a8f403f80321ccc035802b007a020402b403d803201ac86d802a8077014400c4039818e0062018c25105a2040412d400d80be3c8a003c00d01fa0d4c00391e70049001e00c803b00d604cc018800d01fa056c07a803902ae55341b38221011600c400340398032111c073803d01f2036c0204031803200e400680fd02b6067c09980c710f222a40188025007e030c032806d028e061c3308781013e23b409385d502ae1c3c37a814a807f00e40cf81330062009401f84e92c0100c600680fd0062449201fc019033e04cc01c800d01fa01ac012871f08a2049c04b954d02ad00ee00680488073003407e876f003200e4012806b001a03f40ad8133018e21cc43a884d1092086c01f815706220ddc1a9894500760e8496986610ee20d9c39489a1045e077a01dc5492a825bac01d822f107d00fe2a4818d20b600fa01cc00d01fa1dcc01c403f843615240c6825105a2214caa080ef046a14241374039801a466407e401f9346280438486230baa010a006c0190eae003438e80450266146c00f80d701620644899401f801a0114099802302ae007c0c685472a0203fa00fc00d008a04cc0118157003e035c0c992b8803f006400680450266146c441887310ee258443a85df09d2008c0ab805b007e007c38e87570a8204c40b193870072135c00792c3005e049a022c90b007f00343ab803f003a0114ba3944b01ad011600c80251176028a01fc019004a149c035800d0e3a011401f815d289622ec870870c807f0064022800d0e3a159c0bd8127007e22ec46180b910c6055c10b8d5702a100fe01f8018808b04cc00c80c1004900be00c85210ff2029a011c0190a360fbc041400d801a0094017816500a50036017804500463c8c245802f008a1d5c0068052808b1ccc017875700e500be0cf802e807f028c012402f803204cc02d8757005e01a40098009801200b601682f5023e2514092801d00ea5c2a017c01f007e0074088802e807f007c06280a9003a405a00dc01b001e00ea018c0190dae1bc402240238032017c06680f70045009e17a801f015e02cc06480130a021444018813505661d4c34389a28047085c2b184fd04b500660139741003202ec02a890b0049006602a8025003200fc0308077242e008a03bd01f10e60414a258973030a198406d80ce807f0154012854d02ca114401184f708c600fc06c80710116018e10d832a80ab009c02a9741003201740cf8063017501560568733002a004c004803100ee02ac4ed857701ba037c068805480ef009c17a9741003201743998023065e3f8c0cf801c80e70074796405da5ce0282008c193002100fe02f803f017501662d98081006501263b780fc806b080404a402f818a2b1a002c0c50092166c1068005005e01dc133805d1d5e3aa40078ea7034a1f7484d8bf504f23a6a017c09b0331001603b807f005e04240898ec100fe00bc0848049041a166c06282671d0600d40cc800504f207ec765402f818a01fc0078049041a01dc133807d021600bc02c83c30c6a1f7484d827911023b3202cc07f00fa3922017c0c504ce01dc024820d00fe003c03e810b0b3609e40178e3d1c8e00d40cc800503f500be2cd8635005e1f943d7811b00e60164740410b8baa392c76c8edb1d0a29ac0c0407d818a0124106826700fa1754094407f80fe1754090804c80ff01740978ed08093185403f804900ee0314133807d00ba042c7be8e951ef209e47a8813902763b1a09cc05d021601fc097c1071e45042e03f807700fa044c782807f02261854024807d1e0209e403f8113018a099c03e810b1df204ec744410b80fa01fc08981091d7901fe03b80c500fa042c097800f00fe2bba097c07700fa0174097410b80ee01f402e810b025f04847be410b80ee0314133807d0baa003c085812f04f24f3409c8e451cb238fc72a813b806e1e7c0af41398baa26dc09c8e7f1d8638bc76241399c4a1ea43d5909b0f6a057c0ea412f80ee3dec72e8ec91d3200dc10c8e252a46057a085c07d021608741428f048253042c0458987045103ae3a280ea824303140e7407f8baa01fa024c0490b66)) (q (ReplayFast.packedGroup 4 0x1224095803f003708b40214007820a000ca45803910e6213483180070912010401b821b045a0e8426c801b005208cc0c78124808f485c001402781ee009a022c145030d009601280438016022a012c1050006001400792c30122054c6f28b351b19007e001800508c6493c3b986610d061a2400f4021833e0172001c003004900660108018808323b400c403f812e0062003d639000d00f60478006807713dc0034037a5a6006201ac9d1003100c603c801880574be400c4029a2ae001a00ec3790031005e1f78018802b146c00c400d80060094082853516ce061c96186f12152005c166804f005221fa002c007000a01c4045400580c6006402f8ff90032017c7918003000a0414065809101a20094081800d002a070c00b81bf043e4b0c0b681c502a5005617982250e0e000c01280ed0da61172006c00300320244b518025020a017c2a38269052a00a43a2874705e608948d68047024604b456889c501d20c84850816b056e0cda002c00501ee00641398119022e086c0a6809100be011c04580eb1efd0016001800501260092002c019000a00340184005800a06340254005800a002c0458091037d002e0388006800b16bc19881070122048c07d40038032000c00284630016197c399801500d600ac00e80170b660e7c070401d8032) (ReplayFast.packedGroup 3 0x38021000600040088607000a022443c88a9037a002400f924f014a198402040098006001400080110c0e0224439884d0b5600c405281bd004d001608280010022181c00a80d50012029400b80050b5601bc9f180190ec2004c194813d026e00b2002c0b500050006ba081050002181c006835f003a00ac01a803f025a1b5c0528005001e002c0458a6500890006001821b000200243b980230036181a011c19301cd006e2d58023014900261288004800f000c0108025000e0d8c0cd814901ca00f441e885b00360e8c017800d0281001e0238003020a0364a4580070cc200cc96180290076004c0c780088053)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42498 : (runProg 6 (evenMask 217) (s42498,get4 s42498 0) p42498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h30 h64 h72 h76 h78 h87 h88 h91 h92 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s42498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R (R Z7791 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u24 Z996 24),Z4692,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1943,Z5479,Z1943,Z1943⟩,⟨Z2677,(R (R Z6570 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z175 76),Z3765,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1191 87),(R Z5141 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u72 Z2079 72),Z5723,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u87 Z2823 87),Z6887,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4184 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),Z5239,(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u109 Z2317 109),Z5826,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,(R Z7300 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z747 u16 16),Z4444,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z5365,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6214,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3298,(R (R (R Z7522 u30 30) u92 92) u94 94),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z5058 u78 78),Z1025,Z1025⟩,⟨Z1972,Z5505,Z1972,Z1972⟩,⟨Z2731,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R (R Z1225 u8 8) u23 23) 24),(R Z5159 u78 78),(R u24 (R (R Z1225 u8 8) u23 23) 24),(R u24 (R (R Z1225 u8 8) u23 23) 24)⟩,⟨(R u72 Z2095 72),Z5749,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2852,(R Z6994 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z4224,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1515 u94 94),Z5270,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2334 45),Z5862,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z822 76),Z4535,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1784,Z5386,Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z6280 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3326,(R (R (R Z7604 u30 30) u64 64) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5079 u78 78),Z1076,Z1076⟩,⟨Z1993,Z5613,Z1993,Z1993⟩,⟨Z2771,(R (R Z6722 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1305,(R Z5179 u78 78),Z1305,Z1305⟩,⟨(R Z2202 u108 108),Z5769,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z2889 u88 88),(R Z7065 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z499 76),Z4264,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u87 Z1607 87),Z5293,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5994 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3186,(R Z7388 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z908,Z4568,Z908,Z908⟩,⟨Z1852,Z5413,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6332,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3388,(R (R (R Z7739 u30 30) u92 92) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z5098 u78 78),Z1114,Z1114⟩,⟨Z2048,Z5645,Z2048,Z2048⟩,⟨Z2787,(R Z6796 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4150 u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1342,Z5203,Z1342,Z1342⟩,⟨(R u107 Z2235 107),Z5792,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2972 u60 60),(R (R Z7218 u30 30) u94 94),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 Z633 45),Z4328,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5319,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R Z2482 u108 108),Z6102,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3236 u64 64),(R Z7447 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4624,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1882,Z5459,Z1882,Z1882⟩,⟨(R u124 Z2659 124),Z6428,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3491,(R (R Z7774 u30 30) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,(R (R (R Z7796 u30 30) u64 64) u94 94),(R u1 Z12 1)⟩,⟨(R u24 Z1000 24),Z4696,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1953,Z5486,Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R (R Z6578 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3793,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5146 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2083,Z5730,Z2083,Z2083⟩,⟨Z2830,(R Z6917 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z386 72),Z4192,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1481,Z5245,Z1481,Z1481⟩,⟨(R u109 Z2322 109),Z5831,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R (R Z3099 u108 108) u123 123) 124),(R (R Z7310 u16 16) u92 92),(R u124 (R (R Z3099 u108 108) u123 123) 124),(R u124 (R (R Z3099 u108 108) u123 123) 124)⟩⟩,⟨⟨Z764,Z4451,Z764,Z764⟩,⟨Z1769,Z5369,Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R Z6236 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3304,(R (R Z7533 u30 30) u94 94),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R Z1038 u88 88),(R Z5064 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1980,Z5600,Z1980,Z1980⟩,⟨Z2749,Z6660,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1275 u27 27),(R Z5164 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5755,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7003 u30 30) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4233,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,Z5275,Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z5871,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4540,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5393,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z6294,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R (R Z7702 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1083 87),(R Z5083 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2006,Z5620,Z2006,Z2006⟩,⟨Z2775,(R (R Z6739 u30 30) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z273 u8 8),Z3881,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1311,(R Z5185 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2210 43),Z5774,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2893,Z7079,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z525 43),Z4276,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1611 91),Z5301,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6014,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3201,(R (R Z7394 u16 16) u64 64),Z3201,Z3201⟩⟩,⟨⟨Z926,Z4574,Z926,Z926⟩,⟨Z1859,Z5433,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6362 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3451,(R Z7748 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R Z5117 u78 78),Z1140,Z1140⟩,⟨Z2052,Z5652,Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R (R Z6809 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4158 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5209,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2247 43),Z5802,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R (R Z7258 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),Z4332,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1676 u88 88) u92 92),Z5323,(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u49 Z2490 49),(R (R Z6136 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,(R (R Z7453 u30 30) u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z971 91),Z4636,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1888 u108 108),Z5464,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2663 124),(R (R (R Z6533 u30 30) u92 92) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3498,(R (R Z7778 u30 30) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7831 u64 64),(R u65 Z21 65)⟩,⟨Z1004,Z4708,Z1004,Z1004⟩,⟨Z1962,Z5494,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3800,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5150 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2087,Z5738,Z2087,Z2087⟩,⟨Z2834,(R (R Z6937 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z394 72),Z4203,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1503,Z5260,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z5843,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R Z776 u75 75),Z4514,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1773,Z5374,Z1773,Z1773⟩,⟨(R u113 Z2521 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3309 124),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R Z5068 u78 78),Z1042,Z1042⟩,⟨Z1985,Z5604,Z1985,Z1985⟩,⟨Z2756,Z6680,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 Z1284 91),(R Z5168 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2175,Z5760,Z2175,Z2175⟩,⟨Z2871,(R (R Z7007 u30 30) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z477,Z4238,Z477,Z477⟩,⟨Z1588,Z5283,Z1588,Z1588⟩,⟨(R u109 Z2358 109),(R Z5966 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3153,(R (R Z7376 u16 16) u64 64),Z3153,Z3153⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4551,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z5402,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R Z6310 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,Z7724,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1096 24),(R Z5089 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2020,Z5631,Z2020,Z2020⟩,⟨Z2779,(R Z6774 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1321,(R Z5192 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2217 43),Z5779,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z4294,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5306,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R Z2457 u16 16),(R Z6040 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3208 u94 94),Z7405,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z932,Z4584,Z932,Z932⟩,⟨Z1866,Z5438,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6380,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3456,(R (R Z7758 u64 64) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3756,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5121 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨Z2815,(R (R Z6848 u30 30) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z333 72),(R Z4168 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u91 Z1397 91),Z5216,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 Z2309 45),Z5810,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2984 124),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4356,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5343,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6168 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3263 u123 123),(R (R Z7457 u30 30) u94 94),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u91 Z982 91),Z4668,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1913,Z5468,Z1913,Z1913⟩,⟨Z2667,(R Z6540 u92 92),Z2667,Z2667⟩,⟨Z3506,(R (R Z7782 u30 30) u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3583,(R Z7841 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),Z4729,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1967,Z5499,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨(R u24 Z1219 24),(R Z5155 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u72 Z2091 72),Z5743,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R u24 Z2844 24),Z6943,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4212,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z5855,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3115 45),(R (R Z7356 u16 16) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u72 Z811 72),Z4528,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1779,Z5378,Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z6262 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R (R Z7600 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1068 u23 23),(R Z5073 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1989,Z5609,Z1989,Z1989⟩,⟨Z2764,(R Z6698 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u91 Z1292 91),(R Z5174 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2180,Z5764,Z2180,Z2180⟩,⟨Z2878,(R Z7033 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z483 u12 12),Z4250,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5288,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R Z2381 u78 78),Z5980,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7383 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z904,Z4558,Z904,Z904⟩,⟨Z1841,Z5407,Z1841,Z1841⟩,⟨(R u113 Z2557 113),Z6318,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3378,(R (R (R Z7735 u30 30) u92 92) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R Z5094 u78 78),Z1105,Z1105⟩,⟨Z2043,Z5639,Z2043,Z2043⟩,⟨Z2783,Z6786,Z2783,Z2783⟩⟩,⟨⟨(R Z298 u78 78),(R Z4130 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1328 u30 30),Z5198,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2223 43),Z5785,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2952,Z7155,Z2952,Z2952⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨Z1625,Z5314,Z1625,Z1625⟩,⟨Z2475,(R (R Z6066 u30 30) u94 94),Z2475,Z2475⟩,⟨Z3229,(R (R Z7414 u30 30) u94 94),Z3229,Z3229⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4596,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1873,Z5454,Z1873,Z1873⟩,⟨(R Z2650 u60 60),(R Z6400 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3465,(R (R Z7769 u30 30) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3761,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u87 Z1187 87),(R Z5126 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2072 u8 8),Z5716,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2819,(R (R Z6852 u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z340 87),(R Z4174 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),Z5221,(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2313 109),Z5819,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2988 124),(R Z7293 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z696 u30 30),Z4368,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1742,Z5350,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3294,Z7468,Z3294,Z3294⟩⟩,⟨⟨Z992,Z4675,Z992,Z992⟩,⟨(R u109 Z1930 109),Z5473,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2671 124),(R Z6552 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3522,(R (R (R Z7786 u30 30) u64 64) u94 94),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R (R Z7792 u30 30) u94 94),(R u1 Z4 1)⟩,⟨Z997,Z4693,Z997,Z997⟩,⟨Z1946,Z5480,Z1946,Z1946⟩,⟨Z2681,(R (R Z6572 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z176 76),Z3769,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1192 87),(R Z5142 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2080,Z5724,Z2080,Z2080⟩,⟨Z2827,(R (R Z6892 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z381 72),(R Z4188 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5241,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u109 Z2319 109),Z5827,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3011 43),(R Z7302 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4448,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z5366,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6216,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3301 124),(R Z7525 u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R Z5060 u78 78),Z1031,Z1031⟩,⟨Z1975,Z5508,Z1975,Z1975⟩,⟨Z2734,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z211 1),Z3825,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 (R (R Z1226 u8 8) u23 23) 24),(R Z5160 u78 78),(R u24 (R (R Z1226 u8 8) u23 23) 24),(R u24 (R (R Z1226 u8 8) u23 23) 24)⟩,⟨Z2096,Z5752,Z2096,Z2096⟩,⟨(R u24 Z2853 24),(R Z6995 u92 92),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4228,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1516 u94 94),Z5271,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2335 45),Z5864,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u72 Z823 72),Z4536,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u43 Z1789 43),Z5389,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R Z6284 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R (R (R Z7688 u30 30) u92 92) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z5080 u78 78),Z1077,Z1077⟩,⟨Z1994,Z5615,Z1994,Z1994⟩,⟨Z2772,Z6724,Z2772,Z2772⟩⟩,⟨⟨(R Z270 u8 8),Z3878,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R Z5181 u78 78),Z1307,Z1307⟩,⟨(R Z2203 u108 108),Z5770,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2890 u88 88),Z7068,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u76 Z500 76),Z4270,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1608,Z5294,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5996 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,(R Z7389 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z920,Z4570,Z920,Z920⟩,⟨Z1853,Z5414,Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6338,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3413,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,(R Z5100 u78 78),Z1127,Z1127⟩,⟨Z2049,Z5646,Z2049,Z2049⟩,⟨Z2795,(R (R Z6797 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4152 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1343,Z5204,Z1343,Z1343⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),Z5796,(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,⟨(R u124 Z2973 124),(R (R Z7239 u30 30) u94 94),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4329,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5320,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R Z2483 u108 108),(R Z6108 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3237,(R Z7448 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z968 87),Z4626,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1884 u108 108),Z5460,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2660,Z6432,Z2660,Z2660⟩,⟨Z3493,(R (R (R Z7775 u30 30) u64 64) u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,Z7797,(R u1 Z18 1)⟩,⟨(R u24 Z1001 24),Z4704,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1955,Z5487,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R (R Z6580 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3794,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5147 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u72 Z2084 72),Z5731,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u87 Z2831 87),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z388 72),Z4194,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1489 u30 30),Z5246,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),Z5834,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨(R Z772 u75 75),Z4452,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1770,Z5371,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R Z6240 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3306,(R (R Z7534 u30 30) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1039 u92 92),(R Z5065 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1981,Z5601,Z1981,Z1981⟩,⟨Z2750,(R Z6672 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u27 27),(R Z5165 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5756,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R (R Z7004 u30 30) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u75 75),Z4234,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1575,Z5276,Z1575,Z1575⟩,⟨(R u45 Z2339 45),(R Z5890 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3147 109),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4548,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5396,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6296,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,(R (R Z7703 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5084 u78 78),Z1088,Z1088⟩,⟨Z2012,Z5624,Z2012,Z2012⟩,⟨Z2776,Z6745,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z276 72),Z3882,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1315,(R Z5186 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2212 43),Z5775,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R (R Z7086 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4284,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1612 87),Z5302,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6016,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3205,(R (R Z7396 u16 16) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z927,Z4575,Z927,Z927⟩,⟨Z1861,Z5434,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R Z6364 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3452,(R Z7750 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3735,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5118 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R (R (R Z6839 u30 30) u92 92) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R Z4160 u78 78),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5211,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2299 45),Z5803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,(R (R Z7259 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z663 109),Z4340,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z5325,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2491 49),Z6148,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3258 u123 123),(R (R Z7454 u30 30) u94 94),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z4648,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R Z1889 u108 108),Z5465,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2664,(R (R (R Z6534 u30 30) u92 92) u94 94),Z2664,Z2664⟩,⟨Z3500,(R (R Z7779 u30 30) u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R Z7836 u64 64),(R u65 Z22 65)⟩,⟨Z1005,Z4716,Z1005,Z1005⟩,⟨Z1964,Z5495,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3810,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u24 Z1212 24),(R Z5151 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u72 Z2088 72),Z5739,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2840,Z6939,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z397 72),Z4204,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1504,Z5262,Z1504,Z1504⟩,⟨(R u109 Z2327 109),Z5846,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R (R (R Z7344 u16 16) u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z4516,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1774,Z5375,Z1774,Z1774⟩,⟨Z2522,(R (R Z6256 u16 16) u92 92),Z2522,Z2522⟩,⟨Z3314,(R (R (R Z7588 u30 30) u92 92) u94 94),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1063 u23 23),(R Z5069 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1986,Z5606,Z1986,Z1986⟩,⟨Z2757,Z6684,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R Z5170 u78 78),Z1286,Z1286⟩,⟨Z2176,Z5761,Z2176,Z2176⟩,⟨Z2872,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z478,Z4240,Z478,Z478⟩,⟨(R u91 Z1599 91),Z5284,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2360 109),Z5972,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,(R Z7377 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4552,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z5403,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z6312 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,Z7727,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3686,Z87,Z87⟩,⟨(R u24 Z1098 24),(R Z5091 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2021,Z5633,Z2021,Z2021⟩,⟨Z2780,(R (R Z6778 u16 16) u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z286 72),(R Z4122 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1322,Z5193,Z1322,Z1322⟩,⟨(R u43 Z2218 43),Z5781,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z4296,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5308,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6044,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3209 u94 94),Z7406,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z933,Z4586,Z933,Z933⟩,⟨Z1867,Z5439,Z1867,Z1867⟩,⟨(R Z2626 u123 123),Z6384,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3458,(R Z7759 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3758,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5122 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2061,Z5712,Z2061,Z2061⟩,⟨Z2816,(R (R Z6849 u30 30) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R Z4170 u78 78),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5217,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 Z2310 45),Z5813,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2985 124),Z7283,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4362,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5346,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6174,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3291 124),(R (R Z7458 u30 30) u94 94),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R u109 Z1918 109),Z5469,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2668 124),(R Z6546 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3517,(R (R Z7783 u30 30) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,(R Z7847 u64 64),(R u65 Z27 65)⟩,⟨Z1009,Z4731,Z1009,Z1009⟩,⟨Z1968,Z5501,Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R (R Z6596 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),(R Z5156 u78 78),(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,⟨Z2092,Z5745,Z2092,Z2092⟩,⟨Z2846,(R (R Z6950 u30 30) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4214,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3117 45),(R (R Z7357 u16 16) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u72 Z812 72),Z4530,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1780,Z5380,Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z6264 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R (R Z7601 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1070 87),(R Z5075 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1990,Z5610,Z1990,Z1990⟩,⟨Z2768,(R Z6708 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z256,Z3873,Z256,Z256⟩,⟨(R u91 Z1293 91),(R Z5176 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2198,Z5766,Z2198,Z2198⟩,⟨Z2880,(R Z7035 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z488 76),Z4252,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u91 Z1604 91),Z5290,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨Z2382,Z5986,Z2382,Z2382⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7384 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z905,Z4560,Z905,Z905⟩,⟨Z1849,Z5408,Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6320,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3380,(R (R (R Z7736 u30 30) u92 92) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R Z5095 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2044,Z5641,Z2044,Z2044⟩,⟨Z2784,Z6788,Z2784,Z2784⟩⟩,⟨⟨Z300,(R Z4132 u78 78),Z300,Z300⟩,⟨(R Z1330 u30 30),Z5200,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2224 43),Z5788,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,Z7164,Z2963,Z2963⟩⟩,⟨⟨(R u45 Z622 45),Z4318,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u24 Z1630 24),Z5316,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2476,(R (R Z6068 u30 30) u94 94),Z2476,Z2476⟩,⟨(R Z3232 u64 64),(R (R Z7435 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4604,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1875,Z5455,Z1875,Z1875⟩,⟨Z2651,(R (R Z6414 u30 30) u94 94),Z2651,Z2651⟩,⟨Z3467,(R (R Z7770 u30 30) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3762,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u87 Z1188 87),(R Z5138 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2074 u8 8),Z5719,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u87 Z2820 87),(R (R Z6853 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4175 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z5236,(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨(R u109 Z2314 109),Z5821,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R Z7294 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4425,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1745,Z5351,Z1745,Z1745⟩,⟨(R u113 Z2509 113),(R (R Z6200 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u124 Z3295 124),Z7471,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z993,Z4676,Z993,Z993⟩,⟨(R u109 Z1931 109),Z5475,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2672 124),(R Z6554 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3524,(R (R Z7787 u30 30) u94 94),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R (R (R Z7793 u30 30) u64 64) u94 94),(R u1 Z8 1)⟩,⟨Z998,Z4694,Z998,Z998⟩,⟨Z1947,Z5482,Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R (R Z6574 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z177,Z3773,Z177,Z177⟩,⟨(R u87 Z1193 87),(R Z5143 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2081,Z5726,Z2081,Z2081⟩,⟨(R u87 Z2828 87),Z6898,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u72 Z383 72),Z4189,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1466,Z5242,Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z5828,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3016 43),(R Z7304 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4449,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,Z5367,Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3302 124),(R Z7526 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5062 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1976,Z5598,Z1976,Z1976⟩,⟨Z2747,Z6608,Z2747,Z2747⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5161 u78 78),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5753,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2856 24),(R Z6997 u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4230,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1517 u94 94),Z5272,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),Z5865,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3141 109),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4537,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),Z5391,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2531 49),(R Z6288 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R (R Z7697 u30 30) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R Z5081 u78 78),Z1078,Z1078⟩,⟨Z1995,Z5616,Z1995,Z1995⟩,⟨Z2773,Z6733,Z2773,Z2773⟩⟩,⟨⟨(R Z271 u8 8),Z3879,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1309,(R Z5182 u78 78),Z1309,Z1309⟩,⟨(R Z2204 u108 108),Z5772,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2891 u88 88),Z7075,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u76 Z501 76),Z4272,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5298,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6008,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3195,(R (R Z7391 u16 16) u64 64),Z3195,Z3195⟩⟩,⟨⟨Z921,Z4572,Z921,Z921⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6344,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,(R Z7742 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5101 u78 78),Z1128,Z1128⟩,⟨Z2050,Z5648,Z2050,Z2050⟩,⟨Z2801,Z6801,Z2801,Z2801⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4154 u78 78),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1353,Z5206,Z1353,Z1353⟩,⟨(R u43 Z2243 43),Z5797,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2975 124),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4330,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5321,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R Z2484 u108 108),Z6112,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3239,(R Z7450 u92 92),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z969 87),Z4628,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1885 u108 108),Z5462,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2661,Z6444,Z2661,Z2661⟩,⟨Z3495,(R (R Z7776 u30 30) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7822 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1002 24),Z4705,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1956,Z5488,Z1956,Z1956⟩,⟨(R u49 Z2700 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3795,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5148 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u72 Z2085 72),Z5732,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u87 Z2832 87),(R Z6926 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u72 Z390 72),Z4196,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1490 u30 30),Z5258,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2324 109),Z5837,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R Z7315 u16 16),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R Z773 u75 75),Z4456,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1771,Z5372,Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z6244 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3307 124),(R (R Z7535 u30 30) u94 94),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5066 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1982,Z5602,Z1982,Z1982⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1281 91),(R Z5166 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5757,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,(R (R Z7005 u30 30) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z459,Z4235,Z459,Z459⟩,⟨Z1576,Z5279,Z1576,Z1576⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3150 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4549,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5398,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z6300,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,(R (R (R Z7704 u30 30) u64 64) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1093,(R Z5086 u78 78),Z1093,Z1093⟩,⟨Z2017,Z5626,Z2017,Z2017⟩,⟨Z2777,(R Z6764 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z277 72),Z3883,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1316,(R Z5188 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2213 43),Z5777,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2908 49),Z7088,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z602 76),Z4288,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u87 Z1613 87),Z5303,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,Z6024,Z2435,Z2435⟩,⟨(R Z3206 u94 94),(R Z7401 u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z930,Z4576,Z930,Z930⟩,⟨Z1862,Z5435,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3454,(R Z7755 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5119 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2055,Z5709,Z2055,Z2055⟩,⟨(R Z2811 u23 23),(R Z6843 u92 92),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4164 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1358 u94 94),Z5212,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2300 45),Z5806,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,(R (R Z7261 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z664 109),Z4344,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5326,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6152,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3260 u123 123),(R (R Z7455 u30 30) u94 94),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z4652,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1890,Z5466,Z1890,Z1890⟩,⟨(R u124 Z2665 124),(R (R (R Z6536 u30 30) u92 92) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3501,(R (R Z7780 u30 30) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,Z7837,(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),Z4718,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1965,Z5497,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z6590 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3811,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 Z1214 24),(R Z5152 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2089,Z5741,Z2089,Z2089⟩,⟨Z2841,Z6940,Z2841,Z2841⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4209,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1506,Z5263,Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z5849,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z809 76),Z4520,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1775,Z5376,Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R (R Z7598 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1064 u23 23),(R Z5071 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1987,Z5607,Z1987,Z1987⟩,⟨Z2762,Z6690,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R Z5171 u78 78),Z1287,Z1287⟩,⟨Z2177,Z5762,Z2177,Z2177⟩,⟨Z2874,(R Z7021 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z479,Z4246,Z479,Z479⟩,⟨(R u87 Z1600 87),Z5286,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2361 109),Z5974,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3179 u64 64),(R Z7379 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z883,Z4554,Z883,Z883⟩,⟨Z1837,Z5404,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z6314 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,(R (R (R Z7733 u30 30) u92 92) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨(R u24 Z1099 24),(R Z5092 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2029,Z5637,Z2029,Z2029⟩,⟨Z2781,Z6779,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z289 72),(R Z4126 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1323,Z5195,Z1323,Z1323⟩,⟨(R u43 Z2221 43),Z5782,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2942 u123 123),(R (R Z7141 u30 30) u94 94),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z4300,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R u91 Z1617 91),Z5309,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6048,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3210 u94 94),(R Z7410 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z934,Z4588,Z934,Z934⟩,⟨Z1869,Z5441,Z1869,Z1869⟩,⟨Z2628,Z6388,Z2628,Z2628⟩,⟨Z3460,(R Z7760 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3759,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1185 87),(R Z5123 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2063,Z5713,Z2063,Z2063⟩,⟨(R u87 Z2817 87),(R (R Z6850 u30 30) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4172 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5218,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R u45 Z2311 45),Z5816,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z2986 124),Z7284,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4364,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5347,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3292,(R (R Z7459 u30 30) u94 94),Z3292,Z3292⟩⟩,⟨⟨(R u24 Z990 24),Z4673,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1924 109),Z5471,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2669 124),(R Z6548 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3519,(R (R Z7784 u30 30) u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨Z1969,Z5502,Z1969,Z1969⟩,⟨(R u113 Z2725 113),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3818,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R Z5157 u78 78),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨(R u72 Z2093 72),Z5746,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u24 Z2847 24),(R (R Z6962 u30 30) u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4216,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z1513 u94 94),Z5268,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),Z5858,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3121 45),(R (R Z7358 u16 16) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z4532,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1781,Z5381,Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R Z6270 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3324,(R (R Z7602 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),(R Z5077 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1991,Z5611,Z1991,Z1991⟩,⟨Z2769,Z6713,Z2769,Z2769⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u91 Z1296 91),(R Z5177 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2200,Z5767,Z2200,Z2200⟩,⟨Z2883,(R Z7053 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z489 76),Z4254,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u91 Z1605 91),Z5291,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5990 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7385 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z906,Z4564,Z906,Z906⟩,⟨Z1850,Z5410,Z1850,Z1850⟩,⟨Z2574,Z6328,Z2574,Z2574⟩,⟨Z3382,(R (R (R Z7737 u30 30) u92 92) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z113,Z3708,Z113,Z113⟩,⟨(R u24 Z1108 24),(R Z5096 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2046,Z5642,Z2046,Z2046⟩,⟨Z2785,Z6790,Z2785,Z2785⟩⟩,⟨⟨Z315,(R Z4146 u78 78),Z315,Z315⟩,⟨(R Z1332 u30 30),Z5201,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2225 43),Z5789,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2965,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z628 45),Z4320,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5317,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2477,Z6084,Z2477,Z2477⟩,⟨(R Z3234 u64 64),(R (R (R Z7444 u30 30) u92 92) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4616,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,Z5456,Z1876,Z1876⟩,⟨(R Z2653 u60 60),(R (R Z6416 u30 30) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3488,(R (R Z7771 u30 30) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3763,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1189 87),(R Z5139 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2076,Z5720,Z2076,Z2076⟩,⟨Z2821,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z345 87),(R Z4176 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1424,Z5237,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z5823,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R (R Z7297 u16 16) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z724,Z4427,Z724,Z724⟩,⟨Z1746,Z5363,Z1746,Z1746⟩,⟨(R u113 Z2510 113),Z6202,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3296 124),Z7476,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4680,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1936 109),Z5476,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2673,(R Z6558 u92 92),Z2673,Z2673⟩,⟨Z3525,(R (R Z7788 u30 30) u94 94),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R (R (R Z7795 u30 30) u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z999,Z4695,Z999,Z999⟩,⟨Z1950,Z5483,Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R (R Z6576 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3774,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u87 Z1194 87),(R Z5144 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u72 Z2082 72),Z5728,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u87 Z2829 87),(R (R Z6908 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u72 Z384 72),Z4191,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1477,Z5243,Z1477,Z1477⟩,⟨(R u109 Z2321 109),Z5830,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3089 124),(R (R Z7306 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z750,Z4450,Z750,Z750⟩,⟨Z1768,Z5368,Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6220,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3303 124),(R (R Z7532 u30 30) u94 94),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5063 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1979,Z5599,Z1979,Z1979⟩,⟨Z2748,Z6640,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z5163 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2859 24),(R (R Z7002 u30 30) u94 94),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,Z5273,Z1518,Z1518⟩,⟨(R u45 Z2337 45),Z5868,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4539,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z5392,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3340,(R (R Z7701 u30 30) u94 94),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1082 87),(R Z5082 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1996,Z5619,Z1996,Z1996⟩,⟨Z2774,Z6734,Z2774,Z2774⟩⟩,⟨⟨Z272,Z3880,Z272,Z272⟩,⟨Z1310,(R Z5183 u78 78),Z1310,Z1310⟩,⟨(R Z2205 u108 108),Z5773,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2892 u88 88),Z7076,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z510 u78 78),Z4274,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1610 91),Z5299,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6010,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3198,(R Z7392 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z924,Z4573,Z924,Z924⟩,⟨Z1858,Z5432,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6346 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3418,(R (R Z7747 u64 64) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R Z5116 u78 78),Z1131,Z1131⟩,⟨Z2051,Z5649,Z2051,Z2051⟩,⟨Z2804,(R Z6805 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R Z4156 u78 78),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5207,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2244 43),Z5798,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2976 124),(R (R Z7257 u30 30) u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4331,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5322,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R Z2486 u108 108),(R (R Z6134 u30 30) u94 94),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3241,(R (R Z7452 u64 64) u92 92),Z3241,Z3241⟩⟩,⟨⟨(R u91 Z970 91),Z4632,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1887 u108 108),Z5463,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2662 124),(R (R Z6498 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3496,(R (R Z7777 u30 30) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7829 u64 64),(R u65 Z20 65)⟩,⟨Z1003,Z4707,Z1003,Z1003⟩,⟨Z1959,Z5492,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z6584 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3799,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5149 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2086,Z5736,Z2086,Z2086⟩,⟨(R u87 Z2833 87),Z6932,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u72 Z392 72),Z4201,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1491 u30 30),Z5259,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2325 109),Z5839,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z7322 u16 16) u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R Z775 u75 75),Z4468,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1772,Z5373,Z1772,Z1772⟩,⟨(R u113 Z2519 113),(R (R Z6253 u16 16) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3308 124),(R (R Z7536 u30 30) u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5067 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1983,Z5603,Z1983,Z1983⟩,⟨Z2755,Z6678,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z231 65),Z3845,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u91 Z1283 91),(R Z5167 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2155,Z5759,Z2155,Z2155⟩,⟨Z2869,(R (R Z7006 u30 30) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z466,Z4236,Z466,Z466⟩,⟨Z1582,Z5280,Z1582,Z1582⟩,⟨(R u109 Z2357 109),Z5964,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3151 109),(R Z7371 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4550,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5399,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z6309 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R Z5087 u78 78),Z1095,Z1095⟩,⟨Z2018,Z5627,Z2018,Z2018⟩,⟨Z2778,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1317,(R Z5189 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2214 43),Z5778,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4292,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1614,Z5305,Z1614,Z1614⟩,⟨(R Z2456 u64 64),Z6032,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3207 u94 94),(R (R Z7402 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z931,Z4582,Z931,Z931⟩,⟨Z1863,Z5437,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R (R Z6368 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3455,(R Z7757 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3741,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1144 u88 88),(R Z5120 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2057,Z5710,Z2057,Z2057⟩,⟨(R Z2812 u23 23),(R (R Z6847 u64 64) u92 92),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R Z4166 u78 78),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5214,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2301 45),Z5807,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2983 124),(R (R Z7263 u30 30) u94 94),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4350,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5342,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),Z6156,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3262 u123 123),(R (R Z7456 u30 30) u94 94),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u87 Z981 87),Z4656,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1892 45),Z5467,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R Z6538 u92 92),Z2666,Z2666⟩,⟨Z3505,(R (R (R Z7781 u30 30) u64 64) u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z7839 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),Z4720,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1966,Z5498,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R (R Z6592 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3813,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1216 24),(R Z5153 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u72 Z2090 72),Z5742,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2843,Z6941,Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4211,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1507,Z5264,Z1507,Z1507⟩,⟨Z2329,Z5853,Z2329,Z2329⟩,⟨(R u45 Z3113 45),(R (R Z7355 u16 16) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z810 76),Z4524,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1778,Z5377,Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R (R Z7599 u30 30) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1065 u23 23),(R Z5072 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1988,Z5608,Z1988,Z1988⟩,⟨Z2763,Z6696,Z2763,Z2763⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1290,(R Z5173 u78 78),Z1290,Z1290⟩,⟨Z2178,Z5763,Z2178,Z2178⟩,⟨Z2877,(R Z7026 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z480 u12 12),Z4248,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1602,Z5287,Z1602,Z1602⟩,⟨(R u109 Z2363 109),Z5976,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7382 u16 16) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z894,Z4556,Z894,Z894⟩,⟨Z1840,Z5406,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R (R Z6316 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,(R (R (R Z7734 u30 30) u92 92) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R Z5093 u78 78),Z1102,Z1102⟩,⟨Z2032,Z5638,Z2032,Z2032⟩,⟨Z2782,(R (R Z6784 u30 30) u94 94),Z2782,Z2782⟩⟩,⟨⟨Z292,(R Z4128 u78 78),Z292,Z292⟩,⟨Z1327,Z5197,Z1327,Z1327⟩,⟨(R u43 Z2222 43),Z5784,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4308,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u87 Z1618 87),Z5312,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6052,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R Z7413 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z936,Z4592,Z936,Z936⟩,⟨Z1870,Z5442,Z1870,Z1870⟩,⟨Z2647,Z6390,Z2647,Z2647⟩,⟨Z3462,(R Z7763 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3760,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u87 Z1186 87),(R Z5125 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2066,Z5715,Z2066,Z2066⟩,⟨Z2818,(R (R Z6851 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R Z4173 u78 78),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5220,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨(R u45 Z2312 45),Z5818,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2987 124),Z7287,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4366,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,Z5348,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z6194 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3293,(R (R (R Z7460 u30 30) u64 64) u94 94),Z3293,Z3293⟩⟩,⟨⟨Z991,Z4674,Z991,Z991⟩,⟨(R u109 Z1925 109),Z5472,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,(R Z6550 u92 92),Z2670,Z2670⟩,⟨Z3521,(R (R Z7785 u30 30) u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,(R Z5057 u78 78),Z1019,Z1019⟩,⟨Z1970,Z5504,Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3821,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),(R Z5158 u78 78),(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,⟨(R u72 Z2094 72),Z5748,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u24 Z2850 24),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z406,Z4220,Z406,Z406⟩,⟨(R Z1514 u94 94),Z5269,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2333 45),Z5859,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z4533,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1782,Z5382,Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R Z6272 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R (R Z7603 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1072 87),(R Z5078 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1992,Z5612,Z1992,Z1992⟩,⟨Z2770,Z6716,Z2770,Z2770⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1299,(R Z5178 u78 78),Z1299,Z1299⟩,⟨Z2201,Z5768,Z2201,Z2201⟩,⟨(R Z2888 u88 88),(R (R (R Z7059 u16 16) u30 30) u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z495,Z4256,Z495,Z495⟩,⟨(R u87 Z1606 87),Z5292,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5992 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3185,(R (R Z7387 u16 16) u64 64),Z3185,Z3185⟩⟩,⟨⟨Z907,Z4566,Z907,Z907⟩,⟨Z1851,Z5411,Z1851,Z1851⟩,⟨Z2575,Z6330,Z2575,Z2575⟩,⟨Z3384,(R (R (R Z7738 u30 30) u92 92) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R Z5097 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2047,Z5643,Z2047,Z2047⟩,⟨Z2786,(R Z6792 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z318,(R Z4148 u78 78),Z318,Z318⟩,⟨Z1341,Z5202,Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5791,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u60 60),(R (R Z7193 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 Z631 45),Z4326,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1661,Z5318,Z1661,Z1661⟩,⟨Z2481,Z6092,Z2481,Z2481⟩,⟨(R Z3235 u64 64),(R Z7445 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),Z4620,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1879,Z5458,Z1879,Z1879⟩,⟨(R Z2654 u60 60),Z6424,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3489,(R (R Z7772 u30 30) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3764,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1190 87),(R Z5140 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,Z5721,Z2078,Z2078⟩,⟨(R u87 Z2822 87),Z6886,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4182 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5238,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 Z2316 109),Z5824,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z746 u16 16),Z4428,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,Z5364,Z1748,Z1748⟩,⟨(R u113 Z2511 113),Z6206,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3297 124),(R Z7478 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4690,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1939,Z5477,Z1939,Z1939⟩,⟨(R u124 Z2674 124),(R (R Z6568 u64 64) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3545,(R (R (R Z7790 u30 30) u64 64) u94 94),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42498 ok42498)
