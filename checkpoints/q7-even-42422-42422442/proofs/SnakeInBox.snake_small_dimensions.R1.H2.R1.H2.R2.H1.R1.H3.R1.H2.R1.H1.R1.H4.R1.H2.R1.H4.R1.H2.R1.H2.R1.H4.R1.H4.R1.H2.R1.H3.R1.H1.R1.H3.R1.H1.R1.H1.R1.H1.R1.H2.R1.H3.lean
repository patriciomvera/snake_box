import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138555109113976) (lf 57349) (lf 57349)) (lf 12819243179) (lf 2056413) (lf 3252619)) (node (node (lf 7453250302387237781643) (lf 127553281785876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702859460787) (lf 15638257831) (lf 3391821)) (node (node (lf 253975) (lf 12617924658) (lf 253975) (lf 253975)) (lf 140200551866527) (lf 13503584177088541573222) (lf 3383707)) (node (lf 57728185999399) (lf 12322920488879339946054) (lf 16712130803) (lf 2031736))) (node (node (node (lf 2483134469) (lf 1044923083607834632) (lf 2483134469) (lf 2483134469)) (lf 855780697633505422) (lf 778319) (lf 3375385)) (node (node (lf 43432789811215) (lf 15570567272) (lf 43432789811215) (lf 43432789811215)) (lf 8120639529) (lf 136904835915945) (lf 3391835)) (node (node (lf 12550627475) (lf 129755123646526) (lf 12550627475) (lf 12550627475)) (lf 869299194305052832) (lf 62129856913457) (lf 136349106503696)) (node (lf 101716168335497) (lf 16175079629) (lf 136905641107641) (lf 136352327729216))) (node (node (node (lf 2617368583) (lf 81373255860236) (lf 2617368583) (lf 2617368583)) (lf 16174817457) (lf 876647) (lf 3162407)) (node (node (lf 1224988445433233416) (lf 104464611000356) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 105016045559963) (lf 7449960491) (lf 3211625)) (node (lf 123705863954577) (lf 57729259970569) (lf 13651140118578579005490) (lf 131951999451166)) (node (lf 163834346430474) (lf 186924762103876) (lf 16980598971) (lf 131956428636256))) (node (node (node (lf 900799099506311300) (lf 96766553096206) (lf 900799099506311300) (lf 900799099506311300)) (lf 133053390676114) (lf 15906709733) (lf 3375425)) (node (node (lf 11879587985) (lf 97867943788586) (lf 11879587985) (lf 11879587985)) (lf 16980123837) (lf 13429788193594314358860) (lf 3375481)) (node (lf 161630893957126) (lf 13893214411) (lf 136905641320629) (lf 105565196386356)) (node (lf 11879620749) (lf 1827015) (lf 1139548161054572732) (lf 7084360464600666636328)))) (node (node (node (node (lf 1106053) (lf 14966489108) (lf 1106053) (lf 1106053)) (lf 11879637135) (lf 9224371956932425629850) (lf 3227913)) (node (node (lf 1206973497100812292) (lf 1044925284241702948) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 134702591025317) (lf 15503777959) (lf 3457359)) (node (node (lf 3825393685) (lf 134152364916786) (lf 3825393685) (lf 3825393685)) (lf 35738356228145) (lf 16175194347) (lf 3539327)) (node (lf 57727649128485) (lf 100949364644899552838074382) (lf 17114783975) (lf 109963645616186))) (node (node (node (lf 4630814725) (lf 8560027915313891016712) (lf 4630814725) (lf 4630814725)) (lf 62126769446953) (lf 1827023) (lf 3522841)) (node (node (lf 9731956875) (lf 6494001601647080685604) (lf 9731956875) (lf 9731956875)) (lf 136902151184553) (lf 136904835899561) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 129757942218856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 6778626117) (lf 1657386792527921200) (lf 105562780467216)) (node (lf 128104984289445) (lf 15101141137) (lf 1121531563521802424) (lf 131954818023496))) (node (node (node (lf 10134610055) (lf 90169349013516) (lf 10134610055) (lf 10134610055)) (lf 12953460881) (lf 1925351) (lf 3326247)) (node (node (lf 88520417992841) (lf 134151425392676) (lf 88520417992841) (lf 88520417992841)) (lf 7010609527555859234970) (lf 16846266603) (lf 3178861)) (node (lf 123156108132496) (lf 1477237857281671176) (lf 16577880243) (lf 1376296)) (node (lf 1925291) (lf 778263) (lf 16846315707) (lf 136355548954736))) (node (node (node (lf 1138699) (lf 1098966279941685268) (lf 1138699) (lf 1138699)) (lf 64325255864371) (lf 16443613413) (lf 3522881)) (node (node (lf 10403111059) (lf 127554758180906) (lf 10403111059) (lf 10403111059)) (lf 35738356244511) (lf 139104396091621) (lf 3473785)) (node (lf 11342766215) (lf 42336231399437) (lf 136905641205941) (lf 123157382692916)) (node (lf 15906250893) (lf 2023575) (lf 14093884496544902398014) (lf 136351522422836)))) (node (node (node (node (lf 1204359) (lf 14161412144) (lf 1204359) (lf 1204359)) (lf 12819194023) (lf 761933) (lf 3244301)) (node (node (lf 1207006482650996740) (lf 828759099197292592) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1515577) (lf 66528037642281) (lf 3473749)) (node (node (lf 1261038683465875464) (lf 129754720993336) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 175926222979120) (lf 17114718443) (lf 1179664)) (node (lf 31339370061833) (lf 8781650092016033906830) (lf 1693419988264583272) (lf 131953878499386))) (node (node (node (lf 13221568645) (lf 91268592222216) (lf 13221568645) (lf 13221568645)) (lf 1369155863667154984) (lf 193520556818524) (lf 3473695)) (node (node (lf 10671480967) (lf 93469494558756) (lf 10671480967) (lf 10671480967)) (lf 136351858458792) (lf 9150666052579048063176) (lf 3490145)) (node (lf 88521357615247) (lf 125357748953220) (lf 16175194345) (lf 98966650126366)) (node (lf 101716705222793) (lf 1008919579920498832) (lf 2056315) (lf 123158993305676))) (node (node (node (lf 13356032135) (lf 97865930522636) (lf 13356032135) (lf 13356032135)) (lf 102816485367955) (lf 1876069) (lf 3309867)) (node (node (lf 88520417976457) (lf 96768163708966) (lf 88520417976457) (lf 88520417976457)) (lf 9224227823600260169882) (lf 16040943819) (lf 3162479)) (node (lf 123158188531856) (lf 13490495625) (lf 68727597867123) (lf 113260972589096)) (node (lf 11879669901) (lf 1540295950055555094) (lf 1711436586065756252) (lf 139654620758136))) (node (node (node (lf 9597722763) (lf 93468420816916) (lf 9597722763) (lf 9597722763)) (lf 31339638464533) (lf 16443547813) (lf 3293509)) (node (node (lf 3556941843) (lf 101166881374256) (lf 3556941843) (lf 3556941843)) (lf 12953575611) (lf 139104127590605) (lf 3219847)) (node (lf 1384489) (lf 15906480331) (lf 1135043461982863540) (lf 139650057355316)) (node (lf 15906349197) (lf 16711885001) (lf 1148555360443678942) (lf 113262180548666)))) (node (node (node (node (lf 872488965) (lf 1540191) (lf 872488965) (lf 872488965)) (lf 16040419471) (lf 16980386013) (lf 3211535)) (node (node (lf 13758505101) (lf 12349341752) (lf 13758505101) (lf 13758505101)) (lf 3825639465) (lf 108807751488355205487820840) (lf 3408215)) (node (node (lf 3959644171) (lf 15570796648) (lf 3959644171) (lf 3959644171)) (lf 106115557171361) (lf 9372026984762366017742) (lf 112159850332176)) (node (lf 92919941079177) (lf 16175079631) (lf 1693419988130267192) (lf 109964048269376))) (node (node (node (lf 13221798021) (lf 101164197019656) (lf 13221798021) (lf 13221798021)) (lf 1581233) (lf 15101304993) (lf 3195173)) (node (node (lf 9346855575561) (lf 97867541135396) (lf 9346855575561) (lf 9346855575561)) (lf 34638576115755) (lf 9150666052579047833768) (lf 3195235)) (node (lf 8191210140627843104910) (lf 1646665) (lf 132507057856689) (lf 109961766567966)) (node (lf 8560081976655523119240) (lf 1080987069563076752) (lf 8523833403) (lf 131955220676686))) (node (node (node (lf 79791760605864921497911300) (lf 129751768203276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102266662445202) (lf 7852630117) (lf 3244337)) (node (node (lf 11879456909) (lf 107763280150566) (lf 11879456909) (lf 11879456909)) (lf 139100906021045) (lf 13429788193594314408036) (lf 3457393)) (node (lf 15369314469) (lf 15638012041) (lf 68727597867061) (lf 138549740404776)) (node (lf 15906201765) (lf 2023641) (lf 139104664395965) (lf 113260301500446))) (node (node (node (lf 10403045515) (lf 101165002326036) (lf 10403045515) (lf 10403045515)) (lf 103916265447603) (lf 7449927719) (lf 3424585)) (node (node (lf 12080816274) (lf 129754184122416) (lf 12080816274) (lf 12080816274)) (lf 17114341567) (lf 9298240007368016167116) (lf 3441021)) (node (lf 57727112241189) (lf 15906611405) (lf 2023543) (lf 1671244)) (node (lf 1062952877965000844) (lf 1007691) (lf 9408965512754617893054) (lf 139650862661696))))) (node (node (node (node (node (lf 90117) (lf 14161084424) (lf 90117) (lf 90117)) (lf 11879669903) (lf 1810587) (lf 3350935)) (node (node (lf 1155085) (lf 129752305074196) (lf 1155085) (lf 1155085)) (lf 134702322573461) (lf 16577847527) (lf 3359055)) (node (node (lf 10671546515) (lf 104465550524466) (lf 10671546515) (lf 10671546515)) (lf 17114325151) (lf 13503521126143666995278) (lf 3441023)) (node (lf 57727112241161) (lf 12322848423038629232654) (lf 17114800375) (lf 2064508))) (node (node (node (lf 4630618117) (lf 10738532360) (lf 4630618117) (lf 4630618117)) (lf 1071961176731369638) (lf 1040479) (lf 3408153)) (node (node (lf 9961376916589078724614) (lf 15839002732) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 106115288703145) (lf 136905372803301) (lf 3473755)) (node (node (lf 12550627467) (lf 134153170223166) (lf 12550627467) (lf 12550627467)) (lf 869299194036617376) (lf 62129722695729) (lf 138548129792016)) (node (lf 128105521160359) (lf 15101173905) (lf 136904835801273) (lf 138551351017536))) (node (node (node (lf 9597689991) (lf 10738565132) (lf 9597689991) (lf 9597689991)) (lf 12953460905) (lf 1594336947366314084) (lf 3211559)) (node (node (lf 1225005488064806920) (lf 107763145932836) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 103916399648939) (lf 8255266859) (lf 3228009)) (node (lf 123708011454623) (lf 1477237857281687620) (lf 16577896691) (lf 136350046027806)) (node (lf 1342130966965346314) (lf 186923151294484) (lf 17114816755) (lf 136354475212896))) (node (node (node (lf 7379454313395251101828) (lf 101164599672846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1482805) (lf 16443580645) (lf 3408193)) (node (node (lf 1204243) (lf 101166478721066) (lf 1204243) (lf 1204243)) (lf 16980091061) (lf 16175177963) (lf 3408249)) (node (lf 161635054714919) (lf 13758980235) (lf 139104664576181) (lf 109963242962996)) (node (lf 15906250917) (lf 1826967) (lf 1139548160517701820) (lf 105564391079976)))) (node (node (node (node (lf 1138821) (lf 1826976) (lf 1138821) (lf 1138821)) (lf 16040468647) (lf 794717) (lf 3293449)) (node (node (lf 9887797105876965343236) (lf 11007164452) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 6936804533563976614036) (lf 1908841) (lf 3539279)) (node (node (lf 3825393673) (lf 12617973816) (lf 3825393673) (lf 3825393673)) (lf 175926223028280) (lf 16175194343) (lf 86871082516496)) (node (lf 31338833158153) (lf 16040714439) (lf 1144050661371822310) (lf 112162668904506))) (node (node (node (lf 9463472261) (lf 90169080578056) (lf 9463472261) (lf 9463472261)) (lf 62125695639569) (lf 2089183) (lf 3359007)) (node (node (lf 9731956871) (lf 6789149506826970382372) (lf 9731956871) (lf 9731956871)) (lf 105565532881064) (lf 136905372803273) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 130857453863016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 11953940561512800755716) (lf 132507192107241) (lf 7379562399781945344016)) (node (lf 101716168319113) (lf 16174882961) (lf 9187586568371679461560) (lf 136352864600136))) (node (node (node (lf 11208351879) (lf 91268860657676) (lf 11208351879) (lf 11208351879)) (lf 16174817457) (lf 1990887) (lf 3162411)) (node (node (lf 9731956873) (lf 93469628776486) (lf 9731956873) (lf 9731956873)) (lf 9224227824150620029098) (lf 15906726091) (lf 3244397)) (node (lf 123158188531870) (lf 15638012103) (lf 16846315699) (lf 105564391079976)) (node (lf 12550758539) (lf 974919) (lf 16846250171) (lf 138554572243056))) (node (node (node (lf 1006739467) (lf 10738630676) (lf 1006739467) (lf 1006739467)) (lf 29140480991253) (lf 15906676933) (lf 3547567)) (node (node (lf 12013723795) (lf 129753781469226) (lf 12013723795) (lf 12013723795)) (lf 69823350956091) (lf 16175177957) (lf 3506553)) (node (lf 15503532199) (lf 59928551661581) (lf 139104664461493) (lf 131953475846196)) (node (lf 12684927117) (lf 9076798002143725928598) (lf 14093884496544365527102) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 14966734898) (lf 1204363) (lf 1204363)) (lf 11476983951) (lf 1024093) (lf 3293453)) (node (node (lf 9731940491) (lf 1044931881311469616) (lf 9731940491) (lf 9731940491)) (lf 35737953542185) (lf 62129453998121) (lf 3490133)) (node (node (lf 153935386165256) (lf 134152767569976) (lf 153935386165256) (lf 153935386165256)) (lf 106115691421873) (lf 17114718439) (lf 102264245534736)) (node (lf 57728186064937) (lf 15101190349) (lf 1693419988264583224) (lf 136351925076026))) (node (node (node (lf 10000375941) (lf 8560081958509419560968) (lf 10000375941) (lf 10000375941)) (lf 1369155862660448272) (lf 193520556818524) (lf 3490079)) (node (node (lf 13892837519) (lf 6789194542823244169252) (lf 13892837519) (lf 13892837519)) (lf 136352328261800) (lf 9150666052579048063144) (lf 3514795)) (node (lf 88521357582479) (lf 125358017388676) (lf 132507192074417) (lf 1294366)) (node (lf 128104984289417) (lf 1080977173958426768) (lf 8523849851) (lf 138552156323916))) (node (node (node (lf 2751602697) (lf 101164465455116) (lf 2751602697) (lf 2751602697)) (lf 133603213615283) (lf 7315726437) (lf 3326251)) (node (node (lf 97316510998665) (lf 8560118003799113007142) (lf 97316510998665) (lf 97316510998665)) (lf 106115557187765) (lf 1941613) (lf 3342703)) (node (lf 1315106069458231300) (lf 128106595131529) (lf 8121131123) (lf 123156577386536)) (node (lf 15906250923) (lf 1777875) (lf 1711436586065690716) (lf 139654889193596))) (node (node (node (lf 10403029131) (lf 96766955749396) (lf 10403029131) (lf 10403029131)) (lf 64325255864357) (lf 15369543845) (lf 3342661)) (node (node (lf 434197) (lf 12617908272) (lf 434197) (lf 434197)) (lf 106115691405471) (lf 16980484325) (lf 3375485)) (node (lf 26940786663461) (lf 112713566560397) (lf 1117027414004498612) (lf 1523770)) (node (lf 846773498378748044) (lf 778333) (lf 1148555360443547838) (lf 139650460008506)))) (node (node (node (node (lf 2483101701) (lf 1827004) (lf 2483101701) (lf 2483101701)) (lf 16040583335) (lf 16980353229) (lf 3293455)) (node (node (lf 13758472325) (lf 1540256) (lf 13758472325) (lf 13758472325)) (lf 8120639541) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 10671579283) (lf 15839232108) (lf 10671579283) (lf 10671579283)) (lf 106115557105825) (lf 1974385) (lf 113259361976336)) (node (lf 128104447402149) (lf 15101190289) (lf 136905775554745) (lf 112163071557696))) (node (node (node (lf 7231862348606289805445) (lf 12617580552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450129) (lf 1013431976714764448) (lf 3227941)) (node (node (lf 26939175854093) (lf 8560118002699601379364) (lf 26939175854093) (lf 26939175854093)) (lf 34638576050203) (lf 9150666052578913616040) (lf 3228003)) (node (lf 8191210140627843072142) (lf 57729259987013) (lf 16175177905) (lf 112160789856286)) (node (lf 8560118009301034107016) (lf 1990867) (lf 17114833147) (lf 136353267253326))) (node (node (node (lf 92918464454791) (lf 10738581518) (lf 92918464454791) (lf 92918464454791)) (lf 133053390684339) (lf 7315693637) (lf 3326257)) (node (node (lf 97317584773257) (lf 127554489745446) (lf 97317584773257) (lf 97317584773257)) (lf 16980091067) (lf 13429734148749317144652) (lf 3482023)) (node (lf 12148056197) (lf 128107668906121) (lf 8121131061) (lf 139649252048936)) (node (lf 15906349227) (lf 1777815) (lf 139104127525053) (lf 139648580960286))) (node (node (node (lf 13624270987) (lf 12617678868) (lf 13624270987) (lf 13624270987)) (lf 101716973740197) (lf 16040927463) (lf 3457353)) (node (node (lf 98966046916740) (lf 130853695766576) (lf 98966046916740) (lf 98966046916740)) (lf 140200686117023) (lf 1957999) (lf 3473789)) (node (lf 31339370061863) (lf 14832738445) (lf 8523817079) (lf 1687630)) (node (lf 1062952877562298508) (lf 614427) (lf 3162371) (lf 139651399532616))))) (node (node (node (node (node (lf 90119) (lf 9396019212) (lf 90119) (lf 90119)) (lf 16040468651) (lf 2056395) (lf 3547567)) (node (node (lf 42332338626571) (lf 134150351650836) (lf 42332338626571) (lf 42332338626571)) (lf 134702859493557) (lf 16040911015) (lf 3408207)) (node (node (lf 10671546503) (lf 127555295051826) (lf 10671546503) (lf 10671546503)) (lf 1144019871287689374) (lf 13503584176538450182222) (lf 3473791)) (node (lf 31339370061861) (lf 12322920488879339945998) (lf 16712130791) (lf 2080894))) (node (node (node (lf 2483200005) (lf 6125057697579801018376) (lf 2483200005) (lf 2483200005)) (lf 1071953479747289230) (lf 778271) (lf 3424537)) (node (node (lf 9961593089371192508422) (lf 15973220462) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 136902151184565) (lf 132506789388457) (lf 3490139)) (node (node (lf 1302559) (lf 127556503011396) (lf 1302559) (lf 1302559)) (lf 869298094524989600) (lf 1657386792662171752) (lf 139647641436176)) (node (lf 128104447402121) (lf 16174915729) (lf 1121531563521933528) (lf 139650862661696))) (node (node (node (lf 10134560903) (lf 7231862344203410636812) (lf 10134560903) (lf 10134560903)) (lf 11879653521) (lf 1892581) (lf 3227943)) (node (node (lf 79724190736521) (lf 127554355527716) (lf 79724190736521) (lf 79724190736521)) (lf 103916399648923) (lf 7181262891) (lf 3309929)) (node (lf 123708011454609) (lf 1477220814650114056) (lf 16846332147) (lf 138549069316126)) (node (lf 1532075) (lf 186924762103828) (lf 17114816747) (lf 138553498501216))) (node (node (node (lf 900812294115631238) (lf 12617629710) (lf 900812294115631238) (lf 900812294115631238)) (lf 31339638579237) (lf 15638241477) (lf 3440961)) (node (node (lf 3422724115) (lf 12617859114) (lf 3422724115) (lf 3422724115)) (lf 1135012671898730676) (lf 16980484331) (lf 3424633)) (node (lf 1324114368224616454) (lf 1053955576194228362) (lf 139104933028069) (lf 112162266251316)) (node (lf 12685025421) (lf 2023623) (lf 1139544861982818492) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 14161313828) (lf 1204357) (lf 1204357)) (lf 16040583345) (lf 6510321741) (lf 3178765)) (node (node (lf 1207006482650996746) (lf 11141382182) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 9002857885867424759972) (lf 62129454243881) (lf 3375445)) (node (node (lf 153933104447496) (lf 107764488110136) (lf 153933104447496) (lf 153933104447496)) (lf 175926223028272) (lf 17114734831) (lf 92368640737296)) (node (lf 57728185999397) (lf 16040714383) (lf 2039929) (lf 113262180548666))) (node (node (node (lf 10000343173) (lf 6494001586253917896712) (lf 10000343173) (lf 10000343173)) (lf 62126769446929) (lf 1826975) (lf 3408159)) (node (node (lf 10671497359) (lf 8560036937906308562980) (lf 10671497359) (lf 10671497359)) (lf 1116998273120764072) (lf 136905372803241) (lf 3440993)) (node (node (lf 10551960982613777367054) (lf 130857722298476) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 125358017413317) (lf 16175194349) (lf 9371873810140984098832)) (node (lf 128105521160357) (lf 16175079569) (lf 1121531562716496056) (lf 138551887888456))) (node (node (node (lf 13355835527) (lf 93467883945996) (lf 13355835527) (lf 13355835527)) (lf 16174686353) (lf 1990891) (lf 3195179)) (node (node (lf 10805715087) (lf 6789194543922755797030) (lf 10805715087) (lf 10805715087)) (lf 9224227824150619963546) (lf 15906726059) (lf 3309933)) (node (lf 1008911880453079184) (lf 128106595147913) (lf 9224480056519836713138) (lf 109962437656616)) (node (lf 12550758539) (lf 581655) (lf 2072701) (lf 139654083887216))) (node (node (node (lf 2885787659) (lf 7231862348601457147924) (lf 2885787659) (lf 2885787659)) (lf 64324987412517) (lf 15906676901) (lf 3178821)) (node (node (lf 12013756563) (lf 134151828045866) (lf 12013756563) (lf 12013756563)) (lf 69823350956063) (lf 16980517101) (lf 3539321)) (node (lf 15503515783) (lf 12249124504285601153092) (lf 1135043461982863588) (lf 136351522422836)) (node (lf 15906349221) (lf 15101272265) (lf 14093884494345342271550) (lf 109963645616186)))) (node (node (node (node (lf 80273610948740) (lf 14161477688) (lf 80273610948740) (lf 80273610948740)) (lf 16040419495) (lf 8389369933) (lf 3326221)) (node (node (lf 112709673787531) (lf 11812470832) (lf 112709673787531) (lf 112709673787531)) (lf 4362543157) (lf 66527500509225) (lf 3539285)) (node (node (lf 153935386148872) (lf 12752224318) (lf 153935386148872) (lf 153935386148872)) (lf 106115691421857) (lf 16040911055) (lf 105562780467216)) (node (lf 57727649128457) (lf 13893214353) (lf 13872496543863466164280) (lf 138550948364346))) (node (node (node (lf 11074117765) (lf 96766150443016) (lf 11074117765) (lf 11074117765)) (lf 1369155863667154960) (lf 193520556818524) (lf 3522847)) (node (node (lf 7600770206283894702214) (lf 8560081973902582349860) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1116998273120764072) (lf 8855486620552901755048) (lf 3539297)) (node (lf 105014166282383) (lf 5302198343) (lf 16175194289) (lf 102265185058846)) (node (lf 6789194545579406164104) (lf 1080987069697327248) (lf 8389615675) (lf 139651667968076))) (node (node (node (lf 4899086345) (lf 12617613324) (lf 4899086345) (lf 4899086345)) (lf 133602810945683) (lf 7047258181) (lf 3178801)) (node (node (lf 9731940489) (lf 101166210285606) (lf 9731940489) (lf 9731940489)) (lf 12953559227) (lf 68727060930637) (lf 3375473)) (node (lf 1315106070263537668) (lf 15638143177) (lf 7852679221) (lf 131952670539816)) (node (lf 12684976293) (lf 1827033) (lf 139105067245757) (lf 102265185058846))) (node (node (node (lf 11476770955) (lf 97866467393556) (lf 11476770955) (lf 11476770955)) (lf 64325255864341) (lf 7449944167) (lf 3375433)) (node (node (lf 98966046916740) (lf 107763951239216) (lf 98966046916740) (lf 98966046916740)) (lf 140200686117051) (lf 15906676941) (lf 3391869)) (node (lf 31338833174565) (lf 15906480325) (lf 1135041812513980596) (lf 1572928)) (node (lf 1062952877965000868) (lf 1007709) (lf 1148555359906676926) (lf 123158187999296)))) (node (node (node (node (lf 4630585349) (lf 738678308946083848) (lf 4630585349) (lf 4630585349)) (lf 16040386703) (lf 138553499295948) (lf 3375377)) (node (node (lf 918813498284261508) (lf 12751994942) (lf 918813498284261508) (lf 918813498284261508)) (lf 4362543145) (lf 136905372803303) (lf 3490135)) (node (node (lf 10671579275) (lf 15973449838) (lf 10671579275) (lf 10671579275)) (lf 7121298999747529801888) (lf 62129856946281) (lf 123154966773776)) (node (lf 97318121824393) (lf 16174932113) (lf 136905775456441) (lf 113262583201856))) (node (node (node (lf 1006706695) (lf 6051198665889813790732) (lf 1006706695) (lf 1006706695)) (lf 1974449) (lf 843877) (lf 3309861)) (node (node (lf 26939175854089) (lf 101166076067876) (lf 26939175854089) (lf 26939175854089)) (lf 11585104751532957909018) (lf 7449976939) (lf 3309923)) (node (lf 8191210140077751713934) (lf 40136939708425) (lf 16175145137) (lf 113260301500446)) (node (lf 163831125205002) (lf 1728659) (lf 16980599027) (lf 138552290541646))) (node (node (node (lf 92918464454789) (lf 90169483231246) (lf 92918464454789) (lf 92918464454789)) (lf 133052988022930) (lf 7315693605) (lf 3391803)) (node (node (lf 10805715081) (lf 129753513033766) (lf 10805715081) (lf 10805715081)) (lf 12953559221) (lf 13429788193594314408012) (lf 3359091)) (node (lf 15369412773) (lf 5302231115) (lf 8389566517) (lf 1474612)) (node (lf 15906201741) (lf 1728711) (lf 1139548161054703836) (lf 9371783745845017919518))) (node (node (node (lf 11476885643) (lf 104463537258516) (lf 11476885643) (lf 11476885643)) (lf 134702591025331) (lf 16577798375) (lf 3539273)) (node (node (lf 12080816260) (lf 134152230699056) (lf 12080816260) (lf 12080816260)) (lf 12819325087) (lf 69826572574799) (lf 3506557)) (node (lf 26940786663433) (lf 15906480269) (lf 8523800691) (lf 1835104)) (node (lf 1062952877964951692) (lf 1007643) (lf 3187075) (lf 123159127523406))))) (node (node (node (node (node (lf 1161938600137375748) (lf 14161182740) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 12819243175) (lf 2056347) (lf 3211529)) (node (node (lf 42332338626565) (lf 792723705108496420) (lf 42332338626565) (lf 42332338626565)) (lf 101716973625493) (lf 16577781927) (lf 3440975)) (node (node (lf 86871553228934) (lf 130853829984306) (lf 86871553228934) (lf 86871553228934)) (lf 1581121) (lf 140203907735787) (lf 3506559)) (node (lf 26940786647049) (lf 12322920488879339913230) (lf 17114783987) (lf 105565599039546))) (node (node (node (lf 4630683653) (lf 6493992579054663139336) (lf 4630683653) (lf 4630683653)) (lf 1071961176731369614) (lf 1843423) (lf 3490073)) (node (node (lf 9961593097067773902854) (lf 16375873652) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 136901614280873) (lf 136904835899593) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 129755526299716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 5167980613) (lf 1657386792662138928) (lf 7084306408210998558736)) (node (lf 97318121808009) (lf 16175079625) (lf 1121531563521933496) (lf 113263120072776))) (node (node (node (lf 11208302727) (lf 8781388846397831544844) (lf 11208302727) (lf 11208302727)) (lf 16174686377) (lf 1990885) (lf 3309863)) (node (node (lf 9731956877) (lf 129753378816036) (lf 9731956877) (lf 9731956877)) (lf 138001394393267) (lf 16040960235) (lf 3342697)) (node (lf 105563922088080) (lf 1477237857281687560) (lf 16443662515) (lf 139648580960286)) (node (lf 1400971) (lf 186924761907220) (lf 17114816699) (lf 139653010145376))) (node (node (node (lf 900812294115631236) (lf 129751902421006) (lf 900812294115631236) (lf 900812294115631236)) (lf 31339638579221) (lf 15638241445) (lf 3506497)) (node (node (lf 12013707411) (lf 107763548586026) (lf 12013707411) (lf 12013707411)) (lf 1564735) (lf 15906726093) (lf 3449251)) (node (lf 1324114368224616454) (lf 1679437) (lf 139104933028021) (lf 113261777895476)) (node (lf 15906349233) (lf 1630359) (lf 14093884496544902529118) (lf 7379562412976084877352)))) (node (node (node (node (lf 1138823) (lf 14966620196) (lf 1138823) (lf 1138823)) (lf 16040468623) (lf 8389402717) (lf 3195149)) (node (node (lf 1207006482449645572) (lf 11409817642) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 9002857885867424645268) (lf 66528037642313) (lf 3391829)) (node (node (lf 153935386165268) (lf 127555697705016) (lf 153935386165268) (lf 153935386165268)) (lf 1441187619047669808) (lf 16175194319) (lf 98965710602256)) (node (lf 57727112224777) (lf 131405532717199) (lf 66528440295481) (lf 123157785346106))) (node (node (node (lf 11074084997) (lf 8560036922513145774088) (lf 11074084997) (lf 11074084997)) (lf 1369129474381381648) (lf 1843297) (lf 3440927)) (node (node (lf 10671480971) (lf 91270471270436) (lf 10671480971) (lf 10671480971)) (lf 136352328261812) (lf 136904835670185) (lf 3473761)) (node (lf 86441664369572064459407374) (lf 1026932878649892996) (lf 132507192107185) (lf 92369580261406)) (node (lf 128104447385737) (lf 1080987069697327304) (lf 1121530463204868280) (lf 139651399532616))) (node (node (node (lf 11208417415) (lf 96766418878476) (lf 11208417415) (lf 11208417415)) (lf 132504104607889) (lf 133056612319460) (lf 3244331)) (node (node (lf 11879456911) (lf 8560081975002093977638) (lf 11879456911) (lf 11879456911)) (lf 9224218816401005428890) (lf 16846282987) (lf 3342701)) (node (lf 1008911880453079184) (lf 15638012101) (lf 2007157) (lf 112161460944936)) (node (lf 11879669925) (lf 974871) (lf 14020088513050675347548) (lf 138555109113976))) (node (node (node (lf 2885804043) (lf 90169885884436) (lf 2885804043) (lf 2885804043)) (lf 64324987412501) (lf 16443547845) (lf 3227973)) (node (node (lf 1220629) (lf 8560118009296671146032) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 16175177933) (lf 3187075)) (node (lf 126455112851590) (lf 12249124504285601153036) (lf 9298276040563618513076) (lf 138550545711156)) (node (lf 15906152589) (lf 16711950553) (lf 115457101795695841518534718) (lf 112162668904506)))) (node (node (node (node (lf 1089541) (lf 1728700) (lf 1089541) (lf 1089541)) (lf 16040583339) (lf 15101305037) (lf 3162383)) (node (node (lf 9731940485) (lf 11946688562) (lf 9731940485) (lf 9731940485)) (lf 66524816023605) (lf 108807751488355205487820872) (lf 3359063)) (node (node (lf 3959676955) (lf 13154877508) (lf 3959676955) (lf 3959676955)) (lf 106115691389089) (lf 17114718415) (lf 109960827043856)) (node (lf 57728185999369) (lf 15101190345) (lf 1693419988264484920) (lf 139650460008506))) (node (node (node (lf 13221601413) (lf 97865662087176) (lf 13221601413) (lf 13221601413)) (lf 1450153) (lf 23623114846) (lf 3178789)) (node (node (lf 1187857) (lf 96768029491236) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 9150634525732254580904) (lf 3162467)) (node (lf 8191210140627843104918) (lf 13893181639) (lf 16175177961) (lf 105563719991326)) (node (lf 8560118009301034123428) (lf 1080987069697294480) (lf 8523833459) (lf 123159127523406))) (node (node (node (lf 4899282953) (lf 127552744914956) (lf 4899282953) (lf 4899282953)) (lf 133603213598867) (lf 7047258149) (lf 3211569)) (node (node (lf 10805715085) (lf 12617826342) (lf 10805715085) (lf 10805715085)) (lf 12685107381) (lf 110016824881924623630630988) (lf 3441009)) (node (lf 12148088997) (lf 14564270217) (lf 8389599349) (lf 136350717116456)) (node (lf 11476967565) (lf 1777863) (lf 139104664527037) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 9002839851673342902292) (lf 13624254603) (lf 13624254603)) (lf 64324987297813) (lf 7047274535) (lf 3408201)) (node (node (lf 10000416900) (lf 127555160834096) (lf 10000416900) (lf 10000416900)) (lf 12953575583) (lf 16980484301) (lf 3416479)) (node (lf 22542605918217) (lf 13758931085) (lf 1135043461982748852) (lf 1638472)) (node (lf 1062946280492531852) (lf 761883) (lf 1148553160883421374) (lf 136352327729216)))) (node (node (node (node (lf 1409392645) (lf 792721504474628104) (lf 1409392645) (lf 1409392645)) (lf 16040583311) (lf 794719) (lf 3522833)) (node (node (lf 1171471) (lf 13154648132) (lf 1171471) (lf 1171471)) (lf 8120705081) (lf 136904835915977) (lf 3359067)) (node (node (lf 12550660251) (lf 16376103028) (lf 12550660251) (lf 12550660251)) (lf 869299194305118384) (lf 62129856946225) (lf 131951059927056)) (node (lf 128104984289447) (lf 15101173961) (lf 136905641238713) (lf 131954281152576))) (node (node (node (lf 2617319431) (lf 7231790286609372577804) (lf 2617319431) (lf 2617319431)) (lf 12953460881) (lf 876645) (lf 3326245)) (node (node (lf 26939175837705) (lf 12617809956) (lf 26939175837705) (lf 26939175837705)) (lf 105016045559987) (lf 7315742763) (lf 3178857)) (node (lf 106113677910161) (lf 57729259986953) (lf 1085498367919587504) (lf 123155906297886)) (node (lf 163834346553387) (lf 7852302357) (lf 16980599019) (lf 139651802185806))) (node (node (node (lf 756683911430455428) (lf 93468018163726) (lf 756683911430455428) (lf 756683911430455428)) (lf 1089973376486105234) (lf 6778560549) (lf 3350935)) (node (node (lf 11879456905) (lf 96768432144426) (lf 11879456905) (lf 11879456905)) (lf 139101174472885) (lf 13429788191944845590604) (lf 3252619)) (node (lf 1026919682362613892) (lf 5167996939) (lf 139104933028083) (lf 102266661453876)) (node (lf 12685025445) (lf 1728663) (lf 1139548161054703804) (lf 98967321215016))) (node (node (node (lf 13624500363) (lf 107762072190996) (lf 13624500363) (lf 13624500363)) (lf 103915996995733) (lf 15638257863) (lf 3375437)) (node (node (lf 1237015) (lf 101167015591986) (lf 1237015) (lf 1237015)) (lf 17114325179) (lf 110621361578709332567834702) (lf 3359103)) (node (lf 57727649128487) (lf 1695823) (lf 8523800679) (lf 1966192)) (node (lf 11879669927) (lf 12765696389844770045978) (lf 3227907) (lf 139651802185806))))))
set_option maxRecDepth 524288 in
private def p17265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ca30dc6a70c35182e353860a88871bbc22145fb8dde17ea352c6ef0da1185e37786168a831b742a044438d6e110a351c6bd08851a8635c844287ff1a8c1ff469f8d4a0ffa34ec69f07fd1a6e35083fe87a31a6c1e846998d3a0f422ffc69907a1001e2ff8006948f15ec4fbc5b9022e27da094c425025103ae13e854701d609722f6c4230bd9267e215899e948b16ec5024999885626624a1c42b128510ee213843a872310a41c845f9885617e22f8c42b0be117d621585f4827710b409d4137885a04da09cc42d027117ce21585f28bef10ac2fb4a438b7627f22a6c5870a9924ee216893a827b10b409e4a41824e0fec1c14a3f802203ea4f1c9e30b2528f6015805e943f037403244b3889612ca4cfc589133d1b5e0798a1e8cdf10a419b83ea8c0b136c302866e8cf3149c36b8678947719ac37e4a3988ce12d251bc583134928d62d485ad0ac2128a4d2c42b0b8e2692519c677068528c62da899c93f704044fd4a2f8542015c24a8a2d822626342cb46f58aae164c37186f70dea1742515c6e30b2128a621281010251289e31281128b7f16fc2de844e944b1b9c33c49ed884616e44f646ff8e02108c37f85e89447109c4cc4a21932e165a4ddc42b0b0626ea4d3c5b905de269a33ac6830ce9287e2ad89a8943b109c21d8a1b875a051a4f5c42513d5286619389248daf1b9c36b4a178b5a11fc1f54a158b0616a2509c327068510c62128430942304040874a0f85da0c2a506c053022527fe16c889a8db71b9437389fe8d27165c27e86db0dd119ae35986928c3f19ac30f46838e021a0a502c42b1409282e0878a098c4a1992503c335068d281628685f48db7149c36cc6db0db1280e1ed83e90b51280620d85dc93ff199418849fd8856160c2f946b18d621acc333831093f716d42bd89f693f326444f8c593135727c437a499585d204041858995135527de1778633884618ca4fac9e90b2526c621189b093e7123c1a3436186c21022219c41f081e16cc21949f18dee1b8a4f7c5b50ab217424eac9d50b2118ce319812893bf10ac4ef49ed8af60bac4d849eb82522654187499393260c324f4c94b0dc5279e2da868e933b107c207899c8cbb1bdc32e49e58a2227824f1c9b30dc11a5e380869707a127862c38589089d19a633586688e0b1c14344c6db0d11277e2dd85f293bb015408949db845a0c42219c5e9136a10ca4ecc48f0b2d275e24084b493ab0f2c1a349d3879a043249ac42d05e624d24e8c0ad02a110c621881010d6a04a431ac66b0c69273e20385e0939b1ab4312c6e70c4918ae33086670e021acc31586b102520fdc219499393261bfa4e5c42b05f604dc20385f2939317142e1844e8a9b0eec2e1854c886b103c20f86a90869271e35986b0938b039c12c493f927e043a4e1c1011355019e21583030a1a17da032c0650012019a4e0c42b060617ca283c4190bc1128e251850692eb11ec2308974937f1444289844e937b15842b4844e937714342f849b98b6a17424d3c42308661aa4380862b0dfe269a4cdc423133526de21b830b0d621acc33344ab87e212ac2d649b58d5226ce38086fe936317a437f8701135f1984185499b881e266c4c849a1884e26824d6c6f70de926ae21282e9022e04a2347c6930d661bf42e846778d1e1bdc33b494d878a253421b49a9878a043c311c68f0dee188a4d3c129079e17a24d2c2ff0be5268e2e3858308560bd42f949a187de26624cfc47b0be126762e8899b8866251e4a386f48a0f160c215849d089e171428385f09333106421d49978d621acc37549958c56264e3808660932316cc2e8498f8052054a244c489090e0faa028c48900a1263637586278d66189a4c5c461096514e629c84610902067c25949898982261e03781c0895f0fc425785aa930b257c31b498384fa26062a3825c8ce31a9c338497f8c8218da07ac0e7006603d24bec4bf09bd25e628e897892f701b40474979897a13624bbc06b017602224bac52b09690146028816e8b5f195429182308b4f169c1ec85ae8d871b7c36149738246048400a460f8de2183a4b8c64f0c0205922fdc5fb000d18a623c81628c0b1b7c36545e58c0a18a22efc5df08021792026c04d07d525be23d84b28d9f12fc325c06d06d617f626d86c90bfa192c0e046038c061b3a320c6ef0c81191601c847302bd1806300864492db12fc0df496b89f2132e26484cb081125a632086ef0ca9259e2a3856e92cb01b40de46438c861936378864c92c7257c3064961807211cc197495f8dde192a4aec6cd0c271a9c309495b8c22256636f866e92af151c12f49558d9618ee36f863a8d77180435d844282cb01040b249538e0218aa4a8c03f09a101fe03f84088cf7151c231856c80f30f541e9807900f6102225dc6db0cf512e625d8445097120a60bf81731051253e21383ef0875172e2e585c9089d047608e801489a311dc0b344cf89a2133c204494d8d56252e37b868e9293047404049478dee1aaa1e4c3cf079217a24a2c5c1038a0b6c16649438b8e17d24a0c113127f18ac38086208c6717a4165c6330d661c1a164c2cb080e0b2249ec4750982140a49dc103023604f249cc463096124de27284f3089d24d608f813687e70fcc1e247e98fee0a543f44437883e10da499c40d00ef107c218407380e601dc204493181ce0972497c0330139) (ReplayFast.packedGroup 6 0x18dc3208160961f11e40b34b0d89ce113a585c04109a12c263538648960f01bc57acaf5045d2c164c281c09607006c0a9495588ba2c044aa84da8bcb11d42f24afd80da2bf22f2c4570bca2c06010815295ff0d444b04afd898208cc57acab503812bb6020847712d308cc4b48166887b10f422084da95cb01b40e04ad385ee04fc5694a9d805603145724a45898e13e2521c0cb077124de435888b04e222622d5c46108d21692254c4a90b550cbe018846506a60cba34ac2e11486291434a89370ad62bd249bc2e113be161c2c489370bbd11be235846f0bbd20b63d484910e99209e3aa848f0e992096413818902fe06544124827904e063c0bc882c904f2bb44134a458b760b8434a8a9d047e291254ec41b09e2178a522c695148a16ec17085f515fe29142dd8a4305c22a7457e85f495ff15ac2f0841915fb145c1da469593be16ec34a4afb8016004c07b498b8012004407b452b8a56262a41fc0250052008441f4af98546090c18f42b98572239257bc48f12312bd618f8af385520ac2578c26d11092bbe132888a95db060c4544aeb8922288403b4ae98dda054a2c5c47d0b152b9e01b8ae580e20272571c07501392b861c6853e87f3103c03b438187f20e022b7c4690add2b3e18c843a94b324dc2f1411d8802100c166410595ba04ec09c81050239017605480ab0029016e02e805b002927264e489e58be61a564f285f48bcb126c353863e8677047c09c42a9959e0aa419d855b081603cc1e2894b0dc61a542f28a5895bf0c5c44d4add8236040c09b42a985521e02549ca9306550cee19d877c9597126c02c860b0d892a261c683b4935313b42f1433b959e0a441548acb0f02050c5448733084a1e142ad80f3151615ec4d4833b08221ddc1cf877895132b3c15182a915960c6418b8781153a15c4544878293cf03cc4f34adb838a0b2256cc4050be92a7620c8a9c95af048412e4a9d93be16ec2c385e1153a178a56ac54b04b9263e082898e95a702b409c4acb95962b3c568c0f310d52a2e0808732939715ec3c2472d8e5a10ec1ec83db1395165e54585968e5b100c20082fb14d60bec2f94423884610843964acf85461d7255fc2d5157d2b3626a85b50ba52b2e15180f8947f156451843f3881e0fca4f8c69f0df9279e20989a8927f0be4190468f8d1e0f12376c63b0c211a5e209855d13ce29922cac3db08750fce2ac89f0867f002451f433b86761a3434a894b0d2e17943718111067e16521e3c4ed03e90cf6080893f14510cee1f983c7067a044431085e50d2e1bb419d433d867a0d0434b86e10b292b261fa8076958f0d541a583ea88ff11fc23e83ea857b118c15e49f58ab610444fa43c3864e0f0a51dca3b13212b164d5899093c716cc4f185e89587164c4cb8076958301bc0de4abf85e22af60e282cc957707140f94ab9848607f255bc3ed087527c64f889ee956b193432b4ab3883e0c2a558c56b0bbd03f630184da81f303f400680f8955f155c2c94aad8aae1742555c9ad0c590af623085de821b04340898267057928361508a0c9553011c51e4a738ab229ca553c50d0bed0cee19d8594954b14344a14aa384820bc418f4aa18952169a54fc5f30bee28542d685c50b8611ec231844e953b11a42b94a9b85f217ca351c6a30ce20caa54cc627022529de0508a7707092a5e4d684130ba129c608b8a70952b061c4784a938ce618fa548c4ad0b4d2a3e235832e924f135419389268bff26b42ff4a8d8b6a1a72545c6990dd52a262ac891e950f112c2b74a8588de0cb2541c5c70bf12a064e38076866311bc1984a7f866a1b9a53ec13d015f02bc0588014946b160c51a4a7b8b7629e62c185f093ab12a42274473944a1adc4ea433388e60cca33dc28b0cf60a3a53bc3fb024d29d602381b687cb0f941c84a738536164a4fac9f5078929c61778a2894df00dc1974a6d8c4a18aa535c3e9026d29a619a80a10c56274e512834686930d241a383bf13a5299e2a783c094cb104c079855d078927062dd89c094c7010c0304a558b6615ec52a4a618606297e2e385f294bb1a243184a5b81e626a252cc29b021e295e1e7859294ab13f42f34a538c460452528c3f90bcd293e2d98a4d8af6179a525c11f0279292601680608cef19dc1e04a4187a218ae31786870c550d161e68344946715ec2f4438f899e0e3c1b249fb8af610ca350c4990d421b024eac557091e27524f9c953024d26d64da807693d310441938a330785269e19a89f2931f040c00a49798af616cc2f449518606290a4a6c46f065d15de4f483c08ae315dc223857090530fec1c1470188ae1bde31d81528de3119419745918b220f2c1a146ef8b7617c2373c35d07010db61b683f90ba51b9631183c28dbf135433fc36d07021a0c33f462b8842290220fc41f0c551b7608b89fa8da7045c4d346d188162532363c45f131d1af622989788d7305f441446b383062542095c42502550e0e21083828bd3108c2f4412f884a04ba093c425024d04b6212812c8bd7108c2f545e78846179a2f7c4230bdd0e262108388870f10841c3438188420e021c2c42107091a7e359869e8d331acc34c40078dbe001a304c6df0c111a8637886a08c731bc431c43d18dce0f4235bc6e70dc91a6e37b869a8d031bdc34045418e02150234ec7010d39197e32f86d28d4f197c36346738cbe)) (q (ReplayFast.packedGroup 6 0x17be284853e87fb0b8c5a543fb910a244c13888c887130eec2ba412d870e0e141e58a50825704b409583cd079e0fec1fe83890e0a17ba25bc59f08c6204c25b4aeb8032114c1b589ab86820caa358c22d0d6201da4bcc68312a626aa319c0a112a61a0c31982e70bee13ec4bc499595e60aba3edc29513291f563ed87d4940b0be45024a8d818a2a32564c58314650f961f285f695070f2c2f745ed8a8e15d2214c40f085117a608b89b312a616e42f442ff85fe2a0a20fc4ad0b5904a64a989b30bd617b41fe812887930bb43308667083e26cc4e38ac9079129de0fc8b6d03e527562c285ac893f127c2d64829838a08ec0fc45d38b66174a413c3bd077609720e6c5ed07962d3a040c1cd010109164ea8245037518ce3418953014204b409583cd10510fd61fa81010af6209c3194429928e174a1b0c42906c126ae0508978933f0a84575497994ee0f341c3493989fa1e723f0c9790ee912c614d82a10fc10fde4cf84b11272177219ec33d14220fdc4d54b978cbe1922540ca810ccd2e5617487728ff71fec4f687ec9727208c445817711192e4611d81c504412aee11d8aba93bf1b4c3c247db85da1f6a4ccc99907b2277a5c1c15b03e527fe0be8b1e92f325e44ff4b7d81e61dc24ffc29f16f925e65c189ff12f12e3e20085f2952f16d454b4b8d89de09340fe4b8b844e2e26025816e934b13ec53f497992f21dd2347c4130d1d10c620784308b23155c2c849798f06044e08989a512f21c1c4e383f90ef92e1e209855713712696089877d17061e1414f83f90d5a1adc4d28579155d2e0e14f89950ee52dde22b81548aef0ba41c1c22d0619044e089829f16ed044e1c183a107060e7c3bf83a30aae1c44080829f02261dda1c1c7850ef20a7c4ca8383154a1dca1c1c77f0aee2e0c26a829f0e22155c1c18b85872e1dea5c1c3a90aef0a7c2bb4b8185ae2b6a319c6a9170218ca2cbc48f066a165a5c0c3f700ed2dfe32f863e96fb16344f9436d882a0db25bdc50f0a7d2de611483108aef1ddc2bb877e96ef15ec17685b313612dd626a87c096e715c44534b71864e2dc22c8c411064e123c2c84b7188220f024f5c0a106ba27aa5b7c46b065927ae4f5812c8b230f04348894b09761b8c2c8497985da25e22ccc0a106ba1054212811705d216d42cc812a954b0bfc5524b4982ba07d230ec0b50441030e30e80c293e70abc44c498d8c1e181a34dc42506ba028409385998d3618b21c1c415020202841c183cb0b9e164c1fe89f30dc10e0e050835d082a28a41c183fd16921a12089c055091e044c4c685988d1f03cc34744b188c212c2349c35d0d25209e4a989b3104d0ffe34483fe950f00d42384813888a2a1a407c29f13291226244816e8893111422441b7842206da404c80f101209ac409433380720cca237c46f065928b60298a2c8df7055c0f945298a521bea55cc15715711bc61a786f096db11b40af4449889213e25b5c24b064915be226856e96d3010c02f4b67914a225429088a087ab0f54204444d888e113427c4b6584720c722cac4250b29173e2e7859296c7072c166447188e2057a5b0c291063d18be3178b5f8c4a28325aec5bb0bc52d6e2bd87dc93eb0a6c4fa4b59838a088a52eca5d037529d6271844e94bb29d40304a3385f22a9a35cc52b0d7127de11c831e8daf0a6c36b49ab939a01da3f9c9ab0b3115de2ab85768fbb04044fb47db85d21fca3eac7d50fb61f7236bc9f5079e1b5a514c35d0142049c4f5ca5d070520b617689eb12a626cc41649eb853e26ba36bc4110dad1bfe2bd82ed061e27ac33083fd0dfd20b6176882794660ff451445cf9356173a24ac82d092a209a049c093012e00525abc90d12220dac4294b55864e125449243bf877e247a3edc2e90fb52a36021802b00c51a4e208869a8cef15ec34943438cee0d0a2bbc411091e0c9c2bb85988b2b045c546433b851e0a2c2a3826082770bf419d4139827204ec201859493eb03cc4fa4b5385d61e124f4c0f313d10f0e20883c28fb70bac3ed4aed82fe2bb24f3c55d13cd2b3620a8acc95f30b7457c4aa985be2d2a0cec19d155114ae23d852a942b0fbc50a472d82861cb25a8c5b905d628ca5a7c4fd070217aa294c6d90a510e3e204807b071d27e62bd89f88cff0d7433f46df86ba105436f456d851e0a2c2a3856c969b0be434a4b4b8ace177a347c55d0d1d2d264d685ce90670b74192482f87de105c21d4825880e178a35cc82510661ae44568187105d17a617785e902530f3c0944b4785c209241924a41866a02842bd8a40968b13b417185de9067209441988b502ee233a2f8c29f021d132652284f9099217c254fc2d7038a05740f949d589422752285c3ef0b062a7a1fac3f507fa10c2284c50b0a12113a4b4c04112d12aa60698aa89017053c4054b43881a1b4a590cb210c9d2d0626081be967f18243274b3d822e28a2596c1a516592cee305863c9673185c0524b37890a05ba59ac35900c52cce4b1898882db05b400a4b31890205ba597c047008608923ebc7d70ff31fe417787ea8d9f116c3674b2d8902011c0b74b2b897e0702516c10114592ca625e84da964f148411847d585da0bac3ea4b258c260222591c2310cb22c863008162963f00fc5874b1d8c82058a58dc4c103812c662908b1788ea126a58ac041161d2c4e02081609623) (ReplayFast.packedGroup 6 0x3e407b828c8fc70a743f14b298a3a2ca25fdc45b00460caa3f1c7e3053e1f925fcc38d07652fde22b818f02a5190e03681770c8527264e48518956b2ad41194bed8b8617144f08bec8573245415c890084cf22f413388b8928f251c5664319862a0c642854bf58f0228fc3be4877853603cc2ad8876877b0ef43ae4bf386062eba5f8c14b11352fbe133887a8b63087446b43bd877a16c43474bed937e17da5f5c3a9028d05660ac81f303ea13d404e43bd8b761e0a12fc3bd04bd14a626a8529159929f617e8a7c95030bac540830a97d303340a644a9854e12a25f3c51f097a0dac26d4b0b82fe2c2a280c4c11636148423a86530cbe14025ecc63717af257c0de4b2783262c9a5cbc02f0356017a5b0c45702f211dc24d4b1f8a622a2258ac4610a6e12d21eac03d017a01621c4c5d707110f4e1e983d4950b11e458a8b970a05134635f86c10c82183c2688001011d0e2623483888c87130458f8643038103de07380f6885310a421b432d865a2a145b04b718aae2dc25d6c53515112e361f48bac915b00a4456434388220d0a549c45d12f926a62c18bd891df00bc5eb48cf81322e32258c29f0961233620c89a8916b226444a8191116a2cb441148b5912a22640bd888c915b117c54986c6915711740a948a985020b14076895684df09ac13788c8902722a4477881302f6060445a48a9915223340c2818d119d22a645588a9032622b2477c17302f223ba578caf110dd26e64dc879697cb117458144b3888e12ca1c8c51707212f8e1b589168cf7055c33d4be187b21bba343c6870e060e022f3c4150bcd281e2498a069413026416b8a08928304044a04aa985ce2d92515c55714552a0e11685b905d613f44c949f18b6a10841ae89f0945717444d68a2a9453045c0808a2891a713dc55443878b720e1a384c2fb11a51b7e17c89f68d3702fc57e468989fa1b7a318c1010d350e1e31a87090c621a2427e82ef15060e1a5efc96316552f762dc84fd0bd5019e2c1806696f30a745bc4a978a3e174a371caaf0aae2a5c3714ab985ba2ae245dc1af117529b609f8a6c904b100c4124a5b8536296a529c10114a529d62758a7497b7197c3294bd987de169236fc335064e1b7a5ebc1ab107d2f5625f8ae48a0b1304282411182220f0a536c2a5168d29360c288d08dd70a7c31346e98cd2276a1fbc5bb07ed0e0619a84fd07022932313c055091e276437486eb0976189c1a3462380aa188a477c17511dd107e1f7841e92ff25fc58f41cd93661a0c27e81cc94d30bb409545e789aa16cc2e984fd0bce1bca4f8c9f1159904ae27e812d014204aa4c9c9930bd525fe4bf8b028c470a543114a11852a03cc50849dd81420cd40808a6d13b9294e02a8a6886870c9c19a834292f30d641dc42838a8e0a0a24ec585093a16b2436c24110d9234e127813f06450f9e00e83e6919b234c0c488cc81f700b407d462381e6294a061c0a112f2030a088c62302212f4e0798bc48c8f0afc13c825a82cb01040b280a30c36191a378c3770de12c2623b849b161205922fdc06f007a17ea5e8c6a50a050116022805e979f067c4eb4bcd80622a3a5e5c58104b90c3e02a829f091e0c3c3328a250c4a0d1e1a389dc82530bb4094412d8c6a1c243188689014213f40964bc5978a0f0a4c7c98f07d52f2619a838693c7155c2bd89e2978f106c27b8bb2978b1a343418a7e94af05144a7431d849204fc18e4a0982ae2aea2f8c29f14ae17c208aca0902292b6628b83e595b20f925b2c2dd16c92f0e01580611783003c04e44af8b0612ba5dfc58314c11bfe28b85f48863040414f86fe85d3045c1748430847f08fc190459586ba16543464b8f822e10c25b0c4650b4926ae222847b113b15d42d2447f85ce2d82202c583171e253a1f3c45513550f8608f85c706020b321eec479098222721ebc64112be05942208986869b0f841eb83e707ba11fc0d9834d09690e4618180b30bf21014203839107ce04f2548c2a715212ef60108bbb897e01b40478bb992c6070212fc3bb04bd2ec64ad808e945b12441508a2c96c7242c45f817511ad2506029894116792ac64b98b6289d313a45584b3183462cc2373c45d1601179e34189b30dce0f2c2f342df87de0a9420c82df1552159c5d8847c928f251c4994bb784720c924dac11f13692d46540830c936b0bf44a245e1936a2d4223ec5e10b4e16a423e85be976b0a544db4bb38b820b6c2f14bb18ad211842d349d1826e274409e497192e2261a5d7c5830bed15ce25f898684fb118c13e85470ae52eb61ed8050975701b40b7c4bf03850146028816f009e0faa5d4c00f0016018a5d3c00f0016017a43fc51f1651168e012802910fd0d562d183550971294600e8a5100b12e96052861b0ca119263248653113b059c00281c08627226c44e831311292e8e203813c97430bec34a4a5394a60f0a5cfcb9f04e209ac47f4b9f90f2099443a4b9d82ee061c4684b9b90d609ac44b4b99917e21ec135890096db20ec1a0891685070a0c4984b4f8a42148c4964b4b86d6255259dcb4d0f09294659d86c6917700bc459c46702bd21b617b8322908b151c12d43cd807a006405c8058868f0f341a3410b879a042c1a3483f851211c241ec1891601007e41f801f107a009c422401f803e008c4364813916622ec0bf88aa8a0f16ec2834705847a))) (q (q (ReplayFast.packedGroup 6 0x434093877d1436226a120c0650e4e20ea096c7e30566242a093c10d024e04b43be83ad0e66090415184c90e261e2c08083a707321e243c6833513ba11fc4f544c9875a0bbc3f383a70e221ddc3ee80550af220ec20f806485471c941d38399054504b6093810d1032226c3be81450e6604b41d38399054613243c987890f1a040452044c98202291a151c7b50f2e1efc3d78335145104b6390872516b61c4a093c10d159204343be8399024e090417c8a0511e62794190831f077a051414882a3074e287c41d812d030e065445f8467123104b6386875113ba1d32093c74304820be45028a3315160c7c1de8579074e0a8c39c8a2f0e5d0436093810d17e204b4548812d0832281c2dd85070bc611a42648a7b0abe26fa264c41907ee2464264862d0f22203c3e4462d8c5a1e4c24787888c5b203c3c044c98e821d0c2478738825b10645038737025a10642648a150ec203e4310c0f310f513263cc879f0db61e82096c3050ff22452086c12709921df45d48733025a0e5c3c287730202106452b81170b7217a453882ef0e221ddc310862d05be015432e810d0eb904b620c8a570f0a1dcc538877f0e2204b43bd4ba989922e8e3998b9f82021e143b98a47948e1e025c6c20b11ad2dd6116871095b31c54050879c89932d34093c73316ea1df43c1877f0ef21dcc08084d51236132420a88171036045c56689f10de6254c59e812705ce027c56c8b8d0802101c4b584690aae247a5c6c5f50a2e1dea56ccad90f751fce2ab87f297171e4c555cacd1556270a319c6330cc113262c183ef09912e0e5b78916970310542e94b7596ea1e0c3bc84150f0a174c37987330bd21dca5bac77f0f0613543bc4af784162d8a56fc7c516ea1ec252ec963163528ae2bd85b3145527460158a5c915f05f4457424f838e093c113498392161f9e56f89148e570b5444d47278fce1c9c02b872a8fcf015402987e6863b0bdc18e494584561dfa090c1211305046e17b81430641040e081811b13a1244e1838912815702ac4a24a7d823e29f236dc3f715ed1b562bd86268703123c1c044f189e220fa34fca7509d617be0b585ee812708ec04945938db6164a293c5b50d3d0e0627e85270daa1a0c4d9838096bb123c4874b2988f2140a500c3db140112a62b484a89597114c59447e3860e1f8a067c0cf17590f7e1ef8b8c84ff09fc5654b4980362fda586c36b17f520f622b883c8de300dc378427d8b3e09f20b2c06f02c90c3e116830e81272e0416b81c504a2024c1134ae3847a2d6256ec8f31236148c48c483f86062792165c2cb107d27965f689e495af16fc4664acb857e271254ac1c515292a4618287d512290b361648ad7059926f64de8a90941708b45654a038a9a26fa4d8c9b106160f3c5054a0187d2280c0d185a487fb13dc1fe468f8b661a3a4e7c2d7012502ae20189ce812702ac02e809302b62aea2c0c5850b0229d207fc0ff14012b2e14a8310957b08440da46fb846e1bea55cc11f05fa2af255bc20311c90d2602a834888cb119425a4ab58c36028a51dca3b0789280608f82fd13a115ae27a8b0c89e315ac2788a00952b2e2c5ac46ef922a0c2448540af95ba02ba326c3d907b61932272c6ef09ca2782180c301128517de2fb85f507d22e8a526ca6106020fa45254a2780562ea404e464d8be6101c09b46198c3219340e044af895e0eda459c2d711650416082862c942b106453d85bb0ace28544d485dd054e25d2503cbeb156d27be27d8be0916708ec45949d38d0e28944d3c055134d0f2e1e589d2933f055c55c8ae303e91bfe17c86fe902700245e0413982860bdc05981388b57160c264c5ab0991149617b831e883714943bf43338666245a1b1c2a5153502a620d82e109ee2d7204ac1751025020604a8363024602a40404913829a226a47fc44f09ea2d2204dc09b1705233e50683cf133d22ce04c8a9f161a20a21f0c2d7038a0f82436c0b3044d21ae4d88665079e289a41fc2ef17b91ffe02b8a068d3f1a7c37e89ee8ffb00d445947f1956a2b023f4c83b117e063c48c44b182f2235a192c4b10fd109a613488ff117209cc484424f966e088204bc24f05c20c9427681f901ae025a1e3cbef1201025e12782e1064a0f1c27685df03f2025c5a382a9107d1fbe453827710d509a613488bd04da244a3f6c03f08ee2b2a3ecc19b09022e222f7c509044505d63ec85ef165a05d4478817311a905d60ba8a4c8fb322f445b819102f620ac59688ae8d2717bc45e88b7032220aa2f7c5ef1072061441a45ef83162a521a1c13f10d90c960e282e109da20945698b4d064a0b841278343073b13b42ef859f0abe15942f74343864a0aa417084ed0bbe153c12782b109d2158c14488cf0a1214fc1d5839d09160eb41a1432585c2093c1928145027e0e941d5839d05c213b42ef831f042e14fc2458b4d0a9e0d0e34987770ef210441a187d90ffa1b4c3ff46938fe21fb41a187ee820b108434940af815e0412289c3a10efd099e5cf826710dd039e07380fa87f7097c289427587f62ffc139827510dd2ffe43c82771179144e454840885ff144c2c482fe97fb2d9454d4be197c2288a56ac2c915aa0b3254dc583077a17ca4e3c2a900c923262c183bd15351bd60a089a08ccf104c2d9829f0af61bd2186c30d0cce0a364e383f884d3099413488c881ef) (ReplayFast.packedGroup 6 0x11ec0d78a38871f215400c88f3017e22fc0c3845f15d202421a5c019017e0214217845b06d60244308860d0c2a256430b860307ce2f9c48c891d0a620ebc1bf838d10ca00f403580a48667084c43242cf841e2192151c0df0771093628d8085085e14f429a891d05460dfc12683b0854712f448c847510760214151891712c222fc3f48be517a218da151c4bd08ea114c00c836b06822bac33686710d461a9436686c509fe135c24d84970af6103c0cb855115850636036806b031908de21783b8824f05cc48c8b2d11ad029e2358a6e810b029c042812710aa06f6068889a824f029c0938085016e06f2053c0a710aa02140fdc0d71135029e41d8019010a02dc0fd80a6824f0214070c0e1113502163be82a3074e0a8c28d8127046e021447980a7056e0b3c42a8a9d0056289c432809d02e2072c3f888e4837b06f405342a3824e1c6411b808511e6029c15b871f06660a8c23f88e5059e215454e81ef10ca22fc560864f0c760d441ac8917071e2462167c237024e029c04281bc8547021405382b7038a23940de8855153a00ac51381ef10ca2a3c0b888bf1582245c4c286c6837b071404181fb03e6008c57f8916824f08dc0de83a7024e021447981bd074e08dc05380830176219402181c511ca07e40f9806d0a5a00bc48e8063163605c40cc864f11ae180431441bd810a23cc11b80a7056e0a8c1a88359122e24641678855153a00ac432809d001e01a40e588e5037a193c31d86011616235c1a581ef117e0e3e0c486c68697246447981f515ba2e5c0cc890b03261d52167c237010a23cc1518351122e0d6448c84550672029c15b88171036020c05d889b10ca10e402181c511ca07e40f9806d037a11b40178b970c9e25cc48586c312d6064c58c85c1071e2472151c237024e0ecc1bf808511e608dc0538083017621940218bf9123a071447281f300da2c6c017865300c6197c0d789190a4224f211bc83b046e215415183a7107608dc42a82a30672021447980a7056e0b3c38c871f038a239419981ef117e061c00d834b10ca2b9c48b86c714a218dc0028bd686970f5459f8ac08667246c26a872308322eca167c2a3010a23cc0538817103602f444d8865072e10e40388ae7013a245c0e28009006600d405a887b03ea047c4da84cb09f211a41df42a3810a23cc05382b70546146c1678865017a07144728ac112be1954119818702fa06440ca88bf11ae242c48c803517822cc2167c2a3010a23cc1cc80a700e202740048035016a22fc0e28ab905fa061c0fa85c90d3e0902151c0a7056e0ecc1bf82a30e321c5c0e288e5059e21945738327122d0b3e01e8ac100de2e92151c08511e6029c15b80bd10ca01c45738bf9013a245c48e8035117e061c363863712be07145a088e4846f20ec04288f3014e02fc00c81fb856e0714472806d037a258c04441c38106246c0fe836b0419063655b8864810b08f4042416f86d6021e1a88916810b029c15b881702de1f043d8871d076a0ee411b875303f60d441ac8357122e246422a848d09221f0c15181d303d2078c4728855117e02140438179031a235c485820b123a13040e1864f0c761aec5bb82630aaa247c2cd866f01d603e45cc42a38f821d4c24887c30f62246c56f836b0a3a177c2b38855123a2a1c10584b1117d07ee3a9883b03f607a40f18855117e02e40bb886504fb082446b41fb90761d4c3d880a712362b7c2e085df104a0a8c16781fb10aa078445f87e9031609f448541fb9236020c1b5833303f50a8e0e781d10fd221541a78be282df129441d834b02de07a442a81e3117e00840e988e500da08dc05382b704720d441ac81bd122e2464327845f0c762c040aa818d054512961a5816f03d221540f188bf0042074c472806d014e0adc0de864f0ca218ec3098b4905722464432834f0412245c46b81770d8d0d2e0b781e910aa078c45f81d311ca08dc032883b06961c3405c886517f20fb6104891d0c86235a1a5c83b117e1fa40bb8461179e235a120c70d00aa1d320b7c0a7046e11fc1208339094a20ec0b781e1117e0fb4472891b056e205c40d896d0c9e18ec5f287e902ee062c1a588d71216081c105848107be0b244a183eb0b3a15242c5416f91ca246c15b816e894b0ce405382b7094a00ac5d3809c894b239448d816f90aa07ec036816f0c9e25645868332848311fc472891b046e029c15b823912da193c328863b0c26090223fc1c5014d111e10c8864857301ac05c80888483019441d8241117e11745f2801b03160554151c90b04c60aaa120c1e112c2215448b806d00320dac047420d92c2245a096c86507ae235a086c91d11ae12f454240a7821a029c3be820d1136050c11e88f3074e0a8c09a89150402226c0a1823d11e60e9c151813513ca019c286812d094a13ac29f412d825a0902151c8650e2202f405d82a2856700ac5b440a7821a1df4053820d8282226a053c0a711e6226c0a1877f16ea1dd2053c77f1136050c05381350412083c106426192721e92106c915040217d45d789e5077a08dc0ae812d0e960acc5b140a79136050c432812504c2029c48a82018eea2d4c3b940a7841a0804103891d11ca235c03780410572029c27e87848573130430c4261860624ec2fb820513ca111c13082b90ee5100e2018401060629ac2f942a39076049e5e18854821b)) (q (ReplayFast.packedGroup 6 0x5bc1a885f7122d00c6217846b1232037c151851b0a6a2474018817100c900c623a84bd08a61b9c5a586370c7e245c30186a70062253435e8499123e154422140a3806e0384051803510aa20ec00c80371236067419c810d10ca02e438c836b122e0d3c48c818302e2065c322890b039e0a1c13d82b911ca21ec480860d01ca17ea0c1c019079a181c30782b8821b20ec01b810d123206f40c1827c837b067419c891b021a24642298037010a10bc067891d0aa61afc35284750a3a12f40de83b506fe140a0dec23d006d067601b803510aa246c042842f049a0ee2086c0a3107600dc01a8855123602140d4853d046e0d3c48b836b0e32014c3a740a3806a215401b891b010a028c12680d981c208da051c037006a215448d833906d2135c48b4037806e028c21c883a814b14c41df40a3806e02dc01a8855123623cc05180a5067213fc48b834f12320654034c06909862192052c03510aa246c1a5820c8147215400c891b11e622fc0c386e700eb18f430982b910ca01a6066889a806f00dc41d88f3006a215448d8085085e07f457f89170ace11fc1dc4037806a215448d88f3003202fc38c836b038607e448b8339069e24642918453032a1fb438f88d7042a14fa01ac03501b200d448d8085085e078445f8037033a122201bc1e1117e0744472842f1076081c5f2863712be14040f088bf17ca18dc4af864103a22394067891d07ba09f201ac035037a00d401588f312360214217809d00ea07d41ab810c806b23cc48d883b006e075c01a88e503f60214217809d00d201c443280bd007a15cc328895f0c36195405280a306fe04941da851b122608d201bc1fb1076246c47988bf030e2f9431f86a70c7a182c00d8085085e07d403a809d006e0ccc48e840b1232148c5b68b6107aa141a205c531163e0ee4432833907a90cce41d818717ca18e432b86370c82147c199436f917e23cc21780d50c3224640c484d30106077447284b3123a14b454483b910ca0ce41a8806f122e1b1c4568637081610dc4af86ab03821a04262836e8967186448c8457031218b419c8351163212cc48b462d8c322464290818907622f341bf8917127a2dfc36346198a6e25e230bc8bf107600f44798187122e2db4528460988ae061c00d863d0c7e182c35383d5163221942f1891c8bcb22fc22b883b11e6061c1dc852d123a029c48b8b6d163212ce36086390d8d0cde45f88f30de2245c22f842f0a6e0ee419c81870036134c0418b03115a18dc31e840b086e19044af860b0d560f54340886506de178c1af891d163627fc19b88e4833b11ac48c8179033a235a244c1d111ca117425f846b1232122419c8351122e16c4363891d0c7e1a9c2a9448988d6246401580d303a223941518535123a11d41238a8d00c62194023897111ad11ae29e835905450d5e0b8802b102e206c06a81d711ca11ac48c817f11ae011c022806306ae1222235c4bf01aa0d642c583b907622a34023851b0a620dfc43288d7123a15cc5ed8b28821b10bc479891b01aa2bfc48b845b03ae2394086833906b212cc48c88650a4615cc584864f12be235c3618655008e2c641188b97123a086c377410d81aa246c1dc83b106fe11ac4328b7b0a3606bc2c58531008e04322c5c02b01aa2cd2259c91b1232114c4798523018e075c47284bf07ca235c10e891d0a7e2c6423a83b50d7e0dfc5e843e588ee126c3538648866f084c46b433393fe235c19980bd0465081e45f883b102e206c0b887e902ee062c29e88d712160ed41dc820909020d541ef833707d61674259858b0416081c1f245538a3a2c5a280c57310c9130e00c82b9131a0f5224bc8bf10aa20ec00c8203069e115c48c43699076006419c88bf06d223cc05f818717ca18f430980598c160224002805886d322fc41d801906720214217834f12321fa45a4863d0c260ae443280cf123a14742f242bb91ca01b42cd840d0576219406585e3123a148426084751636140432786c30d762c6424b857d0326154c56142bb88aa01b42cd8369081a008c40c89770c221834300895f1616070458d8ac111ae10dc261891d0d52086c34e82bb1229159e19c816f08b62c3427f86710b3602ec366806d10ca159c47245f7961a19c4366845b010a10bc2cd8acb00d624740678864888f247422388e48be720f40c4863d0c7e184c35389771632219448e80cb0bc714b454445df8bbe05e413e45df89822c1436345b1819e082c43288d702f20f5c31b86c68b37008c5d8832a8acf0d6410c89191596247229cc1950d86182458c805907aa247401f85078b62219227fc02306d62c344ad809087db215447980bf004622fc0c386c714a218f40028b2484070634042842f07da24645a486370c7a257c30982b910ca033c101891d163623921f6c53b031a021421788171036074c47283ed0112184431d8b0302e205dc0c588d7121614e424083df0b3a2b1a1f6c0b701720ed4432838d07d9135e45f883b00460dac58688ad0ce605dc30a88d70572082443244c98196018a093c8bf0d8e20f409344b188720ee2252cb1b1239123642a802311e6021421788bf091a18f4309897714862192246c6c7107a05c40b9891911ae11844eb447f9236116c4798023010a10bc1d8846b10ca25dc30a860317ce143c48e446b805e010c57081af00c510e606e889a877f) (ReplayFast.packedGroup 6 0xdf445f885506ea245c011801d11e60d9c09386370c7a19043098977011e2194002806d11ca084c46b8173161d00fe10c88e4806b246c01f891908a623cc2918035003a00c41b3805910aa010c48e807511ae05fc23b803711ca0864432808581762bb2021c91b0062007401a803f00b2215404288f312320d9c56586c90d9a1904309804311ae05fc3144043805e00c41b380470332010c0318865016e01ac0464085803a23cc2b3808680b3246c48c836700b2114c479852306ce01d446b817f08ee00dc0eb88e480eb011c0cc8b3680b3246c48c88f3123a01d446b817f15960164364407581aa00bc023819900bd00fe01a801d00c2247448d88f30a3e00fc42a801d006a06bc233802f00620d9c1ac807511ae11e4021886500d602ec4b4808d02f61854485860311de21fc22c891e8087010c264407586b2011c2408063074a12d201fc01d006a00fc030c359014900fe01a801d03ae06bc00e8b2f0b1500de25f80fd0c9100d648d88f3117e00c41b3803510aa00dc46b803f1232148c0c48955097a12fc48e821511c900de01088f308ba00c41b38173115618dc31e863f12be184c3018bd5006d00fe596801c806f25dc43f8446806b246c47988bf08ba0074018836700560ddc06a8917005200d448c8523031222ac45686370c7e0ce432086031596136c48e84bf11ca08644328b0b11ae011c0304035917e00a448d88f308ba00d446b8173115618dc31f864112be180c43f891d006e23945958005162100de10c8b1310c900d602381a50b15007601b8035107623cc018836706ea0df448b8855003a02fc04886110c1a18044ac895f07ce246404288d7007e05f44ff891d00ea2394572844102cd02161be885506ea245c1b3848103362c5419c832b087e2b9401cc1d911c900de01a883b11e600c41b3891b006e215400c80bf0122184430686150c02257c3018bd511ca0d9c01c891d00eb0864432803d042a235c0be8160807321fc565845b08b2246448b891f00720d3c1984037923600c41bb891708b600d441d88f306ce075c47284bf006e2464291860507cd00de01a81d711ca12fc018809911e620ec01b891d06f6119c29880750e3e02140b8819104521ff44b7890b054a1c52042c03511e61c340d6815712161c3c042821f10ca0a54583408591e61bbc18f871480eb11ec298803508ce20ec4798031102e206c05e889b10ca0e3403a839f029204d409884cf139101d64798035107602f4432847b0a62119c25a81ad00aa1ea4116821f063e1e6201bc377122e116c1b3887f0d921b2c320895f12b227fc1f388d71232075c47285730fb2219201ac83b00620d9c01a837d071e0dd448b403580620d9c479891b117e117441d801b030e22ac31f860310fe247431b895f0c8200dc432803d0ae600d44724037917e23cc41d8187003622ac31b8641043a235c01f8160806b08540b088d6806300c401b81e3117e00d4042842f006e00c429d82a306a2245c235891908ae037c1da837f03d22154010818d03a623942d8891d08ea13042ef88651312193c329863b0d76197c5bb85050aaa10dc2db857d0da21aa4135854080b31904314403780ea0ce401a803715fe245c01881ef10aa016448c845511e6021421781d9057501d601a8085085e12c40188035006e07bc42a81d911ca01b457f89170046016448c8085085e146c296891d1636194432986130cbe01d449e80b706fe0ec202cc031006e00d40f78855065e245c0118085085e18641ac80b700b101a6308863b024d00de45f88f3006a00c4042842f06de2154010803706720d6448c84570be500de45f8085006a00c41b78855004223cc2178bcd122e049c246863d0c72146c29b86130cae24644bb818910ca032c44d8231060e054201ac0350062078c41d88bf003600d401881e910aa00dc24b891708be080a01bc035006214ec06c8084806b20ec479803710aa02fc00c803501460ce40538919032a01a441d88f3006a00dc42a8019017e028c0538919032a0ce405f80190062021421781d900ea130c472860d10ca01b44af85e30949029e42a803109a60214245853703b2239403680890c1a257c58d84370d5e1b6420d40a3907623cc01b8855017e0064018803512c2245c02c891916da115429c861100eb0764044806d11c9016642a8031010a10bc29b81d9075e239403680890c1a257c58d891d12ea0e340b8819b025900de01a81ef006100d641d8035006e0ce405b88f3117e061c00d807510aa0fb448b834f1232115c41e85390c7a184402c407591e622fc0c3801b018e21941ea86070c7201d45a4891880eb23cc45f81870de21b1c48b4037810a10bc0188035006e215441d88f3117e061c00d80750d8e2e0a01bc0b71076029c0638865006e185c48c4037807a029c48b88f3117e061c29b83af03ba0dfc36388e50c6e01bc59c4035907623cc45f8031010a10bc01a8855017e028c19c83ed122e0ce41a780368147021438c840d0062134c217871700ee0ee4355853709da1a044d689190e460d041b64035907600c40428035067222fc479842f066e00de48c8609169100d60188085107610bc19b85e5123100c601b803510aa246c042842f0146037c2358919006222fc0d38aff122e0dac03283390bed00c6042842f006e028c2358919006a215448d80310672)))) (q (q (q (ReplayFast.packedGroup 6 0x1b742bd878d0c4e0b4c07d406180c203f43a082d313ba0a6c3b54061891e274c5298746809b050c21d83db082624d402687b902221efa026c557082601542108335009a11cc4e986f9137101362ab84130f9a15ec026804302122642022c39f0f521eb43d380610f5e1cb439c81010826155c52d804480c315ec52a87030d6e29cc022c2dd0ec5006e1c9877500c2051c1d08045082e0e7c00d871f0e161c8438b871b02020a7c24780df114215ec1fb87248037051c00d87ab0f921eec3a18055045a29a406189ef0fa1006e51183d9053e018c4cc82e700d20c3c00d87b880d30a7c3d487390f4e18cc4ed406380d208b40b784310259018638883a1008a0e7c03081770f02018c2bc86eb0efd01861cf87a90f560a7c4ed86650d6e1894030876305b21fec2dd84f080c7270414f806b00c6274c0b74177978e0112031c29f0f721b543df40458eea0e4c3c0806307420e7c3c181770e3e1c4c38b848f053e16d40224177853e05dc02a877f13b6189c24783cb0cc905de1cf877680c71e040bb83a10f06044c388878302f6018c3a0417b873e29341808a61013e13ec2bc829f0aae2abc2c986e1045a1a0c3dc8bc90f5105e6130879e82ef05543ba416f8f5e1f4439287bf0f9a269c14f86e90cf9059e3e587cf0fa61eb439189d30f7905563c187850cce1e02084c1090bfd04560798114826b0a7c5c386e30dfa0f3c54c413190d60c2a051c5b30146022a097c77315561de2046c08d0f1504b63a3873d07021ce2093c24f002904462478a2a821b124c33c87fe81fb1f343a08b5b0f2103ee14d8766808b1fcc02240f180ae0442072c81f1126063c44340e3822e0e1c09740e185de1dca06fc4210b2d03661658a70814f0b5c14f8733014e2e54185406382261c2c116829f02260c441cf86650e722894312806281a7029c3b987110aee1cca063c0a70f020a7c4ed8710814f1dcc33189ad159a1de2052c4fd0ef5028e1008711045a264c27e83930ef502461cd85e70ef5022e18382010e220e0c331808b0ef1023e3888a0b0eb9023626a8b80811713544d68b80810f1f843c040758f0a0a7c4f6877280d71f344f6879080d31f34416874080c70a7c03140618ab60182031c48f00aa0d1a030c0f30be101662bd876100b21e6a02fc1130e6501662ac8a73082a2b12026c557082628ea024c79b16e21e62023c2ed0e6501162098aac8087104c2ab89f8803300b400c404189e6139201fc33914c500e626e843f09c100c623b84988053112c4d54023885a263a010c9d10375006e4ee8740800702340018090800f02d4003804c80330cfc02f4007809202d2002c005000e078c00d8005000e14bc0188367102e206c45f801902e22bdc011883b0416235c0bc891908c20d344ba852b06720d6c1a9859d122e0fac020802908be0cac47286730c2a00e40108854807300ac0698044804722fc0bb8b8c803322fc003801b000a00c41b3837506fa245c42a820511ca008437686c6800f006c0028019107600e40b880311236001c48c803f10aa0d9c06f820f040a2194472806b16561944309897b0046021c0324039800a006c48d80070072246200ec4bf12e100660038919003a235c01880050036246c01f885500320d9c021886500d602e404586110c021aca021c005041e006a01fc03f03c222fa01fc20b11ae05e401cc20b11ae11dc10288e5097e25c416740079236006c002801d11ae001c42a8043007e001400d820511ca01b40188367003200e2021c031000a006c00e88d7000e215448d8367117e01045de88e480830014102801a807f018441d400788f614cc48d81e1117e081447284bf008605c40bb883b041e2194020806f130e193c003803f122d001e01480068087078445f820511ca11ec299820f10ca0f5c31b8be50d8e20ec48b81b3007f0d4c232401d8036082c002401b800a006c0f1801d117d001e31d845f000e055407180f104c603ec43d401d80362474002803106ce07a40e9885511ca06342608bb90041006e48e891b000a00c41b3801b12322b2c364895f003a073c4728b1b00da078442a401d923a00c41b38acb0d92257c3208005117e0074472898910ca082446b817907b90086010897a803b00c41b38acb0d9618ec45f8005003a235c0bc86e703a2215200dc91b123a00140188367003607840d48855007e20ec0e788e500da2c6c3288613011e023401180b7122e0d4c032403f800a078442a803106ce00640e78bbb11c900e65ef808e8037001448d801b107606cc06f803586b2019200dc8bf08ba2474002801b0072215401a88d70412007443288e516660ae201cc45d123a0014018803f11ca00e400d845d06ce08240cf88651312193c329863b12b2180c5f281551526062c13185cd12160ddc48b832b0aba0ce425b891e807f117400e803991ae00d60bb897e803b07fc002c035000a11b400e802f00620df442a8375122e008c47983670072247429684c700c2246422a803f11ca01b4047859b0c220ce4300804311ae2c2c43280cb14c5010e017804703321214031821b072a272201fc00503b200d201cc035000a00c41be885506ea245c0118367007201b452e808e800b00d4018837d10aa0dd448b801d11e601a4002891d006a00c41be885506ea245c01188f306ce25dc047886500da00fa002c0350062) (ReplayFast.packedGroup 6 0x13402487850b6a0bac20783f916a210d435589b3135a2a5c2f5405982a2225202ac2a70ad22a82024c021009a01243c182d70ee60ba4399404985ae1dcc026805500921e0c03385830722103c00d8a310e221dfc2a786b105220a74257874880ab0b5c3b9804d00921e0c05683031276019c11d85b50b061dfc4a383f908521de435a84d3013219a45bc8749054e055c0fb81c70392016c0da8245042a170c2fc404980921e02026c2dd0ee9012602680490f050136010878307f21aac4d68b8707c21dca024c05f05ba012416b87eb07f21aac4d68b8680930b7400d87f4808f226418988b503262282010c77d0037008400d8b4d0036011c01088c90ae203e44ca875d10ee1e0200dc04d008e00841de801b0752018453c84fb073601243cd876101e61e645e2879c8093006c026805508320ea403086f5008e00841de8a7909f60e6c024806300d601d43ed805880eb1f6c3c5406b814a0182031c73b0e722f4c39e40498eca1d8c3b38411064e29fc024868509a6252c53385dc80b301643c440618eea011c026805508320ea4030802107ee0abc050877f0eee2d743c04061875a0136010804d00c2011c464878080c30084026805500c21e040a389a080c325443c040558042011c02682e5146e1e02026c04700361de436b875c808f0b8c0234049864e104403a404780c6008402a840505f201ac031804907520134010805500c2122c1cd894f080229e427d80870b060fbc00d832d0b56011c16b808b124e1e2455587988117029c3cf40878f5a1ef419a8a7f0cea284a02ac2dd00c6021c023404d875a012616e82d70092018c023806b004201343cf87a30f0e104408b85b500aa1e844a7840114f213ec28b842515b21e741ae83ff07090156208859113e20152026c2d70092011c00d80a30f05012600d806b008e0e6403183a7011e013416b82dd08221e8c3d0879d0f0e1654024404d80c6023c1cc804700d601340458782811f00844a78061080214c453c408b8226022a031c2e3008e01ac00d8091011e051403187830eea0e6c09780a78f221ee42da80c280c7008451b8091011e051416b8775008e018c092806b0036031c053877e818f2e2c3e4406380c61f3a051c1250145029651b80208147034c3bf4091875a023e16e8047024a051a045c7930e4216643dd404d954a0082023c0470e66013401040558f320e5c3ce404d8606100c326843a808f011c0a08732808f0b8c01080550116011c18c8736808f008403083ef003601342c1804707220eca045c02100aa018424583ef05ae01ac04587450e6a1c2c026808f0e81022e010806100d61e0c045871109161dcc3bf808f845a14a2045c0670041015602a808b05ba1cda045c0210e5a1dd202ac78305ae1e04388808b00aa1dfa045c01b018d01561d387730eee015409a404d946a128c14282790a99011e253883e804300843c240438ed61a243b3402180420b8405182dd00431e140108043009a0e6c1f786f5083228741d4801b008e1e6c39b879902f21e7453f86850d16252c31a8a710f0e0b643b080f30785011e021804d00420e6c1f786f50832287404580a1008e26bc3998129014a1dfa045c2e3009b1e1401083ad00d61e0c048877e80431e143ba8711009a0084035808b05b6037c1cb875d052a188c079878905d6023a06fc78d0ece0bac2dc829501e626c2045c2e300410136010804d05c60b6c045829501e6080418589b10cc216e40e6879081171dac541875e809b1e143ba871100420e641d382db05c61ddc02a808b0ece1e3414a804c8117010c01083a700d60b6c171877709da0284100830b0116198425682470d06269429f40c39386045c08240218f0a1dd401080a38eba1a3c3c1408b85560194045883881430a543ae408b80a60902010c2d70142022c010871081170b5c00d878301161dfa010c04307de0e9c100877700aa04c4148829d093a1d240ab84ad083e091c4de81c9004216040fb40a18b6616e43ca408f8b7226c203ac3350cfd016620880f3064e1b945084043811e173402180590fa201d43b680f90ae215740798a650d1a254c16a879310d2050c5388742811f016402182e11001010e02c82e1008601d42b887d30aae03e45be888480eb0b7402c40438af601ac02c830708220b742b880750b66010c2ab85d114561bcc37e89b30cd6293c5b883c108ea0ca45b9831b11fa14840c9849b0d4e196c593407593ea1dba035c01b0ef101a625d834480b31dd43c0807500d21fdc034801b00d60b5c02c87a480d701a416d87a280d30b6c0aa401b8746006a031c7a3101e1e52030c58307de26a414285ac808b1f543eb401b8e22105c00d83ef0876011418a8acf07420e4c28581430efe1dec54582d50f0a1ccc3b980a101c2038a022c7750e22006c022841707de10ec0a3839307420e7c4a88bbf07de0b943bf87770ef6018427d8bf280c308b42c1883f021a12a43a440458eea01141cf85130e221ddc02a875d011e0a5408a404d85d616e40984045808a0ff400d40458f06144c3c2877505ae028a00dc3930f02006c17083a10036011402687110ef61cb439983350842040405089dd14a618ac2c783d0809b006c1d08045082e0e7c0b3804d0e3e1c6c2118725091e0cd42bd868714aa1adc512870713b2042c34c404d809a01843dc873d0f7e)) (q (ReplayFast.packedGroup 6 0x20d4173806502562e1202dc239000e010c292814880af1e14038840f0f05011e00386de8087001c02f874900861df400380470f061e14207800701561cac3b986d30e660bdc11c805b11220a643ae404380d21cac021877d000e1dcc3c087830f0a272c15083f313f62aa43ae4043800e010c17d805704960c8a02bc7810efa1dfc38882a100ad011e12580468147001c17c8b6480871c443c0877d1516010a038c6d30ee501a617c80de80bf006c5db4057886e039435683cf16bd010e50689cd086d001e154805f0492001c00d814500e20eb41d4832107360be43a482a5105e2684148877900861f2c3d6876f0f7a124c19a89e880871ddc02b832700860f0c07880690d21010e079804316f901c6038875700e2017c003801b07521d340518097074611bc25c849514321d3a051c3a90e9a1d641d1874f0b220eb43aa40718f02017c003814500360a4403880970746288c1d4846f06aa1ddc5aa877880e3051400d824906420b9c038878313c61e12038c145003624fa003c77d00be01c404b80a3000e0a9414887490efe03ec3c040078efa028c02f80710f0a038c3ae80070ee60a4439980c101e60cf2051cb4d00e101de09f824900ed01c6038804d000901c6053807081231ccc20789de80ef0bdc02d4071800e1dca02fc05f05521d22033c77317ea1e0a02fc05f00ee02c405a824b09da02441d380a3168a16f44e3828900ce1c142408070816b017c03b80b1054a001c5a681050e2202d43c0829101ae1dfc0558733092219dc09c877a816b02d411c80c6820b2cec02f407781620a9402f8291020a092c27680a3168a158c284853f09162d343c0877d139601da082c2a505222d343c0877d0efe03ee4e580e4816303ec02f80b105c2092c1ce40fb847203e43ae80f30e221dfc115887281cb124403bca21086d017e11c8077000e017c063801b0522039418b87730f0a030448a40e580360c8417387110ee62504399405f80be0a94464405f8472017a06bca71020218ba02fc077000e017c0638ba280bf01dc02f80b100360e9c502850d1466271c2e285c30b12278453a83a102ba14fc0fe807110262cc202fc0770156017a060c2ef0e6502d63c987130f2e1e4439a857b145902c60b882b081572514388407784721df43c1800701560a9403b8007015602c43c180ab054a1e0420787110efe10dc4e688ce81630be40268171140a0c8455384070b8605241f48589027a20fc0588b8914ea05740388a3d03f902ae3b980a78f061a5c3ae409f90de21cc0c4888081270394094881d032a2222003c2f1000e024c2e0811a81270bc400382d5015501c608280fb173a22ba003c2d5013e0bc40e282390592024c15480710eb2001c3f282a9022a01c405a81c505aa0bc416480c10eb501c616a82f1038a0b2411c809f00e2024e0a283ad0222029c128827b139e024c0fa8b91098e12141cd8518814f027c17882d5038a047452b8af280e30b5417881c5059208e404f82a9022a001c05a825104a609ec0f981f5024201c405380d70136031c09140d7843a1ae204dc1c5152a2d64224809b02d902d6579800785aa0bc40e282c9023a08e404f84270552253c15283ef0286035c0978007071a04c2003c827016a04b40034131952a2d64222844b0902161444e412f904e089c1108485166e0144096c0111795048e03884ef10260e6405a4121844e048427585088243089c1108485098e2cdc28c83931025045617882d5038a08e404f82a90e5a171c4d182ff0dfe297c2fa812d0562161c28889bf022a048454f410581f620ac0b9883081f720d45ce88b681af048c0098104813f027c3be40c18472071416a829104f607d420984d301f5027e09782f3023e0aa416a80d7054a071411c8ad315aa003449d8a77013e020c3c183f90d6a187c38880c100a61d2206bc12f01ae1e143c182d505e60714164823905520a4420782b104f607d426980fb0f0104be097877c81f715ec2d980fa825f1e0c09782a505221ccc3ae810113cd04be3c180d700ef0a4403b40fb8aae173a03bc40f0f0201dc4e580fa81af0b542e38ab905ea297c2c385890b8e17d416a812d0552071411c85170a2226fc1668321153e045406b8120825b003c0058ab0825303940c48187104104864098b370c39046e16a81c5157e0484164410985e2042208ac04d11fd044617a8320821b2bbc44b410b84122e4a084c2d513ed04160e58ad481fb02b417e822681c70b8407140fb932e2aba071c2f7027e08fa06fc36317f9034e026833a818f006c08d40c5809a1bea04dc04d0135030e00d8b6a814f031415940a587c60f7a051c04d09d1024600d88cc811f0134145408b809a0b92043c04d071101d6026899e80d7013433d406780362b5a031c28107f501862c28a16809301242b6405f803623ca019c04d02b60a3c01981f280b70c84026c2e300931e0c00d877d05ae1dcc02680490f09013602d840f009a17843c0405b8b6a103c02d851b0b1a018402682eb1502266c02f82910ba6116414e83f908661aa435685790afa15fc4d98a250c4a12ac2f584bd0e221ddc350834880c316d4207805b0a3602dc02682eb1502266c186805f0ba6116414e83f908661aa42be857f136617ac25e82330d761962023c32305ce011a02fc28d0df9016e010878300b60b5c3b9405b8efe) (ReplayFast.packedGroup 6 0x6c003814b0092010a023c047117201dc48440418026002c0f68043000e175c16d8041008a0c1449188c104da240a020c4f314060102010c47b0902088a009c00b03da013402180070042097c4228259138a096c00980ed089a152c2ed8061008a0c1404640618856010428b806081230114046c923118209dc43e40218016006c003814b05b607b40f38007089a0134498804300be0abc03d859f004101ee02180718fde222a010c469148a003e5b3877e8017013400d80070042002c007804d000e01c403389f280e3001c010807b011a13ac05980ad03b6079c00d858100e20fc41d840718116013417e811f05a201c42e485cb011f17bc155408d816602b400d83b480f7003c01080070276022a038c5370b59003e01081db03ce001c0078071089201ec046804d0086022c02f82fd05a2292c11085cb05560abc2348a00811b047c045407b815a01d600d800702a101c6010800700e213ac007802103b6079c003801b0116047c16885c90a1203f40a8400f8042013400d80070017022c17e800b089a01d2005c00703ce076c010808d01160b1c08f804d104e10b400d800b083a1022005c2fd011e138c0038365001e002c009807b130229f4110812714020aba047c50f10d90236010805f00850206003808a80ef09dc43a402189e620fc16d80210086001c1008bb50ee901d6081825c8047008c057407185fa022a035c031008501a602682ae806700cc3ed804280671dcc010806900860a54019878480d301ac089806905ce171c4fe878080d70b6c3c140698086040414a8ab280cf02843ba406588b625f2030c40909960d92011c3eb004604cc4a4405f80ba07b4026827504ce11a42f6405d809a03e202dc90f117a238c429883d00af01b45ec4055916e23c413988fc80132264004888a80a710241b0842b0a310126445889704da229a023c26f15e100ce1e48a0e80632e6c445402d830200c2006c293052e1d5a004c273114d001e016800d001201dc00380090066025c3c140078012017c006804d0492001c024831e801b0034016c0470ef900363ae80090066025c3c1800d000e0024019809700be0d0c016400d801200cc003805315360b9c384805f0019014e0048033012e017c0338047806600240038145018500ce02380330efa00240038145168d011e02a80330012014c0238a6d0e65011e029804700660b840048007063a1d0a029c05300aa011c02f80330f02234c3b986d3081a1de2029c04700a600cc004805b00ba015c3a38a6d0fa101763b88ba10e61016e023805f0066016c02b805d05ce1e5c59e89530d5224cc3e888d30f690176170806880b7017c029803300b60b9c3af8b3d12a61aa4499877101521d9202dc6950ee1011e02d805f00660b840048007063a1e14023873280b7017c019869505ce2e8421b86a912a61ccc59e877280af2d3401940558eba014e131803301f20b84310404781c20fd2019c783006601343ae86970066011c16a868f0f2d011e019804d119200cc16a801b00ce00cc021c04d0eb900ce0048007063a010c0048033028a1df2021c04300be011c02987950e8a1f4c5a187b280a7014c1fc86ab135a1aa402a85e9011a1e4202ac3f90d5626b43da87cd159a1e5a029c73500a61d02021c043001200cc0a280570f821cfc02a878f008e1f1c06c83950f6d015e023805700860156004824901322824178808110522aec56d815b04a6094404d805d172212144594043801200cc0a2805f0086011c02f8056805b0244016805501c21cd202ac0910f2d014e4a3873a80930b9c00640438f8a1e3c34b8768805b1e0c006c733171e1dca004c02d0092002416f8052801300b402482e1000e08e418f82f705ce017c021855f0aca2114029842708320fbc07c805b00aa161403880a30b5a019424087df012a11c4004800d020e0184401881103222052021c02d00920b840038239063e0bdc02185a7057a052420c83ef08f901562df8a588093010c024805302861cca029c02d05c2001c02982390a49014e0a48042809300b402f8b4d173d010e003802d05c22eda019c007176d00b63c18043014e017c029801b0486001c18f804907de0154051806b13162bec019808f149200b41d3839f00ea24bc27c84cd0189023e2b081570036090c00381b5042203140fa856b125d01ae00383ef01460154121801b02ae023c06982550026003422781c9018a07d42b5809c8093010c12180530036001c18f82e7014e20cc0a1805f009203bc019854f08261dcc1e2868d12a62cf4399403382ae03dc019802d157901260ab80d3009201ac009800d036e0562053c00700be029c02983ef0156010c121801b01f21d7418f82e700b502ae12d88450a9216a2053c75d00a6001c00d890b05361e02051c4a113a9016e1e3898280a7014c02182f715f2017c3ae86970ee5014e029805f0efa015e02b873280a7017c02182f900a6052405180a680a72be454d40438e92016c00d804306360b54026800701561c4402987730f061df42da899d0eba153c14c85a7107222ec0ba40ab80b6006c16a804d014f1dcc3c1877d0eba28fc3c040718b0a0fc424f4069800e27da02fc0070211016e0238043000e016c0a182390f0a1e0c38887330b66017c5518773022e0e843bc84150c620e643bd405f8e22014c3bf80ab063e))) (q (q (ReplayFast.packedGroup 6 0x8ec0fb4001809a077c01788bb001600040af864508a2000c01080dd00390086003801f0006077c02688bb005e002c000864502be114400ec8951146228444f84bf0a46192a001c02f009a000423881df001622ec01c804311d223ac46f801d11da148c0018039005e00040ef88df016e02ec5b4885e80071574001400183be002c02688bb0072066400088e911d6237c4658523010a217c44780c900e9007601c800b11d60d9c1b58aff11cd00060cc81df0002234402688bb11ee11dc0b8801b000e002c47c801d10c2032c02c400183be020c0d5802302e2013445d80070016016c0108051000200cc291803b045e19541eb886701961ca201dc00b000e006c05b8151114500ce005800700da24a425f8af5016e007c4504001801601b40198309045a00ec4948bd50c9e1944300861302c20004044403b8a4611dc4908165043e219a010c05b001601b40ef80830356008c0b8804d1176010c00d803b1252021423b88671642070458d843f125a01541b380cb071a0ec419c802080ab11dc591829709a200b201dc05b03be020c0d5802302e200ec5ea864f0ca61804301816300aa10f202dc00b00da077c04181ab0046066402688bb11b623742918453097e00ec2fe805586ce2bfa01dc04d1176010c0b881990d9e23d449288d908a62f54327895f0d86195401682970461008e01c804d11e2238c00581f7122222ec487852300461914367890c804724442298523097e05c40cc88d508ee008c01b833906ce25845ab403980720154026805b00760754003804312a20abc07c826680b7001c0274055809a03e402d803b80720b6c0ea8007009a211401d82af00a9016e003801b02960754035405180a224ac494851f11ed015e0268a9b009d0156021804d04d209d416189c48077001c026804f15360ef401d4049809a0122029c04d003101465a788f90a3a148c47d404f8096013c3ba80510522006c3be801b086e26dc35682010c4a03fc0874051809a03e4027806710f1013e07980428097010c026801b029603e456840498556169a023c8590a46215a010c021093500e60e28080802b1bdc3654003800600e2007c05d008609d40078463009a00544b3400392ba000a01ec073007a07da022c2950ee90106213880a807b01f403f403b842e29e2014c573017a00f455a8650804705fc1f24021963a1afa00fc01b02a1005e06d80d103ed005616d88448027043444c400f84ce010a006c0eb0a8e22a432381368017013407c800b09ce13d427b84ef03b607b40f881e7000e0de41b8800d001e004c22583bb0a96014c02682c501da0962009c00b009a13dc27a800703ce07c40f681db09de139c006800f0bda010c13a856b0c8e121411080690a2a11ec2428483009a006c01483f1076e032c0dc82aa801f0dc41bc8375009a010c13380471012021c2ba854508120abc02180470a86112c40482670b42003c4e4838d071608841f5804f014a03a40d081070076008a006c00b06e20de41ba84f509ee076c0f681f103ce01340218007001a099c0238809010e15d422585430a8a102403485a1001e088c113804b00a2068401d89730115003e160808a801b002c1b8837906ea13dc0ed81ed03e2079c0268043000e0034225854b0a8e152413a8041055e088c113804b17122cc40d085a5007601e41e980ed00290036005837106f213d427b81db03da079c0268043000e15ac2ba82750c8e096c0108223058a0b1c243816b07a61694156400b801e14b40068013001e079c02680170896007c4e2827f15c62a540d0805f03ce004c00680170896013400f89c504fe2a540078ae30342001c00d800b0296012200fc013001e13b4003801f00830afc045401f800e0134006801f055a05c400980170a92151c2a5800f0a36002c0ed81ed03e2079c021801b0446089c2fc81a30342023402282b700ae0154066804080ab0534020401f8026005c2a5800f0016076c0f380071376015400f822280ab0afc182401f83da004c00b8547001e14dc2a485a507e22dbc0f8800d009a001c15581a1007605a42a589bb09da002c0ed81e70086089c048854b0036095c20e80790029005e0068013001e13ac0ed81e7009a001c53a8647011d0036007804d0026005c02181ed009a004c00680e704e9003600785370019005e27584ed0bd90036009800f09d613b4026801712ce07b40f381bb000e003c276804d0026005c349808b03da010c0f38055000e076c0f882b700b600343a5401789d613b42f685a68027005c030805d001e13b40058007011614dc296851b03b607b40f881e70086006c00382b7029a02dc1d58012802f01740f6806a8027004c00b8a8f003d004e02b8077012608cc32c86550c76257c009826b02a6115c4404013802622c2049c09f04d623140ca882a80ef21444708837120e24140ca8afc80c3017400581ed0086006c003803101ba053a02fc4ed000e022c15b853703b607b40f881e700af23dc45b884f11be20d402b8b48809314b429b851b03b607b40f881e70126010641188a5111e1a6c421401392ca06fc2608846801f0104021805f001e01840ed81e7009a001c009822503460aaa009c04d0082003c03b80070026002c0f6804300362fa402440778b3e15ba007c0610016079c00d80070296003a030c041148a11a4009800b03da) (ReplayFast.packedGroup 5 0x401c8843111e208c00482b70e2202e405f885b112a003c445800b11462eac327863b02161b9a007c0031086000400788228013020400188430002208c004885b01721c42004c5cd0002208c00188430012003e0ef8895017e1c42004c00b114600044118039111e000c421801711160024452800f06ce2a4c365863b0dce08745c9400f8036033a004c64304122232001c0070036054402e81eb008601340388937004200c2000c043009a000c00380010032003c00480f50025003e00c80010006010c00780d1126d003e00780070039003e02180190006099c13a800b000200e4026802311c6205445e891110f212fc012800f12ae020400885d5002a05c451e400f8016000c488800103ca23c400c88bd0072238c00382b7057e015c007896d121e193c0c487008047002c00c80430046231c13888828047010c00c800304ce00040f280070072008c45888b7004e022c15b82bf1182015c184800f12da23144af81930b5d009e00c886f0002079440680391162010c001827504ce002c01585cd05b617642ea8063007a02741b383731186009c22d80650d921b2c4af89590ae60cac01f885c80470064021800304ea00040f2803904e221cc4388807030a12fc01180810baa0052011c00103ca010c1388873030a00e443880190006099c00382b7057e21f402b8309001e25b4440895f0b5d005622e80430032000c1338275001600040f2802b0b9a0b6c2ec8063007a02741b3837309be168c00a401d885a010200cc1eb0003001c00180010072010c0268805109a214c00c81df005e22ec427885700162164023801d1096066423885a70649007622984bf032611dc5908649006e2cac0df86030d4e0d7c08c84d9005a105429340198002000c4298043009a212413882651082039c4284003800e000c06a8019009a0074010c5470c8e015c157401d8006007c0f5805d00d5006600c801f0086017400181eb00e1006600181eb00ba034403d4003800e000a00bc0390039003602689948013034400f4003809a0aac01c81b103560072000c03901060004001800b03ee005c0d88053001a00e4041800b000207dc00b81b10012001c0018043009a006c0a680310a8e191c02b82ac801b00e4041800b000207dc00b81b10006013400c80170012006c003800302a20034000806a802f001c00180010086005c00f8012802f001c001801b02a200240008043050624da004c0390106002c00081f7000e005c02680090362012415a4009800e000c0008043003e002200bc0390106002c00081f7036600d4001c00b0006000401c80171145007600581f68007000401c808309a6)) (q (ReplayFast.packedGroup 1 0x1c00080570606013a000c0070086011400481250016000c0008039001a244441c88e3047602b4478886300de00a2004c0070095000e003801f0006) (ReplayFast.packedGroup 0 0x50012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17265 : (runProg 6 (evenMask 217) (s17265,get4 s17265 0) p17265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h27 h30 h64 h76 h78 h87 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4141 u14 14) u27 27) u78 78) u91 91)
  have u81 := (R (R (R (R Z4142 u14 14) u27 27) u78 78) u91 91)
  have u33 := (R (R (R (R Z4143 u14 14) u27 27) u78 78) u91 91)
  have u97 := (R (R (R (R Z4144 u14 14) u27 27) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z5090 u14 14) u22 22) u27 27) u78 78) u91 91)
  have u42 := (R (R (R (R (R Z5132 u14 14) u27 27) u78 78) u91 91) u106 106)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u44 := (R u43 (R u42 (R u12 Z2246 12) 42) 43)
  have good : Claims4 f s17265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5705 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u87 Z1176 87),(R u109 Z2316 109),Z3322⟩,⟨⟨Z244,(R (R Z7286 u64 64) u128 128),Z244,Z244⟩,Z1340,(R u113 Z2605 113),Z3672⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,Z1614,(R Z2809 u23 23),Z3881⟩,⟨Z998,(R Z2017 u40 40),(R u107 Z3028 107),(R (R (R (R Z5135 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6774 u16 16),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u87 Z1195 87),(R u45 (R u43 Z2393 43) 45),Z3432⟩,⟨⟨Z309,(R (R (R Z7391 u16 16) u64 64) u128 128),Z309,Z309⟩,(R u12 Z1433 12),Z2663,Z3735⟩,⟨⟨(R u109 Z663 109),(R (R Z7814 u64 64) u128 128),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1675 u128 128),Z2847,(R (R Z4765 u14 14) u78 78)⟩,⟨Z1023,(R u104 Z2089 104),Z3094,(R (R Z5154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6916 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1236 87),(R u49 Z2495 49),Z3498⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z7467 u64 64) u128 128),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1495,(R u49 Z2694 49),Z3794⟩,⟨Z812,Z1853,(R Z2916 u41 41),(R (R Z5069 u14 14) u78 78)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R u42 (R Z2176 u41 41) 42) u44 44),(R u109 Z3141 109),(R (R Z5183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z7117 u64 64) u128 128),(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1306 u81 81) u91 91),(R u113 Z2549 113),Z3614⟩,⟨⟨(R u104 Z399 104),(R (R Z7587 u64 64) u128 128),(R u104 Z399 104),(R u104 Z399 104)⟩,(R u86 Z1560 86),(R Z2760 u22 22),Z3858⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R u109 Z1918 109),Z2976,(R (R Z5117 u14 14) u78 78)⟩,⟨(R u86 Z1133 86),(R u107 Z2235 107),(R Z3207 u128 128),Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6232 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u87 Z1180 87),(R u109 Z2328 109),Z3353⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z7302 u16 16),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1348,(R u113 Z2617 113),Z3684⟩,⟨⟨(R u12 Z568 12),(R (R Z7732 u64 64) u128 128),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1630,(R u87 Z2817 87),Z3886⟩,⟨Z1002,Z2022,(R u107 Z3042 107),(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6788,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1219,(R u109 (R u107 Z2419 107) 109),Z3439⟩,⟨⟨(R u87 Z329 87),Z7399,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1457,Z2669,Z3758⟩,⟨⟨(R Z747 u16 16),(R (R Z7845 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u42 Z1748 42),(R (R Z2866 u40 40) u64 64),(R (R Z4839 u27 27) u91 91)⟩,⟨Z1028,(R u104 Z2093 104),(R Z3101 u128 128),(R (R Z5161 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6945 u64 64) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u86 Z1241 86),(R u113 Z2511 113),Z3506⟩,⟨⟨Z384,(R (R Z7488 u64 64) u128 128),Z384,Z384⟩,Z1513,(R u113 Z2712 113),Z3810⟩,⟨(R (R Z825 u76 76) u78 78),(R (R Z1863 u40 40) u44 44),(R u113 Z2934 113),(R (R (R (R Z5076 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R u43 Z2221 43),(R u109 Z3150 109),(R (R Z5187 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z7186 u16 16),Z194,Z194⟩,Z1311,(R u113 Z2553 113),Z3619⟩,⟨⟨(R u65 Z443 65),(R (R Z7626 u64 64) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1575,Z2771,Z3862⟩,⟨(R u87 Z968 87),Z1950,Z2987,(R (R Z5122 u14 14) u78 78)⟩,⟨(R u86 Z1137 86),(R u107 Z2240 107),(R Z3234 u64 64),(R (R Z5595 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6490 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1185 87),(R u45 (R u42 Z2334 42) 45),Z3375⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z7333 u16 16),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,Z1413,Z2646,Z3712⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z7765 u64 64) u128 128),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u87 Z2828 87),(R (R (R (R Z4756 u14 14) u27 27) u78 78) u91 91)⟩,⟨Z1006,Z2048,(R (R Z3073 u44 44) u64 64),(R (R Z5144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6805 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1223 u22 22) u23 23),(R (R (R Z2456 u40 40) u44 44) u64 64),Z3464⟩,⟨⟨(R u87 Z343 87),(R (R Z7422 u64 64) u128 128),(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R Z1463 u76 76) u91 91),Z2675,Z3762⟩,⟨Z752,(R (R Z1781 u97 97) u106 106),(R u104 Z2872 104),(R (R Z5060 u14 14) u78 78)⟩,⟨Z1032,(R u104 Z2097 104),Z3105,(R (R Z5167 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6991 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1286,Z2522,Z3524⟩,⟨⟨Z390,(R (R Z7511 u64 64) u128 128),Z390,Z390⟩,Z1518,(R u113 Z2719 113),Z3818⟩,⟨(R (R Z829 u76 76) u78 78),(R u104 Z1876 104),Z2947,(R (R Z5081 u14 14) u78 78)⟩,⟨(R u86 Z1124 86),(R (R u43 (R Z2225 u41 41) 43) u44 44),(R (R Z3181 u30 30) u64 64),(R (R Z5191 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7226 u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1321,(R u113 Z2557 113),Z3639⟩,⟨⟨(R u42 Z469 42),(R (R Z7651 u64 64) u128 128),(R u42 Z469 42),(R u42 Z469 42)⟩,(R u87 Z1600 87),Z2777,Z3868⟩,⟨Z989,(R u104 Z1972 104),(R Z2995 u106 106),(R (R Z5126 u14 14) u78 78)⟩,⟨(R u86 Z1141 86),(R u107 Z2276 107),(R Z3258 u128 128),(R (R Z5656 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1190 87),(R u109 Z2358 109),Z3384⟩,⟨⟨(R u86 Z289 86),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u86 Z289 86),(R u86 Z289 86)⟩,(R u12 Z1427 12),Z2650,Z3718⟩,⟨⟨(R u45 Z638 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z638 45),(R u45 Z638 45)⟩,Z1663,Z2834,(R (R Z4760 u14 14) u78 78)⟩,⟨Z1018,(R u104 Z2083 104),(R (R Z3078 u44 44) u64 64),(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6847 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u87 (R u86 Z1229 86) 87),(R u104 Z2476 104),Z3489⟩,⟨⟨Z354,(R (R Z7443 u64 64) u128 128),Z354,Z354⟩,Z1477,Z2679,Z3767⟩,⟨Z774,Z1837,Z2879,(R (R Z5064 u14 14) u78 78)⟩,⟨Z1038,(R u104 Z2101 104),(R u45 Z3121 45),(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z7033 u64 64) u128 128),Z164,Z164⟩,(R (R Z1301 u81 81) u91 91),(R u49 Z2527 49),Z3547⟩,⟨⟨(R u104 Z395 104),(R (R Z7551 u64 64) u128 128),(R u104 Z395 104),(R u104 Z395 104)⟩,Z1552,(R Z2756 u22 22),Z3829⟩,⟨(R u86 Z922 86),(R u104 Z1882 104),Z2959,(R (R Z5086 u14 14) u78 78)⟩,⟨(R u86 Z1128 86),(R u107 Z2229 107),Z3203,(R (R Z5251 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7256 u64 64) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1334,(R u49 Z2588 49),Z3654⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z7684 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R u87 Z1607 87),Z2781,Z3876⟩,⟨Z993,(R u104 Z1983 104),Z2999,(R (R (R (R Z5130 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1145 86),(R u45 Z2309 45),Z3263,(R (R Z5671 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6026 u64 64) u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 Z1177 87),(R u109 Z2317 109),Z3328⟩,⟨⟨Z247,(R (R Z7289 u64 64) u128 128),Z247,Z247⟩,Z1343,(R u113 Z2612 113),Z3680⟩,⟨⟨(R u107 Z551 107),(R (R Z7711 u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u87 Z1618 87),(R Z2810 u23 23),Z3883⟩,⟨Z999,(R Z2018 u40 40),(R u107 Z3031 107),(R (R (R (R Z5136 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u87 Z1196 87),(R u45 (R u43 Z2394 43) 45),Z3433⟩,⟨⟨(R Z321 u23 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1450,Z2665,Z3738⟩,⟨⟨(R u109 Z664 109),(R (R Z7817 u64 64) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1676 u128 128),Z2853,(R (R Z4766 u14 14) u78 78)⟩,⟨Z1024,(R u104 Z2090 104),Z3098,(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u86 Z1238 86),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3500⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z7473 u64 64) u128 128),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1497,(R u49 Z2699 49),Z3795⟩,⟨Z813,(R (R Z1858 u40 40) u44 44),(R u113 Z2921 113),(R (R Z5070 u14 14) u78 78)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R u42 (R Z2177 u41 41) 42) u44 44),(R u109 Z3143 109),(R (R Z5184 u14 14) u78 78)⟩⟩,⟨⟨⟨Z190,(R (R Z7136 u64 64) u128 128),Z190,Z190⟩,Z1307,(R u113 Z2550 113),Z3615⟩,⟨⟨Z406,(R (R Z7596 u64 64) u128 128),Z406,Z406⟩,(R u86 Z1563 86),(R u86 Z2764 86),Z3859⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R u109 Z1925 109),Z2979,(R (R Z5118 u14 14) u78 78)⟩,⟨(R u86 Z1134 86),(R u107 Z2237 107),(R Z3208 u128 128),(R (R Z5353 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1181 87),(R u45 (R u42 Z2330 42) 45),Z3357⟩,⟨⟨(R Z269 u14 14),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1354,Z2628,Z3688⟩,⟨⟨(R u12 Z573 12),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u87 Z2820 87),(R (R Z4751 u14 14) u78 78)⟩,⟨Z1003,(R u104 Z2028 104),(R Z3047 u91 91),(R (R Z5140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6792 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,(R u109 (R u107 Z2420 107) 109),Z3460⟩,⟨⟨(R u87 Z332 87),Z7401,(R u87 Z332 87),(R u87 Z332 87)⟩,(R (R Z1460 u76 76) u91 91),Z2671,Z3759⟩,⟨⟨(R Z748 u16 16),(R (R Z7847 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1754 u33 33),Z2867,Z4859⟩,⟨Z1029,(R u104 Z2094 104),Z3102,(R (R Z5162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6958 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u86 Z1242 86),(R u113 Z2512 113),Z3517⟩,⟨⟨(R u104 Z386 104),(R (R Z7500 u64 64) u128 128),(R u104 Z386 104),(R u104 Z386 104)⟩,Z1514,(R u113 Z2713 113),Z3813⟩,⟨(R (R Z826 u76 76) u78 78),(R u104 Z1869 104),(R u113 Z2937 113),(R (R Z5078 u14 14) u78 78)⟩,⟨(R u86 Z1076 86),(R u43 Z2222 43),(R u109 Z3151 109),(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1315,(R u113 Z2554 113),Z3620⟩,⟨⟨(R u65 Z446 65),(R (R Z7629 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1576,(R u86 Z2773 86),Z3863⟩,⟨(R u87 Z969 87),Z1962,Z2990,(R (R Z5123 u14 14) u78 78)⟩,⟨(R u86 Z1138 86),(R u107 Z2241 107),(R Z3235 u64 64),(R (R Z5653 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6532 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1186 87),(R u45 (R u42 Z2335 42) 45),Z3378⟩,⟨⟨(R u86 Z276 86),(R Z7338 u16 16),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1424,Z2647,Z3713⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z7768 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1653,(R u87 Z2831 87),(R (R Z4757 u14 14) u78 78)⟩,⟨Z1007,(R u104 Z2077 104),(R (R Z3075 u44 44) u64 64),(R (R Z5145 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6824,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1224 u22 22) u23 23),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3465⟩,⟨⟨(R u87 Z346 87),Z7424,(R u87 Z346 87),(R u87 Z346 87)⟩,(R (R Z1464 u76 76) u91 91),Z2676,Z3763⟩,⟨Z755,(R (R Z1782 u97 97) u106 106),Z2873,(R (R (R (R Z5061 u14 14) u27 27) u78 78) u91 91)⟩,⟨Z1034,(R u104 Z2098 104),(R u45 Z3108 45),(R (R Z5170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z7000 u64 64) u128 128),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1287,(R u49 Z2523 49),Z3525⟩,⟨⟨Z391,Z7526,Z391,Z391⟩,Z1546,Z2734,Z3825⟩,⟨(R (R Z906 u17 17) u22 22),Z1879,(R u42 Z2949 42),(R (R Z5083 u14 14) u78 78)⟩,⟨(R u86 Z1125 86),(R u107 Z2226 107),(R (R Z3182 u30 30) u64 64),(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7237 u64 64) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1322,(R u113 Z2558 113),Z3641⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,Z1601,(R u86 Z2778 86),Z3873⟩,⟨Z990,Z1976,(R Z2996 u106 106),(R (R (R (R Z5127 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1142 86),(R u45 Z2297 45),(R Z3260 u128 128),(R (R Z5662 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u87 Z1192 87),(R u109 Z2363 109),Z3388⟩,⟨⟨(R u86 Z292 86),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u86 Z292 86),(R u86 Z292 86)⟩,(R u12 Z1429 12),Z2651,Z3719⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1665,Z2840,(R (R Z4761 u14 14) u78 78)⟩,⟨Z1019,(R u104 Z2084 104),Z3082,(R (R Z5149 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z6855 u30 30) u64 64) u128 128),Z87,Z87⟩,(R u87 (R u86 Z1230 86) 87),(R Z2484 u128 128),Z3491⟩,⟨⟨Z356,Z7448,Z356,Z356⟩,Z1480,Z2680,Z3769⟩,⟨Z775,Z1840,(R u104 Z2882 104),(R (R Z5065 u14 14) u78 78)⟩,⟨Z1041,(R u109 (R u107 Z2140 107) 109),(R u109 Z3134 109),(R (R Z5175 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,(R (R (R Z7067 u16 16) u64 64) u128 128),Z173,Z173⟩,(R (R Z1302 u81 81) u91 91),(R u49 Z2528 49),Z3551⟩,⟨⟨Z396,(R (R Z7560 u64 64) u128 128),Z396,Z396⟩,(R u86 Z1554 86),(R Z2757 u22 22),Z3830⟩,⟨(R u86 Z926 86),Z1883,(R u42 Z2962 42),(R (R Z5087 u14 14) u78 78)⟩,⟨(R u86 Z1130 86),(R u107 Z2230 107),Z3204,(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1335,(R u113 Z2602 113),Z3656⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z7686 u64 64) u128 128),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1608,Z2787,Z3877⟩,⟨Z994,(R u104 Z1984 104),(R u43 Z3005 43),(R (R (R (R Z5131 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1146 86),(R u45 Z2310 45),Z3317,(R (R Z5679 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6099 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1178 87),(R u109 Z2325 109),Z3339⟩,⟨⟨Z251,(R (R Z7292 u64 64) u128 128),Z251,Z251⟩,Z1346,(R u113 Z2614 113),Z3682⟩,⟨⟨(R u107 Z556 107),(R (R Z7726 u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1621 u91 91),(R Z2813 u23 23),Z3884⟩,⟨Z1000,(R Z2020 u40 40),(R u107 Z3033 107),(R (R (R (R Z5137 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6779,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u87 Z1197 87),(R u45 (R u43 Z2395 43) 45),Z3434⟩,⟨⟨(R Z323 u23 23),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1452,Z2667,Z3739⟩,⟨⟨Z724,(R (R Z7826 u64 64) u128 128),Z724,Z724⟩,(R Z1677 u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z4767 u14 14) u78 78)⟩,⟨Z1025,(R u104 Z2091 104),(R Z3099 u128 128),(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u86 Z1239 86),(R u113 Z2506 113),Z3501⟩,⟨⟨Z380,(R (R Z7482 u64 64) u128 128),Z380,Z380⟩,Z1498,(R u49 Z2700 49),Z3799⟩,⟨Z823,(R (R Z1859 u40 40) u44 44),(R u113 Z2924 113),(R (R Z5071 u14 14) u78 78)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R (R u42 (R Z2178 u41 41) 42) u44 44),(R u109 Z3145 109),(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z192 u76 76),(R Z192 u76 76)⟩,Z1309,(R u113 Z2551 113),Z3616⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1568 u78 78),(R u86 Z2769 86),Z3860⟩,⟨(R (R Z959 u17 17) u23 23),(R Z1939 u97 97),Z2983,(R (R Z5119 u14 14) u78 78)⟩,⟨(R u86 Z1135 86),(R u107 Z2238 107),(R Z3210 u128 128),(R (R Z5360 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6346 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1183 87),(R u45 Z2331 45),Z3372⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,Z1355,Z2635,Z3707⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z7753 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u87 Z2822 87),(R (R Z4752 u14 14) u78 78)⟩,⟨Z1004,(R u104 Z2032 104),Z3052,(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6794,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1221,(R u109 (R u107 Z2421 107) 109),Z3462⟩,⟨⟨(R u87 Z334 87),Z7406,(R u87 Z334 87),(R u87 Z334 87)⟩,(R Z1461 u91 91),Z2672,Z3760⟩,⟨⟨(R Z749 u16 16),(R (R Z7850 u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,(R (R Z1778 u97 97) u106 106),(R u104 Z2869 104),Z4888⟩,⟨Z1030,(R u104 Z2095 104),(R Z3103 u128 128),(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6970 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u86 Z1243 86),(R u113 Z2515 113),Z3519⟩,⟨⟨(R u104 Z388 104),Z7502,(R u104 Z388 104),(R u104 Z388 104)⟩,Z1516,(R u113 Z2714 113),Z3816⟩,⟨(R Z827 u78 78),Z1873,Z2942,(R (R Z5079 u14 14) u78 78)⟩,⟨(R u87 Z1082 87),(R u43 Z2223 43),Z3158,(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7195,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1316,(R u113 Z2555 113),Z3632⟩,⟨⟨(R u65 Z449 65),(R (R Z7632 u64 64) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1582,(R u86 Z2775 86),Z3864⟩,⟨(R u87 Z981 87),(R Z1964 u40 40),(R Z2993 u106 106),(R (R Z5124 u14 14) u78 78)⟩,⟨(R u86 Z1139 86),(R u107 Z2273 107),(R Z3236 u64 64),(R (R Z5654 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6566 u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u87 Z1187 87),(R u45 Z2337 45),Z3380⟩,⟨⟨Z277,(R (R (R Z7342 u16 16) u64 64) u128 128),Z277,Z277⟩,(R u12 Z1425 12),Z2648,Z3715⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1654,(R u87 Z2832 87),(R (R Z4758 u14 14) u78 78)⟩,⟨Z1008,(R u104 Z2079 104),(R Z3076 u44 44),(R (R Z5146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6828 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1225 u22 22) u23 23),(R (R (R Z2459 u16 16) u40 40) u64 64),Z3467⟩,⟨⟨Z348,Z7429,Z348,Z348⟩,(R Z1465 u76 76),Z2677,Z3764⟩,⟨Z758,(R u43 Z1789 43),(R u104 Z2876 104),(R (R Z5062 u14 14) u78 78)⟩,⟨Z1036,(R u104 Z2099 104),(R u45 Z3115 45),(R (R Z5171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1290,(R u49 Z2525 49),Z3545⟩,⟨⟨(R u104 Z392 104),(R (R Z7530 u64 64) u128 128),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u86 Z1547 86),Z2748,Z3826⟩,⟨(R (R Z908 u17 17) u22 22),(R u104 Z1880 104),(R u42 Z2956 42),(R (R Z5084 u14 14) u78 78)⟩,⟨(R u86 Z1126 86),(R u107 Z2227 107),Z3191,(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7247 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1323,(R u49 Z2576 49),Z3652⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z7672 u64 64) u128 128),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1602,(R u86 Z2779 86),Z3874⟩,⟨Z991,(R u104 Z1981 104),(R Z2997 u106 106),(R (R (R (R Z5128 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1143 86),(R u45 Z2300 45),(R Z3261 u128 128),(R (R Z5667 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6764 u16 16),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u87 Z1193 87),(R (R Z2381 u78 78) u106 106),Z3392⟩,⟨⟨(R Z295 u78 78),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u12 Z1430 12),Z2659,Z3722⟩,⟨⟨(R u109 Z659 109),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1672,Z2841,(R (R Z4763 u14 14) u78 78)⟩,⟨Z1021,(R u104 Z2085 104),Z3087,(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6902,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 (R u86 Z1231 86) 87),(R u49 Z2490 49),Z3495⟩,⟨⟨Z359,(R (R Z7452 u64 64) u128 128),Z359,Z359⟩,(R Z1489 u30 30),(R u49 Z2682 49),Z3773⟩,⟨Z776,Z1841,(R u104 Z2885 104),(R (R Z5066 u14 14) u78 78)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),(R u109 (R u107 Z2141 107) 109),(R u109 Z3137 109),(R (R Z5176 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z7081 u64 64) u128 128),Z179,Z179⟩,(R (R Z1304 u81 81) u91 91),(R u49 Z2529 49),Z3591⟩,⟨⟨(R u104 Z397 104),(R (R Z7563 u64 64) u128 128),(R u104 Z397 104),(R u104 Z397 104)⟩,(R u86 Z1556 86),(R Z2758 u22 22),Z3833⟩,⟨(R u86 Z927 86),(R u45 Z1892 45),(R u42 Z2965 42),(R (R (R (R Z5115 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1131 86),(R u107 Z2232 107),(R Z3205 u128 128),Z5267⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7271 u64 64) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1337,(R u113 Z2603 113),Z3660⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z7687 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R u87 Z1612 87),Z2795,Z3878⟩,⟨Z995,(R u104 Z1985 104),(R u43 Z3011 43),(R (R (R (R Z5133 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1147 86),(R u45 Z2311 45),Z3318,(R (R Z5688 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6230 u64 64) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u87 Z1179 87),(R u109 Z2327 109),Z3352⟩,⟨⟨Z260,(R Z7295 u16 16),Z260,Z260⟩,Z1347,(R u113 Z2616 113),Z3683⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z7731 u64 64) u128 128),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1625,Z2815,Z3885⟩,⟨Z1001,(R Z2021 u40 40),(R u107 Z3037 107),(R (R Z5138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6781,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u87 Z1198 87),(R u109 (R u107 Z2409 107) 109),Z3437⟩,⟨⟨(R Z326 u23 23),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z326 u23 23),(R Z326 u23 23)⟩,Z1454,Z2668,Z3756⟩,⟨⟨(R Z746 u16 16),(R (R Z7829 u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u42 Z1742 42),(R (R Z2865 u40 40) u64 64),Z4789⟩,⟨Z1027,(R u104 Z2092 104),(R Z3100 u128 128),(R (R Z5158 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u86 Z1240 86),(R u113 Z2508 113),Z3505⟩,⟨⟨(R u104 Z383 104),(R (R Z7485 u64 64) u128 128),(R u104 Z383 104),(R u104 Z383 104)⟩,Z1499,(R u113 Z2708 113),Z3800⟩,⟨(R (R Z824 u76 76) u78 78),(R (R Z1862 u40 40) u44 44),(R u113 Z2928 113),(R (R Z5072 u14 14) u78 78)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R (R u42 (R Z2179 u41 41) 42) u44 44),(R u109 Z3147 109),(R (R Z5186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z7169 u64 64) u128 128),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1310,(R u113 Z2552 113),Z3618⟩,⟨⟨(R u65 Z440 65),(R (R Z7617 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1572,(R u86 Z2770 86),Z3861⟩,⟨(R (R Z960 u17 17) u27 27),Z1943,Z2985,(R (R Z5120 u14 14) u78 78)⟩,⟨(R u86 Z1136 86),(R u107 Z2239 107),(R Z3232 u64 64),Z5373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6348 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1184 87),(R u45 Z2332 45),Z3373⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1359,Z2645,Z3708⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z7762 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,(R (R Z1650 u16 16) u64 64),(R u87 Z2823 87),(R (R Z4755 u14 14) u78 78)⟩,⟨Z1005,Z2038,Z3061,(R (R Z5143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6801,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1222 u22 22) u23 23),Z2435,Z3463⟩,⟨⟨(R u87 Z340 87),(R (R Z7410 u64 64) u128 128),(R u87 Z340 87),(R u87 Z340 87)⟩,(R (R Z1462 u76 76) u91 91),Z2674,Z3761⟩,⟨Z750,(R Z1780 u97 97),Z2870,(R (R Z5057 u14 14) u78 78)⟩,⟨Z1031,(R u104 Z2096 104),(R Z3104 u128 128),(R (R Z5164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6981 u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3521⟩,⟨⟨(R u104 Z389 104),Z7507,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1517,(R u113 Z2718 113),Z3817⟩,⟨(R Z828 u76 76),(R u104 Z1875 104),Z2946,(R (R Z5080 u14 14) u78 78)⟩,⟨(R u86 Z1122 86),(R u43 Z2224 43),(R Z3179 u64 64),(R (R Z5190 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7201 u64 64) u128 128),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1317,(R u113 Z2556 113),Z3635⟩,⟨⟨Z459,Z7647,Z459,Z459⟩,Z1588,(R u86 Z2776 86),Z3866⟩,⟨(R (R Z986 u81 81) u91 91),(R Z1967 u40 40),Z2994,(R (R Z5125 u14 14) u78 78)⟩,⟨(R u86 Z1140 86),(R u107 Z2274 107),Z3237,(R (R Z5655 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z6598 u30 30) u64 64) u128 128),Z35,Z35⟩,(R u87 Z1189 87),(R u109 Z2357 109),Z3382⟩,⟨⟨(R u86 Z285 86),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u86 Z285 86),(R u86 Z285 86)⟩,Z1426,Z2649,Z3716⟩,⟨⟨(R u45 Z634 45),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1657,(R u87 Z2833 87),(R (R Z4759 u14 14) u78 78)⟩,⟨Z1009,(R u104 Z2080 104),(R (R Z3077 u44 44) u64 64),(R (R Z5147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6838 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u87 (R u86 Z1228 86) 87),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3488⟩,⟨⟨Z353,(R (R Z7433 u64 64) u128 128),Z353,Z353⟩,Z1466,Z2678,Z3765⟩,⟨Z773,(R u107 Z1815 107),(R u104 Z2878 104),(R (R Z5063 u14 14) u78 78)⟩,⟨Z1037,(R u104 Z2100 104),(R u45 Z3117 45),(R (R Z5173 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z7030 u64 64) u128 128),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1299,(R u49 Z2526 49),Z3546⟩,⟨⟨(R u104 Z394 104),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u104 Z394 104),(R u104 Z394 104)⟩,(R u86 Z1550 86),Z2755,Z3828⟩,⟨(R u86 Z920 86),(R u104 Z1881 104),(R u42 Z2958 42),(R (R Z5085 u14 14) u78 78)⟩,⟨(R u86 Z1127 86),(R u107 Z2228 107),Z3202,(R (R Z5248 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7255,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1327,(R u49 Z2579 49),Z3653⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z7681 u64 64) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u87 Z1606 87),(R u86 Z2780 86),Z3875⟩,⟨Z992,(R u104 Z1982 104),(R Z2998 u106 106),(R (R (R (R Z5129 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u86 Z1144 86),(R u45 Z2301 45),(R Z3262 u128 128),(R (R Z5669 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6767 u16 16),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u87 Z1194 87),(R u45 (R u43 Z2383 43) 45),Z3399⟩,⟨⟨Z300,(R (R (R Z7382 u16 16) u64 64) u128 128),Z300,Z300⟩,(R u12 Z1432 12),Z2662,Z3733⟩,⟨⟨(R u109 Z660 109),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1673 u128 128),Z2844,(R (R Z4764 u14 14) u78 78)⟩,⟨Z1022,(R u104 Z2086 104),Z3093,(R (R Z5153 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6910,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1235 87),(R u49 Z2491 49),Z3496⟩,⟨⟨Z365,(R (R (R Z7460 u30 30) u64 64) u128 128),Z365,Z365⟩,Z1493,(R u49 Z2688 49),Z3793⟩,⟨Z811,Z1847,(R Z2888 u128 128),(R (R Z5068 u14 14) u78 78)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R u42 Z2175 42),(R u109 Z3139 109),(R (R Z5177 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z7106 u64 64) u128 128),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1305 u81 81),(R u49 Z2532 49),Z3613⟩,⟨⟨(R u104 Z398 104),(R (R Z7577 u64 64) u128 128),(R u104 Z398 104),(R u104 Z398 104)⟩,Z1558,(R Z2759 u22 22),Z3854⟩,⟨(R Z933 u81 81),(R u45 Z1899 45),Z2973,(R (R Z5116 u14 14) u78 78)⟩,⟨(R u86 Z1132 86),(R u107 Z2234 107),(R Z3206 u128 128),(R (R Z5340 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7277 u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1339,(R u113 Z2604 113),Z3671⟩,⟨⟨Z512,(R (R Z7696 u64 64) u128 128),Z512,Z512⟩,(R u87 Z1613 87),Z2808,Z3880⟩,⟨Z996,Z1996,(R u43 Z3016 43),(R (R (R (R Z5134 u14 14) u27 27) u78 78) u91 91)⟩,⟨(R u87 Z1175 87),(R u45 (R Z2312 u41 41) 45),Z3321,(R (R Z5692 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17265 ok17265)
