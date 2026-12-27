import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s27318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479132) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 900825489865244712) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827885064449117683724) (lf 8781415865796572561416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 9003074047650059616292) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793297612932) (lf 136352529055820) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062944631225090188) (lf 1117009263874179118) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729111) (lf 846753699786522636) (lf 729111) (lf 729111)) (node (lf 66528440393785) (lf 1044949469739221040) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117108257235077) (lf 8855392002071987912728) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950563344404) (lf 9150666041026793046100) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 6241820749) (lf 8707601874500905631764) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 1288063580369010702) (lf 1080977167783411740) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 581699) (lf 1062965521945559082) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 127554087092272) (lf 15638257831) (lf 15638257831)) (lf 3424599))) (node (node (node (lf 1597587) (lf 1080956277062172707) (lf 1597587) (lf 1597587)) (node (lf 92919873962120) (lf 105564659367980) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405532684431) (lf 8707709954294892953608) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946225) (lf 93462246850602) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 24740957888523) (lf 927825091356753944) (lf 24740957888523) (lf 24740957888523)) (node (lf 61027123585067) (lf 9150539923744552026166) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630359) (lf 1098955282677432332) (lf 1630359) (lf 1630359)) (node (lf 16443613373) (lf 8707908135768241799218) (lf 16443613373) (lf 16443613373))) (node (node (lf 10671546515) (lf 105564390883356) (lf 10671546515) (lf 10671546515)) (node (lf 855784546461073558) (lf 122604942196748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843877) (lf 1062930883168043028) (lf 843877) (lf 843877)) (lf 3309867)) (node (node (lf 15100813465) (lf 8264916051025648255006) (lf 15100813465) (lf 15100813465)) (node (lf 8412670170696942895236) (lf 130856849883184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 1071971071261786192) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 123158389325870) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1008911881190768684) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 666609714423037964) (lf 62128917192777) (lf 62128917192777)) (node (lf 7583965233) (lf 8560136020396645777450) (lf 7583965233) (lf 7583965233))) (node (node (lf 13892706443) (lf 8264898033328603856920) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660497452) (lf 1008919579114340430) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16711885013) (lf 936836692953399310) (lf 16711885013) (lf 16711885013)) (node (lf 925793) (lf 7674728343549600366652) (lf 925793) (lf 925793))) (node (node (lf 88520954929289) (lf 116553870065692) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685041835) (lf 1062972117538930708) (lf 12685041835) (lf 12685041835)) (node (lf 1990851) (lf 9002857866071852417044) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 95119098552453) (lf 1008911880251244574) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 6272523563778688778248) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063176) (lf 9002776810074652622884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 116561118781524) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 9150666019036560490540) (lf 33538124849165) (lf 33538124849165)) (node (lf 1990867) (lf 7674584201973245181964) (lf 1990867) (lf 1990867)) (node (lf 16712114419) (lf 103358120001584) (lf 16712114419) (lf 16712114419))) (node (node (lf 936836692953890952) (lf 8264961083723387158552) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 7852236851) (lf 9150593976835685220424) (lf 7852236851) (lf 7852236851)) (node (lf 614427) (lf 747685509006147604) (lf 614427) (lf 614427)) (node (lf 3293453) (lf 8781695128555888640080) (lf 3293453) (lf 3293453))) (node (node (lf 10671579283) (lf 123158187999260) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 1062972118612672548) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 91270202916902) (lf 15638241445) (lf 15638241445)) (lf 3490125)) (node (node (lf 127004935774343) (lf 7379472340983537303592) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560226109437932765320) (lf 738665108900970504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071986469458493610) (lf 9002812838871671652388) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1008913529116033048)))) (node (node (node (node (lf 1106053) (lf 107215269904414) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 1008911880922333224) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 882780298319101960) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 846767993437683750) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885804043) (lf 1117005970372755534) (lf 2885804043) (lf 2885804043)) (node (lf 34637904994347) (lf 900825490804768822) (lf 34637904994347) (lf 34637904994347)) (node (lf 1777875) (lf 1044912086343614476) (lf 1777875) (lf 1777875)) (node (lf 8121032761) (lf 1062977062656868400) (lf 8121032761) (lf 8121032761))) (node (node (lf 954846693886673028) (lf 9150666008041444212760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 122604673695752) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843421) (lf 7010510426915794632724) (lf 1843421) (lf 1843421)) (lf 3522847)) (node (node (lf 105014032031887) (lf 1117009263874179100) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 122607492284464) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 936846589766008882) (lf 16577781927) (lf 16577781927)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 1116999921246863400) (lf 1409359877) (lf 1409359877)) (node (lf 127554691563656) (lf 1116987273641312300) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125265038) (lf 7674728314962298044424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211025) (lf 936842186350526506) (lf 7584211025) (lf 7584211025))) (node (node (lf 9887797112474035109892) (lf 6346391613663047041048) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61027123585039) (lf 109964048302152) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510288981) (lf 8707709956493916209164) (lf 6510288981) (lf 6510288981)) (node (lf 16376496316) (lf 855787287454646328) (lf 16376496316) (lf 16376496316))) (node (node (lf 12282159239) (lf 1080956277062172700) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220062870) (lf 1004407179904008204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892581) (lf 6936777493816350752788) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 303139) (lf 1080950779504082974) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1098994319501459506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 747687701855387684) (lf 136904835915977) (lf 136904835915977)) (lf 3244397))) (node (node (node (lf 13221666949) (lf 107215270101046) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 8855337969871575646252) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448521) (lf 9002677717688710758412) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 7674728333653995716650) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394254614662) (lf 7379472332187444281368) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3691405331) (lf 1080980471687282772) (lf 3691405331) (lf 3691405331)) (node (lf 15101272217) (lf 6936714440123032567822) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 8560226102284798001212) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 105565330522140) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819194011) (lf 1004396186398179364) (lf 12819194011) (lf 12819194011)) (node (lf 7315726437) (lf 8707908119275567382548) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 8412490009117514285188) (lf 954849988058906654) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 7674476113383164837896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579047833768) (lf 855774093315014692) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3441023))) (node (node (node (lf 9740061028098481635332) (lf 123158187999299) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90673421238059478307602444) (lf 109964048269358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632900) (lf 6936723446222775697420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 130849266139184) (lf 16443547861) (lf 16443547861))) (node (node (lf 114359947853960) (lf 105563317436440) (lf 114359947853960) (lf 114359947853960)) (node (lf 4094107685) (lf 1080980466318344268) (lf 4094107685) (lf 4094107685)) (node (lf 1810643) (lf 87970862792724) (lf 1810643) (lf 1810643)) (lf 3375385)) (node (node (lf 1269899) (lf 927851479636181020) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 122606687027238) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 93469226172458) (lf 16443547845) (lf 16443547845)) (lf 3440975)) (node (node (lf 1035920284480454790) (lf 8264916056523206393896) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1071946878650089508) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13086605340)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 8855337967672552390696) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920481182758551622) (lf 6936777487219280986120) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1080995317913796814) (lf 1044926379994841126) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624254603) (lf 1117015863829921888) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 1008911881861857334) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777815) (lf 6936777489418304241676) (lf 1777815) (lf 1777815)) (node (lf 1121531563521933528) (lf 846774590507515954) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080579607) (lf 105563719712796) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 738667310273036300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826975) (lf 7231889370199221420052) (lf 1826975) (lf 1826975)) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 6346436652957855711262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 116011093688368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 882808891795603516) (lf 66528037642313) (lf 66528037642313)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 107215270019116) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 7822239236948668891180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412365) (lf 6272532573176966791180) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 1098971775351783466) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11610988683) (lf 711652309108768792) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943849737030778894) (lf 1080973874617516104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510288969) (lf 8707745985290935238668) (lf 6510288969) (lf 6510288969)) (node (lf 1007727) (lf 1071960072789655608) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 954857684640038940) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 122605076348942) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 1044916484390191124) (lf 1876131) (lf 1876131)) (lf 3227955)) (node (node (lf 1351843) (lf 7822239229252087496734) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 129756532932664) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 6567806592340562624548) (lf 132506789388489) (lf 132506789388489)) (lf 3342703))) (node (node (node (lf 2617319431) (lf 1008913531129298998) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 1116987273641558060) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353737) (lf 882793497290637324) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124957392) (lf 97860293378096) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10805698697) (lf 8855211858086892765208) (lf 10805698697) (lf 10805698697)) (node (lf 16308953267) (lf 1117024661869101168) (lf 16308953267) (lf 16308953267)) (node (lf 9150593986187708924056) (lf 846754799298215950) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3514795) (lf 8707908141265799938108) (lf 3514795) (lf 3514795))) (node (node (lf 972865490711134344) (lf 954863182198259740) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466222497946) (lf 122606552809508) (lf 104466222497946) (lf 104466222497946)) (node (lf 7852630117) (lf 765702107344224292) (lf 7852630117) (lf 7852630117)) (lf 3408201)) (node (node (lf 30239724216359) (lf 8265096195010743402526) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 6936642379230459625480) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 1062939679261065252) (lf 7315742763) (lf 7315742763)) (lf 774708756306296856))) (node (node (node (lf 10268778631) (lf 136352529645688) (lf 10268778631) (lf 10268778631)) (node (lf 103915460059277) (lf 123158187999278) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206549) (lf 6936741460621285212172) (lf 134705007206549) (lf 134705007206549)) (node (lf 974903) (lf 936852081955274800) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 1080969473886650392) (lf 12013723795) (lf 12013723795)) (node (lf 7852204069) (lf 1117024657037197388) (lf 7852204069) (lf 7852204069)) (node (lf 1728715) (lf 1044923084413141012) (lf 1728715) (lf 1728715)) (lf 3490073)) (node (node (lf 10478164980977407000588) (lf 1117002666804314140) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 950357389318963242) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 1044928582776586282) (lf 7449944167) (lf 7449944167)) (lf 3211601)) (node (node (lf 26940786663461) (lf 900812289283047464) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 7674593206973476683784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057873069) (lf 7674692301558441803812) (lf 132507057873069) (lf 132507057873069)) (lf 109964249595932)))) (node (node (node (node (lf 1204363) (lf 774711505823563816) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 8855392010868080934952) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920480632667160590) (lf 1044909887320424456) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974385) (lf 8707709970787567370278) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 774702701744455704) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743847) (lf 1080963973643862070) (lf 34637770743847) (lf 34637770743847)) (node (lf 1827015) (lf 882782497342423052) (lf 1827015) (lf 1827015)) (node (lf 136905708339416) (lf 8707709977384637136946) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10268893331) (lf 1008893184392282140) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 1004396184787566604) (lf 100617327796375) (lf 100617327796375)) (node (lf 8302034753247350751392) (lf 846758097833033748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309863)) (node (node (lf 12953329823) (lf 774706000413687838) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 122609505796144) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820840) (lf 1071960076145508412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 13087801390) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 900825490133680172) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192783) (lf 6051198665889813790732) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 846770192461004842) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43433863667727) (lf 9150296712871999160344) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695672361) (lf 123158187999308) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973286937) (lf 6936642382528994508814) (lf 5973286937) (lf 5973286937)) (node (lf 909375) (lf 1071984262045827128) (lf 909375) (lf 909375))) (node (node (lf 10330573028832560988168) (lf 100059182383132) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8120639513) (lf 122606285127700) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515)) (lf 3522869)) (node (node (lf 3020234789) (lf 900825489194156062) (lf 3020234789) (lf 3020234789)) (node (lf 44535120453701) (lf 1071979319478042684) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 7674611236765148987428) (lf 136905372803273) (lf 136905372803273)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 12886237260) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 8855392013067104190508) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080987069898670280) (lf 6567779557548658819084) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 1044932977064558640) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026907785) (lf 1008889885857529880) (lf 14026907785) (lf 14026907785)) (node (lf 3825623061) (lf 8265096218100487585864) (lf 3825623061) (lf 3825623061)) (node (lf 680011) (lf 8560136005003482988558) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 9003083068043453907004) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 109964048269340) (lf 1946378259) (lf 1946378259)) (node (lf 4094009373) (lf 1004407181514620964) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 846766900637040676) (lf 6778560549) (lf 6778560549)) (lf 3375437)) (node (node (lf 88859811084653856798556166) (lf 9150593953745941037086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 846764700003172360) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 6936777502612443775012) (lf 15906726059) (lf 15906726059)) (lf 105564056256536))) (node (node (node (lf 11342651529) (lf 1117002671837872200) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 131948912148526) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 8707628891700623392780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 1098981670956531760) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 1080947480969445400) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852236821) (lf 8855446074954330406990) (lf 7852236821) (lf 7852236821)) (node (lf 1810525) (lf 738671705970737172) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 10478164998020038557708) (lf 131948912148508) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115624304800) (lf 1004407181917274154) (lf 106115624304800) (lf 106115624304800)) (node (lf 6912794663) (lf 10737877040) (lf 6912794663) (lf 6912794663)) (lf 3473749)) (node (node (lf 31339370061863) (lf 1080956277062221864) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 7010528434717234380808) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177901) (lf 9002857874867945439268) (lf 16175177901) (lf 16175177901)) (lf 116559171977244))))) (node (node (node (node (node (lf 90117) (lf 136352529055772) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 105564391178280) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 74770549178376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 765703199339659302) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 954876383787122766) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 1080987063388209198) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 581655) (lf 855760899175481356) (lf 581655) (lf 581655)) (node (lf 8121131113) (lf 1062963868517138480) (lf 8121131113) (lf 8121131113))) (node (node (lf 83572884127876) (lf 9150539907251877609496) (lf 83572884127876) (lf 83572884127876)) (node (lf 11363716799950965997588) (lf 9150666047623862812768) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 6241820701) (lf 9002749779680795328532) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 1288063580368977934) (lf 1117005965339246620) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1614019) (lf 1062972119015325738) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 129753110380592) (lf 16577847527) (lf 16577847527)) (lf 3539287))) (node (node (node (lf 7158066364012550996100) (lf 1080956280485314600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 954857684640055340) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125297862) (lf 8781496930589865377800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211049) (lf 846770192460939306) (lf 7584211049) (lf 7584211049))) (node (node (lf 42333143932939) (lf 1008889885857382424) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049810447) (lf 8855446061760190873654) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023575) (lf 7231970430594467725324) (lf 2023575) (lf 2023575)) (node (lf 16443482301) (lf 8781695112063214223410) (lf 16443482301) (lf 16443482301))) (node (node (lf 12282159251) (lf 92364077334556) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 950362884863918092) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876645) (lf 1071938082557001748) (lf 876645) (lf 876645)) (lf 3506477)) (node (node (lf 123708011454617) (lf 8855211861385427648542) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276495052932) (lf 950363986925699122) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803303) (lf 1098992669026058320) (lf 136905372803303) (lf 136905372803303)) (lf 3342697))) (node (node (node (lf 11074117765) (lf 131954482479150) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 1080969475228827692) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220488) (lf 6936642381429482881036) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107241) (lf 8707709972986590625834) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 8855193843688383250456) (lf 10671480967) (lf 10671480967)) (node (lf 1369155862660497448) (lf 1080977173152399438) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14564368537) (lf 1071944681774759950) (lf 14564368537) (lf 14564368537)) (node (lf 8121098337) (lf 8560172059089269456956) (lf 8121098337) (lf 8121098337))) (node (node (lf 88520954912905) (lf 123151745138716) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685041819) (lf 116009886548010) (lf 12685041819) (lf 12685041819)) (node (lf 1990819) (lf 7674701299961603538964) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 125905692598437) (lf 1080969474289303582) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 630578717843881992) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 801730896981262372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3416479))) (node (node (node (lf 1122313) (lf 116561320345684) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 105565330522158) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728659) (lf 8560027917512914272268) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 114354578456624) (lf 16443662549) (lf 16443662549))) (node (node (lf 114358739894408) (lf 8855256894083166552088) (lf 114358739894408) (lf 114358739894408)) (node (lf 3422855189) (lf 9150666034429723279432) (lf 3422855189) (lf 3422855189)) (node (lf 1007643) (lf 765699907515662356) (lf 1007643) (lf 1007643)) (node (lf 3326221) (lf 8781713142954398154832) (lf 3326221) (lf 3326221))) (node (node (lf 10671579275) (lf 131954281152540) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 1098994318561935396) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443613413) (lf 91270202982438) (lf 16443613413) (lf 16443613413)) (lf 3539277)) (node (node (lf 127005875298439) (lf 774711499985092648) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 738665109437841416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 846766893926121508) (lf 1941613) (lf 1941613)) (lf 1116999920173121560)))) (node (node (node (node (lf 1138821) (lf 900827138461597726) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 1080969474960392232) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523106831) (lf 936823494652854280) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090831) (lf 1044926379994775590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9597722763) (lf 1008922877850550356) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 105565330702390) (lf 26941189349391) (lf 26941189349391)) (node (lf 1827033) (lf 1062926485121531916) (lf 1827033) (lf 1827033)) (node (lf 113643491687329514818043960) (lf 1071984262045827120) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 116558232961156) (lf 756691601501437980) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307680295) (lf 122604673761288) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810645) (lf 765693303735009300) (lf 1810645) (lf 1810645)) (lf 3178789)) (node (node (lf 8191075032088930599054) (lf 1080987063388209180) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 14160429104) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 103364830920760) (lf 15503777959) (lf 15503777959)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 819749701120606252) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 864791195556429868) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 8560226073697495678984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210993) (lf 1044928579018031146) (lf 7584210993) (lf 7584210993))) (node (node (lf 9887797121270128132100) (lf 6715326495137909162008) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 927851487286640712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973385289) (lf 8781496932788888633356) (lf 5973385289) (lf 5973385289)) (node (lf 16376365244) (lf 882808885621522488) (lf 16376365244) (lf 16376365244))) (node (node (lf 6715326495144419672198) (lf 819749693805658140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 1062965519932293132) (lf 3825655849) (lf 3825655849)) (node (lf 1925349) (lf 8707664924895688933396) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 319523) (lf 864791194616905758) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 116011093688376) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915945) (lf 6936723459416915230756) (lf 136904835915945) (lf 136904835915945)) (lf 3309933))) (node (node (node (lf 13221798021) (lf 107214598144054) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 765699906978791436) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507124990184) (lf 8560172049193664806954) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9597722761) (lf 774702703892070424) (lf 9597722761) (lf 9597722761)) (node (lf 7717969971) (lf 1117009268706312276) (lf 7717969971) (lf 7717969971)) (node (lf 16711885001) (lf 6936723447322287325198) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 8707800054874742849596) (lf 3318163) (lf 3318163))) (node (node (lf 7969714099905612644488) (lf 900819985864507420) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12013887643) (lf 116009482977316) (lf 12013887643) (lf 12013887643)) (node (lf 7852597349) (lf 8781695095570539806740) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 1026913085091496068) (lf 1080950779504328734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877768) (lf 6936615357632695353352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052578913616040) (lf 882795691481890852) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473791))) (node (node (node (lf 9740205152082650513412) (lf 123158390112352) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460059301) (lf 12885524526) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762089264516544363790356) (lf 765688905688498188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498644) (lf 134148203675696) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1204243) (lf 927847086555775000) (lf 1204243) (lf 1204243)) (node (lf 4094107669) (lf 1117009263874179148) (lf 4094107669) (lf 4094107669)) (node (lf 1810635) (lf 846764700808478740) (lf 1810635) (lf 1810635)) (lf 3408153)) (node (node (lf 33537051025429) (lf 954873077803057180) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575607) (lf 1004407181648838694) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 93469226237994) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 8486322021408760414342) (lf 8855211866882985787432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 747672308155727880) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749316948012) (lf 1098968476816965668) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 107214597963804)))) (node (node (node (node (lf 1138823) (lf 1008913529518686238) (lf 1138823) (lf 1138823)) (node (lf 57728186064937) (lf 1008898681950797864) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322785372643846045710) (lf 7674647250169005228040) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 131957436268750) (lf 7231970444888118886438) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10403045515) (lf 1117015865977405536) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 1080969475899916342) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728711) (lf 8707664920497642422284) (lf 1728711) (lf 1728711)) (node (lf 136905708437736) (lf 1062947375842525234) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3691192343) (lf 900806791724777500) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 950349690724188172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 8707628896098669903892) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 10805829785) (lf 864783498035396638) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115941660810297348) (lf 122608163455024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 936852087324147772) (lf 66528037642281) (lf 66528037642281)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 1008913530458210348) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 8264961094718503436332) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434573) (lf 639588116658765836) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 6936777505910978658346) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11610988677) (lf 7822131139562495524888) (lf 11610988677) (lf 11610988677)) (node (lf 26941189365801) (lf 1117002671636545608) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967257) (lf 8560226075896518934540) (lf 8120967257) (lf 8120967257)) (node (lf 1007679) (lf 1098981670956531768) (lf 1007679) (lf 1007679))) (node (node (lf 10330428896601853558792) (lf 1008900880973791260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 1004407180038225934) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 1062930883168108564) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 1368227) (lf 8264961087021922041886) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 129757338239032) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388457) (lf 765702100364902436) (lf 132506789388457) (lf 132506789388457)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1116999922186387510) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 8855364991469339918380) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 1062937482385784844) (lf 15101206729) (lf 15101206729)) (node (lf 132506990739664) (lf 846774590507466800) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14026924169) (lf 9150359763266782461976) (lf 14026924169) (lf 14026924169)) (node (lf 1089971177395601554) (lf 927851479636213832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761931) (lf 7010609502809062080526) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 8781695117560772362300) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711117960) (lf 1008906378532012060) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 103366039781530) (lf 950362886474530852) (lf 103366039781530) (lf 103366039781530)) (node (lf 7315693637) (lf 90170691289124) (lf 7315693637) (lf 7315693637)) (lf 3424585)) (node (node (lf 30239724199943) (lf 8855392005370522796062) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455598217) (lf 7674512142180183867400) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 1071946878650023972) (lf 7449960491) (lf 7449960491)) (lf 878296495538143256))) (node (node (node (lf 11342520455) (lf 109964249628744) (lf 11342520455) (lf 11342520455)) (node (lf 130303739125901) (lf 131954281152558) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 7010528436916257636364) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 1044938474622779440) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1116998270905679896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 8265096221399022469198) (lf 7852204053) (lf 7852204053)) (node (lf 1728667) (lf 1062937482922655764) (lf 1728667) (lf 1728667)) (lf 3522841)) (node (node (lf 10478164998020038606868) (lf 113254932774940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565935550622) (lf 116009885696042) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047274535) (lf 1062942981286101034) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 31338833174565) (lf 92364077383720) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 8560036922513145774088) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726061) (lf 8560136017098110894116) (lf 15906726061) (lf 15906726061)) (lf 13086851100)))) (node (node (node (node (lf 1335435) (lf 878296496611885096) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 8855446054063609479208) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967755) (lf 7231970428395444469768) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 8781496947082539794470) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 83565970948120) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 8855364996966898057270) (lf 25841409253391) (lf 25841409253391)) (node (lf 2023647) (lf 936825693676175372) (lf 2023647) (lf 2023647)) (node (lf 136905574121688) (lf 8781496953679609561138) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10671562903) (lf 1080950779503951900) (lf 10671562903) (lf 10671562903)) (node (lf 135801968418983) (lf 116007872364556) (lf 135801968418983) (lf 135801968418983)) (node (lf 1013431976714764448) (lf 882786895388868628) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326247)) (node (node (lf 15100813471) (lf 6715389548831227346974) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276696404162) (lf 127558314950704) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807456308923179341512744) (lf 1071961175657136190) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 109964249595950) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 105564659613740) (lf 15771984011) (lf 15771984011)) (node (lf 53331750395977) (lf 6272559594774731063308) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161873) (lf 1062942977796014122) (lf 7584161873) (lf 7584161873))) (node (node (lf 9961448981879698046982) (lf 6346436649659320827928) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369121227842879528) (lf 131954281152588) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120901657) (lf 765699907113009166) (lf 8120901657) (lf 8120901657)) (node (lf 1720442135784570942) (lf 1071986461069115448) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 10330573028832560971784) (lf 12885278748) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279021593) (lf 950352989795991572) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 8560136008302017871892) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 3020201989) (lf 105563720089630) (lf 3020201989) (lf 3020201989)) (node (lf 57729259987013) (lf 1062972120357503038) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 8560054952304818077732) (lf 136905372803241) (lf 136905372803241)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 13087801420) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 696403) (lf 738667308461096972) (lf 696403) (lf 696403)) (node (lf 1108019665060905138) (lf 1062947375842476080) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14027071629) (lf 1080947480969199640) (lf 14027071629) (lf 14027071629)) (node (lf 7852204083) (lf 8855392028460266979400) (lf 7852204083) (lf 7852204083)) (node (lf 1007699) (lf 8707709957593427836942) (lf 1007699) (lf 1007699)) (node (lf 3178765) (lf 8781695121958818873412) (lf 3178765) (lf 3178765))) (node (node (lf 1946378251) (lf 12885524508) (lf 1946378251) (lf 1946378251)) (node (lf 1581245) (lf 1004417077119418404) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 1062939682751217700) (lf 15906709733) (lf 15906709733)) (lf 3391821)) (node (node (lf 88859811120682653817520134) (lf 9150666011339979096094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 936836692550746120) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 7231925407792333471780) (lf 16040943819) (lf 16040943819)) (lf 107215269855256))) (node (node (node (lf 13490135177) (lf 113262784528460) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884109) (lf 954876376337989678) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 9002776796880513089548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 936856480001851440) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 7822347312344609701912) (lf 5704458261) (lf 5704458261)) (node (lf 7852040213) (lf 9150593980134220103758) (lf 7852040213) (lf 7852040213)) (node (lf 6510321749) (lf 6567779561946705330196) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 1302559) (lf 136347495530524) (lf 1302559) (lf 1302559)) (node (lf 12953567392) (lf 950367284923760682) (lf 12953567392) (lf 12953567392)) (node (lf 16040927463) (lf 103364830920752) (lf 16040927463) (lf 16040927463)) (lf 3490133)) (node (node (lf 26940786663433) (lf 864791195287994408) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 7231889363602151653384) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 7674728330355460833316) (lf 15906676909) (lf 15906676909)) (lf 116561319460892))))) (node (node (node (node (node (lf 90119) (lf 107212987285534) (lf 90119) (lf 90119)) (node (lf 31339370061861) (lf 927847087629516840) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939107644646129676) (lf 846751500763267080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856700463) (lf 6936741474914936373286) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1006739467) (lf 1008919579315667022) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 1117015860944044078) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 974871) (lf 882782497342357516) (lf 974871) (lf 974871)) (node (lf 8121131065) (lf 1071971067906097200) (lf 8121131065) (lf 8121131065))) (node (node (lf 954846693886673028) (lf 8855446045267516456984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 1004392885984198664) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 747678905762365460) (lf 6241755165) (lf 6241755165)) (lf 3440927)) (node (node (lf 10551816850382935736334) (lf 1008922871206674460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 1071979318270083114) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 134151156957232) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 1089541) (lf 1080956277062393896) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 1008900880973807660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 7674701293364533772296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 855777391849898026) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217674757) (lf 1080947480969052184) (lf 42334217674757) (lf 42334217674757)) (node (lf 61027123585063) (lf 9150593966940080570422) (lf 61027123585063) (lf 61027123585063)) (node (lf 9076798002143725928598) (lf 7674692288364302270476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 15906611389) (lf 8781713126461723738162) (lf 15906611389) (lf 15906611389))) (node (node (lf 10671546503) (lf 954855485616750620) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161174) (lf 1004406080392364044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876647) (lf 1098959680723877908) (lf 876647) (lf 876647)) (lf 3359023)) (node (node (lf 15101075617) (lf 9150359766565317345310) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1062965522482430002) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 6272640672762163413028) (lf 132506789404873) (lf 132506789404873)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 136352529055790) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1116998272247857196) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 7231790286609372577804) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 8781496949281563050026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706439) (lf 6715389545532692463640) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660481064) (lf 1117005970171428942) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 15101272265) (lf 6272631653468280750094) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 8707746011679214305340) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394325) (lf 131948911902748) (lf 119307817394325) (lf 119307817394325)) (node (lf 12684976283) (lf 1004393987374891044) (lf 12684976283) (lf 12684976283)) (node (lf 1597603) (lf 7674728321559367811092) (lf 1597603) (lf 1597603)) (lf 3178821)) (node (node (lf 774711505958748292) (lf 1116998271308333086) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874249) (lf 630578718380752904) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 90163711967268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 123158187999267) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403915789) (lf 954863182198259758) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8707601870102859120652) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 127550328602672) (lf 16712114405) (lf 16712114405))) (node (node (lf 114359947870348) (lf 9150404799263056248856) (lf 114359947870348) (lf 114359947870348)) (node (lf 7852154917) (lf 1080977167783411788) (lf 7852154917) (lf 7852154917)) (node (lf 12765696388744587329562) (lf 87970862727188) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3162383) (lf 8781713156148537688168) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 136352327729180) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 116009617195046) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 846768000148668454) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 819747502366670982) (lf 7600833269868454576168) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262142083443769480) (lf 6936714436824497684488) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 1044925280483213348) (lf 62129722466349) (lf 62129722466349)) (lf 107212987154460)))) (node (node (node (node (lf 1204357) (lf 107212987531294) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 1116998271979421736) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 1044909887320358920) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 846767993437749286) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403029131) (lf 1117009268907638868) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060971) (lf 927847088569040950) (lf 61026184060971) (lf 61026184060971)) (node (lf 1777863) (lf 1098955282677366796) (lf 1777863) (lf 1777863)) (node (lf 136905775554793) (lf 1071986461069115440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116558434312324) (lf 774706000279355420) (lf 116558434312324) (lf 116558434312324)) (node (lf 93694038668630720082395158) (lf 950373879711924232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843423) (lf 765693304271880212) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 8191210140627843104918) (lf 1117015860944044060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 14965735472) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266164902) (lf 114359947362360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 878301994438541356) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 7379517379178834346028) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 8707800026287440527368) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 1062942977795948586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017453136196747268) (lf 864778000074522648) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 91277957880799342247591950) (lf 954873085050912840) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8120901717) (lf 9002857861673805905932) (lf 8120901717) (lf 8120901717)) (node (lf 15839494332) (lf 1044938474622779448) (lf 15839494332) (lf 15839494332))) (node (node (lf 1253401) (lf 105564659351580) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 1062972117002059788) (lf 3825655833) (lf 3825655833)) (node (lf 1990885) (lf 9002812830075578630164) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 352291) (lf 7379517371482252951582) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 116011227922488) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 8560036937906308562980) (lf 128108608430249) (lf 128108608430249)) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 927848737836482614) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 1008900880974053420) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206735) (lf 87970325856268) (lf 15101206735) (lf 15101206735)) (node (lf 1085498367919587536) (lf 8560226092389193351210) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805698701) (lf 7822194189957278826520) (lf 10805698701) (lf 10805698701)) (node (lf 11289920813158002606098) (lf 1080987068757049440) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564270233) (lf 6936741461720796839950) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 8781587031169715273788) (lf 3326211) (lf 3326211))) (node (node (lf 972865490711134356) (lf 100060658843676) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 104466222563498) (lf 122606552743972) (lf 104466222563498) (lf 104466222563498)) (node (lf 7047258181) (lf 8781713109969049321492) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 1026915284114751620) (lf 1116979577060163614) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 7674485120582419595272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 936838887815643172) (lf 1925227) (lf 1925227)) (lf 3506559))) (node (node (node (lf 9740205152083657170950) (lf 131954483134576) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 95119232770189) (lf 113262583201838) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 6567806579146423091212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991351) (lf 855787287454646320) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 954868684320047128) (lf 10403094675) (lf 10403094675)) (node (lf 7852236857) (lf 1080987063388209228) (lf 7852236857) (lf 7852236857)) (node (lf 1810587) (lf 882793497827508244) (lf 1810587) (lf 1810587)) (lf 3424537)) (node (node (lf 33537050976269) (lf 1008916274136809500) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 116009885630506) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 846770199171924010) (lf 15369543845) (lf 15369543845)) (lf 3490127)) (node (node (lf 1035927981061849222) (lf 9150359772062875484200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 747672308692598792) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148748914294828) (lf 7010609514903689986084) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 12886237212)))) (node (node (node (node (lf 1204359) (lf 1080971123556745246) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 1080956277062467624) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920481182758551566) (lf 846751500763332616) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 131957436235982) (lf 7674692302657953431590) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11476787339) (lf 1117024662070427760) (lf 11476787339) (lf 11476787339)) (node (lf 61027123601455) (lf 1116998272918945846) (lf 61027123601455) (lf 61027123601455)) (node (lf 2023635) (lf 9002812825677532119052) (lf 2023635) (lf 2023635)) (node (lf 136905708437720) (lf 1071954575231483954) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691241495) (lf 86866519113756) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 1004392886252634124) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401323098192) (lf 801722100888240148) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211559)) (node (node (lf 106113677910169) (lf 8264898036627138740254) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 122608297689136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 1044938478381236284) (lf 62129453998121) (lf 62129453998121)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 107214597963822) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 8855256905078282829868) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 6936615359831718608908) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 8707664936990316838954) (lf 7584194641) (lf 7584194641))) (node (node (lf 94567463469188) (lf 8264852997332330070040) (lf 94567463469188) (lf 94567463469188)) (node (lf 62125695688749) (lf 113262583201868) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288921) (lf 9003074034455920082956) (lf 6510288921) (lf 6510288921)) (node (lf 974959) (lf 1071961172301299768) (lf 974959) (lf 974959))) (node (node (lf 10330573011789929414664) (lf 1080958476085461020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825541145) (lf 1071979316391034894) (lf 3825541145) (lf 3825541145)) (node (lf 1990887) (lf 1071938082557067284) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 1400995) (lf 8855256897381701435422) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 1004417078730031164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 6936741473815424745508) (lf 136904835899561) (lf 136904835899561)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 109964049014856) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350181) (lf 9150512896649229615148) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948553) (lf 6272631652368769122316) (lf 16174948553) (lf 16174948553)) (node (lf 1990771) (lf 855781789896425520) (lf 1990771) (lf 1990771))) (node (node (lf 14027071631) (lf 819738698689396760) (lf 14027071631) (lf 14027071631)) (node (lf 4094107699) (lf 1080973869248512072) (lf 4094107699) (lf 4094107699)) (node (lf 1007709) (lf 7231970431693979353102) (lf 1007709) (lf 1007709)) (node (lf 3227913) (lf 8781713131959281877052) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1080963973643681820) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 1004406082002976804) (lf 104465551409306) (lf 104465551409306)) (node (lf 7315693605) (lf 801730904363253796) (lf 7315693605) (lf 7315693605)) (lf 3457353)) (node (node (lf 88858040197222780681601030) (lf 9150539910550412492830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 765699906710355976) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1098968476816900132) (lf 16040960235) (lf 16040960235)) (lf 107212584632344))) (node (node (node (lf 10268778629) (lf 927851487487967304) (lf 10268778629) (lf 10268778629)) (node (lf 103915460010125) (lf 136352327729198) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 7231889365801174908940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 1062952873400696880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 8265042148516679974936) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 8855392031758801862734) (lf 4093943829) (lf 4093943829)) (node (lf 1663131) (lf 1098966279941685268) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 10478164998020038606860) (lf 116553870311452) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953567420) (lf 950362886877184042) (lf 12953567420) (lf 12953567420)) (node (lf 7449927751) (lf 1098971778305130538) (lf 7449927751) (lf 7449927751)) (lf 3391829)) (node (node (lf 22542605918217) (lf 927833887449923624) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 765686706665242632) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177957) (lf 8707709969688055742500) (lf 16175177957) (lf 16175177957)) (lf 113254932439068)))) (node (node (node (node (lf 1597579) (lf 105564391890984) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 9150593959243499175976) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 7674692286165279014920) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211053) (lf 9002857875967457067046) (lf 7584211053) (lf 7584211053))) (node (node (lf 7453250302387237781643) (lf 105563317043224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 8265096208204882935862) (lf 61026049810471) (lf 61026049810471)) (node (lf 1826967) (lf 1062926485121597452) (lf 1826967) (lf 1826967)) (node (lf 1007723) (lf 9002857882564526833714) (lf 1007723) (lf 1007723))) (node (node (lf 10268893319) (lf 1116979577059786780) (lf 10268893319) (lf 10268893319)) (node (lf 105015642742935) (lf 122604942131212) (lf 105015642742935) (lf 105015642742935)) (node (lf 1013431976714698912) (lf 936830091722620948) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162411)) (node (node (lf 123708011454623) (lf 864785697058684958) (lf 123708011454623) (lf 123708011454623)) (node (lf 954873085387358340) (lf 129756532932656) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751456828358694338600) (lf 936856485370658884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 13086851118) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 927847087897952300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843418185) (lf 666609713886167052) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161841) (lf 7231970447087142141994) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961593105863866925062) (lf 864783497632743448) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124826914795126824) (lf 136352327729228) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101272277) (lf 87970460073998) (lf 15101272277) (lf 15101272277)) (node (lf 991345) (lf 1099008059235991608) (lf 991345) (lf 991345))) (node (node (lf 88520954929301) (lf 109955994992668) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819341491) (lf 1004406080929234964) (lf 12819341491) (lf 12819341491)) (node (lf 1925315) (lf 8707709960891962720276) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 6778363941) (lf 927847086958428190) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 1071979319612260414) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 8707628904894762926116) (lf 132506789159081) (lf 132506789159081)) (lf 3506553))) (node (node (node (lf 13355835527) (lf 113262583898190) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 8855446056262632734764) (lf 59927477755949) (lf 59927477755949)) (node (lf 1745107) (lf 6936714439023520940044) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1071954575231434800) (lf 2007157) (lf 2007157))) (node (node (lf 14027071625) (lf 864791194214252568) (lf 14027071625) (lf 14027071625)) (node (lf 4094058533) (lf 9150539933640156676168) (lf 4094058533) (lf 4094058533)) (node (lf 679963) (lf 8781496933888400261134) (lf 679963) (lf 679963)) (node (lf 3195149) (lf 8781713136357328388164) (lf 3195149) (lf 3195149))) (node (node (lf 2080595987) (lf 113262583201820) (lf 2080595987) (lf 2080595987)) (node (lf 1548461) (lf 1044957720103157796) (lf 1548461) (lf 1548461)) (node (lf 16443580645) (lf 1098968479770247204) (lf 16443580645) (lf 16443580645)) (lf 3440973)) (node (node (lf 100616656707719) (lf 6715389554328785485864) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769540) (lf 6125057697579801018376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 8707664933691781955620) (lf 16040943787) (lf 16040943787)) (lf 927848735823216664))) (node (node (node (lf 13490266249) (lf 123158389325900) (lf 13490266249) (lf 13490266249)) (node (lf 846771849111306380) (lf 1008922871206674478) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729159) (lf 801717702841729036) (lf 729159) (lf 729159)) (node (lf 1117028513516142774) (lf 1044942872669356080) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 5704491029) (lf 8265069170114444247064) (lf 5704491029) (lf 5704491029)) (node (lf 11363464596172407341076) (lf 8855446078252865290324) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 6510321741) (lf 738671706507608084) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 1288046537603203086) (lf 954876376337989660) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953551008) (lf 1004417077522071594) (lf 12953551008) (lf 12953551008)) (node (lf 16577798375) (lf 107762877497392) (lf 16577798375) (lf 16577798375)) (lf 3539285)) (node (node (lf 57727649128487) (lf 8264961092519480180776) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 7674611221371986198536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 8707745998485074772004) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 123156241842204))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564056305694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 954868685393788968) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 855758700152225800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 91263223595046) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 1080977173353726030) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 1117024657037197358) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104419557378146326) (lf 936825693676109836) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 66528306077753) (lf 1098992666072973360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558434312338) (lf 9150593950447406153752) (lf 116558434312338) (lf 116558434312338)) (node (lf 31339772796967) (lf 950352988990685192) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305045) (lf 6936723450620822208532) (lf 15101305045) (lf 15101305045)) (lf 3473695)) (node (node (lf 105014166282383) (lf 1080980466318344220) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 1098994318964588586) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 846774597218435122) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 872488965) (lf 1080971124227833896) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 1080958476085477420) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 8781505937789120135176) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 882798990016774186) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217805837) (lf 1116976278524887064) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 9150666024534118629430) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 8560136003903971360780) (lf 1777753) (lf 1777753)) (node (lf 16376496348) (lf 9003074055346641010738) (lf 16376496348) (lf 16376496348))) (node (node (lf 12282224791) (lf 1008898681950502940) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 950363984375562252) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106994141370981130044981282) (lf 801722101290909716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522863)) (node (node (lf 1008911880453079192) (lf 1008893184392413214) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302198343) (lf 1062972119552196658) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 747687701318516772) (lf 132506789404841) (lf 132506789404841)) (lf 3195245))) (node (node (node (lf 11074183301) (lf 105565331415094) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 8265042159511796252716) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595529) (lf 8707529812508821061644) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 9002857878166480322602) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892837519) (lf 864785696656031768) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 1008922877649223764) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 738668407435853838) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 8781532987974186729532) (lf 3252619) (lf 3252619))) (node (node (lf 119307280490633) (lf 136347495284764) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819259563) (lf 950352990869733412) (lf 12819259563) (lf 12819259563)) (node (lf 8929278100447367282850) (lf 8781587009179482718228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 1026915284316102818) (lf 7822320294045380313118) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485877828) (lf 6936606350433440595976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 846766893926055972) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 123158188548192) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723149) (lf 1008906378532012078) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135043605) (lf 9002749775282748817420) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 129749620293680) (lf 16712114389) (lf 16712114389))) (node (node (lf 114359947870344) (lf 900825488791502872) (lf 114359947870344) (lf 114359947870344)) (node (lf 7852154901) (lf 1008922871206674508) (lf 7852154901) (lf 7852154901)) (node (lf 1827037) (lf 801728704534691860) (lf 1827037) (lf 1827037)) (lf 3293455)) (node (node (lf 1269907) (lf 109956263641116) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 122606686961702) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 936839992696242214) (lf 15906676901) (lf 15906676901)) (lf 3408207)) (node (node (lf 1035927981128999074) (lf 7822194198753371848744) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443753096) (lf 7674584199774221926408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749317144620) (lf 1062939679261130788) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107213926793244)))) (node (node (node (node (lf 1335429) (lf 927848736225869854) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 8265042157312772997160) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 1071931485487235080) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268774) (lf 882796790993584166) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 11476770955) (lf 1080987068958376032) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 954868686333313078) (lf 26941189316623) (lf 26941189316623)) (node (lf 2023641) (lf 801717703244398604) (lf 2023641) (lf 2023641)) (node (lf 136905641238745) (lf 1099008059235991600) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237015) (lf 819741997224149020) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1004417075240370184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827023) (lf 6936741465019331723284) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 8191210140627843104910) (lf 1117024657037197340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734143692805) (lf 103359663538224) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 134151156957240) (lf 1908841) (lf 1908841)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 105564660326444) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616866) (lf 819749695282135084) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535523156041) (lf 9002947931467330224136) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194665) (lf 1071950177184907306) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797121271134789636) (lf 7379409281792660979736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 91277957943850287122137102) (lf 1008916280579457096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973385241) (lf 7674728317161321299980) (lf 5973385241) (lf 5973385241)) (node (lf 134156258083004) (lf 1062952873400696888) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 31337759301641) (lf 927836086473162780) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639543) (lf 1004396184921784334) (lf 8120639543) (lf 8120639543)) (node (lf 1876163) (lf 846758097833099284) (lf 1876163) (lf 1876163)) (lf 3309873)) (node (node (lf 417827) (lf 819741998700740638) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 127558314950712) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 765702099828031524) (lf 136905372803301) (lf 136905372803301)) (lf 3162479))) (node (node (node (lf 1006706695) (lf 954870335600754742) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898317) (lf 1080958476085723180) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948559) (lf 846764700271607820) (lf 16174948559) (lf 16174948559)) (node (lf 132507124990160) (lf 9003074050948594499626) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14026924173) (lf 8264916047727113371672) (lf 14026924173) (lf 14026924173)) (node (lf 12282388627) (lf 1117015865776078944) (lf 12282388627) (lf 12282388627)) (node (lf 16711884953) (lf 846754799298150414) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 9002947960054632546364) (lf 3350935) (lf 3350935))) (node (node (lf 972861642219094152) (lf 927841584031383580) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104466222563482) (lf 950357388916310052) (lf 104466222563482) (lf 104466222563482)) (node (lf 7047258149) (lf 9003074038853966594068) (lf 7047258149) (lf 7047258149)) (lf 3342663)) (node (node (lf 1368103) (lf 7822347315643144585246) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 720657313366704136) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1044925280483147812) (lf 7449976939) (lf 7449976939)) (lf 107212584484888))) (node (node (node (lf 9740205152083657170948) (lf 136352328081528) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130303739125925) (lf 116561118134318) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 765688906225369100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 882808885621522480) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1008911879848591384) (lf 12013707411) (lf 12013707411)) (node (lf 3825508373) (lf 1117015860944044108) (lf 3825508373) (lf 3825508373)) (node (lf 1827019) (lf 936836693356052500) (lf 1827019) (lf 1827019)) (lf 3473689)) (node (node (lf 10478020865789331144716) (lf 1080973869248479260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691372703) (lf 122606955397162) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 882798996190953514) (lf 1892455) (lf 1892455)) (lf 3539279)) (node (node (lf 1384489) (lf 105564390932520) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 6936723444023752441864) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 7231970443788607258660) (lf 16175177963) (lf 16175177963)) (lf 13087801372)))) (node (node (node (node (lf 1597575) (lf 1116999920575774750) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 8265096200508301541416) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920481182758518798) (lf 936823494652919816) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 131407344877774) (lf 8560136018197622521894) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13624270987) (lf 711652306021744664) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 8855337975369133785142) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728663) (lf 846753699786588172) (lf 1728663) (lf 1728663)) (node (lf 1121531563521933528) (lf 1098976173398360114) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3691175943) (lf 954849988058529820) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841239) (lf 950352989259120652) (lf 105015642841239) (lf 105015642841239)) (node (lf 1013431976714764496) (lf 81367618945044) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227943)) (node (node (lf 123705863954585) (lf 8855193846986918133790) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 116012436029488) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 1062952876890751036) (lf 66527500509225) (lf 66527500509225)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 12886237230) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 9150404810258172526636) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434569) (lf 720657313635139596) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194609) (lf 9002812842170206535722) (lf 7584194609) (lf 7584194609))) (node (node (lf 1171471) (lf 8855148807692109463576) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 116561118134348) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120901705) (lf 720657313769357326) (lf 8120901705) (lf 8120901705)) (node (lf 974911) (lf 1062977062656868408) (lf 974911) (lf 974911))) (node (node (lf 10330573028832560988180) (lf 1116987273641295900) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8120639529) (lf 116009215361044) (lf 8120639529) (lf 8120639529)) (node (lf 1892547) (lf 1098959680723943444) (lf 1892547) (lf 1892547)) (lf 3506485)) (node (node (lf 1466531) (lf 9150404802561591132190) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1062972120223285308) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 7010528450110397169700) (lf 128108474212521) (lf 128108474212521)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 109964250579016) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 8265096202707324796972) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 738667307924226060) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 936846584397054000) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805682313) (lf 954846689523777560) (lf 10805682313) (lf 10805682313)) (node (lf 3825623077) (lf 8855365006862502707272) (lf 3825623077) (lf 3825623077)) (node (lf 761883) (lf 7674692289463813898254) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 9003074060844199149628) (lf 3293449) (lf 3293449))) (node (node (lf 2080612379) (lf 1116992771199516700) (lf 2080612379) (lf 2080612379)) (node (lf 1548349) (lf 950363985986175012) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 90170691354660) (lf 7852564549) (lf 7852564549)) (lf 3539273)) (node (node (lf 88859811120685952419553314) (lf 8855446048566051340318) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668971721) (lf 87970057420808) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 801730897383931940) (lf 15906726091) (lf 15906726091)) (lf 878301993096364056))) (node (node (node (lf 11342520453) (lf 1008916280780783688) (lf 11342520453) (lf 11342520453)) (node (lf 130304812884133) (lf 1080973869248479278) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117540287063797563540) (lf 8560054939110678544396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 1071960072789655600) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946361877) (lf 1008889885857775640) (lf 1946361877) (lf 1946361877)) (node (lf 7852236837) (lf 9150539936938691559502) (lf 7852236837) (lf 7852236837)) (node (lf 999920077649821850) (lf 6272631656766815633428) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391773)) (node (node (lf 85837127663780156267462668) (lf 123151745384476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624304800) (lf 1004406082405629994) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449927719) (lf 97867272699952) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 57727112241189) (lf 1008898681950552104) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 6936741458422261956616) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 8781496945983028166692) (lf 132507057823917) (lf 132507057823917)) (lf 113262784528412)))) (node (node (node (node (lf 1335443) (lf 107215269986344) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717199) (lf 8560136001704948105224) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 801734195516145706) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155085) (lf 83567984214040) (lf 1155085) (lf 1155085)) (node (lf 34637770743823) (lf 8855392018564662329398) (lf 34637770743823) (lf 34637770743823)) (node (lf 2023623) (lf 1071933684510556172) (lf 2023623) (lf 2023623)) (node (lf 16443613405) (lf 7674728338052042227762) (lf 16443613405) (lf 16443613405))) (node (node (lf 12282175639) (lf 774711497837576220) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322663) (lf 116007872430092) (lf 135802505322663) (lf 135802505322663)) (node (lf 1013431976446263456) (lf 1044916484390125588) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195179)) (node (node (lf 12953329817) (lf 7822194193255813709854) (lf 12953329817) (lf 12953329817)) (node (lf 1026930679425286276) (lf 129757338239024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487591464) (lf 1062957274937262148) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3228009))) (node (node (node (lf 13221568645) (lf 116561319460910) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 954868685662224428) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 6567707499954620760076) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 7674692304856976687146) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480971) (lf 756688305382555672) (lf 10671480971) (lf 10671480971)) (node (lf 11216124826914795126824) (lf 954876383585796174) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14564368585) (lf 846764700405825550) (lf 14564368585) (lf 14564368585)) (node (lf 991329) (lf 8781505966376422457404) (lf 991329) (lf 991329))) (node (node (lf 84122774184073) (lf 5100650524) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341483) (lf 1062965520469164052) (lf 12819341483) (lf 12819341483)) (node (lf 1925283) (lf 8781496937186935144468) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 954868684722700318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 1062972121565462608) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 8781415881189735350308) (lf 136904835670185) (lf 136904835670185)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 113262785462350) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 9150593961442522431532) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 7010501415318493364236) (lf 1728707) (lf 1728707)) (node (lf 8121131093) (lf 1098976173398310960) (lf 8121131093) (lf 8121131093))) (node (node (lf 87970460827784) (lf 7600878297068635340824) (lf 87970460827784) (lf 87970460827784)) (node (lf 4094058517) (lf 8855446071655795523656) (lf 4094058517) (lf 4094058517)) (node (lf 1007691) (lf 738678309751390228) (lf 1007691) (lf 1007691)) (node (lf 3244301) (lf 8707908152260916215888) (lf 3244301) (lf 3244301))) (node (node (lf 2080595979) (lf 116561118134300) (lf 2080595979) (lf 2080595979)) (node (lf 12953559213) (lf 1062965521542905892) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 765703206855852070) (lf 15638241477) (lf 15638241477)) (lf 3457357)) (node (node (lf 127005875314855) (lf 864785697729773608) (lf 127005875314855) (lf 127005875314855)) (node (lf 7969930299079227113608) (lf 6272631650169745866760) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 8781451909986754379812) (lf 15772246187) (lf 15772246187)) (lf 954870333587488792))) (node (node (node (lf 110512261243017) (lf 131954482479180) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674276) (lf 1080980466318344238) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974937) (lf 76969572433932) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 1062957271447273520) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 8265096191712208519192) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716799950966112276) (lf 9150593983432754987092) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510321693) (lf 6936714443421567451156) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 1288063580369010710) (lf 1008919572671741980) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 565315) (lf 1044951123436044330) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 114359947362352) (lf 15638257863) (lf 15638257863)) (lf 3359063)) (node (node (lf 31338833174537) (lf 8855256902879259574312) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344237589254090412032012) (lf 8560054936911655288840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8781713118765142343716) (lf 1957999) (lf 1957999)) (lf 123158389325852))))))
set_option maxRecDepth 524288 in
private def p27318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3db604a823c961b01045864f6b9dde02d23a5c78d0e953da60e1870a9ecb15f42a34f1d8c363c727a2c37f08ce0e4a79cc0ad17ce009401b803318522f4c23980ef02153c762e785e68d37012478e46938d26123c34d4f378b323cce396879f8f6a1e7a77fc16902ce008a775c05b03d91b763e086dc985b15847ac4c2b8baa17f2609c29505792fc60b3834e961f189c2cc4b0d816a1a9477747ad9ee60b0a3d5c1b11dd51e9604780b48de704e4369c6d30de51d2603084a48e2715ec2e246db8af6170a1d1c38307451b3e2f382bd0d9711c43d346c78362010c13a81c4846717440d6808707f608ca362c05b03d111c63e0872a872b15ac0e3c1b1038d08ce7998230815b02b4119434b8a76183a0e6c6cf0f59070e3df8712815b06b40d78bfd182602b460b81cd038609ac60e82eb05da2f4c6178659046e08e41a3834b08e1073660b81af182606b45fe81b11e6e2f4c02381cd0ad630bc1a082ed183902b60d68bfd03620e54056856704de071a1cac1af182606b45fe81b1047e3db40e240ad815a1b2c1ca8c2e8467302c0d88b0f046608fc0e381c50ace010c616825f179108ce58781b10466159c0e381cb04ee011c60e8f6f17a508ce58786e118520dfc0d88c2d015a30bc2a886c70d960e545fe86c503960094021804717922f4c04383fb0db63d3411946c5961e02b461786cb072a2ff43638c2d0aa21b846148c0b036214b42b08c2b0c661d245e48275183a0b8417c8c1317a63c0477487a51ee21b1438e8f688e93021c1fd8f3304651b860d8804b0ada072a365c0ad185e06c40e280471ed62f4a363c0ad185e30b40d885cd0ba22ff41ca8eff03890e561358b0c815b30b40d8856b038e072c01280430096011c5e48c2917a60e5405685d117e10e567bc8c2c815b30b42a983fb06fe17a43d487ab0d8e1b2c3a486e1072a03f4056808717e33d145fe4b0f981607bc5878c1317e2305c16a8f651e7230745fe823f04ee3da4616871d0d8a1ca415e8f798c6e302a38bc6c70e2d2fc65878c1317e208fc60b8f3983620b6416d8bd31e7230ba5f8cb0f1826302c0d88f7917fa2fc410d8c1718560b5416c82db183a2f4c61780470ad6073413a8277179230b404385490c661744119871d0d8a1e942f483fb1e3a30a27bccc171ecb06c416a82d905b630745e98c2f04d63ce6023856b03992f3620f84f680bb0e1402e84210b0a0ed2587cc0b03623d945e98047161e3bb40e6852d0ac2159c2b58ee9185630b461786331e723de47b8823d068e0254612829317993ce6123825d1e722ff27bcc1ef057a1ca4362871d045e2ff41a08b0d961a3072117c5d1045d2c3e60b8f6517a606c45878ee90cb230bc176835d18392c3e5878bfd047e07bc6058f711ed21c74362872905753dde2eb84f69ed308fc7b48c0a9ee32ff46058bf105120c546124b0f9eca2f4c1358c1d03860d1c1a5823704723dc432c8b0e9eeb0af47b9c7130f7e1ca27b8cc1d08e22c3e6178b0d85da305a238c1b11dd203bc0238b0d161e078c1c384f708e2042a0f1c5470046078c2a380230cf604a41944f659eca3cdc5fe4f4584d63d127b7c2eb182d3db60218bc91816096c79c4f6b85e6305a7b3c1b10ad619640e6800d05a53d967b28f67182d3da6116822f1792174413c8c2c9ecf08fc1158c0b05d6307413a8277179230b404385d104661c7436287290f4a3d9c10d8c2b0a9218cc2f34f6783de302c5f8863705793d9660b82eb05e630747b28c2e845b021c122822c9ecb302c0d8856b039a010c5e4833d048a3094144835b14411c7e3e0871e9ec7002400581e90a6608f27b0c5d904793d7e3508c2c9ebb06c400581cc9eb715ac7abc1b11ead3d660d881cc9eaf010c0e64f558706012c2b6839e9ea70e0c025856d07413d461c1804b0ada0e8a7a7c1b10ac2071a7a6c7bf0e393d2e2ec85fc9e93004c11e4f4789220ca27a2cc1705d630727a1c50b08f13d0636f8f3f8f6a1d2279ec7a91e771ed43874f379e6e305a79cc34118393cde17582d9183a0d0460946db8db61d1405680fd07293cd62ee823c9e6717a438e87bf0f493cc628384bd0a313cbe1fd8abc9e5b06b4029829b03b13cae3e387009e5315943534c27890e1c143dd8780981f19643354c078d7a2ac2600c0510ae607625fccbf91802301c1508c0e98030a341448c2697f32fd4600829517f13c9e11382210ac21702792c5470c1a17f2791c5870baa185a790c7b30ea92fc65f88c0b050e2ff22e5c50d098a114c28c45c98b9614a42e44f1f83fa07c45f44f078a1a131c28d4b298a1e3c1a593c5dd0c210f9e5938b2909490f861f3848d07c13c761c184730ad20e8a78dc5db09ed3c66266814e9e2f13340a84f158f2216863e187748b3f1684290859e813b058c04e4f138a0611ac788c1711e1f1ddc3dd86f89e1b13fc0b885151e171bdc3e187909e130fac1ff47cd87de10aa368c7cd08221b443b64f07875610a230acbeb1806080460646138c2a14cc3094f058e021f1c3744f03899e05420a9c5df09ed05260a9849102911dc63a387c10ee13c062e885e69dff002c11e4efd8aba170277dc5f30bf6151a77cc16503193bde24f848f00fe0f8a77ac6250c3e3b42779c8f3065a2a52778c11502fd3bbe046809109ed3bb629f852b1dd7011c0e64ee981de0b4a773c1a9037d) (q (ReplayFast.packedGroup 6 0x3e1a099c13b090204ca23cc3230eda231c07b833b0976142435e847914861ef47ce879714721bc4033813a8b2714242c9859714863e7451c44798cda20c428486bd14863e7451c85970d16197432f86a7147e17d422e84bd08f211d4024839e9e870d947ec4b978cda142435e86ab148619747ce868b0b2e28e23b6c5090a1a065c7dd422f845e267239dc4e309aa05ca39ac45d1e8511fe240847f06251b0e22d84ad01fa197c281846c845f08bc3b642fd8d86290a117ca4109fe0594191873b06e23f5c7cf81271fb6231c07b80c7018603540688a21147a181c35f8a450cee3f7c1aa822f1486184c15b84391d0908be5108a3d0c0e20c40b2851106ae1cd411782fd00ce3a145cb8a3909963f9239ac43114750bf61638335185e08bc3c882070f861cd417e4fdb83263e7a39dca41064628ac195873b1fb53fa624884a30d293f9e33a85a30d213e5627f8667147e116c2548f951ac73c5428a473b864628ac195867102ca0d8451081d11ac61cec4634d6382360c8c5158a2103a20cac41785110326062c0618d629fcb12942c28617076a3c6c2dc86a30d213e5632e86671f2a28fa7f1c39708e93f8607b89e49ac707946b14f438cce3d0a7eec4af1edd277e70c83f918d11db64ef8323133a29143b68fdd1e6a0cd44634fdd86460dc41958a2a8c2b382c10b86148edb29040b2876d06a23f747eb8fdf812a049c33b882f047a14cc36283289fbb0c8c5208a2b1fb73cd44638a210ce20d940e8873a9e6b14440c98f348edb0c8c1b083711456288433881d10e761db4463473b822612d4189873b0f8e1ba43e4c0f7026d1db651d832306e228ac51081d106c2046c0b285110326062c05b80c7147a10c430386710e7e0c3c18982c709060d4c20b822b0ede0ac4393c7430e4d1cfe39f873d0f2e1eec3b687c9082a137c35d4fd983a20c4a4efc6bf14811c0607c817286471c0419181a513bd3f5e288812702ca06427eac0ff00453f4e331854693d703f4281865f1f090c8e380850d13d50c8619084a3064527a608889e48e031c044f44fd189da0d3a7cfc5111f3d3f3e2868fba9e2f01ec78b47b78a1a3be203ac5a10f6d01c603a807100453f3622d838b08d13f2e3e3873a9f77132428d477f8f8e1dfc2434fa5898611e27cec50d08a2131428b47cb8f961dae3d9876a9edf03e409b49ed8a1a3dba380c7010d7e27b24f5c70113da1af44f585091df3115c28e49e788c213da4f0c5810b89277677780229177113c21448198cee1a52380c81913be1c040d289e88eeb16bc77c85468e031b044f587750d261c0445d89df0b7227844ee89e386b61aaa40dc483026920667ce870111761dd440c881b0d821a4c4f585b90b5e168c4f089dd1df2151c33986950d4e130432489e70736278c7dd838b1b393be62f786a693bb12d42858fa513cd26462888ef8923f0584011470193be067c48f8fcb1322055c3ba84cf0d2a19dc4ee836709363bc438087c70dea128c4ef814d1f0e03d44f484ff02e60d5c1be4fcb8eea133c34a89df032a126c2518ef986da3be27bcc45d1ef11c263a187089f931c141888fc78f761cf27e2c7930ddb1eec3764fc38cea3f0633985469f7f115c28b4fbd85c21f1c39d83109f7710fc21d89eb0b7227827c1cf830e013ee67d3817e9f6f0104081801901693ed61518e769f67031c2124fb188ba11e27d7c45d08e91c762ea86430e393eb60b98fab9ee21baa7d4c15702223d7c0bf4fa79e0a04da7d2c4fb08b6247c4f180f908760e2c2358f15185d3e8e28486aa9f2703f47c24f8d81f23e1622d8f849f071f1c3c74d9f8a220dbc093818c82c7133c7c140bf82c602fc0c547758eea277a4f2c4af08b63e323bac775123d1f1626585b90d311dd67d18f9d0cce279c07e87748eef1f1c3e247759f26264433389e709523e8c0ab850308b6197423687750eee1f0c3dd87910df214540b889e513c60fe41fb8cf30d36367a7d1c66713ce140c22d865d034a27a425489e501fa278c23687750f861e4428a86c1085a10ec4f589e11f4316e432949e581fa1994330850308b6197440c881b095211b43ba87c30f221454360842d13d617bc7c089e30b4610c44f28f250ca13e4e7c9819913bd3e4e7c988190cc23e841b689de9f4305942888ef9069e048409382d29f3f0dc40938ef89f3b27a47cdc50d1f0d3e661d583e4879b0f347cbc7750ea31f0c3a84f9581fa11b27c9c35b13bd3e4607e81729f1f1eec3bb4f8d88da04dc7c5c7750f861baa7c4c7750f861c0a7c3c4c71edd3e1623687770f761be40b94f83823e05327c0c6610cca151a7b8c7c30ded3dbe284851a9ebf05cc79cc7010f8e1bd279ac11b1df13cc62868f309dd7130434a4c2f896a14520dfc037037d30a60478f34984b162c2c484a4982f17743074be7808202d25e9c55b0b852c362ae85c28e3b156c2fe470f8e1e1ed43d485e684f709ec586470b89961a52238c4710e1908be60b80ad17ce08bc7b88bfc85131604775422f9ede3e046128c0b0512302c0568be70482305c10281a905de0bc45e98c2f1e7230a40df870b0f7e1c741178f5e985302b46148be69f030cf47b74f7f899e053a614c5590d3630a27b8c3411ee13d262c385dd1e9207b27bec57b0c1d3dee044829b04613de628384789ee30ba460e4f6f983a02b45f382e9182d) (ReplayFast.packedGroup 6 0x400c3c986ed0d0203dc0994681925a206c52290250336267481083bd918e04440ab84bb08b6140c07c8f251fba40b451c8a211fee1c0c38485a108d611b41de8681090d40b6284902b898a145a792c1570dd23cac7925025918e206c52283390f93409451f850b08ba231c4968a4120061e3c3b281a70f92120c0898a2b0a2205947eb84f7016e031c1f4841314791f26463892d1482400c3c986ed1036291425d87c8a053157c1cf50278c361042812c8c7125a290480187910b42206c3618a44a0473e2c09a5021947e407e28384bd0a2d407661784fd1475406e342846c85fb0bf45205019809615b47ac500f87d61042801c4ff185d206e40d8fc5898222ec33390010d2616d439a850b1f8940062df86929f8b3dec7d74f93893e1a627bdc049073d3c4e2858fae903724b44638a3f095e140c07c8f7b1036037451d8f130a2a29040cd8453133a28e40888f8d871604d478ecf8b08d5206e7bd892d118e28fc07c8503095e22ec51d8f1d00fa28e41c5846b0ef21df479086d310360f221e5d00f07953dee49688c7147e03e428184af00c628ec78e8f130a2a29042298457089a28e45218a3d07160e9c1f5846b0ee63d8e3b28f1e9e2728ec4638a3f01f2140c25788bb0f221684235846d1e260e2c32e8a391e93132c2df83e31e87127c34b4f1d925a231c07c8503095e22ec78e846b0ee6168479587910a2a29040cd899d02ae0444792ca2102fd3c761c4838b1e3a28e278fc60108213c762df83e09e2728fc463838901f611aa3dac7b50ca130061d583dc917708bc49647c786623f123e1c03b007e11da3e0c5630aca1a4424f83dc8f7f048c01147bb87fa10443b287588f73130c800439788ba0e5a3dac5d51e491ece2818f928f63140c7c647af88b63c4a3d3c6711e8508ce12982328f470be480147998a1e22ea0dfc559037d1e5e2a48f1c8f1b06ac7bd4743836a3d221c8c1fb1e3d08b61018c00835b06b411642cd836a3d8a0eac1ab03a906be0d782cc83b306ac0ec41d78356075a118c1ad046108d60d6823486ff0dfc1c8439386fe0e4a236c45b08d911a622d846888df116c23747398e861ce237ec7970df91b563da86d48e8f1f043a3470d8f821c323c5c7c10f4d1d7e3d9875e8d9b1eec36647818f761ee23a7c7c30e9d1d6e3e1875a8e831f1c3c047258f8e1c921d4c74107511e263a087b08f0f1d043d1474d8e821d32373c78d0dcd1b5e3c686d68f0b1efc3d746e58f7e1b92293c7990a4d13963c584e48f071e2427247818f0a13923a7c78709c9121e3c184868d9b1e0424343a98e9e0ea2003c6cd000d076e2b981ab03b53f8e2858fe2a02f133c5cb5015834a1eda144c1b305113db60da8f6c8d8b06cc3624c29836a30a2607c56b181d404e2c38b268f9b143c3e641cb8362072a1cdc38307350e861c183a08cb7118432d40f388c603ca0e4c1b1039107160d881c483d706cc0f541ed836607b228ec50d0a39146628685188a2f143428b41e9836607a20f3c1b303cd07960d981e488f7117423d447788ba11da1f8c38707e10e761c1839c873f0e0c1cf44258a1e109228fc50d0a3d0ed61c283b4847b06d411e44278a1e109a211c50f084510a628784288857143c21542d3836e0b4a774c1b71dd1404608f8f02831714440c5418d8a2206320c7c511031d3f5e1b88fd6a01f163c34947758d2a1a4c7f386730ee906462888190a01b0d847fb500b875a1292804c3ab08920f92084c01502113f1608984b502723f146175007899616e43484fe388ba19a47f1500581f61bda17ec2fd1489400e17982fb1bc540060a6815101fe01c205fc511017d3ffe1c483de9ffb0dc409383248ec31e5c3b04751874e3c241e487510eb53fee08f814e9ff33e5c1e3407580ea1a2a0cbc1971f3d3fde088817e9fcb234407c8a588ea71eec3a94fdf8a8e3e0433986909f7f17d47df46ff8e861bfa3dec5090f793efe2f785469f7714247ce47318f6a1cc27d9c4c70a121bc277cc6c114852e5e33b86988da31b4435d47bd8a1a066c77c47558a220eac2248fb288d7116c235447581ee3ea21cbc475072e17f239ec0f70a061bde32f89e48de314347df46ef8a063f822c9c0f70a063ea2117c73d0a12143411783231fbe231c0888593148a131c28b845308ae0cd451c8a43097216547fb8fbb0f91164e463815709763f9437586ef0de21f0c3d987970dee1d543de88c7067612ec2c985091fee12f451f850301f22e5c1ab81729fef231c2868517085a114c2268a39147a019c7f5c3a707953e1e28681a11f0d3f7e39e851b89921424286851a9edf3dbc09b8a5701ea1cd626087349f0b140c7c24f95899e1a52782c6990afe129239ec22f1fd60c8c52086c114863c1439e8a2186d22882782c3350656231c7ca8a2a8e7b29043608a4302ae1cf45158f95118e044425a817f1e0a1f227cac677099e1a5434c8f950b723f7a39ec1571de219c408a87050f761cf47a18a209feb0b9c17081729fe71c147e383128d93001c3c686c89fe3156c2a34fef822204da7d2c45d0a163e927f6c3671de13fae7ec8a409fcb044419d87c89fbf28e421d8a3a9fb31afc522447986c63bc2117c22f08f226727ddcf210ddd1dee3cb877a9ec31434264851b8342146a09dc50d02751d963e387648b2f06d47b044798a1a11e4522813b8336))) (q (q (ReplayFast.packedGroup 6 0xf360cc80f90a0641541e6865d20fa2794196899a879b03e4349858f0b7616e41918999066228b40338a2f08760f324ccc0f90a063f7437486eb0b4211ac4cc8a2d071628ba4cccfcb1e56410c3d389989347102c8298a5701c229744d1892f1469268e8369087208606644d15087822603e428187030e0a3cac2d086ed0f1e11ac2368fdd026a145432e833107821a4c19185bf149142163ca8416a1070fdc528506582ae1e3c1ad8f2b20c9420626585b907b941fe2c081eca0fb055c07c850308da1ec43b983571e564036806837494af03840d28a56a0af1d0437a4f898956164237bc3330ded3dbe0bf8f8908d9295e7b786c114ad3dbe7b786c10d7a297a7b7c40b20a6038449781991edd406e2ad86a89edf140c7b7865d0d82233c51980f920aa415a7b7c5030d82233c4d08a3301f241540ab8fed0e061c142d086ed08d63dbc09a833120360c8a83dc0fd08d9406e80d8a470716293283cc5dd0479102e07081a50815418607d9057865a2792498c4eb0a2d102e070840b125f0d6c44cc36b06e9102e44c9053126224cc49590570226116c338906106ce13ac07d832d026e1ba43768f2b0efe1e4c0c183a520c602dc205842d084a24ba83bc32d026d41d635f88d2a0e71afc5145071811e08f2837c6bf126d41b635f8a60a0d70c447e586e8a0d30e1c27b5067817205f2003c787000d41960bf836106e9418e27d8514a0c312bc4f1865d0b6d417e1c58ec08b6f044407d832d026e279437484d71e563fb22d6c5ad0b6e151a1d4c3a9000d41762b185d50a8d416e2df8698a0b31384201501b80c604c480d8f48a0af06644865055822604440cc899aa0a7414c46684b514ad414e25784a9119d08be3a6871081c308bc07084c913da03840d0822ea0a33ec47d786a70202413e2b2839ea087055c7f64fd982ae05fa77cc3b5094929062348527080d20c62808f090a4e11a2417c569073508be77c822f14820384417883120863f62826c5f5073d410e28586672085412e1d58422a09302fc3dc4a3f89be100a51dc15702e528e61f58740925b128c0a6422f845e28e45208a3f09f612a451d843b071614543c885a108d603f44965047808a41162b483a0a087133c3ba5041874e403a81fc4cf207b16ec34c503b818a008a81cc05b03d940de7c18514a06b01e40a450338bc61a9a818c2d10cb540be24684a1029d40b62da8546845f3be4496822f0b7a038403f902d205e16f422a83e1045201242b683a2a05f038403f8f18a05b1334250845507c9409625181508f2b1dac3ca4d639ac611b2811cd6308d5407624184129df33be4520501b871211aa228c4c508a2147a7fcc5090b953f167b88170879b0e2c28083cd08d53e5e022839e9f1b16ec3494f63a04611b2792c403148b1d7c37d4a438b7e16d41cf4a3d8ed61c1a1f1cf9307c5247e2e785490b3617a4463c78b0f3922ee00c81028f7f3e5c234441f9e36107c1f843bd8756109217ec3a708250386070842d05fa0ef4812408b811602d21deca3b05fa038421688c70336267449681110a0a1efc2848fbb1b4628e45228517097212f451f80f9077a3e323dfca3b05fa24b4463819b133a044407088bb148610f42198a39147a131403e90090b7e291425d80f71e4a247a094c1290f7d368e26385169b13123428b42fd81c210b445d8a4105fa28ec21d8431147228f403e85bd20120f8425f8d8901d201141d185650ca536260708a41147610ec51c842d117601f417e85bd07c210c451e81a70eaa031c1f780e3008a02d2510c11102ae05f217ec2fd1482038445d8d89148616ec51d843b086228e45108a3c9b13110421c8a39147a2f6e03e84cb0b7e4022510c07d099640222c8c38b08d60ff4293c75f0ef104ce2808da281c304cc29380e11476114c51c84571486113451e88c709722f6c522859114420e9c49685051b12368e1c58ff908d5362651f8d45897a27b25edc52702663e6a293ca410d7e149a48fc339026d048609080228a4f231c52084b501c204cc45d882f10622f6c80e87930dda149c031807300ee034c09a810f0222267405f891f0315149e5208bdb0a4e28fc7e28a4499df05940c54527948a24b427f88c7096a40743c885a1117611b4235865d07123d242938a3897b7231c510c0f712590386070850902661474070c8c71442038419c8a4481c304cc51080e1147e2f6c67784c10a16199c7d78da30092040c16d80ef1b112f6e4638a21067203d40708a3f0e6a29121e5c569073d038652088c7096a3d8c0708a2109f614543c885a1203503865208a4501c20f2a515c38b1a890f2e7b184fb118e12d409988bb17b6145403e87910f2628e42d087530dda11b409a865d09060f2a070cf63148213ec46384b5144204cc031812f0a2a1e3c795892d01c226741968f9f145503860ab8f0d02fa027c05b80e0a04b142428e50218c0a105a7b1c0fb118d3c767738471058936361f58412944304cc6c6481b824203ca3e4cf9707911b262c381ec8267231c40d8a45067204cc49688c71036291425d87c90336114c22b844d133a28ec51c8a43147a04441f583a701ee04dc7b186e88d03141407c8fdd07163c72293c38b147504e636485268267231c40d8a45067204cc4968681103629140cd899d118e044425d8f25027104ce463881b148a290419c88c7125a) (ReplayFast.packedGroup 6 0x409a5b5c04f00d52cd606e8650965f2ebc04a912d04410a860278068853f0a7c59782a917090a7e150829f16690a965d08b6b052a0a925b5cb6b17292e8659a8bbd05262e82891c4b115592cc60289122854b0aa41528b31175e2d9a5b5c29705222ccc5d78b6aa25b143c2888057019144ae2878612a253189c893c5710b35449602982a7224715dc0ec42bb8ba60a3404482baa243035c114511f8a421494367511d8bba161c30b511b8a1e17742bd8616a233035c110511782ae13fc0b851158f1e418e2549062a22728245028431140544463c3871a8e3f022414582bb8e3e0aea887c5870d892ebe2878511012a016c064430f861e2ebc5c6820916a12e6e267869896bb0bac1778df8861f0c3c5cd820d16990c3e102821316b90c36187848506194436104820f18053d0626584cf010102a6018837f1e8202a2885c02b1dcd4416030805b0849021e0439104a21300bc77351079eaa0e7c01f822887a70f4c7aa51058ba60a3415f871f8e3e08c2881c0530ae63dce14782bf1ee60762880c5210a4a17a287fc74d0db1349e87f8d2705ea375a87fc2df05ba33f2572c3a7086a104a20ac6050872105256bc65905a52b5656b8ad5086a2b9218bc0f1062e0b4a569c43f087211045694ad7886210ec56b50fd8846034c21550fb8982142c3338faea1f318341d78422948312ac52050f79902371c1328e7487ab00fc2af83d5073d43d62ec856704de17f2879c26d008602d2878c26f219543be42887e10ffe3f8444550d58a160e8a00dc00f003602d25f5c5650ad21aa23aec43b0eb92f765f5820903fa08545ee4beba1aa083c0fb8beaa1ab43545f050ed9baa09846464dbb9b7639046f982411ce536ee876824304aa36ea876cdcf049238aa631cc631be6329c12b8e7298c743b4644825518c543b6130825b1b9d43ae0fb81fd1b8d43a63218bd2a1cf007400880b4a1cb159c0e44d638952358a871c689192d43863448e38879b12a41e650df834627b286eca350b85436e81b817ca1b303e468b4f298a1619a47948fae9c03370470082471ba9435e6338e0104be375286ac2031b4d36c66d890d51cb609046ee50d5848e09346e150d38032042a6d8ce351c3e09646d84d2da1a634b46f082f319f534b617882ef1a59434e74b8d2705f6375a868c2f11929433e8678c59048231f24f5c4ad13d5433e12582451b8543366368e1f04ae36c203ac65f00e9432e2b381c6a073010408544d78a0a029c0bb41798b0e40e20b7c16f09ae05e2864c50b0bea19a435350c7882a134c28a50c5808e012c23b44d98172060a208c4d908213f167e28702a18712ec09b50bd9f5e42f47d850c19df61ab285fcfb11f5e03bc85ec049020542ee22a85bd07c942e639482c2a16f0fbc01150b58bae0fc2859c4bf07c942c611e85dd0bb2193a857c5330b8142b6020804508ed1b4630383a707d61b42855ced107863b12039c07700e6008a518c043146142a63c38710a14f06641b683788ebb0e2c1d384fb0eb942962de8650831f05940c7508b876203142124fa78a7619aa6c3c07d211535566aa8fa705c60b7c6ac4d5599ce361c17a8d54a1470b84188422f845e0dfa40dc1611035428625484ff0e063cac7b885a10f1e05c423583f70a293fd67fa831092131b04484509f8a9e3c7284ec59b00d6426e36b87a0a1330fac20a50978d7a2412813c5f90d593ef60b382d2824b3ef43744121824a048278fc43d07d60e9c78f4591887a0fac8138590933326643b95095889a1472418c1130222243a3aecf0910621d743a9c7530d060f1a03ac4ad00ea11b27f0c50302263f827fbc1571fed424e2fc86a8a12314ec2fe4a418a020e2c5204fa799d60b7466f48c5822a3e9c77842ff88da231417f508f991a092c71846df9e761b7a846c78f07d61d9420a508b8b7a11541f050898bf20a1283ed07d21164224711826118d5422e120825704aa31c2844c2490496320283ed07d1b8e315c1278daea0fb41f462a825b1b69421e120825904aa390a841c249049a39d283ec2450486317283dc24104ae31ea836ce79191a093c718410980120422832c04720ab15ac7ac49e989f627a2785c4b31e15414e2fc827e9f7304447dc501b80920e8a7e0c50107d604cc31785909f071af44804f0b895a12ec47f457d8afe15f42524a6589f611b252bc4a9095e12ac47a4a4d920612d457f4a478d7a2a8a51ac55d203528c62b382791eb128be063818a945b0e2c2354a2386ce0da4532499f801608f2466c44b0a39232e1398596919308e42a348c58ef61cda3e9c2bd0e3f1c7c395440b9e1628ea086c0e1081604340d287d30332267a3e9d053119a1f4c4978a308fa704440ab87d10dd23cac23c8a228fa303dc83b410d81c206942058a5701c20434468835b20a6233c3e8889911891f461ad87d10fa6197428187030b4241ea3e8c5030d5217d42f788cb0fa21e3c79587d3a086066445447d18fa61f4428a86bf0876234c46489a38996401c7f38fc0879b3e0c831410da0a6102c07089a3125e0f32083c10d001a041a1b7c36f0def0d6c1ba43cd81f2140c1e68a33022628b437b8a5e945b044c19680f90a06279432e86930b72291c3408a4c879b03840cc80e1079a415407c850301c21afc51b89a502ae410c83287030a2a3dc42d08171210611aa4cccf2b2085)) (q (ReplayFast.packedGroup 6 0x1241d051d3891a10923c4c7890e35474623b83cb1f6140ce32e9032a39f037c07480b7085a104a3dbc5090f6d47360fd8b30a39706dc0da834ca3932fac1d151c7808e465a1e4c3a7085e0f227f9c11506c611e40e88ff2a38b0da453451c387721dfa8e0c43b155940862f1916104a6097c71047c3874e40820bac505014e05d2234c38b08d241021ccc3990f8642b4862804ca08310bc82051bf88aa194a6c6c4311b1912b619b8a0a88d346b4256850108d146f633d900a9fff10b47ff51bb8f86053a8dcc565073546de225901ea36b177c1f84f799d820fec65244bd897a3de2798c5e308013bc62268f308b83156c2e048c58222231477882df1f9146ce2248b28a36310cc05c918ea35f10cc05c8185147a463a8d6c76b0ef146ae0219196a3533acc17a8dea9a4f349c6f18e9105c634ba8c5c587044d19f629b85410cfa462a144c221051208a28b8c537070a14f41c39170a34f0e741cd8f55007e157c11447838d9a1e0a2e4cbeb07350f661ec85c8a34b011c8cc41e385a217642fd823703c514c6298853f0bf942465aa8eee89a714b48484407836206d413e41e3836e0b3c0f144018802134c20351a39cc20b7c72851a1891e1244193502987a240a28cfc56703953aee247849106493ade22683f096b3399c75b86271d7515a62b48b5894cf0da4533519d891613da8cdc5630aca11ea25bc4ad096e2b628ccc5671eb140ee060903aa32f15ac0e551958be2151a7a3c48f1e8d464e2188ac2a3230eac1f74fa78a563e9a1cbc4bf072d463e3029098888b13142228f98947f135451f50058a0240128c6cdd1210638b28c5c38508be12924bfc97f086225a28c4c0b10166008a4bfc42f087625fa8c3cbd30ab62c2a700ce01230e09641208e4ea30f3a3c1268e30a30b32342338c3ca30739bc6e582631cfd05362448497029924b6247892ca30306dc0d98326a21b39bc73c84671a311fe67378e7107ea39d23dfc3e507be157c1d1474f88b614043a743c78ff21fec011406f8f7e0f1a036c06d000201ba879c449077914662268519091a124421284f5031528b62808a2c95ab07f488147d182261f4204bc4eb012d04ce25581328f83156c3e0466f897619ba569cad315a943a6106910c9ac713ec6b14b5d85e62d72841c241210529367858a4c947713fc51d43a18ad20e8286fc57b21d106fe04790f2835306a40df5023895213ec811419582360652239c4bd08e542de26490de9fc714246d147bb897e3f8a1d8c429084e0ec485b4195832a264220fc4f7012f025c20f468b87d61eea337c66f06661a2a8bfc1930236054405f8070a2fb0fac572517b9d5e325c1fd8eaaa2f310ac22c517780f217128bac4bd0a0e3eba770c3870a7a0e1429b844d22e9170e1c183850a6e14bc262845307ba0f7c03e85c2827f04fc2524edf9dbe3a043108ee0a2eb183c21151739a5a34dc16b8d02a2e3183c215515f89a212925eec45522c50e465ee915f072236b41038bf2a2df16ec113516d86be0df28b5c34909ed45a68b38e3b04b238828b3c241049a399a7b7c5031edd45967378cd5051638f243dc38301ea03dc23b84c30fb521d6216908110e721cc218843b10e921ce43d843510e5458e1c1838500f613341ef516198fe32741238c6ea2bf2f746068dcf03ea382a840c383070a42026f4c6c11bd143be267845f070a19dc08f84a4879b0f340bf4f6f81fa055c7b74de98a8e37a44354e9b870643ea6f4c5470d7a224c6f4819f070643ec49787e1111603ec257802110a20b4c089832d026e1ba4795885106b61ffc87790430cba204c4f1836d1fa13a56265905a9bd3151c8ae886a9bbf377c74a8de905ba3ac274ac2d705aa37da6efcddf1d2a0ba474d515d86b60df28adc85b0716218a1f7c0c107de10922c8c3a70a0a12e41c580f908d604cc3b987650b2130062238c00a05b17fc2c7864a88e7141c23b43a188e60e825dbc5ab20591ec625787b0973f025483c4b77964a2e7c4658b55976e2d545bb825516912d561218b54976f2e4c5a6824916dd2e7e5db915b04aa098c5cf515b969a09745b05159808a455e2b283a2a2ab21ac8a9c6bf10e14546563914f8d7e2b2a8a6c50f0a22452e004800b01912a168a58a850d7a2a0a8a5c6bf0d822a1a5dec2a3177945263038ac49197023c4655147836e06d41a94f73969a2e7c1268b6e845b014c7b941ab835608b2872c53304792d561208b54976f2edc5c9825916a92e0e02190e496b301141d14b09893a122c89d814c87cf2d6424c849b093a122c58483e6965b2e0c58c824d16592e0e12582651705451658a8b4904a62d828a1cb8d04be2eca89fc58103cd2c9689f8b1d164a095458a513fa27e2d3412d8b54a283082412b8322a27f095c1308b928ebb12dc3ae4bbb8ac2087c5a8c03d03912c2e29985fc961309945dd4087848a021a582cb0b160a2d341058b08960b08441028b0496172e345a88207161544f64b086bf12c944ee06b814e8467154c11951398ba208c289bc98b226b1afc4c7513394e21afc53a51318b0e079a897c05b03c92da6068837c968b0c3c5a28b69171a07cc105912e968b0c3c0f78b4d16a207e41088b4517422c125b4c1ef03e208141038b6917422c2a897c1ef061e2d9c5d08b08a25b01640f44baf80b207925d0c059172b16040f44b8589ce) (ReplayFast.packedGroup 6 0xe2c1f583a70ee61de43b28f210ebe104c1e48f09016e018c04f80de821f2a4c0879291153d043e94688e3096a255427f810f0dd61bb47b885a10f2611ac80189ff136a445c1fb8a9893ff2a4c4c8c35b214d043e94688e313fe043c08889b513222a4a4ffd28d11c625544ff879320062a9c9418a9a954f4a344718955096a04d403189ff0f26400c2168aa7136a031c549819901cd2a9e4aa86f90e0a055c0bf8a3b06c20d5c1ba8a9293ff4a344718a9313fe043c08889b5132306644c849ffa53a2a5c7c78a6512aa13fc94688e3096a11ac1c4865d1fba04d40318aa7251a238c7a4833513fd4a767c78a2d15314a6e3b9876520813c1e0d28f06a3cf140c8f3419d833a2644248929682e3140c07c8170a53316fc9405297833a27b294ac6070d752a9e3428aa6a527142c27b52918d7e4884553528f8236064c677525583424952946d22515254a2e33a86731df506061b48180a51313a4252528789521eca942c25f18414a0e2188a98a01b055c806528189960f9220ec41d0c2548b62a6922c800b15dc2e9829d00091e360e18f4d1e5a14943c6527f83b244442cc4bfd9c920f0c5fe499d8bf24972486c43b20c522a683e827d01c11bde454890d13361bdc4d0499b834a351237bc99d01ee1bdc35f89a5025a0dac910899b020e04341968ce8a4fb0b5c753527b836e06d41aa40a9878602a293cc2531b5d28a678d841b07e1289e2848516944b289407081a5144d121e37f8486944f1edc7cd8a2714513f3e2848fcea4ef410425884fd0f293bd693b8ef51d92186c76552779d9a3b4c3188ed4a10749dc84390831c4549de6e38df5048e36d293ac4af0222055c07e84751f720bb47b752738a161aaa8d4d0431e723e42697c57b0baa37a23d1cd2f0f4646a217bc2f71bad49c617082dc9d233a4416d82f11bb13a466f182e51d21412e305904a9f23140c7c8526f899e416a936c0290a960f0c233839323f21672935c2910c1149a633b8324a4cf0d640ba526582c6404401d810aa4c710fc28a47958f2a14520c2c3a701720614368526180c207a292fc113066604da92ec35d0d59496e2ad8692a4b30af439687172249466e8cd847b1f6212fc7cb525787ea0f041bf439b87a20e6a92ac4c90a3d491611f85fca3bb477435e9244a4a733bc1b952518c56190431b8ee2a49f09bc5dd524d9af607c46b2524b9cde37bc0f88e128067492c01980371a71492e67f80351bdd1c8605e86e70e4100160ec8005046149260cd8ff8a057114c81551ad945a46b4209448582c2062a08ec44d0909030e08e81930186062a923c3ed0855491635f8acca3bb477456749d993b21af44eb524389f613f427f8974a48306c40d98220948b100c5228176a1b7055c25984ff21b548fe0cf916c943b48f450f86c1143948f635f86bd143548ee0cd85caa1ff15341e1806d21fe0dfa91cd19f0506071291bc03d246b15840e5523388c611740854fd38a1643247e986a69d67009c0354e9d8a9215cc1e286310b353a5e2a681ab06fe1d1c38a4c9f8d8603f43be86ff02dd30ce64f8c32873312fc1cc4de1a0e6289216ec2dd1bc23a741748e9685bb0b746fc82d71d650b7616a82dd1bd50abe0e882ae8b5f19d433985471f0216ba918c3fb01570214055520980a60a3c0ec50f79b8a37940fe8da89df333f41738dea993f327c77c825504ae32a277ccc9f1916098487b4c9f84c6099412c8c80986730cc64f8c5704ce43da64fc25d241130ce6e88c6504b637d23e5cc33052e327a28ccc251df1136e0768102890b031c28c819b09d613b421284a10315061627184db184e061220cc1830302120c24284e109c610643e586baa45f009c2a483fb245b0f0c1bf522b84de4662697cd2f1a6e0bdc67e522981fa489e1ac8c42a44b0d6c911c19f06f94886285866713c5289e35e8a26a43f177c11e521d81f23ee290dc6c1159148663608a92a303047c33b9180a42f16e480b50c78e0e431c3b5847d082d463e219918e8a33066c28c409789ea025a3e0c4cb0f8129962548a64a06319e481844b7896612da516c4ab14593f0621b8fc0a0a3142c82846d1885e1b42340c4af0d0116de25785b69ec712bc7b14751885e1d422c8c4330b2148562d486909f2712347c952138b0e305a4f4c32d13d1484607d8d62a41f16e4349520d874e482e3388fed09ba1dfa904c25f18b9481e33a8698a40b16a434c51f3867a0ca2167c2cf064927862b0821b13c147763608ad086630cc43d34441888247745584441888247ca901cbb704511f1e03387c68b5f16bc34952018222060a8c8c339065e23722d8c449232116962d885a50a8d41a622f9068a3ff050c11351fd8a5e150433551fb88c219aa8fcc7470f3943e628790f913cf279c2a350c78e0e3cac3b5878f218d47de06d8652a3eb1ab435585f50cd50ebe1d7879893d303ec4f4500582220ce480251dd888247728f9c439155547c61d784a4a3df0d6426b51ed86ae0d7426b80e0a3d70d7407047bf8f7e01241ef519386ae28ea812c43f2325123e2479024a3d318044ae51e781f211b28f2c09f02dd1cf6088873ca39f027c8e7473d86721cf28f1c35901c14786007801f02051d3e0bc822687e70fcc3a746cd8d9a1e4a8efc441087e2aa28eec4351585476e35f8a08a3b303bc8ebc047021547561c5887c8743)))) (q (q (ReplayFast.packedGroup 6 0x126c24a85df068a13da525c5f72329292631c82c492831afc541493f822641da49ec93d127e0e2c4a04a2598fe316c1208c6e93ff16ec3254935a32e1a4a499cbe503f636aa469c22120fe08a2468c11b15351f262dd86528edb07cc73246f78cee40f2228cf6922150dee37b80e10f921bdc284845106f640ac52444518dee35ac37b85090dee147422b837b0d7a1bdc228844d14a5172e07c8a2c88a30dec07086bd11a204b43b683a70dee142452f842d11a624d42e58505034a35147f28a59145a11443b9877900c61d943af89fe91a7234409686f70a12115c52f48d186f61bdc46986bd01c21f24468476d8dee35bc3b688d38dee234c0d180e091a73f3c37b476d86f61bdc3b68a5901c21f2628490148edb0e2c08685cb0f6e1bda2e5ca4f06f5114628184b90f92238a1bdc37b0dee066c1bd86f70eda0dec49988d30dee351452d845114c214242e58a4b023a29545288591126d11461bd893311a61bdc6a28a5b0a2611445258a51144a047449b8a5501f21b62368c67106ca1b42499c13b0ded0dee499837a8f67055c3d949a588963f8a499c93301c10dee4d286f706f6296c6b7cd451ad70694070437b94a20dec53086f708ca038485b810d0a12172c5258a5f11a624dc2c8844d14a90dee23286f708ae495449b88d301c204341bd837d06c20d5c2c9468182221a026b0d0c520a9297e37b901f021a1472519c1b30362088a3a4c5030e0114663a4851880df12ac1c5842f074e01ba4d0c1570f6124ce37b8f9b216e0c6408648cf86b61ab20bfc15714763ce40bf46f781c2489437b415382a60d52416c6591dd120ae33a85a30d311d362518ef700fe1a6c78c474b8ca641743284747822228ec09acfab02690cc608983308def03843a6915d021a1174285835b24421ab43a388cf0bde20b46f0882b0dee0d8c52f832d0e9520b6288836d02ca13dc1a8809b04791bde8ae810d24421d34467832d20e612d441583630ded20ae4d089a48633142c22e90fb0cce1cd43498eeb0706157c02491e1093619d433984db0632151a3a6c74d125e28ca3a6c92f0e991bde37b893286ef0d6c1b583768e9b1d34415882d0d82043c6af810d22b9357e28584c10cce1dd23b4c4ff02ae40dc23c47538ea61da265ec02d245932ee70882091c0d314e0cf837a985b3824667829b1c451d461c58750873b01241ce445188a23e74283810c97af055c257921c97ab12d43e84aa38cce49ca499d06f12651d363a68a32919f41d44674a9f8a6a171a51bc0fd146d293e35e8a4e94931af45244a598d7a296252ed0cb072a1aa24d0c6bf134128de28180748f3b069484a474d8d7e28da3a5c8cf126612ec37b47478e8e297c3608a608e8f1af435f8a5c8def03dc37b872182ae3ee238dc457203d1b663038a968d0f13f428a43199eee1a9a01ac04f078601ac84d859e8053416c0148035063116760228f6a8547157c7cb423581120a8c2068721046900d601a8029048e15b46be40358052091c82d8d53006a00a41238d810052094c2f18a9f0aa308fc616439389863eba18cc2471aa500d601a83bf078600a41298247189a0e4c5eb4035806a00a4129824720b60c646a986c718990c66014905b0632009401681ef0aa6094c123823f1aa62f5c82a82190db236146b08d790d0e15cc7818f2c863300a4129824720b608fc2a885731aa631346b08043043241546bc8d8505e60b6c7ab8ce51aee14b40778ee90632042c08184c302a115460f785530052094c123905b047e1c6c6a98c4d0db2010c5eb90551af23614343926d0b3a1544672471b83de1c6c0148f2d0e8e1e8436b81ef0052091c82d8d531ac208645b58bd68e8f07bc2a9862f0b351c6e2a987151e921c6a36ccc4d019632f21c9c0d91afd00d6014824704a235ea014cd6b20b635442f1823f0052409c6ba81c5008e0bcc6714029a0b6354436c8d6f0aa600a41db81ef0bc608fc5518d69153e010c82a8d751eae15846b886330d0e167c3ce8747006a338c1c9807d17a900d601a8f448db3416c6a8856d847e40622a8c79d0e8e0e4a014d05b1aa2178c11f8aa3153e010c0e2823f20b635442f18aa3153e010c6b490551aea154465d8bd503de00a43d585610ada35c46b783c30c660e4c3a587a118a6167a1c9c02d07860e4c232810b00322f9a014d05b1aa232ec5ea8ce300523d546b7402983de08fc82d8d510bc62a8c54f80290e9a1b646b5813100da0f0c6b88c2d8ac23d5a014c029047e416c6a885e315462a7c02190551aea15447a283c3185a35c265dd05b1aa2178c11f803d177635c42a48aa31ad22a7c31990551aea44440f782191abe35ac2b986870b321e6c0e19209019632ea888c23f007a071282dc259049a35a2813c23f0ad63d5c5518a9e9e931d1c3c3837f0bca166a790c03f209d3c0e888859c98a71a1c6b54c4f848a35b2625cc4f0486312a553d1f90b3d2a8e551825f04a635a2551cd73048a360a54fcc4d18a6091c6254a9b80f23c0a1f1c4cb07c52a66265867720b52a5e94d8a2c95270d7c81349ff874e0fac8e78f08936b01e406f447f8ece1da42d08fc708fe11b24aac3eb2359238e07c846a8827142c1e4c7350cce43ec3538049209d043e94688e312aa03dc4aa810f1546142454981a5205627b46a2851d152e129c54f842d089a2a642818a9b145a) (q (ReplayFast.packedGroup 6 0x32ec102820d1c1512de6d48da7042636b2259c1f103ee1db2239cc4118920b6c61f43c78aaa442a199d23d143d05ee6b28d7b0522366209bc0791efd005e00b83c70ec612dc1e3833302f6005c09b853d0a6e12cc1ad847310fa20cc2fc8a930d52142c32e888b0c2e2104327860708aa11a443b44b390d6216c25983eb08621a1c3c787650fc202e441c47e1a03a436a25bc3c7066605ec00b8137096e1d8e35f87fe896f12dc35f887c896f08fc87381570706004429780a7096e2f746c384551afe3c2c0e4876308621a1c63087911ee205d412a8c868ec700440108105047e439c435888b0fc20d6c3aec0f9188630f412a8c38896f12dc218842f10ed12de053823f21ce055c1c1875d0ec6142c25b88150d7e222c6be87af18a203e40cf87e0902b1afc43b476386b6029c28283eb0d5a178c20187630dfe499a3aec15710d6215c259875d1e1a218c285887a878f0ccc09b85091f76170c1bd90e7202a115c3f7885b10ae029c2178d2c86670f1c00b8333100b1afc44743c7802e1af4284867f10da42dc441436f8d7a21b2199c6bd002d05ee239880510d6005c239817b100a1f841e387dd0ffe222c07c836f10a20ccc089816506da0d6c1a782c70cda12ec92f86e91f960c441b28840900b20141e3417b878e144400b867f02362054264817a902b0f1c0ca847310d51f7628587dc88e71afc00b43c7802e36e428480170cfe0f1c8fe8f6108e50f1e40581550fca14241c191750d5620441ab89ea802f0f1c2848815002e0f1c26381370a2e205c4318f6108ae114c3ed886d0fde215c2c8885a902f3a6c00b4815802e3c1c1e34813a4ba0dea405c50d070e117c28484f68cfb0dec2e1c50913390f1e2e1886b0cfa005c42f835b2446204c3ff83c70fc249d440983691081201628487dc8cfb170c00b81370a7a14dc09d886b02ca06541b681991b3e1f8442888410c2e181c1b2832d1d69170e00b85c30cfa04dc40586071009202e09b89910a82151429785130a7a14dc6f4838310da43ec43a885720821d944684805932220e233ec1370a7a14dc42d8617107a181c0cc836d1f3e366c41e83651095170e289853d0a82151429b852f0cfa170c6f4887e8b8719f409b85c31b9210c420c88428fc701ec78c467d802e04dc43a88730fc619f430388048cfb04dc00b887510e619f4405480d842608345f0480b883220e233ec875101612c440a86870f1e1e4479587651ee245f405c867d0fd21f548218c5306d620d233ec67d0fd11f8e3f1880d24ee205620c883c901b21d4405c41910751f8e43a880d24ee202a33ec0f723264032308c4b120821d946b844198172181c1b490c70831170e2898814882b128c81f437786c23f620cbc0b90301063e2ca8fea802f063c440813706ee224c28684c9082a21e42178017102e046c0bdc1970cf9005e0d08137108a1f8c29e801d0a6e005c0bd80c91982115c44a8611198510565ee85c286ef200c0c78829102e055c09b8881031e2114414881718e61f8c1f58871033e0ddc4228537002e214c0f68479147a1052414c19510e11f8e05b80b9251e205a0c7c13711020fac29b80170fc6223444984311006400c3c78f2b0eca28ac4228de1102e3e7c42981ed082a02dc0c7836d10e110561c18ae5082a21e444a84551b0e359c0e888289bc304440ab906694571f8c4408137111a224c218880320061e3c7958a2b0332205c088815702fa02e44224a2b8fc6220409b888d112610c440190030f261bb43c78765034e21145158bd510a528ae7eb80b70c0e4262446c8031102378444a888d085e28aa446c71b08ae2234515cfbb10f122363f1838300220084446810501f228aa6f0c7e3110218642e188790b2211cc4464dc98a7a15042a285370a5e144c6f4470189fe1c026dcc6bf102536de7228e2f04aa36fa6c2ce3f1c5209546dc4cc38c0a330a6c0c19302363c5a6bfc4bf07060044010850b020611da6bed1d5111535e62fc837a9aef0fac217850502ea029c7924d758d7a21c2696c383203e456c65742e385c634b416d82e51df135c63c7868698bf37a440048158a7a15042a285370a5e37a440a4a5994b237246db824518bd35be24d869485ef0b7454d82f71d212a6e16e82ed1d21298681b8fd8878f0f1c3ff850310bd0f1e27f84fb078d23464358435222a218a444cde910d9221e33886ba910b064c468468788621a1a43ac4552101217e1c190fb11150f1e1c180110042007400b90fb078d11ce1c180110042040c239484d82ae3eb47f74137826e217a407c4c308ed1f76288816520d104de09b888910ea04dc444880f109a1f72407c137111204b4407888386b60e0c0088541004214bc355810308e619aa43ac509101d213685b880f8d7e2212171cd2d22e60b641718dea826f04dc497884c8fef087c91b4137826e22143fb90b70fb91fde74d8883026e22143fb8503098e0c1494b880f14c249d209bce9b026e1f74289887515361e3c79587f7208606544074137910612a428980fb02260cb409b86ed0f262a6c43ac6c110ea221a6b5c1572142410a641c5410a8a14bc29e85371bd131ce216916310e52a6e4419063110929861b3884c94bf139c274857c94b7173c2aa85e71e7a442a52cca5904ae092c7124a59990609046394a558bb23db2529c4ed0d5929467e886ac949f) (ReplayFast.packedGroup 6 0x36e622e9292971b113c21245af971a36e20a3c4cf10563e042d78f94827f051c919813e9d6b0054004810a9baf39446eb82591d2528de2c78a369b7336e46e24e9b8082010c1714e97898638c26c1cfc30d2935ce21e838b080128960148d5b144a360a6adc0291ae528961208d5a849b28941264e91807a2eec82a86929c63142c645d019191511ee285847a9bcf097c70f4dc198de30ec16c8c6c9ac30b6c680ce3118f6097c7274a6194c209141298d2094c330f41238c46945729845154c8b9ac23eba635c4ff08e9315e2ea86431ef90936645824d04ca49e2126cc57049a31aa5c6d16917192ece63382451b812e366d982471bcd2e266d682471a012d865b08b15171209645d382d717652e265c682d717112d868a18e9116c2097c5a64e9185ae09945d34e638d82263a72bc00b21a539560478be6969f0b6c5a74b8b84be2e2a6e4c22b04823722717c11f24d138b600c800d016938a62d18f809c4b097c6f34e11848a33da686c2fb1a2e09046864e0b81f6373a703c8a30d8222926f5c6bf1285379610d8f4e9b9f0e2c21d90229b9336e41778d0b049a34826dcd1671c4136b66898d0b04b233da6d4c3eb1095367e08884b50ffd3676360810e9b371fdc349434b8a6a0d2a675cd9b1b1635641778cea9b37366c6ab82f519d1366e17482eb19bd35fe6bf820b0422373a6bfce65040e37926bec0b9218d13362669008991728946e88e2d0496322a6b8c519064d359e11e887b02d213da4f5c15713d535067778be69a5b34b46a08e5f05ae37526a0c2f105b6370a69bcc7d05b63232696ce6b1b8a0b947284d039cae398c16d8e8699872edc3494cc1a2ea3dec25e4cbb9f22321e7878a2c923f186c48f4c8386120c1c72a4c738d1200d2585c5291615319656f838b15f93186330865a98ab03f48504c538d521ab43468c518d1e4a22620c4cb07bd09de2b382770f552eae123828b0fa71f4c30a4a4d949a3c2c25484af120d2e1e07e80f711d922ee00588ba915348e44544b8181f6257a5bfc33901f6197c69b4b7b8672430a5bac0530ae60a3c93f4b7380e2052a5b8c04724692db613e8b47a0fa0dea5a1c27f21060dea59dcc05040639ca40cc4cf10312c5e46189291432164c4cb445f8b4e117a1cdc55f07352c1e14b82be83af0a440eb48bf8c42173c1fd85e888bf06d4230845f117d23365a98205175522fe2ec8ff084d709ac1bd4771844612cc191449388ba124c2449157237200fc1f241d783f20c1c2bb81d682871dc45a388bf0fee1dc45a3846108ba12542448143170e15ac34c866a828722fc5a1814316760bcc5b948bf96e62dd43b88b4718a22cec45f8b17008609d482a82f3170d22fe3b88b4708ba3d445b68b07117e2dfc3b88b4716ea314459d813104222dec46683fb17020bcc3508b86917f2c1c3b88b4718a22cec0988489092e053c5b6821118822dc410d8b1716ea1dc45a38f4f0dc209dc5bd8b8107f622fa5b8cb7518a60b645b84c5388c2118c24a849723e60b4a620c771168e15845ba804304ea3d625bac771168e117423191d716ea31045b94c5188ba118c8eb4c4185d62cea601c57324112fce2a781f70ae6166a5f6c291239923461e188d08ee31dc45b94bdd807e455a140c28106f51dc617482ef05e22dd459d8b8717061dc458b4b83808248ca3b8c35d0d420dec1328b8082871174231803b02860412221c48923390dfe1bf877108852d7e2bb91250f1218225aec24319512b9611f82470f5630ea549ca9315ca31ac1288c8095cb099c1298e229527322c716824f1ce929868109161048a38ea515d0211ccd2896512825704be09146de4a25936a31941208c78936b091c12c8c5492ff095c12f8b5e90fb0bc493e48458a5214ac307484385ee0cf4171484189563f3241fc3bf15651e8e275842285ef1e8c41f8b5d19fe0bc46a042dd85ee3a4416e42f7a4e20bda41fc7a316ba0ba41768d02907b06a43b18ec48cf319e47b2483ba30a321241cca25107237141228db29073095c1258e208fd31fa4745862f1d191fa630e86231d111f563ea89b510891f5643e8841002e210c3ea883d088e20ec216838321f620fc1c5902301fa1fa23eac83912fe21f44208843070620f44da884521f6420441f883b07163674811819f0faa03e43f449b590fa1afc420497f908621f4420883d087620ec84086bf108921f64218509202a20e2421c87d1906210a3cbc5490ae21e5c463859a91c7140c93a48d1805a3a5a466c02d21fd217e1d3885e845f00dc11742a1804e0a82037c50100dd23160cf89b4912712bc471488d8aa6495a30ac2470c29222e25791e691070fb482548818a12233243fd171002d21f67708016812f13c404b427984f22e0a04dc09b236921ee04d921e90f31b142998f6c90ef0cb446241e3868e078a439c35b23d9217e2558fc090a7130c82848518a2625fa425c5011f1120d625a8fee906701f485d4829808e040a40bc21d2259205633a858117351ffe27f8a6082ff04540bf47e198660a16142837a845f156411781a88edb01148ac90b3209d1d8e2aa8ee68c2b0a2c0449138896f0d0c78d4201840212dc30a821304222fca25bc20117da381c10a8e108403080425b81fb03fa306225bc2011806080c732420183f208040ff8c0c896712dc25990f703f208046e744b7896e))) (q (q (ReplayFast.packedGroup 6 0x1ed44c184d9128e10c46be45c38cc616dc4c443ef80420f6c8ae819906b60ddc2e183ef0f02247440189370bde06d44f489890cc612fc2d28e311196318a3c0c5ef0bea06d42dc908109963f0c34c43ef8b8600841ed85ef0bc645740cc835b06ee06d4497878107de117e4bd8915154616dc4ba43ef80420f6c497915d06ee0664418835b07de10ec48985b70cdd0fbe27e85ef096a06d422f85150f1e1e442d087e715460fbc42087fb112d0fbe25a896b08b619c43bf83a507de08f244bc4b509fa14543c885a10bea1f1c4208925109e3e3433087b48fcf143c4b88841131211742858d668f0320c425a8409002e1b3427e88510d0e0fac1bd878f0f223cac3ad84030f021f9c714891d241a25c23f3ce8104b63b223c0ce8704b63b3a366c97b12ce2a8c21a86cc8b8724bc8ae8377033220c41ad84b5085a1154227845f0b8625ec4b38aa30d9b0e9c338924312ea145422d86cc8b8712d41bb835b22ba0f6c2168455089e117c04d85ef125e066441886870f1e484433783a70b863cac90589168cdf25c4551896a88bf260c4b98969154613f44be85151e2a21021edd15d06b60ddc25a8021125e1aa432e83db085a115422780db01ba0dec619845f0c96163c35684f90a1614543c987810fce19bc908884f92d626243e385bb12491f9e4a6894b129e01bc4a844d9923a251c26c89828ebb14ec4cf905488bf1774354856b047a002c6e081c887b700840da864f0ca6369c2ee8b9f146a30a40718bbb186604343f386630a8d0dde1ad8376879f2eec2f781b506f2020422f85a71f7e0ed4331810d09a22c942524379977616941ed83cf08c2198c2528b2502190dde1bb85ef0bea06d41bc844f0c92005c04d875d10233f0c1ba86990d260d2434f84428ebb0ddc2f7837908aa113c04d85c3096a13fc21685150f1e3cac4c88021020e0dd41be8361047a232c0868ff7001646643ae45c38042142c2e1823c86f30ddc010837906f617bc01088cb0a1611743efc23d0016359c8cc8b2486f300841bb85ef0fbe08f40058019012a0414072810d23320de23aec8111df2029c3ae48118d7e27323efc8cb06ed0de61ac80f719fe346412b8c4286ef00840da892f06ee1f5c1ad88cf0d5213ac1bc864f0ca6369c2ee8b9f146a2e3477385470cb208f4614800b0fbd0de61ad86a9085a367c1b08a5106f23d9c06d87eb986604323efd055186604346aa437786ee1f5e28588ce8b87002c04c88bb088647421bbc37706b61aa21bbc4ff096a24bc32e83770bba193c21685150f221e4c2d086ed111626443e889b086ef06d41bb835b214e1f7a1bbc35b0cba03e46b1842d0c9e00845cf84ff125e170c0da837d03320dda2e1c0f902263d8c031907101c500860da892f0bf20d7c354865d214e170c92e823909d613e42858a4d0f9e00841bb87d71c661f7e4e488110d7e275471486530c9646fc22785ff138e18444e747d7896a410c38286ed0fa10dde354865d06ee26c44d780f91ac6373c35f842d135a3e844db43778d5219741bb8a23109e367c35f842d154238a432943778222222c3b983751e560dda010c5f906be1aa43e7865d125e00844a887eb0d7e255c7148653085a4842010c5f906be1aa43e7892f06be17e441886a90cba2e140109061122d008635486bf125e20c43eb864f0ca6369c30b908b0fbe0e1401088030256314a3efc65d1c5216dc78147d786ce1afc33884b5085a113c28a80170f1e3cac3bb8fed24021374271877f0d7617fc207864b1c52260a3e7c7d711361f3c44b86bf114e38a4329842d089e106445047d7925e1f7c46a87d7115622bc3298e290d7e2392457c42d089e106446f47df915e235c45987df0d7e240c7148653085a113c20c88fa915f197453388b101fa358c6e786bf085a22bc7d088b894cf12a432e811506ce3dba526c65d125e299c47088ff114622d447b88d906ca410c08a87030b42210447a84551f4229347b74a678cba299c4e889b3123238ce1968fe094cf197453389530b6e2612533c11114ce1c0c38285a10f023f1c4458a7d153a2b9c71983310ce2285c78b8455089e2b6457984b903093c5e32987c90b1e19bc57f4a6782ae3fb45338fd897af285c4ca892717ae2302786c501108136ce6d98de31c7209047304db39e1a388412a8db29e1b09241218dc49b4f193c2bd86528cc7142c33186aa9b4b36946d382431b55380e7018e0504823822701c2550492380a5c6c385171a005a785c10705ed3c0e35f89889df31afc4ea4ef7847e0d6407e922919fe450468c4e3386d229f23ffc43b0ffd1ed622787b498f741b463d8cad048a391a63dc25b048631ea33cc56b0396086c0d891fd1f4e303c0948679064d2d767198b5d1a2d38ce5ae91a29b9303743fb865296bb37241758b5c9b93346416a8d149b831774323918b0c2d36b673082f31a31324671182f91a1531e663c8c9104b638e468782f31c8d32466378c7105da31ea63cc2450486325c62182f319590b7e16f8c79048a090c64b8c9105b2310a63ccc7904b6370263cce391a1e0b6471942df9b5a31e47118e1f05be342a6d6cc7f18fa0b6461e4c79849e398468c8b5d85b2394a549ca931b5a31e41228b5c98f336b4721825b18f136b612e825f048e31c25c4cdad1b922e2467c4eeb851e3812773c10723c23f4a770c2f31ab9) (ReplayFast.packedGroup 6 0x24bc041802501e20dec1ed824104aa00746dd861909ba115432884f92262380a27cc2090a9e2fcc3cd81c3180633340658bf700560ff226ec083003a24bc01280f106f636ec1ed8209048209542a7810d0bea18647cb8e3d006e137432891311c060ff45f98bf70f36032c0e18c031999137606d8d6c87b700940af801d125e020c01280f106f60fbc1e7802b1b760f6c2a7810d0bea1864328845f07fa380c0f5c58703d6134600480130169117e1db83c507863e5c73d43fd80a215cc84e43ef81ae0df21edc1f7041e380c5d783cf980a09245fa43818a961a0c5ba40f1810624bc07842f58492095417a8d0a81e303c41be4025803a00945a340f1844608a402c86c9166900961be808301e215ac7ac803d14ba40640128009125e3d9c83281ef003a186411386c903da19442b780d516ba0dec1c083cf04b6090c3e58c77178231d46398c30879f04ac12283cd851a32aa095ce45052e3332078ca5d010624bc35480f10096413c22a807d214a1d3c07140f18d5246940784035805a00d2078ca5d1b0e1aa4041847b06fa1a4c0d2819909a20f340788009233103c600e892f0d9207b43288589089e278c27384e909da14641a980f102550f363548a5d0106089c03b919887770e1c5c643b19c5632241278e72875339bc642824f1c4d0e061d4824504b639045fb83811c790ea61d4824318ee2f041c08c7487532f1c6518ca707030f0c2a682150b360b7e79982c2846b091412d8e40838f2fdc722809597da3812044cbc719562fb4634408381060dec5dd81b1146a007449781c71eb23d5c80c85a70b760034008804715263efc331808918f631e46488dad049e30f463f883b178604c4342890281132b5c16f4083803a2d1c04a801d06fa033406b837b146a18646d9810d0c86020c11a8dc71bee36d46f88be519920a34108804f0112103416180bd0dce1cba11ac377046a09041778fb71a3108d66db8e2317ee3334102804f00560a5c161872d0daa01ac1db83c11f2e38f2041c2e906f2020c6d78dd3198e2f842e9804f0469020e1218dbf17be3314108804f052e1034161872d0e521b5437280bd0106000c5f38069026233da1bccd85048637321bbce3f048239c2128cd591ada09046bd4183870a0e1c2118016812b02540afc0db06f905761bd810da10604340ae824304ba36f20aecdd104a236ba086d083210e098c8c640958c92007402aca9306f5007602a801d22ba0d6c0d281990d52233c27c850b14990086010809518fe097464e409584ce096c73340219cc2325c12f8eae803b457401080950a16007204ac35b06ea0d1c0cc85ef004208f400c892f002604ac04a800b119606942fa80a5036a0414086815d0c92190c2d385bb01c60ec42a3924f02be0f3a0aec5ef004208f4005810d125e004c2fa8f5911a6088c06e87430ca104362f7802106b60dd411e800b021a004c4658361033206942fa8055125e07940e481830b1e057425989fd065a2f5a0c1c35b06ea232c010810d0bde08f400585f5039200640828347033224bc009812b012a02940da8c630c92038c04085a506f2057e32b82e282bb041c47f8ef7114502961c28387002e113c0ae401d919e17bc1ad88cb003901561ad8021014a142c0af86a9030601543258a3506fa043406d8c3314ba1d742dd866a80ab177402a41838042193c5cf8c2901c603946e487ea80ab26440af86a9014a142c02a81b50f9d057e01080a50a161a7c2fa815f1eb2041c421837482bf17bc010899e814b1ab446586ad004217bc00ec87b047a0264221801d00161ab42f785f5036a3d641bd8b250fbe279c22e8461105647d202ac021036a24bc25a837706b645740cc883107b617d42f783bb0cba117c02a87f30d7e25ec7e190070d9a25cc227815e80ab24bc010837706b645740cc83db0776117c32e85ef0bea20c426e810d0b62178c25a83670ce21afc052898900aa10ec218897107de260a052c6bf09fa17bc2fa84b5036a02943fd8fc3200e19bc21d884f0d25029633883670bde17d42f181b500aa10b421d80a507de1fc47e1815f8d5613ac0ae848d0d2905763c08422814b005c4d1885080ab116c27e8515079a1e3c3c884e109c605740af8f2b0eee1dfc3ad840303061aec1d2838107fa029405b80550bfe15d4207838b0f321fd41d445b189fa19740da87e50d7e24747e19007122610ec3e38f8d121513761dd865d0a16278a22fc4b5129a243c26e86bf08be255c551895089bb24ac4a6865d0bc61e443ad89e30a16254426e894f089e0fbc4a591b908760e2c760840104b639ea26ec431083224e21ddc02106b60ddc25a892f0776253435f89571546254422f87910b4203ec532445f921a1a1c4a583ef129d0eee35f83ba87df11542d890b0877700841ed85e3125e45741bb819910620d6c25a83ef0b1e117c2e1891d12e225ec27e843b0ce214543c787911e561d6c7f684dd09c21dfc1dd83fc8b870d6c1ed83ef0b1e17bc2fa81b50b86113c00b809b1021170e010915d06b60ddc0cc892f10620f6c1f7858f08be170c34947b5891a3d0a3c0cb9f10f610922e1c0210ca22e7c49787430bde08f461480130016038c82a82230101117e2f785f5036a115422f8aa32102132c7e190071f020eb426cd28107bb2f741ee445f88aa19442ff845f0bea247440183670b86)) (q (ReplayFast.packedGroup 6 0x389245ccb45117109a60dc82b904d1271e0779038936f2ac41c58aba909f3d7c51041dd83ba09d6301860114d90776561860714e5062e00481c1109d058619a832d13f9039e6cc829d1ad9027609380bf0bf2062c27a816114a6027403980e704ea462432381dd044926d689680e2936308246ac49af980a39c41e08e6e935b26741bd4753802e031c1dd887e88d3438c65341d388d21d4c820411783a6045c189453f8a0614fa4d1c0a70cf91dae3b5900e8f2f186c3cb499f84be29222bbc57724d5253e278894e930b097c4da497d84063a724bac2711ca925ce3398c609127140c449488d805a22324afc01d12bd25a602290289107111c441409789de025a4b3d2412405255e527823c92ab156c6974951851e49624a7c4eb145109ee5c1827a89a7134c354491f8ae2247a4a6c5e51aed206e40d8938833b182c11c819c9297143c33d91f085fb0fac17e49398236064c05f8b72926f0d741bd47fb870a0e1c3fd44bd8cce19dc26384bd22ea012480f90290d2124ae0a98546924b0684778491da1f60e0c6af4917a07646ca48ac017089e060a17ec42f05f9244e1a68fbd06a1243e1d58c408a7f14143f8439783363512061c7dd0e6a43ec024850b08ba0a6c00f80c323c10a6e39a86670a161174288816508261aac353835d1eee0a6c1cb40c38236064c05f851102ca058c06184f70a7e0fc2485c11b032641223dcd18121de1ee2481c425002d240627686aa91ff0e2c5714415867e0d041924137882a04da47dc0f911a923961d3842f12a9237e125816e80db167c84d806c91af222c819840291ab321c0b748cf8b72132c600474b8b72132c80383e50ca219842c2874a890b32e414b8d3e82c7031c947412182361444267819322fe058c0b08a2e813b037c04e807700e6048424248b9894a309493041638236133c33b816324ca360423180ef1ae10b3e08f8677059d22ce1ae9092916316f48df48af874e10bc09947c3886e1f0a455c5a1145921f62818fdd1f16224a428cccf1f6a388a427c07711a5210627585e0906315345ba427f84fe46ac141415d84fe0572140c24d050108ce1438232902318d473847f581fa2a5a3b4c01d15961da400e88ed137e044453783691fee1c14376877516f51da600e91510f7a1d5e00e8ac90d7a2b2a379c4371b4110fe21f8424866346c451e8de0831f07c46f84067831e019c3798756833b0fb42f0401da44a00740ce8987066214240ce8f07109d067600e819c88f30eb430b443f816e3cac510419d8662067419885090ed20cc43f88509034a3fe43ce8f0708f220443fa904110621dbc3848de1087d11e623c8af50c0629ea0c2c369030920c653f86bd1501204656d86bd15b91fd64288af68ed33c1c43e44798c0e180453f443f93a61af44ea433191560cc440888fe866300744c887f1115e1fd44978d9d02ae210425a883108f21da4382843b087e10c47e38adb15ea0cc45ed8a18915f1fc44e88afd125e2a7482187051f8e1bb41b386bd15fe04440ab8a7d235e0cc45798a1717b62b6425c87d091572614360801d130d204600e8810914310ac44bc4eb0d5521f67c1890290a31af457a484f8d7a262229fc53f0045210e03d917690831b0435f8b0090631b0453f48118d8224023e1c0b90f85200e2b0856b0d2d1fee21580168feb1b044e947f18fe22b9c55b856f0fe91fc655b87f10ade2ba23f8cab70a123c1c3f847f58d822ba2266c07b09991fc635e8aea859f0b3c93247eb813645aa3f3c31d063e14620c7c4b900ce063a3efca310fbe038c01e92388fcb17e405a47df836228c403980e28f9f41f413e83228f9717e426843af8c1a0eba3e3c04324691e6607c8dce8eeb2e1c5c0889c8ebb3e0435440e7877601cc073474f9f021dd2397c9fb065a22f2366cd171cd60b9c72846c98d7e2af45598acb0cdf10ec5204657a3b628322e9ce2d2071170e70181f103ea0f3a2d8c4ed06a516962d285b104aa095c65645b1a1da39e22d2cdf91baa096c633437985ea39e41208e4685f333e417c8dd486ef36141bc824906ed0de61bc8df08adf489400e454b8a5a137412c887c8a5b0b5c16d90d689f330e47088cf889bb31646e1825f1bb90f6e2968a9e804b0f6c6d8401d804a00741af85f9050602cc3548a5320a649741a9850b181e465c1be80db0f91117e86790cc87b716bc16c8b88810720e40418d2c853717d487d8fc30092401c827408385ae0b6c5d9402586b6009404181eb808603c68cc90550d51020e1ed84dd125e020c01280f10536117c32884f903d60e4222fc0db1aa50a6e012815f09ba0f6c041802501e224bc1bd84f917c200746d78dc7021a17d46dd865108be0de46a981a5019a331c14d89f713e627c421883e113ea0eac3b6429b853644c46d244f981ae354a26ec3db01060074497802501e20dec6dd86190a9613e406c80cb0ca233148988da503fa0a3c26e44f98a960074041802506f636ec1ed861917be15bc27c828f198a03346a844f9842a13e22b7c083003a24bc01280f106f60f6c6d2815f0add152e00e8083004a24bc078837b1b760f6c30c824307de2f942a58da50ade15d606d8d588adf44c4328454b842a0a1c27cc7ad035513763d68c0287b70074041802506f604342fa8dbb07b6095412084dd076e3e5c71e83bf0786361406c8bf689bb) (ReplayFast.packedGroup 6 0xa1c665428b85163baa19dcbcb05162fda0d1c57b0ac2171a057ca4d199100060d180af1cea39dc30e89790676000435486671ea2261c73783fb071632044b791ab1eb616fc0f7823f0f2e39ca19dc1a3015e39d473b861d12c60cec4c581a506f90cee0d180af1cea39dc30e91348347000405781a31cea193c32585bb0f1239bc2d181b10676320402a83fb0fe61d7411c8f4e867700040d1864b0b761f1a0d1ca5b015e0004327864b0f1239bc3c28e751cc20df44c78c8107f6248c4bd833b113e068c35f897694b702bc4ad864b0c9e39d4000898f1902296c1fd83d11cdd296e7aa86e31cdd263e3c2864b0f8e00023c2c0010c96193c0578e750b7a3d54737878506fa036c64083fb12f61afc4bb89358a121ab23c2c64f08ae44f2371c3fb12b502be0008a7d0dc6192c3c280af12c600f450b81a513161afc49a898e8f0b1b8c057864b14fa285c0688a7d0dc6192c00080af04322a044a240af8dc6192c3c28a7d0002296c543837d0d26067c4bc88a50cce041c7a88a9f015d2a1e5438a5a9527069450b4a6799560a446344a5b8dc6192c54946e380021fdc37148bf95762b245588dcf15991b8e000878514fa299c37189790dc229f449480af04222502371c56f0c9e115452d40af992e008460a8eb11d5e45ec7558027015e154c37181cd117d2a7e54e813112812a7669e8c4307f634e2533ca670b7e2a74543ca8706f92a7653385bd152729f44b14a6794fa299c1be81a5033e2a1c2dd897912de262c452843b0d52199c32e9211130d2a1e0d28a7d0ade44da540c06b1c360a3c66e4a6794fa258c3278a5b889e163c35486ad0cba142c4fec95b12b22574037895e9303387470984671a0d25065e3828398420fec60d405585060152499d285178d21e6246842a8fd32504543458d9f023f0c34c848d0b191e8626386988f0b00040df8a7d0f0a285c066812b12891e1632780db019e04ac1be893a8ec708540fd8e1683f307e460a42bd84223832002cbf718462fbc14382bd0e5a1ca438b8f4d0009075e6118c1517de075c6084715940201bc502470d8e1a307c1088eac8e1b08541098c148c2b2fdc610861517950a366688eaf175638e2095c12b051a0a2c66e42bf9c823b445d58cd8840f39041468ed28003000410382be8003081c6e38001180a082c73046e584b23b42206c1f91bc5081e53e80010fc2081c3728df5081a36ac8758df307aa37bc06c864f0e1a37c2206c2070dca00042068df30426378a372ca7d00021f8410481f10dca385c70c83d51c2603643278e150e1b0fd44bc46e5800208141048ead081b00040f78ba0840f00041038be50422378a103c001040e081460a402b9266081c0f88bee800300ac0008c05057f1f8405ec0d71af5000e06c8c04800300ac3f080010c12035c6ac82591b2d0006386864f14fa00ac3f0800100062f92000c70d0002193c53e87e10007035c50b40018e1a29f40158c1d1842308c38a8bcb052e103415f872d0e523cec37287630002000c05e471580561f840668bd88e1f449466a470d80561f8406d80d917b118265f28259184101ae14882971995013e2e7870e8057018c5a189810fd20dec3868ef50c1239c46e38e751cee39cc1e2802b0aaa27f43d086d707fa01ac517804f10f2333a304cef500c61c5452d8df51be637c42e785490ae20f14894879b03861e145f68a2f10f2332414b840d0c11296e031802b04b23b2c76883c50a9e44a41fe87a1145e1b5c5b58a4d10f308a443c470d8e1a1f823f4c981047e299c6e38e751cee1fa452d4a6794fa26043258063045224a2514cecb1bea00ac03583b707820a8c7624a2397da0a447ba49818fc228a43278b43011e26047388dc71cea39dc30f8a23047e02d44bc804507ea39ba511ce771ce2187c52d49818fc228a43278b43011e29f44c08a4f016a01145244a1786fa258a4c0c23f14ce260476a8a171bed260611f8a7d0fc228a43278a811446285c1518ecb19b62ca44c04a8199920a5c4a24a1794fa155450b4a7b819a3592533ca7d0fc228a43278a4f92c615d6066837c88e325a423885748e2b3b5412c8df68e1b29442baca6706f609642ba4471847e293c31b823f149e033c3868cdd1bee0a3c15f802b08e220f2386cbed0e2a070c3868729078e2c1c6644a4f9daa37d45f6802b1ed220f2514ca2912d2033c5288a4994fa2d0c0478a4f1bde37dc6648de3005a29ea517ca491b5528a611f857512d2288c7378e751cee18745174a2394fa288c5144a7d8c6e18ac76a4a7b809e0a5c161872d0daa01a40988be719fd299e06d8d9694a3036c6bd4a4f86f6096475782ef17ce34f2526cccf04b2336a524ce0904b23862520ccd5199e337466981a908e2304a51ec23f0c3228a4517c0db144635ea514c02b1d8a39bc2aa8f1c9447156450bc02b1e391ae673b86b91cd9205e7c090308d9715ec40b422d8c720a3c11682bf0d964402506c52503b11e261e88f54845f0fd4117457797da1e242bb49fd8c36449a054c54907f602a24fac5651f2d2606206898093e747144dc49f1952229c40e88a0893cf282456682b714e1278e55c8ac707162aba4eac3671521274e4c78601130527466728cdf04b233ca4e7cabd15a22acc2c88ac4805300a467949cd9a7a096412f824719fe48a40df8d0e929b055c4a649c984ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1a388c221000d013e2aa86190c8e25a46118c1b009e06a2304c60918091b967bf84a3173517fe1e18aa71979166e0d48c1a83ff1884511400783fe17fc003859b0002080c56e40078bfe001c0ff86e5040629f2372c3d906660a2e3cb88111ce9056e1458c2c82b303741be400783fe166c38885ff0dca080c50d8825104200043548667156e197450c867501fa2e6c46181070f62341c5e88d3b1a7a1fcc6b1815b02b201444be8027000d1b9619982038dca080c73a45ff8e22166c0ff8adb0bfe00042b786a90cce194c50391bf089e03f45008a03152e28121fece75180a39cc737802d8a920f0c01683fc83573dd40d547118b3607fc000864b0e22282c50d881f14fb07fc199459b83fe29f42cd8ae90af62ade52786a90cc2199455b85dd13ee2a82574c0010c3a2b765058a1b103f1aa4333865d14320df407e84a903323e140ab89968fe71aa4333865d0fe628622cdc1ff14fa2b742b7881f0b352b7653e85b90b1e07fc327844f0ade28045018a050d52199c32e806f140d29f60ff8adb066618742bd90dc8c3b29f430e8e7495b707fc56c44718fc211c432744519cea155473b864f019e02d4667823f08a2449256cc56f0cad2a4e78e8df0931f2a4c6e341fd967607f40fd8c1e8c3b187473b440d81ae359215ece09057a2fba0ffc40d03fe263c5f78e091c1a084c3fb8e16931f07fc15e8e0883ff10344c781f983fe07ec0fc41ff980a07fc730440d881a38246d582051c191036549840d1b8d2a4e0f981f11cc107d601581f51b8d285e0288eb293ef37a4413498f807a261e8cb86a892f303f454e496f95e21afc576496d94e6251e3608a70927b2ae435f8abc901700f48cb47f39252286c07e8503095205bc787846c8f53176c4fc478794161b04504478588ce34fa23cc4cb25023e6423c47118e223b4430e8ed28e23188c3178ed48bb71b044fb43bd8af6184c30788450bb60ef438946db9c2a38fc14e8ecc8a9f3e4c94c42a98552153a31ac2a91d86153e1e28c1a85530efc1e08c1e853308346ec82d919fd083616b82ef1a51082e1058df317ca085c6f1420b8532082c1068c1e85333ab41078c14850732ac634829d18e101b60018ecb00da32a20f3cdf719920aa46f641e58ae6153c2cc90a92211039e0f281e700264392057c0e71ac901b61fb8ec480073de41fc83f51945000649a8003050619fc0368e75000221140578e730c5e1aa4333895f05322e6c2c18c171686015431a8ab68533229408380fb1a3102be0018001050615ec60b8b4315ce000c000857b182e2d0c02a80430c1e14f40368e230c260a0c5c88b93149e16fc10d8e090d52199c347868d208e39bc49e8c2d05321084066903b018e39b4252837d02460dca001c56f000502a60d38d7a80070a0c0368e7500021fbc354859b1ce6194c00186db124246ac8cb86e1015e320401e8e6f0152333a36dc00100da0a0c3f780031cea166c73986a90cce199430c867f149e18d402a85dd1f8640fc7a8896c8c6b07bc2a487f31eae388c11f8f010f521e7c2cf8599076e15cc8238e091cde08641e18c048007166c73986a90cce2d0c55085871c1243ac001459b8af616ec5508ab68153301404280a8850701b473a800115b20a0c4a391370c5e18d47398e710af61b6c20e8c170b350a0e000806d15b22d0c73a91370506305a2cdc21b185907d60fa8c04850715ec101c62f1ce507368d586a88007186473a8b430fc2371c61485690aaa08fc73781a90e2207343c385ed0bce0fd42928e710c8e39cc2cd83c3000502be88780d31c12080c602406d90161b94057806d1526258a057c06d1016115c329406d90161b94354800100da2004057828312522adc55085870412465c01e870c850701b440586e50d5202bc000866713162b6c50b89870cba184c0cf8bdb114a25e44b7843b242102be40586e5226e01b640586a90002194c56c867f0cce01b455b856f237e113c2e4911d015e46ac8cb803d12421d8c3c2828312b502be4058653089e1b9400087e1041202bc8fb80cf131d2ade55b86a880db15bc0f78a4f0d522b6433280010cce19fc40586530cba1fbc49d88b1089e172403685dd223a3f0c81f896b0fe625b6083895b0eea2a724b5c7e106770364112406d885a1b9402a80d9019e0afc19d9165078601b44b6921112d52b662b7913c950f1b9415f86890519293e0d881b51685202e000857b14a62b645278a8715ce2d0c550880b0d52198451a857b036a177462f8aa0950f2b64000857b182e2d0c02a86ad0436142456d8a8706f92b6e4b186c112c12a1e54380db0f2e2512527cad90d5200042bd8efd0c26183c60b84490756176c02a8797149e109256cc0010af62b6456d8add15cf15ec3e3923500aa00445504add8ade00045a187ef15412b6e2b78a350af6171c7dd913c95b316ec2b7893522792ade5a1827f14b92a860da85dd0eb9251e6f58946953f15ec60b4a878fe603341454209841207c40fe8df2841336ac1048e1694b738541fa8e12949b332c0f88cc88f2f18dc3208eca8db7158436d46e58c6e18f476840af86f62d0c3728797223a2e7c2a68a2f16ea02ba4c7c23f12ef36546b28ad5197d248e7618cd515aa384a44fc43b1d811fce1368c288f2f37bc12c8ec48dcb1b946f947898d123cba3c2cca703fa31a2145c28b199a) (q (ReplayFast.packedGroup 6 0x1b60f7806c806f000c70c8e090c6e001c0f780370fc231a412f80851c2e15247068689058a0296396872b0f3e1e2c2cf8599076e014c88040859c323824634825f0fc218dc0f782c50e561e2c0ea89df07f6014c70a83d11c2500de04283ef006d021600180371c32382431b800703de08841be80cd00db06fc7048e05048e332c0ad87d2806f000c70c800700da00dc3f08c6923ba087c70b8e0d0d1222c40298abc806f4774036803701b2194a01bc06d0072000c70c8e090c6e001c0f7821f0b6616f46d58a2f0aaa3c741cf80371c2501b60038227000638647048637000e07bc01687e118d2477412f85bd058a1cac3c581d500a70fec7aa8e12805b001c001822114f6000c70c8e090c6e001c0f78ccb175606fc7024003814a1f8401680070006087c1be80dd0ca6080c1ba807d06c206640364003800e02943f08003005a0df40cc916f044e014c06a8375051616fc1b0806d833e00047aa806d11f22bb463589ca80a7000c003802d044e16ac8b78375014a015400081ef017618740298084817716ac60b408586c201545c78e75180a39846408ccf010a305c73b4085810a014415391250b9e1c645af86d70dce103c35a8a17054202ec25c812f184e3fda001c0a50fc200b400381ef0006087c5b4807d04060df41ba80dd017a194c0d5815f051e336466d8cd119ae15cc34485491e6e267a0afcf5500da29e2001c007044e029402a817b153e001c01680a50fc20df40bd815f01aa070c14581ef051a0fd4162872b0f16000c6108a231da9000e1bd81c10ac20754056800283ab17ac29185ec83870a2c73a8c811ce20fe44b7415f82f60294003805501c6075430e8007014a01540bd80e303aa07bc0e18053851a2a041fa82c30e5a1c5c0af805312a211420e1cccf038639da0eac57b1e4e112459341c3854e1fa20bdc56f0059057e66d8bcb03fe337205ec05503de39d47308e73199e15cc344854900a616643cd81c303b60c1c1a38e52816308fc74840a5805a0fbc0038227005a057c01680070e220df4066856100860a2c0f781bf02b63d5c11f80a5016202b603983a2814b0b1439687290e2e3d3430a805103b208b42928e430e3e336a039c50b0d5900ce25887fe805b0004003802d00661f848ee8073043e080c3548abb0cce2b247a880fd153a01e40834073805a00cc8ee8055149e001c039861d040617742bd85b5014901ce016803323ba001c1138abb0fc2015452785ab0b7e3d54036894108b2102443686a90cce2a843ae8ac90b9a26dc73785771d8d00ce527800700e600cc056861d0406087c2d585b5168617746f48541154102b6019802d0196035c05e8cbf051e29ca019c0330516033c38881bf02b6251a052cde90a821d72019c073000e00b41138221037e02940678032814b2aec56685bf05462ac421d8ec1136e43ec5644073805a4772019c15b14e500b6000800703de186401980550fc222c4039867f0b761f243258f55005a03740698d7b035602947688cdb10623b12052c25f12ed00b61fe802d015a03545cf823f058a1cb43cf8f3f0daa029450b90ab02f63b0c2b985490b3105ee9178d94814b307c60d85730a9a1662039c0330fc21864000800703de05ec10f865301ba034c1e98073035625dc010825f014e0294768417b800e05ec11340ad805a075449182c500621cb439586d50dba02b450b83c31da248c466c40ad815a307a0eac93304be029c7688cdb1d8a0a3c468402d994e32a45e3802d194505ee01987e1000e22c402a861903de3d540ea8647089e026c136847101aa0a341fa837b058a1cb438b817b03ad0fd612f83f51daa070c14890b8851b299c3d6828c88e3001c01988b10fc23d540ea864704da0154227809b0c3207bc54082c30e5a1c5c1fa837b03af18640f786a914a62e146dc8c0f03ae01445f68451845a3b521fac28d1266097c5f68ed4851b2f1c5f68caa84db39d46408e6f07f624f20eac8b10fc23d54036893c8357329c6548c3521c615245ba40a58d122af2039ce751cc239cc64087891cdd00ce30c800703de22c4039823f006609b47aa80a50ca6033c06c815b07fa0afc0d580ad95aa2f2a052c007116201cc0198f5504da08fc30c81ef0b76087c052864703aa03346bd82c50e5a1cac38b8f3f0f1602b46cb80510c320a34143822c851b38f44468e3e845b447c0ec40ad98422fdc60d80ad0ba2154c1fa85e883ab01cc019826d000e16ec0528647043e22c47aa823f0c3207bc0ad86a90d5a142c60780b1051a0b1439687290e2e3d3430a805103b207542908525060e1b3c74c40b19cea30146678e231ce239bc3c687451119029632780cf009f056c8994033800e0294039823f000e22c430c81ef054600cc06580cf03d60b143968f3b1e7e1b54117805114520f1c6f8888d1bdd00ce039800711620a8c5a180b3016208fc30c8a4f03de0eec027807901b2035c32785dd017a0b143968f3b0b4e07bc7e98107006620f46ac404f91620a8c30c81ef009e191c0f582c50e5a3cec36a822f00a228a41e38cc91be237bc1fa822c845f166c5f241eb9cea371c6028e711cde0f04117404f8c9e07ac2388c21009e2f920f5cdc708a23012039c1eb000e01cc052c96b0ca501ce5a180a5011e293c0038e2d185201cc1bd81ef0c1211c4528864e835706ac15f4797844e) (ReplayFast.packedGroup 6 0x28e044862b1c8a09146554095809e47740ff8575021207e41be80d5035e08b404482c5014600143968717012a386c1438e44814708b404482c3226e001439687290e2e3d344b780950146386c722823100a22832141c24517ed04260278109150908be3b18bee809f15bc02741c79886328c2338cac812b021c04a408983ea0b0c3968717011209140e341f983f20af20f9c5f901e1013e0298001009e07cc0f78209045e087c136c0d30ca107d60848283048a07d2117c5f906f618640eb822d99020a3463442098bf2022e021808a83e700042fc837b0ace09e40e48657007a075c6408c6903f62f1a0ecd097120d075e89e8085814e24f2029c08516da07640eb805303e5075e2dd833b0ca106be0eb81ae83b302140ec805316d9080e06c865083ff056c54241f59c0a0a4472241d996da02140ec81f382f6032c11041eb955e10bc56041db8bf209441bd41d996da00042fc837b009e033412841d583aa075e31486411ced075673881af8c563b32097c66109a502160d78b6d010a04bc3d440858ade02120e6c5f90001070e2b1925a835f2db40c7802a83571afc484418f81ae06369268d58810b02143c38b6d010a05ec065802a82f7056c4b6415f931e3822097c15b019a02ba042c0850f9e00042fc837b13de056c067865106ee04ae32b85b91412280c21d8a00810b000404e8649005617bc2fc808506f6056c83e8039030620dc89985b909a2051c04041099c12388c14e8e7681d738a435540ad9ce2063c70a409d841238248758e72805707d40158e08810b17e41bd907d019607d42e18daa802b3e0435540039c3637dc0f98eb08003000c00a808500021874101828b0436158438984490f8e404c02a4001810a027400a8001000602b4084921301d607bc10d869306fa067c095867f0cce007408380fd1a7634f468c8c431a7e173c2a4825f0ae22c3c46385e6825702140df810881d70054056800101d62b72084c0ad010a0274000800300aa04240f7821b04321a4c1be819f019a036c2a78667003a041c7a980fd006a343c69e8bab1971042604281cd00a902b604e8085002a02b40df837d033e00043eb801d1ea225bc083897881d7000c04286a90176465a056c085002a1aa42b58a53013a000c02a8043235607bc10d821906fa03343f480a50b0e184c307912b07da43cc6dc80ad12de007401a9165150e23fa042c01500062d0c04292130c39021604287e11686027400a8003242603ac1be83750212033406b80db10fe16fc2c081b30d521d74356868f0d1a177c27384e9084e14643f3805f11a503ae0018015010a1f8404e800115ba03ac095820b00b200e47a08b97175d04ae1b5913e81d70dd404e40858fc2027400a8003010a03ac084d12106f903ae00a80031686484c04e87e1010a1fa43548001043a0df406680db033e1ab4285896f0ad200743fc892f11a6042407e8484810b0ccc04280bd87de082a04ec015000602f430e820301d6086c04e40eb800602f430e801524262d0a05ec01500022b3400191dd0d52199c32e8ac901fa29943be86ff1476270c05e91e500aa484c07581ef0436086444288f1020e484468c8d3d1a7e2f446218d3b139a0fe41e2891e81d7000400a8acd23ba1aa43338ac901fa1974532877d0dfe02f48f291c70dc22a7455d40bda3ca1f8205dc009007a2e5403040a58256214204ecae723b901863868e731cc2085c60240158ade005201bc8b9119a2e4201acc05199e39847378e730d1200d200ac0610ca6000c01b844f223a015406d80cf237e2d0c7aa8043014a08642c386170a7614ac00b81ef0c3206cc3548a530d5a142c335867f01e2005480b809d01520afc6c88bd9006a32fa00ac1ed002a2b5c1a940a5800600dc0308653014a02ec02a40a580c2194c0018037014a02ee227911c814b000c01b80610ca6161c5a18043089e185c29581ca80c300dc30c864700c216ec2de85b30006086c5a187e1185208fc2ee821d03de161c0d9911d22aa1aa403986ad0a8e19648d384eb0caa07ac88281ed060a462416280eb0e5a3cec398822f035e37641e38e9880c300dc3238003221e018436580e280c300dc323800300c244745ca910509d61ab2030c7c7168500de325803700061f8410d898700122e5201bc0370c9e06fc06780db08aa113c04780030c9603644b4858100c216ec52986ad09ce13a42859133014a02ec1a38ddf0c0e2b1435f8ac0817708fc32581ef0c9e03644b4861903ce290451e86b9052e308a052c4d117ce02ec0f683b5014902ee0f7837b17ce182481a8a49015101863258a350c9e115400185810b8e2e5489f806100be134433b86a9170a314435640a5824e06340a4831f22bd00de001864b0c9e16040d98b430436158448a8455006e171a042c58121b901b67a08698806f1ab4420875c805b405c40a81ec800f034c3294003800e07bc0018e191c1218dc01b867f005a01b470b8223010a31a412f80a4810b0fbc113406d805a001c1be80031c32382431b80850176033403640bb800e000c016808500a744641be402d806e19fc0018e191c1218dc00381ef005a1f84634825f00a6385c052c2c50a920292029c003005a31a43f080371c32382431b80070b7616fc0298aba805b000c2068797006e000c70c8e090c6e001c016803901b216ec55d8a4314b5))) (q (q (ReplayFast.packedGroup 6 0x1e1c07585670252042401e81c904de07f2094cc57000103ae3c38c57013903960af80050002000c2ea818d01d61e1c07281b10ace09e48cf90f100160034008803d02b61f7c7e180df085a2e6c0cc85db035d039600280eb0f0e0634094806303ca05640c780e51436067c0cc88c31252265c25a80f70e8d079600280eb07de1e1a094c15f0002070c00280eb0f0e057c0c68001000617540948b6d01c644ac309860f0836160c1ba86930d321a7c244916a835f286c4cb8a15118624a427e84b50a2a03dc2054129800a03ac00081af047e063413981e501b604a46ca863d1af507960ad818f13f106be0028003185600020c7c18f0c8218ec73940eb831a03ac00041a98cb63bea0c7ce710c7a3b2204ac0950d2219844fb8f80831b000462b800282bf000400190df000a2874075c09d0ace03aa0a3c37d01a2089a094cd95197e35ec8818d6481d70274084803d039502be1228ca4815b39041228ca6800b15bc00085f90009022e6518e131bde079476140058002000c0028b9f015a022c0658b6c815b000c000864306f600145cf80ad044e432a056c643021219142ea8b6d1b760ddc112865708f227d41548a00815708c46404053927a0e2c8a789e2800b00040028053011700f40f940538002001400186451462038a002c0010006190c111800480a3090471e402b870a0e1c48140058006000432186190bf200141bd809d11962c940988c630112248434f85a51406029c02940058002000c321809d02b627ba001c001000a000c02890f48007000c111802a811317646b3402b80060274001804f00a228740008005036a176441381c300550146000800500a209bc035c5671eba165a034ce6f04ae37ba029cc8118d20e0461a40518006088c2b78003013a194400085f906f6186400286571546113c22a88cb124214fc0288a03141228045038a0500c6029c258875080a302bc501402b8b1a1a4a001c0050002000c927826f21ea19240df8a5501c5000e028802b00060df40028b6903de022c11f800111960f5406e81d500d60222001c08b00020014015805100d2232c029815907aa0004002823f119607545b4837d06ea02240cf819906c2000c0ff405387aa0f640ea8a1d12de014c05683f72495022e000800500d206ba035c06b15020b043968f3b0e2e022c0d48dab1bee4494664408b9c261c3c763406b9b8e08c46678e6f005e06a436f80aa800702b492583f700622da4001815f00d60b0439586dd01562932044cc81195631a40298951186901a62b78051805600042ad80050bb206d4044806907aa022c2df85ab00f203ac22c80d300a103ae2d590fb03063e04785408b805601a4000808b07aa001413987872496014c07580dd031903ae0ea80ad07ee2aea045c0690002156c7a5800480d30224015800500d200042ec81b50ab619240c185a30a8e03ac7c0897309da00042ec81b5028e3fa40c680d1034e0d1c0c840898056000400281b50bc647748aa85f907aa0dec04485a70b7a3efc331807900ee022c89e81d70ed2328c64b893d13c60e2c36486851565022e8ee80010bf21e92044c00123ba17e41bd802b0cae063c0eb8053990231a40f88c5c8057088404580890056014c00080050bb206d4465812b0002156c1be819f01aa06643fd8fc3154600740948695091a0f5c4508458825300042ad87fb15460e6c7e1842d0cba1a3c7c081070b5215fc02684590f9a143c21584f11e0a04a40fa86c1142626544938a0f1182058434041f59436484446141af8ab63d2a098cb531722095c591412b83aa286c07480e3033e066405b88c31252265c0ab8a210e063dc451d870101ea1cd450c40a38a822222045c089005608843c34089800217e400280010c9217644658f6d01c501a62dc80010c9216ec5518a03025646e4503905f1401014e029802b04422872029c56f0056088432b404f835e08ba002c0530002001401e804f0ace06c403491990be61a4c7c9858d070e43f400b406980a61fdc002402783aa251446d8593135100160fc8227009e02240fc81ef011600040298567036216fc2d5837d033e009c11f85f31eaa0c6400e8107000a116406a80518ff63e047e186ab0d2a13ac43c4005830607547c0910d13020014511822c804f07e402981ef011600041bd828703ea028c7048e77180a320473080271662014438c86d700d204c48d28d18850f0224027837d033e16fc04f857501b6056c0ea894511b62a8c53f8a7711f629e2116cec70f0a3b620fcc0890116013c0fc837d06ea067c0cc836103fe03540ad87a883ff07545518b16812b19cc4fb8fc281170004029804f22de022a036c03d00d90226027800100a6159c0d88089012a00f40f986930cc241542f9858d0a6e22220fec03d146248e204ac089012a04241138786821307f40848e08815f029c116409580a602241138001011717e48654089811205ec04580d5015e25b2045c053009e022404580950b7e16ac00085f30ace06c40c181d51f863e0434a86ab091a13ac2118acd15a61b6c4b6409580a61fdc04481fe811702240bd805306f6022c04a42319cde0fdc73841ff83f21e1a044c04f0002014c30c85bb0bf2192413c837b177607e409580891ce102560fa896c809f025402791dd16d207fa117ce770c4639ca0d7c62b0c7a3b4a084c1fd045d) (ReplayFast.packedGroup 6 0x43d4004802f180a39cc05585fe805f0b1439687290f3e3d340798ca71c82081c0d64015830619847c08efb0bae03c4211914a8023051c00881f28027032c10c8b6c801300bc73740058002001400a8279006e014c46580a50012194406c820b0ade27ba004c00500062e540098009000200543f2803680a700dc0008005002a000c2c387cb03d100de00a80011196001413c800310fe0634052896d0f522a1405e85810ab62e5489f85c500be19dc2658036806b26c46ca401580b200d40008003000a02ec328845500d204141bd817b16da2c9407382cd0b2e21ec8268013013200546dc819f0416020480b8052833f280c500838b140d06461418bc682f7432c00041478bde051a082c1cd00b102ee2c08649136901a62b7805980b200148ee8001006a25b405285d90ff6000c0d981c3154601a47e1804f17361a64265809c80d3070c3fd81b30b02171426580950be617646f28b6c80b30df40cf819906ea00d43fd80050006000403485d9068e02ec027810503860162082c7fb0bb20d1c05d90f5143a0b74187820b0d3e44b406e8baf0b161624214831d01361fac01b84f30885016600087fb0bb20dd41a380bb03663f0c34986991f261a7c244848b0fd624bc2148baf00b102ee0d985810ab62f4c0aa85fc80d3000c00080a516da1ea42b380bb03950166030842d035d01460308a1c806b001400180010b0e00d432289b4806b000400180198b0e1754307401580d2328a002c015000a000c00c8035043a080a01ac001000a006401a8229008607ca01ac01900b200141dd80030002086c2dd85bd00a2232c1bd80030b020a8c082803482bf07ac21d84311555041600181b300023efc331805280a315bc00240359bde0144737401980b2000c01a821900f201dc000837b20fa17645928131047a022400c850b0d3e041417b406b800217d400181b30a8e051c331815e806b0004002801500b20dec30c81ef01c6192422a82291eaa01ac01a415f80a6075c6514035806a0294056802f00ae1a2416f80f280a7278c02981598d7e2aca079c54d0b3e16641e18571184500be0178ca280b307340024023994637bc76180231cdd015e7588c97010e38e2017cec7010e38f2013c5591e39008e017909e802b000c0008f230a1e001432185870baa0eec0d985f90ade3efc0a38461226600543a180890d3e40c200ac1b30b0e0eec7df86630bf20dec2ea8643028e15bc322801522b2361c8b28a311b7636cc1bb8689107d005683e821901c50016000800310fe063400288cb014a25b4542837506fa2a8c1b0836d01b6067c013801c800b0004001887f031a001400a8b0b02f50056000800310fe0634002896d014a09bc2fd823f0bb247740f781b31546008c0f380150a6a1604901804f00fa3c8402c8a40802b06cc7e18f81028e00547f48f95043a13b406f8191034d008e0d985d90bf63f0c137834702aa14d42c081e1102a480c34c807709220d2411b8023020e03ca002c001000621fc0c68005150a02942ec837500ae0dac11e8013161607b202cc6b9052e0a4c75f40578002000c43f818d000a2a140ac80a50bb206cc1ba837d068e01642c0858b03c2013c11482dd00fa01dc06e8349046e1a7c214802307e2015c2318bb509ed0166000800310fe06340028a85014a0dd41be85fb02b2176446281b30a8e198c00e815f01c601641b581ec82bf198c2308001000621fc0c68a85014a0d1c06e82290b8246cc0af913705ba1a7c3f5810701fa2cf20afc461068e000416e869f0fd62ee43158b9282b343d405240058002000c43f818d000a14cc2ec85f302be2db2002c0010386000c0d9887f154600741be8375118a06347e18e9514ae00145b685fd068e06cc0e18fc302aa14d42c0858b1986259c34c869f01ba122424584290fd505567e18f810351001643f81b303863f0c551801d031a07bc10d804f0d26051c34c865d0d3e077c244848b02b23d9c0448353014a05544a280051f09056611f826f02b202944a2418d836617542c388450696151a0bdd1dd02be2db40e18f4a82bf06cc3fd812f0ace086c10c854701c6175c80c83e31f2645e20acc10701fa34fc6878d19057632e20a3cf810d25042601e80e481d703340ed40e58bf2466202ecd931b2a362c31d868915a1015e5698adf15da10bc57c400581fa03ec44d4003800a000c0c6805d00ae089c349807900fa199c072818f0139039600280030002063402b8227044601dc91580d302f5000e02e8057031a00040e180030baa28cc0a3837d044e03740158fc30d32130400e8223031e01dc0cc819f06ea0d84002922b02b62a0c46d8945135213ec23a409d8eea22fa04acf811b05022e4448bb680bb015c00280010006477402e8c57028d0176002800100ba2a1487a815a80bb06341118057800a000400185d502be039402e8c570116015c03686750c1d022e0008003000a057c07280eb00ba315c2b381b10baa04248cf86e1002243ec7e1801d17361074000818f012a286c50a88c31c16284202ec0eb01ca057c33f80050006000462b809d00ba2db45cf823f0c2610749108421031e022c26584d88117285450c8a1123720e2c045405d8196000406780cd031e208c6ca809500ba28443b682a91b2504a67648c1d07863b0204ac5d509961f049408585012903ae00280030002)) (q (ReplayFast.packedGroup 6 0x13fc4b68147027e486437486eb0dda044c338832d06ca030c7e587771ee216843c983112436224c4458c2f05c2116c2ab816f0e761dfc01883f702560ee41bf41479322144c04986c101ee47740618fd71f3e041c06a80c70c2607745618d4708622aea09fc7d1021d04d6224890e81272644049412b8ce20d9494a412990be239a090c6bf1529041635f88f281e70acc157405f885e017a075cad9143902ae12f80aa80b710bc02d40e985d20832073c4ef129d034e00e89be819342043a540678972019a05ec11f0f7102ee8c08120807700ec09f40ad85e23432055cae5130902a63ee829a814b380c6d240a3a0f62eca04ec6bf1589024e36088f08117348473f84671d1d0206254912280ef47043f8406f8b2a01ba036c8ad138626fc4de8591137101ae55887f51585017e1c584ab074e074a02dc38b0a02016a02ec505014e017a02bc1110972055c28283eb074e1e0c27286b70e123fda009c35b002501460ab884e809703f436c401380263f8c216850900960d5c02b806108ae3d842268051079214141ab835d01c2029c02e89bf155a2b244a68abe80a33f8c21689bb11d22aa455d8ab502ae03dc08884b9074e18040288a8b097a14fc3f8847502e6116c034c6b7090d019679c904280c31424815405f8bca291202ec05f11aa05bc4738aab0df21bec1f58f8f0ebe235a02bc13b0025013e3bc877d0ebe1bfc1ff84e102ed012e0098fe3089a131c7c385090de240ac4ad89590096257482087670b42008c516831912bd008e07a87350ee9004e1ad802300260d5c55e850920562acc0278acb203e351422b844d03362b4456289c51e3e055c3b38f7102ea47aa027d02b15663d844798abd01f2013c08e8ac500062a5a027ccbb02ae2712011c35b0a12004c7b0804f0ed2407c6a284570336015c35e850506ae23c44e184bb004603dc42640578d7a2aea027c5091ec2004c1ab804f0a123d8435e805711e21cf402e89c280af14248158f6106ae1ef402b805f11aa029c8f5405f88ca1dd202bc8e70e7a26e2027c8e90d7a2aec3de804f1375004e02b801280b70e9c34540138a123d8481588a712ca266c2b7879d131203ec009405786b6016c2848f6100ae256c4af8911200a227202ec19b13da124405f85090a3a35140b284431d6e3e9c2eb86a680af1c6c02b405b8f7a015a02cc4bb01ee0ce439040578d7a258a027c04f1341014e35e8ab280a3044c33887d10dd21d94208877e806b055c0888034809f1a14008404ba3d2258a01bcb1b04962d2a01ac4af0e9203e409a4023804623c2017d1911de5009e19c89c480470ce456840198a5642ba00acb9d12fe2caa009c97b12e2260c4e98a96802304440ab850301f23eb47ee400989be28fc7ff8404800b1da44af4003a29229d2000c003000a0024008805b172a443c136800300120014000801116d2004c02d8b95225e47743c3901701a23e7c01a80a880271b142c4852900b62e545a8806d0bf24772008c0030012001402d8b950022443c000801304f2082c3c380cf0ca1004e0018009000a016c5ca80110002004c5b6820b14aa17e43c340138022002400080610f0e17e40bd40118ade00141be80cd00060014004805b172a014400180050012443c030837d01aa04aa004c003000a0004008800900262da48ee4009800a00240008015003203ac5b640198bf2295200ac01123ba0014001800900b624bc4694009800a000400482090012000c10d8011000a033c066837d00b900260008005002200242b785f906f6008c00a913303ae31c41e68c80802b000c0008587002200242b785f906f617bc10d91552032361c0354009802247740008003000a008c10d801103de0df406a81990032060c00485670096435410d805b0366441c2498f51097e198c80483e5019212642c580931eee151a004c18f004e0f840c78009150a25bc0558057040e1a241e18ae2802300040018005002a0044009c5f914aa004a016c6350251008e1378a54802300547c685bb0452000c002805b005a008c0f781b3000217e42f78a31154607cc008869f1ea20dec52a858703be20ac1f1802f091219448a6800b0c32113c004914b07e213dc0c486b900ae02b41e18a89065a239a017c1911809009e6028bf71846021c5e340238ade00560008003002a070c10e8693043207bc00281b30026034c065807d00ee03442ec8a5516d2063c11f886d15623f0c6ca8699098241145648023071e0e341df8a931ce10056002802f05122a6400181df0452005400081c303de06cc62b896d006e0c540278b6d17f2033c06681d5202223c45588aa300ca45644d78d5904a2009c6c8404f8bb2022c0518816806f00040e18005000606cc01b8b6d019e07545668ab11546486c8ac8abb136e227a01bc5d91e96028c0aa402f8006001402d821b005a0054000896d0032013c017803703be043c4788365065a3aa201bc21b0d26199c01681ed15320272017c0010006086c349801514620014017858903be1a641b984cb018e061c22c80e8805f000c10d80010032013c43686610cce28c40f7800500b606cc0f68f811df62a642ec90191576002463289b7243500560028375002a0dac144401586fa001406a80010006086c0c7837d01aa086c2a786930cce3d4c7c98375030e033433f81ef0366006400a8b0b047e) (ReplayFast.packedGroup 6 0x3aa0bac0130cce1a843258a1c82e701cc08f867b01330ca419e832680e719ec070811f098611740398e9701320ca41938173237a15f4252877107660d1c29c85370986142c22e907d021a27d423b80ff13b905ce33d811f08ba130c04c832706520dec1a38b54813319ec61281df11722ddc1914073813201ca064c0c91d023a2430f8e8a8193032431886251d1903260648e8282df3b7c31686391dc9026e313863f1dc5026603b84c308ba047c070850b0bf202640d581df24e6199c04d91bd0afa47448ff8d4523b9026628586ab013217e433d85390a6e038408f84c30a161174333809b237a12948e883b301fe462204dc077013502662fc807701c2142c13e92730cce026404dc50d23b90266261845d023e252c04d867b0a7214dc8de84a509ee47441d980991fa9038608f850b01c101ae035913c82c32cb48a2404b809633a209fc2431876119c63a412584b6093c68584671c4d038626180e082032e0c0a640e1820246ea03bc56f125e05cc03b923f06320074070835f06ea0d848b6819902de04fc0008175095e05844d9832d0fa2044c33881250ddd05860b9835f02c105d645a890511c2236447b815701fa410c08a91af0e0623f42d08bdb145a23d2070c92f01c105861ba836111c503860b9807722da06641af8375244200741b0923f02de04fc08380e111c6275c4d3899502c20adc0d640e1920a238446088d901fa0cac15b8d1680ef24bc1af837506c245b40cc923f02de05cc09f817501c206540ab88e311222a9454287570ce20cb47f9850b0cc6287492e85f300ed06560ba805901c105ee455870282e705bc09f835f214e24644c587fd00fa48fc4979221114605ec4a98173020e03ec2db832d0cba34d434986a9069625520b7c1a522d905a60b4823706a504fe91f81950186144c1af922106ea24bc1b0816f02ea367407b832d027d0656289835f247e074c0bd916d06ea06641b080010d820654703811101f624bc087867113d20cb40eac2e120d620d20e9c51300f9048e85e90bf02460c920b8c5a11ee205c41f9889283a3055c7e28ff68307245c00b8449030503a669380e905d60b5467d41cd9bd2030c44741c98a5e14dc2a2853d18bd06be73086891ce506b600e810721b106ae26186e1218a465c1c941a98a061b0c07e8f10833f16ac903419592321b0448d40938996024a0c8c675099648120c7ceb5029d0636009837c831317cc77d8fc32429038607089d882f70d7c551801c82eb06ac0ec41739286180c4c5407d80fa398c4c6407d8d7e1af44c5407782ae0004542807703b205cc5818aa515de19c41b288770662129c25c8afb15c20eac224807d0b5a0f920b9c66d148e12ec1b1887682df00c40704155a17e2fc485e413f896a1c8203bc87f01aa01da035c06b000104867ca928b0d51030e2b780c281e70bb485140c3803a030c1ad851300020d641bd892f247e055c07e84a90d82043c1b386711ad621dc47c40e18d7e1b044ed40c386b6144c000835906f624bc91f80310d8226a4087867106ca03f401884ff116e044c1968bd5024a279204ec90d1e2a3c32035c35906f5012e1788cde8063030c01886bf009601ac6c0841280d7454c437890a809700c46c0803101861afc070804b02b2058c00186110139012e01880c301c201ac0b1885510c220dc025885c81c3030c35f8abd0186216403540bf81fa373a03bc5370a7a183c0c1406b8062030c0b18017017e03d479a8361251e02dc05d888502ca02041ce806b0fe22a3c55f8aad00ee29bc50386d105fa19c4303873f0656074427187670ede0c347b88727058e21cc158822b06a501ae0188f3506c2221405d928f225e02dc0b186c1018613fc03580e1024204fc3038173152e10d41d38a03082e0cac0e8876f08fe1c9c32e80f3029722cc1bd413f95562ad4502838b06560744707412194da29a44728a6a81c32a345448a630db22a2a035c1dd00d62aea05fc4cf0236064c442928f1e6a206c49c814b067a0d1c00680cb115102f654b902d115d02ee08d8193017e144405e90ef0175032630d8e848187065401840938cea402a042c60d0c161d72018c5130062024c0648155096a03dc061802f02421f443758f71027e142c4ce80e106b202140b7413f89fe12d43e886ed0f2630bc3758f71022603dc28987691fc221f449e865d07ee22cc8f1816e818700c40498155096a13fc06181750fa21bb43c98c2f02f6218c3f8886100ee1a1c907813f157d05ee27f84b50fa21bb43c98c2f0dd63dc4374832d022603dc22d8fe110fa1974459920f01c20d640b780a7155219c48e141758062024c0648155018603dc4248847151e2a2c6e78a89241e19746b18431027e2a320aac09300621f643ed81050046357c47688e91b9e239c907865d1ac610c4475813f818e0ebc4418f808193024c0188513027e12d40b28fd706e23e7c3a980b701aa031c068927b01ee032404e893d0d0e10c43c787930eca1bb46c6909909062dec00140c9896a19dc6af80c9020e05540b98435074e400c68e8d430f1e1d9420b82fd052a29aa0b9c513155229a4303868702be42320aacaab157e373c55a414786b2000209fc09300621f643ed81050cee008c7eb8f9f1abe035406888ed019223a46e788e6825716e48df40938ade00c604989910d8203dc28991dd096a)))) (q (q (ReplayFast.packedGroup 6 0x282c25681cb161a44b46828cfd03ee34c218ec11f12c603d407e8ac90986142c39a80e100e619a423b814f00fe282c0e58b0d225a12ca03fc07f079509c656886bf00ad005e00b837a847f08fc13840c3847e030a0b4c16906f5062e0c5837a82eb05d41bd4311847e322a035c23f00d506260c4837a824304841bd407780ee0dea044c23f011104be11f812e861f08fc38e430b847e3a5a0cec19d06f50c1e11f859684ff09fc1bd4305847e3daa078c23f01e10be611f85d2803708fc00d42ef847e1342172c23f0f010b7e11f8b0a85bb08fc6a042d3847e3d6a166c23f1acd0b1611f8de4858708fc71842c1847e38b215fc23f12ad088e111837a857b08fc7a742bb847e295215bc23f14b90ac611f8c2a855f08fc2ce42a9847e0e52153c23f10f50a8e11f9054854308fc8d241e383c60dea14fc23f230d0a7611f8bba853708fc5cf4299847e41e214bc23f21950a5611f9064852742241bd4291847e3eda147c23f0f550a3611f8be6851708fc6144289847e3d9a103c20706f50a1e2f9837a850708fc77641c183820dea11cc23906f509f62f8837a816b08fc05a423d847e08f20ffc5fb06f507762fb837a816702cc1bd4017903206443308016830b005c1bd405784e607fc02b818513860e5c5644185938604749248ac315622aec09d8ad103ba017a02bc27d030a2b2422d8f870a123f8c478902b089a258c4718ab115762b0c359805684fb06145648ad10a123d844b1873d11e10616283901f1ec240ac22688f1022209e4568866d09762aec5588ac3030a29ca13cc5072056004c33390fb17d63302139c18d03ff2b3403b837b03fe262a0c4c5fb031109c67ac82d3007a3fea137c14304de090c1208b5284df2e441248b4a80fb01dc1bd856f031a0d6403e426784ce31f41218c6c84cf096c1278e1e827f04fc12d82431781095e3448a1e838f32241278e2a827f2f0c1278bf48117095c045825b04ba32c465a8467188d049663d8125221a071c1228d0f08ce38f2045c08b04ce20ea092c125027e20ea136c24b03d9095e88681c704be34f476284671dad005e00b90c082eb005c0ba4189802e0622090c0170241021600b808484a3005c7ef4095802e0252126c017125508de00b875c8463005c714422f802e1d3a116c0171f85088e00b8a4a8443005c7df421d802e40ea106c01721f1078e00b81e28417005c5db4209802e3bfa038c01700e1081e00b8efa8407005c2a3418d834a06320ffc35906b600020fec24317bd07e617c8dc683eb1cbc195833511b907ce2208aaf158210dc56641199086053c08c811f15ad012e02581f305de3b820f9cd8f05f6355a025c04b19e907c60f88b4f16c507c616b82f11751079e0f38b1483db07b465082e5191d07b616b90d083d70a7c5bc8bbd1665079e1228b4c83cb122c6b741e196322d2412b8b6e815b093441c86a1003e02b417984f883b328ac0ed824704a634da055c1d903b60b640558d0a83b7379c63641d994c2091c12982d918f907360e68a2a839328ac0e482d9038906b60d681d91d260b9c75e41d9835a0bcc16c8ea6839b072416d8e8f196a091472741c99cb6324c1228e34838b298468941ad9a9e34ac16d8d32821b2e2470082f30b5d040e8a18b2081472d2c4bf8b12812734b42a58dd7139232841728c5a8107020c22f406580263e8a02cc01701263e0200fc0a3211e3752007c10d039a211c0d6800f10c21fb407e8031100e35ac42c400f801e04343f681ad0062201c0e68847039221bc0d881b70cce01940e2400f821a1fb40d68031100e073442381c910de144c00f800f036606dc0818023034e0164673830b19c1073608681c910de06b428981b1003e003c0db91810fb212d43f68103004600c427f8807034e35546738cdf06ae0b5c42641c98d7e06b20e2cfa501ea28ec1ab82dc80b304343ec87ed038a016443741c5821a1fb400f800f02061f64471873510c106b60d680130a1207240e281b1036e03a607482988393004c0d88509036e349c0e2cf6123c106b6086886682f706d40d88407168d04361ad856f00ee0dec0da81b10a620432061d0cb038a010c02a402b858e0d4a00bc1c90a7a15042a285370a5e005c0158de9112a15bc061402b802e06b40614017805606b4015801706dd00ae29e85410a8a14dc2978de902f6201200bc02b236e005a061c1c910e100ce08a80328057030c015817b8ade0732015c0c3002e112c2848fbb144e13243a98017089600ac05b90150fb61fbc42d886310ae202451080f902f507360e49154818714bc29b81c90a8a150429e80c31bd235d40d6c0170a121e72061c0c3002e223c284879d10d9030e29e85410a8a14dc29785131bd206b406188008393076c0e681d90706150487d81c883b707640e681ac83b3005c2268fe2839b005c2278fe30faa1d4c0e681db0ade21ac40487ef06d204440ec41db83b615bc43541db83b615bc3ed41db839a005c3ea87530a1e43bc2b788090fde21241b4811503b300cc42d41cd90ea15bc42b41c9839a07220e9c07706f61aa47ad810c839b14f42a085450a6e14bc0e641ad8a7a15042a285370a5e22220d5c2730f49026e04d816e8333047c3f14195866e28220bac1b5119105ce138907080e701cc33d811f0986142c22e8173184a161c0ef858103560c3c0ba86970026) (q (ReplayFast.packedGroup 6 0x36c1bb86290c82092213ec3770c7636ea0fec1c904aa07f45f04217842e2032124cdb70492374a11fc0131269071e6378c7f0486325a0d7c1af047e096c12781c70d1238820d7c1af08d209148708e40847f08fc63f824318dd08fe11f868904e7090c644423f8d1231da020c03900820522119c307001648aa10dc69f011108360618b6c807f233c2dc844709963e6401f8aa3239108262258a2683e328b42938d7283d735e44ff41d383a60152043c62d010d077e2178da883ab0a940f5419d84fa06720b4c93702d106de0db86590405002626a800880cf10dc03340f381e6185a0e4c3cf17c1071602a82a120f905fe27591d28207082410640e78896026a070c1c1050902ae172867c813710a4213848d12610266018892080e734441228c44805f01cc16982950d42026c01782a7039100be1ad802f0cce1a8403982a3007a0b4c1548295068202640e2821b0dca1dd204dc02f0d461a84039810305a60aa414a809b05120d0c1a080990cee110c10d86988137072404d834509ee2e9c16c8b4081372e9416c8b3e805f01cc08182d300260d5c14a865d0d42026c0e481f103aa0d6c0178acf069225944e2830b02ae4a1c565409b8d461a84151800b0552004c1448343067a303c1ad82c31e8e110c10d80e723b901ce08182a305a60aa400982950ad606c42f180e1015605fc32c82890686086c0ef820306b6026c3518c0f08ba0b0c1cc807281370d6c2b585e302060a5416980e1015619640d8817f05520a240ef820304360a8c18d8343007a15b400986a307c61a6424480738916110c25b83ed0c96116404d807281c308cc151800b0682178c15482950696038410d829904e601fa070c35b04660a8c00582a90bc60d2c070803d044e1a3c199834500fe0ad45b38b65067508ce19f810303e2178c0ea82a300160d040708013052a0d6c017830b066e25941628a9515960d2407e89c506ce34220f8c2a300160d0419f8ebb047a0b0c7d341d58546002c1a082a9052a075410d833681c3073c0bf80e103ab0d04081833f065e004c1ab832106b646440f88949061626ac4f58a8e82ff178c08182d3052a15ac0558289067a3d1c04c82c3181d026614a86590ad60a8c006833d05123d1c11f82a9007a089c169868d0b7616fc04c84970942049c1ad82c303aa08ca070c1cf0bc6040c151800b0552004c2b5865d06821a8c0bf823d054e0cfc29d834506b6110c19082c30cd60d2c03982b50bca320c3f881f101c105fe1a08103039e004c1ab833306b60cfc190802f061625945678a9515960d2407e830902fe27121a4c96500622b3a199c2a30016178c154834b06b601fc2f28a6a82070b4c3508a2b02060d74199834886bb2c7c5c58bb0869716ec14c864a86931a8c15384f68677004c2b581b123ba1a8c0cf84f70bbe025219bc29904e6192c03f40e78ca6039c32543338d420d141698a2a864b03f48a842cd81ae02b2136c32f03e32a44018894883cb2a6c00982e3020e09b416682db066605946dc850b11760c940f8852d02ca42d40f280c71fae00ba199c1a71ab90c9614882e283cb07943494123868a048a16bc2bb01c50b3654d82e305ae0c9413684dd05ae2a6c0f882e3064a0b3422f432592ea09ec6d8426d84da0b5e49b8a9a84db0b5c178826d1d3634b412c82411d4e06ac71b43238d4e142c17c426d85ae0bc40f88a9b04a609b41328e371d4e0b362ec86a50599094e0f6825283cb156c00781e512e63ddc116820b04061a547ca8581234207d218fcba3175a0b5c5ab431da38e202c0a742339ea61dd46798ce5186e33b46708ce30c6e08ca0eac013034e047c252850f00fe075422c8b990c6e2efa139c273063a399c72d82d91a410c7618e831f05b2348c30d8d1e863f399430d8e68863b397430d8e5884e709cc31086331a963a8c16c8eb884e72d6413982d91a92189c6a642739d42189c752427189860e4c7bd8fb084a7316416d8c66840b08146064215889e2b02107cd7f042a083c6e24215842a35fa0fbc01312c107ce30c902508722ad20eac01303e505be0098ab882a70fac42585e30179048e0a982cc82330594350835306a20dc456b40c99a023a3c1298c8c8137032404d863302dd043e021803d01c503ce2d3918a81c3004c1ab8ab9095226ec3d9895a80ff01cc912807e817f16fc937874d0d2501fe0398273125e043c03f88a5022602fc00e86710a260cb407d835b1322000448d836703aa27a205fc07304e601fc2899221226d01fe039807706b201cc139851300020d6c039c96300e6043c33880570062270c0ab81151fda0d9c35f87030e0a2b447b88fc700fe2b242548f6f01e63e4203fc50b0e6a199c07a86ab06ae05fa039c27112c601cc4788057006201fc4e1836111c60c64564407f8cee258c0398031138601fc28586670982048a03fc8f112c62b24471836914e501ce4b1811f00e602fc32e82710cce19dc26790171c5e19945648057065203f401888151386046403f8a7280e701cc05fc057103202fa039c0730cca09c205fc6bf15a101ce18e865d06e2270c539807300fe199c138407f92c6055c56480570a2629946b18773085a477479584cf032e2aec56180bf156201ec1d587be80e7258c0398ac900ae066455d80bf156101ce18e811f0986142c39a80e100e611dc0a78ad100fe) (ReplayFast.packedGroup 6 0x29c43018049023601643c389e700560dc440a832880570164538866510ce08b43338ac70cba2a441b289f1065600ac3b9846f13c616a45cd402b8e4a3f2c155830d045600aa02cc4cf033d012602686c1002e00244e0805314e201b43338ac701fa197447784af11161dcc3be87650da6012201dc6c1009a014c00b8667158e03f432e8009138200ec47784af11161dcc3be87650da629c40368049809224fc54840499fae02dc063918f158100ee360804d00a600244e080bb0012013436089c10236014c2678619002e199c56380fd0a22219c49b8a710c0600ec0b186128077204c2758a53007618bc02483530bc220b411b8a5f1a95012627486650cce198411c817500b2297c41789e31db500ee27486671a9a20b434d85b11dba08e402c89e2802f013436080530076005c43389370241005e01d804d0d82219c0298049050e07fc11680170e162aba00bc04d0d82014c00489c110ce02a456380490bc601b447780f9002e212c2c88a2d09be2b043b980c70eee3f5c5388a910c060d944434049807624dc354403b809a051c02686c10c32219c00489c100a602a4563806d014e179400b835701fa07c4557803b0e4609a480087868077029c28286fd0ec2416426b4017885a002402686c113821864029806d087a10cc5578ac10eaa13ac44b83ed0d4e24dc3e0924480131b040048157009a014c56386670a161cd407a801715821aac49b805d00d9005e029804d00122b1c87d87350092005c1cf84c11e51005e026801711de143c029861900122b1c87d87350092142c33384c108ba219c3dd806d00760d840aa86a709b624dc7bb92448077141439a80f50cce13047d481d106ae029c35486630311005e0298619009a002456390fb0e6a012443380ff002e02fc22484cd030608741de4017809a002456380530a1643ec33382710abe1a4a004c04d00a6019c03686c111de002432e866501fa005c560803b155e10f451687731e5602548218a90812b03f455784ab0cba405c2c78133090629c41b48f6e8077143c07e84650756025433b8199203600ec09a40958a062a4482187030b4201ec23783890269005e360804d001203f432e806711de01b40ab840910be18042198aaf00ba005c0888a9080bb10cc1f5835900b9005e0298619009a199443384cf032202543308937002e081c0ba86131081044608a836720863dbc383847d0ed50026033804d0d8223bc036805310322a44004847d02222b043008433201e1dbc38490428223019c02686c111de00242558aaf00a62064548811513aa186428180fd00f619c40ab80bf208604d43c387030e0a0e241958f710b423f1c7fa846e80130134360806711de014c40c8a911332014c026806d0d82019c477800910322a44338811513aa140c07e846d126e000417682e11f92410a004c819152219c408a84cf0a06116c0ab80a70bca03f4516846b23de2abc1c486f50df61dfc3af807b074a00246208a3908922b02037c1572351019e033806d809a1b0455c4067895e03e40ab80670e061c147b885a10dda1d2444582ed1fdd019e0ab8ff700ce1acc0b840679fee12bc281804d0f22498c1b48a70809b14247b0861900a6092c7f18f9b00c211340cd806d030a013455f88ed066229ba026c24b00a601847f1844d0c323e6c0cd806d00460614026812911d50136125805300c23f8c22686191f36066c036801300ce036c5b68107004604440c285c901ba01343f0800f11c612bc0ab801306ce1acc0b886eb1fde0cd403780e903c627ea0c2c7f111d2238c1b48a6a8223004c7f18f9b01b61f845b685d900d34914332806480cf014c1258023020e01847cd8fe30026186403380f10086066c226806d02ae489c05387f115522ad4474835908b612bc034406784960184029800f00ce01be28484c70026067c7d186610309019e7f1844d0c32131c7cd819b00da003c28480131f461974330806f030a044433a86990b1e019c50387151405019e03383350ddd019e55f80671559094e7f180db1f35092e13c80538c324774009850900a6178c35640538d7a186412988f323ba092c284902b00a6095c562811d089a271480f8517000a123407c8abd087a28b4425877307d210fa12bc4090d7a186412988f304964774284902b157a273c3ab8d45033627141988a7484a7186428d91dc84971af44b24249889a407a0dac1b1036a05720f4c2570509079e33b87a08133026450441c7801e24720e2c08f016903a60748d2682630714098825b04c22d2a036c06d137501be03f81c7117a23a4473806f11d501a608888e3074e01a47c84067866a019a0f0c5dd0c95071e00e88ec838b092409841c383c2079c1258241163906968ae81c7038607a40d2807706b60714000825b049e094c1758d0a84af0ea4122825b1c79094e12d824f1c41071e1ad889900ee07a40e1827d04a6071c03b825705120b5413342858752090c63a427da2ba0694000427398ee09cc653425785da31ea129c1e903860d6c5b641ed84a607b462d41c3a2ba06940e142499636095458941c3849217640e180770ade4912124c35b00fa0002057ce3f015e39c20f4c1e901ae45720f4ca31125e232c03b82490ade0d6c177837d01b636cc16f88d303d20a7c6dd827d0402095a124c0770ade0d6c0e182b1031a01fc000807706fa))) (q (q (ReplayFast.packedGroup 6 0xd5c028804b0026026400b8775020e29c449b82b31a2d012e00880350062004c01d804b00c62aba025c0130076005c008803500622b1c3ba804b1f1900d600b8775002600ec4af896112b600d4031c12b0d42483a01acdcf12b100460088013007a018c00b8107034e24dc0dc80350eea337c37086c7052e33b461b86e319e500d600b810706ae00d40374011807a018c00b810706ae264c4908035140e004445e406f804633a2031c013002e069c031803a807b005c18c4035806a00f2031c0171f1a24dc0e380230d421a8c0838b37167200ac0144051800223bc01d80f7066a0cb45048a911f1a2a6437b8aaf09822b1c025c03b15721a843e480bd042900f601e806f034e014402580230d42274449b4051834e33aa01ec0091f6601fa01ac03d03ea00d40f38009057a19f403f4035807a1b8400086c7004643ec0388a07117a02644c9850300a2069c01a80b700c6037a038c335020a069c6728213042233c43fb8bce807b133c03884a31006072c01e8149002e06840004071899e053c18e8d9a80df041419a809880d3348468c826319f1003611f800d0bb23ecc034400d84a63f8c7d9801304f20634289820d00ae0024032865d001a2a640f3858f089a27f2006c01300aa2db4078800d00ca04640c68fb3025e0dcc489404f83c20152019ca310aa247da012c13d023e050425084910342064c91282f7002e0b8c7d28341227a00cc056810d009e036c8ac83de802f133c070801700de047c18e80250cce1a841a0833d05020b3c4e3913a80df009400b80e115ae0d0400691970d4224dc1608280804b24dc00b80e1099e0aa433386a30d4201bc049807105f20092038c00f02e600ac11d849708c62e0c038814e812701bc00b866705f22c22037c017244a198433286a10d46199c07082a90126133c00780ed105608bc0698345067e08ec79a8129049a0afc03783e68253125418f806f8f8a01bc019804e81a7038400b82a90d420a02049c01701c2133c33b9017023e0c9c2c0912d172a199c0c7406f92920d9c488404f86ae26e4556806f151100ce027853f0066024a027c3570fe226ec0378a8a8067029c21d804f01a62a3c1b38032809f0d5c07e838b009e28b2049c01313822b1c0b7815701fa321c4394017926e1a4c07084cf10323e547f4867302522dc4774867506b6003c009801700fe071c11082f9012504a6496814f0fee0b8c1a082cd126d038691280ed01c204da093c35b007503b6009803a81c3038403c80ed0d1a08a4017893681db038433986771dd2003c34985bf0416214c09384ed01da1a9c81c893704ee176404141278d2616fc00780e10ce616d41058f8d00f2123c1ad86771dd2127c24d849500262214094812701aa116492385dd06e60d52093c07f024e477c00481f682531a947bb41279a0649442ee8937051e0c8c04140e1a4de133c34a83a121f6395c070807924de133c34a83a121f63ad4093813d126e1a840178281082a234a093ceb5202224dc01788d28247100420183eb157e0e2c555412184e608d41d8411b8236048412d824f1ad104866278d7a8237312c626406785f63462024c02f00ce0d040244117808e0a02064cc1921d22f8a02ec1cd03b228ac02e82db04be0322088c8bb0616395a082c89d006223ba05fc55d017e24dc35086a3050216bc0888eef020a044e0098349067209b47ed80ba822324dc35082810026122c288849d0a1e3dcc8ee80c70b7a01e40a8893d01b6057c5ad824116f9041649b86a100260414245849d0222044c0638079051a053a089c013067e2cbc88d81d5226504465b0834102c104163508105050224dc351855d017e00aa082c9370d46157405f802b126e1a8c350855d002616bc06380e101ff02fc5c482d91b621964157880f0cd503861468936818f069c51240bf88ba47ea059c013016602ec5bf834881770414477406d92ca0ce444e4067835a016412f806d0d9901260178a2b0092019a02cc05908e502ce00981a7009502a605980e081431a8c0154095812a096412e8df6812b3b5412a8dfe80db01b417982d91cbd01b669282db1a29019e06482f314c2342a02eca2b039a34dc1238d6103b5016602c8c9505b2328202cc2f305ce323a024c02f00920174530824700b232d202ec02f0092340461d805985e628aa024c24504be393c0248d1314560b6c71a80ef1ab6011c2b6882902160514789404985e638ea01dc07f002f1b0400b4037828600dc1208245162500ae19f83410245005e4b0800980a6013400486c11382005c32e8667158e140c07e802b06b200ec0248677024e3f5c1b88a99065202dc5578a711ffa073c25582b50c060b1c23687730efa1c9439c86ff055a237c18040498076013400b86c100a600ac3338ac70cba21a4432800913822a44538860300922214477404986ca19c41ac80fd0a06116c257888b02260cb417f87730efa0b241658fcb0eee1dfc39c86ff022e0c4c35d85790606138c34e81bd037605dc05081388077002402686c1138200ac30c8053002e051c0b286a306b2199c56380fd0a0619743c382a9057206e401d8a9106560c0c39987371f961dec23684810f4e29c201dc5111fae29c430c86031ba62d2c5e6861280571b04026861900a6005c3338ac701fa140c332866100122704433803b126e0a1c103822d02ca) (ReplayFast.packedGroup 6 0xda47fb859303a2025438185a100d103ee07d803d013210ec04a40fb800203ac4e280b700c200b2075c001023a0d2205bc0b71f76026205bc0010a2629d44b2809501022b2c05b806b1af102de0ab807b09d643cc05b8c550301028e0008ac481330004567409580022af2040c001005a142c03589ac80ef000401c404d885e054a01ec001009a239c28d803c809b000403b803d12b202045568d45203e2aa40cd8457089a26e4558833100990206000803d00ca19744ac888b0ee63cac0408ab302760252040c00112b200f4032865d11161dcc7958081012b26e44f98ff68103000401e87bd180d01de0008a68807b000403b8159005a00044ac8095151200f44dc8a69000201dc1b1811510aa2474556808102223dbc32e814a812b0004016807712b200f44dc815710aa27cc48e8aad012a239c7fb80f921422aa204ac00112b201dc0168855123a2ab440c90170cba08c408880fd155206740af8d62810b113c6bc80850c9d01de0008aae809b0004555403f80020134016803f117a02644c989211412207432b891d140e03f45018dcf1ad6280490b8076807f01340758001009a2484504881d012a280c016891d007e281c3cc8a00812b000402691130002013450480991326248450290030f1e3cac6f089ee809b0004284804d1ec222f2026c001012a280c28480a31326055c0268a0b1f76115c3788a01203e129c50380f90716268c3d740a3800204ec3de8038809b000402680958002248202ec05d00a20f040414031800229c4018893a807b000401e407d81ea028c1e2812f002101de00089fa80d30fdc0b6846a80773cc4009402d800200ea00ec45901aa10aa000c18d003a000400e81bf034a045a00ec18d00ee044400b92250ade01f403f8e072442041c00e80fb034a01bc0708069051618ac04a4011802200b2034c01100d1046e008811a809f004402740a9802202a2090c011024104ce00881b4826300440e4412f802207f2094c011026102560088094815f00440574127802207a2092c011035d00fe008803e81e30044078411f80220492035c01100d504660088292822f00440e940c38022030a089c01102f504460088146810b0044042410d80222402085c01104fd04160088662820300442d240a58022029207fc0110b8503de0088b5c80ab004402a40f580220dda077c01114a503b6008815a81d3004415b40e180221f82069c01123e9032600891ca818f00448a340bf802203a205ec0110b9102ee00891828167004459240ad8022318a051c0111b7502860088b6c81270044355408f8022328a045c0111c79020e0088e6e80f7004435640798022308a039c0111bdd01c60088be480df00440ae406d80220d42033c0111d91018e0088e7280bb0044738405980222f1a028c0111809012e0088352809300441a64041802238fa010c01117ed00060d2801114a624bc00880770ada00041a782890d5e142c00e91d9011500060088077004201541a380f1008e000400882eb05aa2d7412d8c3e807b2abc01889588073014c03f403580fe00d401d4037802207e41bc82f500cd00d600680528067014c02b402f802208fc000402b8aba06da014c01108ae0002013c011052a009c5b68131164a086a013c69f052a009c008828d011e4242013c011119609ba012c0110a1636e4221831116a9005e0088000802b004411b40138d5200460098127004e06940088017004e24dc2b682a1005e11ec0d28297002624f48a880291b0e05641c58025002900a60098017004e24dc2b682a1005e11ec0d2915114622b3c32f80250096312200ac017126e15b41508a31002a01cc68d4027926e15bc00b802f002a009c147802900ba03bc86480348053005c0178322804f005c017856d002a012423d8025006600a2012c013002200aa00fc20f0191005e49b801500260d5c013801706b600941408839006e070c05686a10d4a03d4041801f067a0d0c34282f114b213dc025913d127a2b3c1a489c516220fa428286b31476055c82b4025804a1a8c01e803917060b7201cc027004a1a8c01e8039002a1a842d7835b002e004c07f81490aba036c329803a807300e406b8101060900f601286a105820d6c013801700262c248ee80350cd200f406c807b00f2369c2e38652807b12742458017002a004c0a88b0523ee02fc32b402585820d6c0138017002600f4352803b0bea00942458499161240e4138807b10662c140754025807a1a94013827b004a01040a68304804b009c00b801306b644f47d2915101fa24f404f835701ae009464f88d51e322aca013c35b002a009c2d78013018e014408383190225014601380150026031c2d78b89002201b407b8104807b0054191810c804f009c14886a50d42009c009919b002202cc8a84027802a070c41c828100260d6c05686a1020e079400f8319067a1a1405d8a590692009c1b49132806b005481c81170215005600a893680570c9489e4015806a00bc01586a1007a0054051826504b22c6a01ec0350d420d04017802b16c2028401ac35b006900ae1ad803500560d6c0088fa702e500ae22e86a3038a42b4245802a806b004401a826b007a0a0c088823c807b00d4135803d0097004c0eb403d806a0d040df8058806b24dc1a082e3002625d449e913d014e07b2008c03d0026005c00880350062)) (q (ReplayFast.packedGroup 6 0x5a407e807501520cbc17482d501a219e46ed4025805a005c040801f004202e405e803d01f6031429f800301920094053802f0052025c2278e7b04aa090c6fd81bf1c9100a622d805f1e1200a40a9402f814e00b401e845b002e32bc642844f04ba025c081805b03be00a61f587590d6205ac3a04025805a005c040801f004202e405e803d000619b407d80c50a7e03246bc814b004a027c0b68119009a303c04b844f0ca63a7c2c782d500e90096010803d005a020407d80c90296197478687790ebe007c05c8003018a14fc1ff84e103510086001801f0cda00b404080fb018a01ac6bc84551162194c0738a36803f1afc001400f801e03d200ec229007e007c10b8d7f040a2fa200cc0bb04ba02ec12a8dfc80230edc083400d9cf60f0c7404001801a00bc000804522b202d40d5808d01220092000c001002d003e07c80eb0866025a000c00f005e0b7c0088513001e003406d8f9b00010046008800f005e289c26284c70b81003e017800d001e010c072400f801a005c22b802f00c600f4465805d002a03d400783c1048201ca007c08b07820102006c02f005202840078f55001e00f4014800d0242011c04783c30041003e00c800e801b003c006801988a6005a006c00f0052003406a811a801b00a400786490142159c006801924890036014800f0c92037c05089e101da00340cd8030801b037c0078649005202842b382b1248a175c006801d013a0284150902e804301641228020801f01441878029015e015c037803d00ba02ac0f7800f0782023e0478245011502ae01480c3014101be0378509002d015e014856d0141014601480a10ada0042014c2d7005201442ec80170a26114c01e924521ea159405680470c7a015a014c0510052020e071829b0ca101be815801680c73eec00b40518ab6176415d80e30c924912023c05100c60f0c041403b8cde00f2008c3e1002200f201cc3c3007900ce05080b302520222002c03b000a112c104848d01550016019800500dd00ce284867d007203040198043016900ce01c8047000a112c326829b00a900060008032806b000401a41078002057a081c001024500260008008820300044fe40538002014a07dc00122a101ae000806a81f300040f940eb80022ae2073c001032903460008a908047000401140cb800209d2064c00112790316000913c817300044f140b780021dd2051c00124a5027600081a6813700044ae409780022b02043c00112c101e6000895a80e3000444e4065800224ea024c00106e500e622580050a2e123401c8424808f011c02484f11f3a15842258da30a1a0ebc2e3821f021e038c182867c8093112c6c48424808f3e742b0844b1b4606c4002803b0c16068c04b851d018a033402a829b0152040a01dc44b000a193a00ac131025e01c41208020800b112c0028643002a026c01d8187203e26946bc8509144e0aec246842309ea0274069403b8a120014321844b0a2e123421184f5091201e403640158a3e147424687a2800b14240008015009200142258651088a407c8dc851709121234023803b00f204741b9806505a24682032c44b0ca2368c0018517091a1474024811d013a13d40b38425043a03348878125038100ee2258015088a407c8dc86510a2e12346bc82e5007501260d981b10131011e30685d5008d001622586510c1a175400a8445203e46e400285090a2e123406480478446080c172856700750016284844b0a2e13242468da30a3a11842a18015088a407c8dc86510a1a001405184f502ce109410e80cd010e02840248c0f008e0b4408f817903160192051c41f00da232c071409d8002012c03682d106e502661c88225007d025609f83c3024d005600a844b012a159c2b181dd0ca20284056810105ca1a0c3da8002812b042444080d101ce0ebc08980a10baa080c043c46100f314346bc85090111005622580cb01ae147c0bf851c801f04fc02c80510042021c03c40079af2004c3338095020e1864070800f1016087c10c87c9000e0374000877519e232dc6728ad519c1003e6bc800f010a00542dd81eb009e03ca00acd7900aa003c00986650cc200fc00a85a302e90056027864b0402161c00a4095899e35e400986650cc20154415817480fb11542dc84cb001e247409585ef0bea09441d683dd07c901a6285866701250196100803e807701f41f0803c807313ac03d40038002000c01d89c50692115c01c403b800200ec0518a750172000c216896500ca1814568845708aa026401e809509fe12c43ca82fc80cb000401d80a314ea02e44b28157000610b4032809908a6115c01e8ad10f861dbc384819680cb055c27f90c702fa120424190850a29000e000803b014629d400180990692271420c84310129000e000803b0006028c2848065138a066c3de923b15a2184c379803c80cb0004284803b014629d44b28157032e1c0c2d09255203e40ac4798acb007a172c04a403b800200ec22680f912ca03ac4e2925511e601a438185a11116197403240698002259453a83691fed00ee00080f900d203ac4e28965013200b400b80b7007a025483187910eb6373c04e838b02da197401d40f980022b2c00080f911e6249404040f9800201a407589c514ea25941b48d9f04920262034c00101f610b407589c514ea259492a901f11e62b2c07c84af0a06) (ReplayFast.packedGroup 5 0x70002146c0054001801204b4003800f1fc609e4006844d000a00040018023152d00060658000801f014c000c001000d000e001809a801b000c4af400b800601c2004c00300f10016229803c8007001c004800180fe19f400880190006156c0028113006a17bc324800d0b7a169c01e82030126041432c8027105e003c00080f704b6002c16a82eb187d003e14e80be801b006401a80071f76000c38d86490022368c1ed80d28017326c64c83c11789001600c8a310032000c00b80db002627d401e80d7000a160416f85a7007e232c07a8015014a03fc1e081fb1b95001600c8003002e036c066800b061e156c21385d7248a0014003400b8036004c00b80d700020064001858f0022002c03f80930442041432e83590201002e00c80030026005c06d855b0c3249142e085d91fc6003a001c019002e000c06d80d7001601143b6849309320044182400b802e000c06b800101b600641f0803d0016090c00688cb17fa0efc1e28bfa801b0004005824307c200f44658e4d1c960f045ff400b87c200f4005801d001a302a00ec3bf078a3022005c3e1003a00f2001c019000600440194003800e018401e80070006000400f845701063d540058120803f000c00c90f5003e0482001c0070a1a006400b801101ba3f8c28b800309120224092401f800200f47aa90f50129002e00583bf024d00767408c0d078239f2009c01100250066008807a802f001c3db8f9b00ed002e00080170016093c5fe401780ce32cc1278e4c802740ac00340118a12001a005ccaf179232cc1f08038800f00b400b8011003a001c034800b1af217bc2fa8013021a3f9c06382c104a240e451885bb06b2232c01b803f05660192009c017005a002c6bc801106b219742f18069000e027c03e808712be00ec03c400b802201a40168007003a005c009812b0ad200f400582d306b200644af838b00f1002e009866101de002c085806d009616ec3e486f7062e47dc06780a2801704cc04280130cc2199411c81bf02ea08c46d3864b01b2447404c4007805a004400f80070026015407082a901e216ec005804f0479007e0168011022600742f785f5045a1a5401680110226247400380170d3e0d64019807d12be01e47a88233007a0e2c093401d805a00746bc8011099600f426784c1002e0d6405b808712be373c03c401d892200b4008801301de1a3c329864b089e007400380e1009e02c407980e8803b036c06c80cf003a33bc8d581bf044e012c036831500910046001801f0cda00b400b808101f6031429f80c9004200f405e80b9004a10b4008806b1af2052c0ce86531b4e00ac2c7855d0b8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27318 : (runProg 6 (evenMask 217) (s27318,get4 s27318 0) p27318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h32 h63 h64 h72 h78 h87 h88 h90 h92 h93 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4176 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z5373 u32 32),Z998,Z998⟩,⟨Z1966,Z6815,Z1966,Z1966⟩,⟨(R u63 Z2795 63),Z7484,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z191,(R Z4640 u102 102),Z191,Z191⟩,⟨(R Z1144 u88 88),(R Z5574 u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2214 43),(R Z6973 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3056,(R Z7673 u88 88),Z3056,Z3056⟩⟩,⟨⟨Z500,Z5043,Z500,Z500⟩,⟨(R u26 Z1332 26),Z5857,(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u45 Z2334 45),Z7198,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3460⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5174 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6434,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5421 u32 32) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2041,Z6852,Z2041,Z2041⟩,⟨Z2844,(R (R Z7568 u88 88) u92 92),Z2844,Z2844⟩⟩,⟨⟨Z255,(R Z4914 u78 78),Z255,Z255⟩,⟨Z1163,Z5695,Z1163,Z1163⟩,⟨(R u107 Z2239 107),(R Z6999 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3202 126),Z7723,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5078 u32 32) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1407 u92 92),(R Z6064 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2490 49),(R Z7234 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3524⟩,⟨⟨(R u72 Z821 72),Z5217,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1781,(R Z6484 u88 88),Z1781,Z1781⟩,⟨Z2654,(R Z7385 u16 16),Z2654,Z2654⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4404 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R Z5468 u32 32),Z1096,Z1096⟩,⟨Z2066,(R Z6907 u92 92),Z2066,Z2066⟩,⟨(R u64 Z2860 64),Z7600,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u72 Z330 72),Z4947,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z5769 u32 32),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u107 Z2271 107),(R Z7062 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7776,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z596,(R (R Z5109 u78 78) u87 87),Z596,Z596⟩,⟨(R u93 Z1497 93),Z6220,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z7263,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨Z921,(R Z5272 u32 32),Z921,Z921⟩,⟨Z1850,Z6718,Z1850,Z1850⟩,⟨Z2675,Z7421,Z2675,Z2675⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4566 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,Z5503,Z1112,Z1112⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6940,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2973 126),(R (R Z7643 u88 88) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z401 72),Z4997,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u26 Z1314 26),Z5808,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2310 45),(R Z7174 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,Z7834,Z3378,Z3378⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5152 u32 32) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z6336,Z1572,Z1572⟩,⟨(R u113 Z2552 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3677⟩,⟨⟨Z972,Z5318,Z972,Z972⟩,⟨Z1886,(R Z6781 u88 88),Z1886,Z1886⟩,⟨(R Z2731 u125 125),Z7442,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4216 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R Z5377 u32 32),Z1002,Z1002⟩,⟨Z1996,(R Z6822 u88 88),Z1996,Z1996⟩,⟨Z2810,(R Z7503 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z206 1),Z4664,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1150,(R Z5663 u32 32),Z1150,Z1150⟩,⟨(R u107 Z2226 107),(R Z6977 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3070 64),(R Z7678 u88 88),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z509 u90 90),Z5051,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1365,(R Z5984 u88 88),Z1365,Z1365⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7207,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3467⟩,⟨⟨Z764,(R Z5180 u78 78),Z764,Z764⟩,⟨Z1731,(R Z6452 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R Z7347 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4304,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5428 u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2047,Z6863,Z2047,Z2047⟩,⟨(R u64 Z2848 64),(R Z7572 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z269 u8 8),Z4922,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1168,(R (R Z5753 u32 32) u102 102),Z1168,Z1168⟩,⟨(R u43 Z2243 43),Z7005,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7733 u92 92),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z5084 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1411 u92 92),Z6072,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2506 113),Z7239,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5231 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z6526,Z1807,Z1807⟩,⟨Z2662,(R Z7401 u92 92),Z2662,Z2662⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4476 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,Z5477,Z1100,Z1100⟩,⟨(R u72 Z2082 72),Z6915,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2878,Z7612,Z2878,Z2878⟩⟩,⟨⟨(R Z352 u87 87),Z4957,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1257 26),(R Z5775 u32 32),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2275 107),Z7073,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3325,Z7782,Z3325,Z3325⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z5128 u32 32) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1506 93),Z6300,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2523 49),Z7283,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨Z932,(R Z5286 u102 102),Z932,Z932⟩,⟨Z1859,Z6725,Z1859,Z1859⟩,⟨Z2679,(R Z7426 u88 88),Z2679,Z2679⟩,Z3883⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4571 u32 32),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1121,(R (R Z5542 u32 32) u87 87),Z1121,Z1121⟩,⟨Z2176,Z6950,Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R (R Z7649 u88 88) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z5013 u32 32) u102 102),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u26 Z1318 26),(R Z5824 u102 102),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 Z2314 109),(R (R Z7178 u16 16) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5158 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 Z1592 63),(R Z6364 u92 92),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2556 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3683⟩,⟨⟨(R Z985 u87 87),Z5322,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1890,Z6788,Z1890,Z1890⟩,⟨Z2757,(R Z7450 u92 92),Z2757,Z2757⟩,(R (R Z4136 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z5386,Z1006,Z1006⟩,⟨(R Z2017 u47 47),Z6830,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2836 u87 87),(R Z7526 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z227 65),Z4698,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R Z5667 u32 32),Z1155,Z1155⟩,⟨(R u107 Z2230 107),Z6983,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3099 u128 128),(R Z7688 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5063 u32 32) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1383,Z6041,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7220,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3496⟩,⟨⟨Z776,Z5193,Z776,Z776⟩,⟨Z1754,(R Z6458 u88 88),Z1754,Z1754⟩,⟨Z2645,(R Z7363 u16 16),Z2645,Z2645⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4332 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z5448,Z1065,Z1065⟩,⟨Z2051,Z6888,Z2051,Z2051⟩,⟨Z2852,(R Z7576 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z276 72),(R Z4929 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1174,(R Z5757 u32 32),Z1174,Z1174⟩,⟨(R u43 Z2247 43),Z7018,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R u63 Z3213 63) 64),(R Z7738 u92 92),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨Z579,(R Z5096 u78 78),Z579,Z579⟩,⟨Z1421,(R Z6124 u88 88),Z1421,Z1421⟩,⟨(R u113 Z2510 113),(R Z7252 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3557⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5252,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6554 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,Z7412,Z2666,Z2666⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1104,(R Z5485 u102 102),Z1104,Z1104⟩,⟨Z2092,(R Z6925 u16 16),Z2092,Z2092⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7633 u88 88) u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z384 72),Z4962,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1293 93),(R Z5783 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2294,(R Z7128 u92 92),Z2294,Z2294⟩,⟨Z3337,Z7787,Z3337,Z3337⟩⟩,⟨⟨(R Z616 u92 92),(R Z5132 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R u93 Z1516 93) u125 125),(R Z6312 u92 92),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u49 Z2527 49),(R Z7294 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3653⟩,⟨⟨Z941,Z5298,Z941,Z941⟩,⟨Z1875,Z6755,Z1875,Z1875⟩,⟨(R u49 Z2688 49),(R Z7430 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4062⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4580 u32 32),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1129,(R (R Z5546 u32 32) u87 87),Z1129,Z1129⟩,⟨Z2200,Z6962,Z2200,Z2200⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7654 u88 88),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5017 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1322 26),(R Z5832 u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2322 109),(R Z7183 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩,⟨⟨(R Z693 u16 16),(R Z5162 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1610 93),Z6406,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2576 49),(R Z7327 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3690⟩,⟨⟨Z990,(R Z5331 u87 87),Z990,Z990⟩,⟨(R Z1939 u102 102),Z6800,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2764,Z7455,Z2764,Z2764⟩,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4254,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5404,Z1018,Z1018⟩,⟨(R Z2022 u47 47),(R Z6843 u92 92),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2840,Z7535,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z237 65),(R Z4906 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1159,(R Z5683 u102 102),Z1159,Z1159⟩,⟨(R u107 Z2235 107),(R Z6994 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7701,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),(R Z5068 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1400,Z6052,Z1400,Z1400⟩,⟨Z2483,(R Z7229 u88 88),Z2483,Z2483⟩,Z3505⟩,⟨⟨(R u72 Z811 72),(R Z5208 u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1772,(R Z6472 u88 88),Z1772,Z1772⟩,⟨Z2650,(R Z7367 u16 16),Z2650,Z2650⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4384 u32 32) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z5464 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2057,Z6902,Z2057,Z2057⟩,⟨Z2856,(R Z7588 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z320,Z4934,Z320,Z320⟩,⟨Z1214,(R (R Z5763 u32 32) u102 102),Z1214,Z1214⟩,⟨(R u43 Z2251 43),Z7044,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7760 u92 92),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5103 u78 78) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1429 26),(R Z6172 u16 16),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2514 113),Z7258,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3570⟩,⟨⟨(R u26 Z894 26),(R Z5268 u32 32),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1838,Z6592,Z1838,Z1838⟩,⟨Z2671,Z7417,Z2671,Z2671⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4558 u32 32) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z5495,Z1108,Z1108⟩,⟨(R Z2096 u102 102),Z6935,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u113 Z2928 113),(R Z7638 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4974 u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u26 Z1310 26),Z5802,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2306 45),Z7140,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,Z7794,Z3359,Z3359⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z5148 u32 32) u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u26 Z1536 26),Z6320,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2532 49),(R Z7298 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩,⟨⟨Z959,Z5304,Z959,Z959⟩,⟨Z1882,(R Z6770 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7435,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4082 u32 32)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4612,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,(R (R Z5562 u87 87) u102 102),Z1140,Z1140⟩,⟨Z2204,Z6967,Z2204,Z2204⟩,⟨(R u107 Z3041 107),(R Z7658 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z472,(R Z5032 u102 102),Z472,Z472⟩,⟨(R u26 Z1326 26),Z5843,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2329,(R Z7190 u88 88),Z2329,Z2329⟩,Z3454⟩,⟨⟨(R Z697 u16 16),(R (R Z5168 u78 78) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),Z6420,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2591 49),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3712⟩,⟨⟨Z994,(R Z5336 u87 87),Z994,Z994⟩,⟨Z1959,Z6810,Z1959,Z1959⟩,⟨(R u126 Z2775 126),Z7459,(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R Z4166 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4180 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R (R Z5374 u32 32) u102 102),Z999,Z999⟩,⟨Z1967,(R (R Z6819 u88 88) u92 92),Z1967,Z1967⟩,⟨(R u63 Z2796 63),(R Z7489 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z194,Z4652,Z194,Z194⟩,⟨(R Z1145 u88 88),(R Z5577 u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2223 43),(R Z6974 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3063 64),(R Z7674 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5044,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1333 26),Z5863,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u45 Z2336 45),Z7200,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5175 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6436,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4298,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5425 u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2043,Z6853,Z2043,Z2043⟩,⟨(R u64 Z2845 64),(R Z7569 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z256,(R Z4916 u78 78),Z256,Z256⟩,⟨Z1164,Z5698,Z1164,Z1164⟩,⟨(R u107 Z2240 107),Z7002,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3203 126),Z7724,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z5080 u78 78) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1408 u92 92),Z6066,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2491 49),(R Z7235 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3533⟩,⟨⟨Z822,Z5218,Z822,Z822⟩,⟨(R Z1782 u102 102),Z6502,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2659,(R Z7386 u16 16),Z2659,Z2659⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4408 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1097,(R Z5469 u32 32),Z1097,Z1097⟩,⟨(R Z2072 u8 8),Z6908,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2867,Z7601,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z331 72),Z4948,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R Z5770 u32 32),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨(R u107 Z2272 107),(R Z7065 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3281 64),Z7777,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z602,(R (R Z5110 u78 78) u87 87),Z602,Z602⟩,⟨(R u93 Z1498 93),(R Z6242 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z7266,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩,⟨⟨Z922,(R Z5273 u32 32),Z922,Z922⟩,⟨Z1853,(R Z6719 u88 88),Z1853,Z1853⟩,⟨Z2676,(R Z7423 u88 88),Z2676,Z2676⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4568 u32 32),Z141,Z141⟩,⟨Z1113,(R (R Z5522 u32 32) u87 87),Z1113,Z1113⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6941,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2978 126),(R (R Z7646 u88 88) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4998,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u26 Z1315 26),Z5811,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2311 45),(R Z7175 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3380,Z7837,Z3380,Z3380⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5153 u32 32) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,Z6342,Z1589,Z1589⟩,⟨(R u113 Z2553 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3679⟩,⟨⟨Z982,(R Z5319 u102 102),Z982,Z982⟩,⟨Z1887,(R Z6783 u92 92),Z1887,Z1887⟩,⟨Z2734,(R Z7444 u92 92),Z2734,Z2734⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R Z5378 u32 32),Z1003,Z1003⟩,⟨Z2003,(R Z6823 u88 88),Z2003,Z2003⟩,⟨Z2816,(R Z7507 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z221 65),Z4676,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1151,(R (R Z5664 u32 32) u102 102),Z1151,Z1151⟩,⟨(R u107 Z2227 107),(R Z6978 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3076,(R Z7679 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5057 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1371,(R Z5992 u92 92),Z1371,Z1371⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7215 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3488⟩,⟨⟨Z772,(R Z5183 u78 78),Z772,Z772⟩,⟨Z1742,(R (R Z6454 u88 88) u92 92),Z1742,Z1742⟩,⟨(R u113 Z2617 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5444 u32 32),Z1042,Z1042⟩,⟨Z2048,Z6869,Z2048,Z2048⟩,⟨(R u64 Z2849 64),(R Z7573 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4925,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1170,(R Z5754 u32 32),Z1170,Z1170⟩,⟨(R u43 Z2244 43),Z7006,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7734 u92 92),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z559,(R Z5090 u78 78),Z559,Z559⟩,⟨(R u26 Z1415 26),Z6086,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u113 Z2507 113),Z7244,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5248 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6534 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2663,Z7402,Z2663,Z2663⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4484 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,Z5478,Z1101,Z1101⟩,⟨Z2083,(R Z6919 u16 16),Z2083,Z2083⟩,⟨(R (R Z2888 u88 88) u128 128),Z7613,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4958 u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u26 Z1258 26),(R Z5776 u32 32),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2276 107),Z7086,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,Z7783,Z3326,Z3326⟩⟩,⟨⟨Z613,(R Z5129 u78 78),Z613,Z613⟩,⟨(R u93 Z1509 93),(R Z6302 u88 88),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2524 49),Z7284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩,⟨⟨(R Z933 u90 90),(R Z5288 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1862,Z6739,Z1862,Z1862⟩,⟨Z2680,(R Z7427 u88 88),Z2680,Z2680⟩,Z3884⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4572 u32 32),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1126,(R (R (R Z5543 u32 32) u87 87) u102 102),Z1126,Z1126⟩,⟨Z2177,(R Z6959 u88 88),Z2177,Z2177⟩,⟨(R Z2996 u90 90),(R (R Z7650 u88 88) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z406,(R Z5014 u32 32),Z406,Z406⟩,⟨(R u26 Z1319 26),(R Z5825 u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 Z2315 109),(R Z7179 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩,⟨⟨Z677,(R Z5159 u78 78),Z677,Z677⟩,⟨(R u93 Z1599 93),Z6372,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2557 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨Z986,Z5323,Z986,Z986⟩,⟨(R u45 Z1892 45),(R Z6794 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2758 u62 62),(R Z7451 u92 92),(R Z2758 u62 62),(R Z2758 u62 62)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1007,(R Z5392 u102 102),Z1007,Z1007⟩,⟨(R Z2018 u47 47),Z6833,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),Z7532,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z231 65),Z4700,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1156,(R Z5668 u32 32),Z1156,Z1156⟩,⟨(R u107 Z2232 107),Z6988,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7693 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z5064 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,Z6042,Z1385,Z1385⟩,⟨Z2435,Z7223,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R u72 Z808 72),(R Z5198 u32 32),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1755,(R Z6460 u88 88),Z1755,Z1755⟩,⟨Z2646,(R Z7364 u16 16),Z2646,Z2646⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4352,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1067 u29 29),Z5449,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2052,(R Z6891 u92 92),Z2052,Z2052⟩,⟨Z2853,Z7579,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z285 72),Z4931,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1202,(R Z5758 u32 32),Z1202,Z1202⟩,⟨(R u43 Z2248 43),Z7022,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R u63 Z3215 63) 64),(R Z7739 u92 92),(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5097 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,Z6140,Z1423,Z1423⟩,⟨(R u113 Z2511 113),(R Z7253 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5253,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R Z6556 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2667,(R Z7413 u92 92),Z2667,Z2667⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4504,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,Z5490,Z1105,Z1105⟩,⟨(R u72 Z2093 72),(R Z6928 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7634 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4963,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1304 u90 90),(R Z5789 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2299 45),Z7137,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z7788,Z3339,Z3339⟩⟩,⟨⟨(R Z617 u92 92),(R Z5133 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R u93 Z1517 93) u125 125),Z6314,(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u49 Z2528 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩,⟨⟨Z953,Z5299,Z953,Z953⟩,⟨Z1876,Z6758,Z1876,Z1876⟩,⟨(R u49 Z2694 49),(R Z7431 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4064⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4592 u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1131,(R (R Z5547 u32 32) u87 87),Z1131,Z1131⟩,⟨Z2201,Z6963,Z2201,Z2201⟩,⟨(R u107 Z3028 107),(R Z7655 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,(R Z5018 u32 32),Z455,Z455⟩,⟨(R u26 Z1323 26),Z5838,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2324 109),(R Z7184 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩,⟨⟨(R Z694 u16 16),(R (R Z5165 u78 78) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6410 u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2579 49),(R Z7328 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨Z991,(R (R Z5332 u87 87) u102 102),Z991,Z991⟩,⟨Z1950,Z6801,Z1950,Z1950⟩,⟨(R u126 Z2769 126),Z7456,(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (R Z4160 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4256,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,Z5408,Z1019,Z1019⟩,⟨Z2025,Z6849,Z2025,Z2025⟩,⟨Z2841,Z7536,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4907 u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,Z5689,Z1160,Z1160⟩,⟨(R u107 Z2236 107),(R Z6995 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7702,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z5069 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1401,(R Z6054 u88 88),Z1401,Z1401⟩,⟨(R Z2484 u128 128),(R Z7231 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3506⟩,⟨⟨(R u72 Z812 72),Z5210,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1778 u102 102),(R Z6476 u88 88),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2651,(R Z7374 u16 16),Z2651,Z2651⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4388 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),(R (R Z5465 u32 32) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2060,Z6904,Z2060,Z2060⟩,⟨(R u64 Z2857 64),(R Z7593 u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z321 u8 8),Z4937,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R Z5764 u32 32) u102 102),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨(R u43 Z2252 43),(R Z7055 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7763 u92 92),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5105 u32 32) u78 78) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1433,Z6182,Z1433,Z1433⟩,⟨(R u113 Z2515 113),Z7260,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u26 Z900 26),(R (R Z5269 u32 32) u102 102),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1840,Z6616,Z1840,Z1840⟩,⟨Z2672,Z7418,Z2672,Z2672⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4560 u32 32) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z5496,Z1109,Z1109⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6936 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2942 u125 125),(R Z7639 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4975 u87 87),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u26 Z1311 26),Z5803,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2307 45),Z7141,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5149 u32 32) u78 78) u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u126 (R u93 Z1549 93) 126),Z6328,(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨(R u113 Z2549 113),(R Z7303 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3672⟩,⟨⟨Z960,Z5307,Z960,Z960⟩,⟨Z1883,(R Z6773 u16 16),Z1883,Z1883⟩,⟨(R u113 Z2719 113),Z7437,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4084 u32 32)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4624 u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1141,(R Z5566 u87 87),Z1141,Z1141⟩,⟨Z2206,Z6969,Z2206,Z2206⟩,⟨(R u107 Z3045 107),(R Z7667 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u26 Z475 26),Z5036,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),Z5844,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2330 45),Z7191,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩,⟨⟨Z724,(R (R Z5169 u78 78) u102 102),Z724,Z724⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6422,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3713⟩,⟨⟨Z995,(R Z5353 u32 32),Z995,Z995⟩,⟨Z1962,Z6811,Z1962,Z1962⟩,⟨(R u126 Z2778 126),Z7468,(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4200 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1000,(R Z5375 u32 32),Z1000,Z1000⟩,⟨Z1968,(R Z6820 u88 88),Z1968,Z1968⟩,⟨Z2797,Z7492,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z195 1),Z4656,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z5578 u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2224 43),(R Z6975 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3065 64),(R Z7675 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z507 u78 78),Z5047,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,Z5972,Z1360,Z1360⟩,⟨(R u45 Z2338 45),(R Z7205 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩,⟨⟨(R Z750 u47 47),(R Z5178 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6440,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4299,Z35,Z35⟩,⟨(R Z1038 u88 88),(R Z5426 u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2044,Z6857,Z2044,Z2044⟩,⟨Z2846,(R Z7570 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z266,(R Z4917 u78 78),Z266,Z266⟩,⟨Z1166,Z5699,Z1166,Z1166⟩,⟨(R u107 Z2241 107),Z7003,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3204 126),Z7727,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5082 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1409 u92 92),Z6068,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2495 49),(R Z7236 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3536⟩,⟨⟨(R u72 Z823 72),Z5219,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1784,Z6518,Z1784,Z1784⟩,⟨Z2660,Z7398,Z2660,Z2660⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4412 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R Z5470 u32 32),Z1098,Z1098⟩,⟨Z2080,Z6910,Z2080,Z2080⟩,⟨Z2869,Z7602,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z333 72),Z4954,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1227 u8 8) u32 32),(R Z5771 u32 32),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u107 Z2273 107),Z7069,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,Z7778,Z3318,Z3318⟩⟩,⟨⟨Z604,(R (R Z5111 u78 78) u87 87),Z604,Z604⟩,⟨(R u93 Z1500 93),Z6296,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2520 113),Z7272,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3632⟩,⟨⟨(R Z930 u90 90),(R Z5274 u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1856,(R Z6721 u92 92),Z1856,Z1856⟩,⟨Z2677,(R (R Z7424 u88 88) u92 92),Z2677,Z2677⟩,Z3880⟩⟩,⟨⟨⟨Z156,(R Z4569 u32 32),Z156,Z156⟩,⟨Z1114,(R Z5526 u87 87),Z1114,Z1114⟩,⟨Z2155,Z6942,Z2155,Z2155⟩,⟨(R u126 Z2983 126),(R (R Z7647 u88 88) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4999,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u26 Z1316 26),(R Z5819 u102 102),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7176 u16 16) u88 88),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3382,Z7843,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5154 u32 32) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 Z1590 63),(R Z6354 u88 88),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2554 113),(R Z7311 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩,⟨⟨(R Z983 u87 87),Z5320,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1888,Z6784,Z1888,Z1888⟩,⟨Z2750,(R Z7448 u92 92),Z2750,Z2750⟩,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4224 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z5379 u32 32),Z1004,Z1004⟩,⟨Z2006,(R Z6824 u88 88),Z2006,Z2006⟩,⟨Z2819,(R Z7522 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z225 65),Z4684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1152,(R Z5665 u32 32),Z1152,Z1152⟩,⟨(R u107 Z2228 107),(R Z6980 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3080,(R Z7682 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5058 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1381,Z6006,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7217 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3489⟩,⟨⟨Z773,(R Z5184 u78 78),Z773,Z773⟩,⟨Z1745,(R (R Z6456 u88 88) u92 92),Z1745,Z1745⟩,⟨Z2626,(R (R Z7356 u16 16) u92 92),Z2626,Z2626⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1063 u29 29),Z5445,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z2049,Z6870,Z2049,Z2049⟩,⟨Z2850,(R Z7574 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z272,(R Z4927 u32 32),Z272,Z272⟩,⟨Z1171,(R Z5755 u32 32),Z1171,Z1171⟩,⟨(R u43 Z2245 43),Z7007,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7736 u92 92),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z565,(R (R Z5092 u32 32) u78 78),Z565,Z565⟩,⟨(R u26 Z1416 26),Z6088,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u113 Z2508 113),Z7246,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5249,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),(R Z6538 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2664,Z7406,Z2664,Z2664⟩,Z3817⟩⟩,⟨⟨⟨Z87,Z4488,Z87,Z87⟩,⟨Z1102,(R Z5483 u102 102),Z1102,Z1102⟩,⟨(R u72 Z2084 72),(R (R Z6920 u16 16) u88 88),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2889 u88 88),Z7618,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z381 72),Z4960,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1280 u29 29),(R Z5779 u32 32),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u107 Z2277 107),Z7098,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3327,Z7784,Z3327,Z3327⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z5130 u78 78) u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R u93 Z1514 93) u125 125),(R Z6304 u88 88),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u49 Z2525 49),Z7287,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩,⟨⟨(R Z934 u90 90),(R Z5289 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,⟨Z2681,(R Z7428 u88 88),Z2681,Z2681⟩,Z3885⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4576 u32 32),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1127,(R (R Z5544 u32 32) u87 87),Z1127,Z1127⟩,⟨Z2178,Z6960,Z2178,Z2178⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7652 u88 88),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5015 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1320 26),(R Z5828 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 Z2317 109),(R Z7181 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3434⟩,⟨⟨Z688,(R Z5160 u78 78),Z688,Z688⟩,⟨(R u93 Z1601 93),(R Z6402 u88 88),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2558 113),(R Z7323 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3686⟩,⟨⟨(R Z988 u87 87),Z5324,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),(R Z6796 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2760 u62 62),Z7453,(R Z2760 u62 62),(R Z2760 u62 62)⟩,(R (R Z4150 u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R Z5393 u102 102),Z1008,Z1008⟩,⟨(R Z2020 u47 47),(R Z6839 u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2838 u87 87) u127 127),Z7533,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4712,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1157,(R Z5669 u32 32),Z1157,Z1157⟩,⟨(R u107 Z2233 107),Z6990,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7694 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5065 u78 78) u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,Z6044,Z1397,Z1397⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7227 u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3500⟩,⟨⟨Z809,Z5203,Z809,Z809⟩,⟨Z1756,(R Z6464 u88 88),Z1756,Z1756⟩,⟨Z2647,(R Z7365 u16 16),Z2647,Z2647⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4376 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u29 29),Z5450,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2054,Z6892,Z2054,Z2054⟩,⟨(R u64 Z2854 64),Z7584,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4932,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1205,(R (R Z5761 u32 32) u102 102),Z1205,Z1205⟩,⟨(R u43 Z2249 43),Z7032,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7745 u92 92),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z5098 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1427 26),Z6160,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2512 113),(R Z7254 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5254,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z6580,Z1833,Z1833⟩,⟨Z2669,Z7414,Z2669,Z2669⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4554 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1106,Z5491,Z1106,Z1106⟩,⟨(R u72 Z2094 72),Z6933,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2893,(R Z7635 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z388 72),(R Z4967 u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u26 Z1308 26),(R Z5792 u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u45 Z2300 45),Z7138,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3353,Z7791,Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z5134 u78 78),Z618,Z618⟩,⟨(R (R u93 Z1518 93) u125 125),Z6316,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u49 Z2529 49),(R Z7296 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩,⟨⟨Z957,Z5300,Z957,Z957⟩,⟨Z1879,(R Z6766 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7432 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4596,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1138,(R (R Z5548 u32 32) u87 87),Z1138,Z1138⟩,⟨Z2202,Z6964,Z2202,Z2202⟩,⟨(R u107 Z3033 107),(R Z7656 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z459,Z5024,Z459,Z459⟩,⟨(R u26 Z1324 26),Z5839,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 Z2326 109),(R Z7186 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨(R Z695 u16 16),(R (R Z5166 u78 78) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6414,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2587 49),(R Z7330 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3708⟩,⟨⟨Z992,(R Z5333 u87 87),Z992,Z992⟩,⟨Z1955,(R Z6806 u88 88),Z1955,Z1955⟩,⟨(R u126 Z2771 126),Z7457,(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4161 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4274 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5409,Z1025,Z1025⟩,⟨Z2032,Z6850,Z2032,Z2032⟩,⟨(R u64 Z2842 64),Z7537,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z244,(R (R Z4911 u32 32) u78 78),Z244,Z244⟩,⟨Z1161,Z5693,Z1161,Z1161⟩,⟨(R u107 Z2237 107),(R Z6997 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7703,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u107 Z547 107),(R Z5070 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1403,(R Z6056 u88 88),Z1403,Z1403⟩,⟨(R Z2485 u128 128),(R Z7232 u88 88),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3517⟩,⟨⟨Z813,(R Z5212 u32 32),Z813,Z813⟩,⟨(R Z1779 u102 102),(R Z6478 u88 88),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2652,(R Z7377 u16 16),Z2652,Z2652⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4392 u87 87) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),(R Z5466 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2061,(R Z6905 u88 88),Z2061,Z2061⟩,⟨(R u64 Z2858 64),Z7598,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4942 u32 32),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1223 u32 32),(R (R Z5765 u32 32) u102 102),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2269 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z7764 u92 92),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z592,(R (R Z5106 u78 78) u87 87),Z592,Z592⟩,⟨(R u93 Z1493 93),Z6200,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z7261,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u26 Z901 26),(R Z5270 u32 32),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1841,Z6620,Z1841,Z1841⟩,⟨Z2673,Z7419,Z2673,Z2673⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4562 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,Z5499,Z1110,Z1110⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6937,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R Z7640 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z397 72),(R Z4992 u32 32),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u26 Z1312 26),Z5804,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2308 45),Z7142,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3373,Z7827,Z3373,Z3373⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z5150 u32 32) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u126 (R u93 Z1554 93) 126),Z6332,(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨(R u113 Z2550 113),(R Z7305 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3674⟩,⟨⟨Z970,Z5315,Z970,Z970⟩,⟨Z1884,Z6779,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7440,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4096⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4632 u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1142 u88 88),(R Z5572 u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2212 43),(R Z6971 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3047 u127 127),(R Z7668 u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u26 Z478 26),Z5037,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1328 26),Z5853,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 Z2331 45),(R Z7192 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5172 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6428,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩,⟨⟨Z996,Z5358,Z996,Z996⟩,⟨Z1964,Z6812,Z1964,Z1964⟩,⟨(R Z2783 u102 102),Z7470,(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z4170 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4214 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R Z5376 u32 32),Z1001,Z1001⟩,⟨Z1969,(R Z6821 u88 88),Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R (R Z7502 u88 88) u92 92),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4660,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1149,(R Z5581 u87 87),Z1149,Z1149⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6976 u88 88),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3067,(R Z7676 u88 88),Z3067,Z3067⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5048,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1362,Z5978,Z1362,Z1362⟩,⟨(R u109 Z2356 109),Z7206,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩,⟨⟨Z758,(R Z5179 u78 78),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6442,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7344 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4300,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5427 u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2046,Z6860,Z2046,Z2046⟩,⟨Z2847,(R Z7571 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z267,(R Z4918 u78 78),Z267,Z267⟩,⟨Z1167,Z5702,Z1167,Z1167⟩,⟨Z2242,Z7004,Z2242,Z2242⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7728,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z5083 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),Z6070,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2505 49),(R Z7238 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3543⟩,⟨⟨(R Z826 u78 78),(R Z5230 u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u43 Z1789 43),Z6520,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R Z7399 u88 88),Z2661,Z2661⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,Z5476,Z1099,Z1099⟩,⟨Z2081,Z6913,Z2081,Z2081⟩,⟨Z2872,Z7603,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z335 72),(R Z4956 u32 32),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1254,(R Z5774 u32 32),Z1254,Z1254⟩,⟨(R u107 Z2274 107),(R Z7070 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,Z7779,Z3322,Z3322⟩⟩,⟨⟨Z606,(R (R Z5112 u78 78) u87 87),Z606,Z606⟩,⟨(R u93 Z1503 93),Z6298,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2521 113),Z7280,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩,⟨⟨(R Z931 u90 90),Z5279,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1858,Z6722,Z1858,Z1858⟩,⟨Z2678,(R Z7425 u88 88),Z2678,Z2678⟩,Z3881⟩⟩,⟨⟨⟨Z161,(R Z4570 u32 32),Z161,Z161⟩,⟨Z1115,(R Z5527 u87 87),Z1115,Z1115⟩,⟨Z2175,Z6944,Z2175,Z2175⟩,⟨(R u126 Z2984 126),(R (R Z7648 u88 88) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z5012 u32 32),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u26 Z1317 26),(R Z5823 u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2313 109),(R Z7177 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3388⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5157 u78 78) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 Z1591 63),(R Z6356 u88 88),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2555 113),(R Z7314 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3682⟩,⟨⟨(R Z984 u87 87),Z5321,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1889,Z6787,Z1889,Z1889⟩,⟨(R Z2756 u62 62),(R Z7449 u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4228,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z5385,Z1005,Z1005⟩,⟨Z2015,(R Z6826 u88 88),Z2015,Z2015⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7524 u92 92),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4696,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R Z5666 u32 32),Z1154,Z1154⟩,⟨(R u107 Z2229 107),(R Z6982 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3092,(R Z7683 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z512,(R Z5061 u78 78),Z512,Z512⟩,⟨Z1382,Z6008,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7218,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3491⟩,⟨⟨Z774,(R Z5187 u78 78),Z774,Z774⟩,⟨Z1746,(R Z6457 u88 88),Z1746,Z1746⟩,⟨Z2628,(R (R Z7360 u16 16) u92 92),Z2628,Z2628⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4330 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1064 u29 29),(R Z5446 u102 102),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2050,Z6872,Z2050,Z2050⟩,⟨(R u64 Z2851 64),(R Z7575 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z273 u8 8),Z4928,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1173,(R Z5756 u32 32),Z1173,Z1173⟩,⟨(R u43 Z2246 43),Z7016,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7737 u92 92),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z573,(R Z5095 u78 78),Z573,Z573⟩,⟨(R u26 Z1417 26),Z6120,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u113 Z2509 113),(R Z7248 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3550⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5250 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R Z6552 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R Z7411 u88 88),Z2665,Z2665⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4492,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1103,(R Z5484 u102 102),Z1103,Z1103⟩,⟨(R u72 Z2085 72),(R Z6923 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7628,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4961,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),(R Z5780 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2278 107),(R Z7109 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3328,Z7785,Z3328,Z3328⟩⟩,⟨⟨(R Z615 u92 92),(R Z5131 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R u93 Z1515 93) u125 125),Z6306,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u49 Z2526 49),Z7288,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩,⟨⟨Z936,Z5292,Z936,Z936⟩,⟨Z1873,(R Z6748 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z7429 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4578 u32 32),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1128,(R (R Z5545 u32 32) u87 87),Z1128,Z1128⟩,⟨Z2180,(R Z6961 u92 92),Z2180,Z2180⟩,⟨(R u43 Z3009 43),(R Z7653 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5016 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1321 26),(R Z5829 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2319 109),(R Z7182 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3436⟩,⟨⟨(R Z692 u16 16),(R Z5161 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1604,(R Z6404 u88 88),Z1604,Z1604⟩,⟨Z2575,(R Z7325 u16 16),Z2575,Z2575⟩,Z3688⟩,⟨⟨Z989,(R (R Z5330 u32 32) u87 87),Z989,Z989⟩,⟨(R u109 Z1931 109),Z6797,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2762 126),Z7454,(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R (R Z4152 u32 32) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z5403,Z1009,Z1009⟩,⟨(R Z2021 u47 47),(R Z6842 u92 92),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7534,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4904 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,Z5676,Z1158,Z1158⟩,⟨(R u107 Z2234 107),(R Z6992 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3102 u92 92),(R Z7695 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u43 Z532 43),(R Z5067 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1398,Z6050,Z1398,Z1398⟩,⟨(R Z2482 u128 128),(R (R Z7228 u88 88) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3501⟩,⟨⟨Z810,Z5204,Z810,Z810⟩,⟨Z1771,(R Z6470 u88 88),Z1771,Z1771⟩,⟨Z2648,(R Z7366 u16 16),Z2648,Z2648⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4382 u32 32) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z5451,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2055,(R Z6901 u16 16),Z2055,Z2055⟩,⟨(R u64 Z2855 64),Z7586,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z300,Z4933,Z300,Z300⟩,⟨Z1208,(R (R Z5762 u32 32) u102 102),Z1208,Z1208⟩,⟨(R u43 Z2250 43),(R Z7037 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u63 Z3218 63) 64),(R Z7759 u92 92),(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z5099 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1428 26),(R Z6170 u16 16),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2513 113),(R Z7255 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5255,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z6588,Z1837,Z1837⟩,⟨Z2670,Z7415,Z2670,Z2670⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4556 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z5494,Z1107,Z1107⟩,⟨(R u72 Z2095 72),(R Z6934 u88 88),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u113 Z2921 113),(R Z7637 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4973 u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u26 Z1309 26),Z5798,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2301 45),Z7139,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z7792,Z3357,Z3357⟩⟩,⟨⟨(R u45 Z622 45),(R Z5135 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1519,Z6318,Z1519,Z1519⟩,⟨(R u49 Z2530 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩,⟨⟨Z958,Z5303,Z958,Z958⟩,⟨Z1880,(R (R Z6767 u16 16) u88 88),Z1880,Z1880⟩,⟨(R u113 Z2713 113),(R Z7434 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4076⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4604,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1139,(R Z5555 u87 87),Z1139,Z1139⟩,⟨Z2203,Z6966,Z2203,Z2203⟩,⟨(R u107 Z3035 107),(R Z7657 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u26 Z471 26),(R Z5031 u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1325 26),Z5840,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7189,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3452⟩,⟨⟨Z696,(R (R Z5167 u78 78) u102 102),Z696,Z696⟩,⟨(R (R Z1674 u92 92) u128 128),Z6416,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2588 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩,⟨⟨Z993,(R Z5335 u87 87),Z993,Z993⟩,⟨Z1956,Z6809,Z1956,Z1956⟩,⟨Z2773,Z7458,Z2773,Z2773⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4276 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,Z5412,Z1031,Z1031⟩,⟨Z2038,Z6851,Z2038,Z2038⟩,⟨Z2843,(R Z7567 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z247,(R (R Z4913 u78 78) u102 102),Z247,Z247⟩,⟨Z1162,Z5694,Z1162,Z1162⟩,⟨(R u107 Z2238 107),(R Z6998 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3201 126),Z7712,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z5073 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1404,(R Z6062 u92 92),Z1404,Z1404⟩,⟨(R Z2486 u128 128),(R Z7233 u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3519⟩,⟨⟨(R u72 Z820 72),Z5216,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1780 u102 102),(R Z6480 u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2653,(R Z7379 u16 16),Z2653,Z2653⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4400 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5467 u32 32),Z1095,Z1095⟩,⟨Z2063,Z6906,Z2063,Z2063⟩,⟨Z2859,Z7599,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z328 72),(R Z4944 u102 102),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1224 u8 8),(R Z5768 u32 32),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2270 107),(R Z7059 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7773,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z593,(R (R (R Z5107 u78 78) u87 87) u102 102),Z593,Z593⟩,⟨(R u93 Z1494 93),Z6218,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),Z7262,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨Z906,(R Z5271 u32 32),Z906,Z906⟩,⟨Z1849,Z6660,Z1849,Z1849⟩,⟨Z2674,Z7420,Z2674,Z2674⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4564 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z5500,Z1111,Z1111⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6938,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2962 26),(R Z7641 u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4995,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u26 Z1313 26),Z5807,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2309 45),(R Z7173 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3375,Z7833,Z3375,Z3375⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z5151 u32 32) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u126 Z1560 126),Z6334,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2551 113),(R Z7307 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3675⟩,⟨⟨Z971,(R Z5317 u32 32),Z971,Z971⟩,⟨Z1885,Z6780,Z1885,Z1885⟩,⟨(R u113 Z2726 113),Z7441,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4100⟩⟩,⟨⟨⟨Z187,(R Z4636 u102 102),Z187,Z187⟩,⟨(R Z1143 u88 88),(R Z5573 u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2213 43),(R (R Z6972 u88 88) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,(R Z7669 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z489,Z5042,Z489,Z489⟩,⟨(R u26 Z1330 26),Z5854,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u45 Z2333 45),Z7193,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5173 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6430,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩,⟨⟨Z997,Z5359,Z997,Z997⟩,⟨Z1965,Z6813,Z1965,Z1965⟩,⟨Z2787,Z7483,Z2787,Z2787⟩,(R Z4172 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27318 ok27318)
