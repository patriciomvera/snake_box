import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s38476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 1062950678270148646) (lf 57349)) (node (lf 7969822186296669536392) (lf 7600878292670588829712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819341467) (lf 954863182198341686) (lf 12819341467) (lf 12819341467)) (node (lf 1007691) (lf 103364831576076) (lf 1007691) (lf 1007691))) (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 1098982770468175920) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 83569326686232) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 950352989393338382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 828753600431046670) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 100066497314844) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 954876376337989660) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 950373881993625642) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 801730904363253796) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 100062001127478) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 7822239234749645635624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 1044923083607834632) (lf 1728707) (lf 1728707)) (node (lf 206715971502168) (lf 1062977066146562152) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 1597579) (lf 3506485) (lf 801734195516145706) (lf 1597579)) (node (lf 1279072873654468628) (lf 711652306021744664) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356211743) (lf 109959484866624) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 765688905688498188) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 3342701) (lf 1098981675117740082) (lf 110511187435657)) (node (lf 127005875298439) (lf 918821190502694940) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 1044951121959649300) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 855787292823371790) (lf 7986815079) (lf 7986815079))) (node (node (lf 927828394321764490) (lf 6442737692) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1062952877763625100) (lf 774706001621647390) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 1044951123972915250) (lf 1695823) (lf 1695823)) (node (lf 16040960209) (lf 103365502828586) (lf 16040960209) (lf 16040960209))) (node (node (lf 954846693886673028) (lf 954875282128011340) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99517816152213) (lf 810742499248603180) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 7010510420318724866056) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260675) (lf 101166076002340) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 1062952877561839658) (lf 10000343173)) (node (lf 105014032031895) (lf 711652308303462424) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 113258019946574) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 103366442188812) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3219847) (lf 1044949475108126800) (lf 11476787339)) (node (lf 57727649128457) (lf 94564442800156) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 134154579869812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274537) (lf 855771900063236116) (lf 7047274537) (lf 7047274537))) (node (node (lf 10035389090457605750796) (lf 89620801650718) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228177935) (lf 819742001921966110) (lf 4228177935) (lf 4228177935)) (node (lf 1071971074416656526) (lf 130856045215854) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389566579) (lf 130852622024752) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282175639) (lf 819734300642738192) (lf 12282175639) (lf 12282175639)) (node (lf 9002857884217955877012) (lf 918828890305691692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777875) (lf 1044936277747367944) (lf 1777875) (lf 1777875)) (node (lf 3457297) (lf 1071957877390688292) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 107764488110128) (lf 11208302727)) (node (lf 417827) (lf 774702707113295896) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 1098994316682887176) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 738678309348737038) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136398098442) (lf 878288798956634136) (lf 1098992670905106512) (lf 81000834017453136398098442)) (node (lf 1044936279962452104) (lf 100063880069148) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710789) (lf 950357389050527782) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 828760197903564820) (lf 7315742763) (lf 7315742763))) (node (node (lf 936836693155233932) (lf 94564442988588) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466419) (lf 954849990743326750) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 828740405888663560) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 107764757299268) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 756683906530738192) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 98964368523316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794713) (lf 6124958620587021942796) (lf 794713) (lf 794713)) (node (lf 3522845) (lf 801731996492890150) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 936852087726800934) (lf 77978150488493595035746308)) (node (lf 2080612379) (lf 900799095143661584) (lf 2080612379) (lf 2080612379)) (node (lf 12819259547) (lf 7822338321638029361206) (lf 12819259547) (lf 12819259547)) (node (lf 1810643) (lf 1071944681640542220) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432583) (lf 3309923) (lf 1071971067906097200) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 918817895189413912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 950363984509779982) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 8560054940210190172174) (lf 16443580645) (lf 16443580645))) (node (node (lf 2080497675) (lf 4496818204) (lf 2080497675) (lf 2080497675)) (node (lf 95119232770189) (lf 116556554731548) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1098994318964588586) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 936838893184614436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83417800140907063963435012) (lf 116553870213155) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 918826688061112360) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 6125057697579801018376) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436586065756268) (lf 747687701318516772) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1062942977795948586) (lf 1089541)) (node (lf 1302559) (lf 819738698689249304) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 112158508154944) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 8560054939110678544396) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 104466222612542) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 86869740339228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 116009618112550) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1062952875682791438) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 13087244316) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449485355) (lf 6715425577628246376478) (lf 7449485355) (lf 7449485355)) (node (lf 100948774286038799349235726) (lf 14161510584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941737) (lf 1044928582776586282) (lf 1941737) (lf 1941737))) (node (node (lf 954862087250813060) (lf 113262784905294) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447573) (lf 819749696624312364) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 846770197561163784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 1062939679261065252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 8560226092389193351210) (lf 11074117765)) (node (lf 855771900802187406) (lf 711652310450946072) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 46734412161093) (lf 950340894362599432) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 1062950676525318156) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 1071984267011932264) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 900818886352863260) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 950357388916310052) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 828752501322055700) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520417992845) (lf 774711505823563816) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142328842870677880846) (lf 954849988058808350) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 44535523156041) (lf 1071972722945146948) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852564533) (lf 855781796473192498) (lf 7852564533) (lf 7852564533))) (node (node (lf 12282224791) (lf 927820693310242832) (lf 12282224791) (lf 12282224791)) (node (lf 30239992635415) (lf 819754092523339828) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728711) (lf 936852085713534984) (lf 1728711) (lf 1728711)) (node (lf 3277077) (lf 936852087592583204) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 130854232637488) (lf 13355835527)) (node (lf 1466531) (lf 7527082313574408159256) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 116007872364556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 801728704132038670) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 107212584779800) (lf 1099008064067895404) (lf 112709673787531)) (node (lf 11611234443) (lf 116553870213148) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 950367284655325222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 103366442254356) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 98966985769012) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031301390908245950482) (lf 774711499179786280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858284177) (lf 6051198663690790535176) (lf 114912858284177) (lf 114912858284177)) (node (lf 7986896951) (lf 130854501482606) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715631349909) (lf 6715389541134645952528) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 7822338320538517733428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729113) (lf 7674485122781442850828) (lf 729113) (lf 729113)) (node (lf 3473695) (lf 936839987327270950) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1098981674312433702) (lf 1335429)) (node (lf 10671579283) (lf 79171280175120) (lf 10671579283) (lf 10671579283)) (node (lf 104466222563482) (lf 927841587118587958) (lf 104466222563482) (lf 104466222563482)) (node (lf 1728667) (lf 846766899294666764) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3211625) (lf 1071986461069115440) (lf 110511187370119)) (node (lf 1368103) (lf 954846692208443416) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 950349691261059092) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 1062927584633159694) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431691) (lf 112163272884252) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915460010125) (lf 6715371534432717832222) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 14161510448) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 101166211137574) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190675) (lf 10939531328) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716796102272647188) (lf 92367298756648) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510599237829) (lf 846766899026231304) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711436585663037532) (lf 8560036937906308562980) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 855785095679164458) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 927825091356753944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 116554675683392) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 101164465389580) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399556) (lf 3375481) (lf 130854501679214) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 92363272028188) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 12349341779) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 8781713106670514438158) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 878301993499017246) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228259855) (lf 7600869293167915466782) (lf 4228259855) (lf 4228259855)) (node (lf 114912858300559) (lf 129756533555308) (lf 114912858300559) (lf 114912858300559)) (node (lf 130857723298000) (lf 97867272699952) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1677910023) (lf 684626310076760080) (lf 1677910023) (lf 1677910023)) (node (lf 103915996881045) (lf 927836086473326636) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 103363220209672) (lf 729111) (lf 729111)) (node (lf 3293449) (lf 846774597486788644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 101167015542832) (lf 13221798021)) (node (lf 88521290481808) (lf 7822176175558769311768) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115943859833552900) (lf 116007603929096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 936852085981970444) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 107212047613968) (lf 1071961177536184382) (lf 24740957921293)) (node (lf 101716168319113) (lf 98962489376796) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 950367284521107492) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 8707601874500905631764) (lf 15638241481) (lf 15638241481))) (node (node (lf 114909770817679) (lf 92367298781224) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288702993) (lf 7822320294045380313118) (lf 3288702993) (lf 3288702993)) (node (lf 44535523123217) (lf 5239505895649074839560) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706483601589) (lf 104465953980478) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1261021641035644936) (lf 6198817656675055681552) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512780695877238806) (lf 7822239241346715402292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 1098981672299167752) (lf 1630359) (lf 1630359)) (node (lf 3408153) (lf 1098981674178215972) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3391835) (lf 114361826410544) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 819738699360550936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 950367282910494732) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 882793497424855054) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 107212585041944) (lf 9002947961154144174142) (lf 112711552868493)) (node (lf 26941055131685) (lf 927851479636181020) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 1071972720931880998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1071957876316946452) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 107214464090164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617462112403) (lf 6715425583125804515368) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432081) (lf 738678308946083848) (lf 14027432081) (lf 14027432081)) (node (lf 2023607) (lf 1044939577892864062) (lf 2023607) (lf 2023607))) (node (node (lf 119309428007061) (lf 6715425569931664982032) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 927840485727911988) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311240331416) (lf 846758103201513484) (lf 119311240331416) (lf 119311240331416)) (node (lf 3195173) (lf 828760199111524390) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 8781587019075087368230) (lf 1335431)) (node (lf 1269899) (lf 7822347307946563190800) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 918844280247222336) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 828753600296828940) (lf 6510321749) (lf 6510321749))) (node (node (lf 110510650499205) (lf 3178861) (lf 882806693980307506) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 810734797835190300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 116010825973780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 855785093800116238) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 116553869975580) (lf 113810124955787) (lf 113810124955787)) (node (lf 846771849111306380) (lf 756691605259616286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707800064226900869260) (lf 116010826219570) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 1071947981517602854) (lf 1958119) (lf 1958119))) (node (node (lf 117108257235077) (lf 918844288233209928) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025331) (lf 6715425585324827770924) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 6272640657369000624136) (lf 134704738771093) (lf 134704738771093)) (node (lf 16510730430) (lf 846770199440212004) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 855787294702420010) (lf 2483200005)) (node (lf 105014166282395) (lf 6198817661073102192664) (lf 105014166282395) (lf 105014166282395)) (node (lf 21475369008) (lf 954875277631717452) (lf 21475369008) (lf 21475369008)) (node (lf 12986944728738600517712) (lf 1044912086343614476) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403029131) (lf 3473785) (lf 936856486981271620) (lf 10403029131)) (node (lf 57727112241161) (lf 92365419511836) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 116011228725310) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 87970862727188) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 918841536971112478) (lf 44533509398541) (lf 44533509398541)) (node (lf 2886000655) (lf 819741997895434270) (lf 2886000655) (lf 2886000655)) (node (lf 131405532717199) (lf 116011631607876) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 107762877497392) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691175943) (lf 684626312492679184) (lf 3691175943) (lf 3691175943)) (node (lf 6936804533563976614036) (lf 7527172396562072010796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 974919) (lf 1044909887320358920) (lf 974919) (lf 974919)) (node (lf 3244301) (lf 855785095276511268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 1071954575231434800) (lf 2617319431)) (node (lf 10805772432) (lf 7527046284777389129752) (lf 10805772432) (lf 10805772432)) (node (lf 125908377215173) (lf 950367282642059272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 9002947933666353479692) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 79171279937552) (lf 1071964476071067716) (lf 42334217805837)) (node (lf 828755251310133384) (lf 918834384642424860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893197963) (lf 1062965521542905892) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 101165002260500) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114909770817673) (lf 94562496806956) (lf 114909770817673) (lf 114909770817673)) (node (lf 26941055115281) (lf 7822347315643144585246) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 846753704886501384) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416484532) (lf 129754721419372) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1261056275853262856) (lf 7822131135164449013776) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015777091751) (lf 918833285130879028) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 8560226073697495678984) (lf 6510288981) (lf 6510288981)) (node (lf 3391773) (lf 6567806593440074252326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 134153036005424) (lf 40133852274697)) (node (lf 95119098552453) (lf 900803493190172696) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 950340894765252622) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1071944681774759950) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046280383705464964) (lf 92369915805724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 927853678659469340) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 116010826154026) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 9003074038853966594068) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46730922074131) (lf 927848737836482614) (lf 46730922074131) (lf 46730922074131)) (node (lf 133602810945683) (lf 810740298346299432) (lf 133602810945683) (lf 133602810945683)) (node (lf 696403) (lf 101165808287752) (lf 696403) (lf 696403)) (node (lf 206716105818216) (lf 936856485370658884) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 119309428007049) (lf 7822230214356251344912) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717040758936) (lf 98964368785460) (lf 101717040758936) (lf 101717040758936)) (node (lf 778267) (lf 747685508469276684) (lf 778267) (lf 778267)) (node (lf 3326245) (lf 855785095410728998) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 1098979475289178150) (lf 90117)) (node (lf 7969822190145161576584) (lf 7822239221555506102288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685041835) (lf 100062001102902) (lf 12685041835) (lf 12685041835)) (node (lf 614427) (lf 936836692819181580) (lf 614427) (lf 614427))) (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 936856480001851440) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 83571205734424) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 950357387439915022) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 846767998940528654) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080514063) (lf 107214597963804) (lf 2080514063) (lf 2080514063)) (node (lf 59926403915789) (lf 113256140750876) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1044951123436044330) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 101166076919844) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801155093) (lf 107214598307894) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 819747497601056808) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 1062937482117349384) (lf 1990867) (lf 1990867)) (node (lf 8389615731) (lf 1071984265401319528) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1335443) (lf 3359031) (lf 101166478655530) (lf 1335443)) (node (lf 1279072873654468620) (lf 756688302966538264) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4362592287) (lf 927853678659469376) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 6567806579146423091212) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261177481) (lf 3162479) (lf 9002947954557074407474) (lf 110512261177481)) (node (lf 819747502366670982) (lf 927828389891653660) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 110514274869385) (lf 1062965520469164052) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 882808890587643918) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394321764486) (lf 10939531292) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288686631) (lf 7822194193255813709854) (lf 3288686631) (lf 3288686631)) (node (lf 61028331806735) (lf 1062965522482430002) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958121) (lf 855777398426681386) (lf 1958121) (lf 1958121))) (node (node (lf 954862087250813074) (lf 112163273048140) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573477) (lf 819749694476828716) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 7674593206973476683784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 103365099257892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 1071960076816597034) (lf 11074084997)) (node (lf 105014032031887) (lf 7526983234382605828120) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 116556554829908) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 882806691430170636) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3391869) (lf 1062963873617641552) (lf 13624270987)) (node (lf 10920940892388331929608) (lf 94566321848348) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8560262138234951729288) (lf 950350791846445092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 936836693356052500) (lf 7047258185) (lf 7047258185))) (node (node (lf 10035389090457605750792) (lf 86867861594142) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449600039) (lf 900806791725056030) (lf 7449600039) (lf 7449600039)) (node (lf 1071971074416623758) (lf 134154580099188) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 134151156957232) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 79169132396560) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 927836089560449068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777863) (lf 1098979473275912200) (lf 1777863) (lf 1777863)) (node (lf 3522833) (lf 1098979475154960420) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 114361557975088) (lf 13355786375)) (node (lf 1351843) (lf 6715425574329711493144) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 950340894631034892) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 747685508603494414) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136196747268) (lf 774708756306296856) (lf 1062977068025610344) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 109955995140124) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 116010826121254) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 846774596413046804) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233928) (lf 107213927219244) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 63225610002451) (lf 86869740879902) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858317001) (lf 846754804398145544) (lf 114912858317001) (lf 114912858317001)) (node (lf 974963) (lf 114361827065936) (lf 974963) (lf 974963))) (node (node (lf 101715631349911) (lf 7527028265980833103888) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 900818887963639860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 639588116121894924) (lf 6510288921) (lf 6510288921)) (node (lf 3359007) (lf 101166210220070) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1044938478783889446) (lf 1106053)) (node (lf 1946378251) (lf 918813493921579024) (lf 1946378251) (lf 1946378251)) (node (lf 12819194011) (lf 918834385984782390) (lf 12819194011) (lf 12819194011)) (node (lf 1810635) (lf 6272631652368769122316) (lf 1810635) (lf 1810635))) (node (node (lf 92918464454791) (lf 3342691) (lf 1098992666072973360) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 7822347312344609701912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 1071972719321268238) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 101164599607310) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080497671) (lf 13086752796) (lf 2080497671) (lf 2080497671)) (node (lf 130303739125925) (lf 8322285596) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 12348710960) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 1098968479770247204) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 116559171977280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 927833887450071080) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 738665108900970504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711436586065756252) (lf 828753601907441700) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1098971775351783466) (lf 872488965)) (node (lf 10551960965571011592206) (lf 83567178907672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564831) (lf 954876376337989696) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 8707628891700623392780) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 114361827262544) (lf 7379454313395251101828)) (node (lf 1035927981061849222) (lf 774711497837576220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 116009886548010) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1071960074937548814) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 810737553727979550) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228259879) (lf 810734798640676894) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929465358) (lf 116011631575108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906709713) (lf 1062942981286101034) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237015) (lf 116561319559252) (lf 1237015) (lf 1237015)) (node (lf 134702859493557) (lf 819749698503360556) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 7010528434717234380808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 1071946878650023972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 8781695107665167712298) (lf 13221601413)) (node (lf 855771900802154638) (lf 711652312329994264) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55531042054213) (lf 950349690455752712) (lf 55531042054213) (lf 55531042054213)) (node (lf 876611) (lf 1098979473544347660) (lf 876611) (lf 876611))) (node (node (lf 1155085) (lf 3539325) (lf 1099005864776204392) (lf 1155085)) (node (lf 101716168335497) (lf 918833285130780700) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 116010826104868) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 846766899831537684) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059469) (lf 92369916002344) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328850567259275278) (lf 86867861569566) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 53331750412365) (lf 1062965524495695952) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 936846589766008882) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282159239) (lf 954842291477118992) (lf 12282159239) (lf 12282159239)) (node (lf 11437260579116744491030) (lf 7379517383576880857140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 1044938476770623496) (lf 2023635) (lf 2023635)) (node (lf 3293461) (lf 1044938478649671716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 134152767569968) (lf 11208417415)) (node (lf 1351717) (lf 7600869289869380583448) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 950357387305697292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 101165808336910) (lf 1597603) (lf 1597603))) (node (node (lf 112711552835723) (lf 927848735823216664) (lf 7674728344649111994430) (lf 112711552835723)) (node (lf 15772000427) (lf 6442975260) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 950373881725190182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 882806691967041556) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 107214463828020) (lf 10403094675) (lf 10403094675)) (node (lf 11289920812058490978322) (lf 7600833269868454576168) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027448465) (lf 6567707497755597504520) (lf 14027448465) (lf 14027448465)) (node (lf 2023667) (lf 134153036365940) (lf 2023667) (lf 2023667))) (node (node (lf 119307817394325) (lf 774698305040252944) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653868811560468630) (lf 918833286473154612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 8781289767206029213708) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 1044926379994775590) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 7674728331454972461094) (lf 1597573)) (node (lf 10671579275) (lf 79173159223312) (lf 10671579275) (lf 10671579275)) (node (lf 104466222497946) (lf 954863183003811894) (lf 104466222497946) (lf 104466222497946)) (node (lf 1663131) (lf 7231862344203410636812) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111943) (lf 3228009) (lf 1099009158747635760) (lf 110512261111943)) (node (lf 3691323431) (lf 83571205996568) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 950350790772703252) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 828760197500911630) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 113254932439068) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884133) (lf 756691603112132638) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 12617244720) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318350) (lf 103365234393126) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 117108257235091) (lf 13087014976) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447603) (lf 7822338313941447966760) (lf 103916265447603) (lf 103916265447603)) (node (lf 134705007239381) (lf 7674584199774221926408) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023663) (lf 8781397866791225835556) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1044936280029069354) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 954846689523630104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 21475369022) (lf 116556554731584) (lf 21475369022) (lf 21475369022)) (node (lf 778319) (lf 103363488645132) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3408249) (lf 134153036562548) (lf 1006739467)) (node (lf 57727112241189) (lf 900812289282998300) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 14161477792) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 9003083042754686468110) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 89620801388574) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449600049) (lf 7822230222052832739358) (lf 7449600049) (lf 7449600049)) (node (lf 114912858267791) (lf 130856045183086) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 12349341744) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 5829855753602429288464) (lf 3691192343) (lf 3691192343)) (node (lf 134702859460773) (lf 954857684640202796) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 855758700152225800) (lf 680007) (lf 680007)) (node (lf 3326217) (lf 7674647265562168016932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 103366038798384) (lf 7231862348606289805445)) (node (lf 10805821592) (lf 756688306724732952) (lf 10805821592) (lf 10805821592)) (node (lf 117111747322053) (lf 116010825875464) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1044938477039058956) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 878288798419763216) (lf 936856487249707076) (lf 42333143965709)) (node (lf 128105521160357) (lf 98964368424988) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 936838888017231908) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 828753600833699860) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520417976457) (lf 878301994438541356) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362477609) (lf 900806793335734302) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412305) (lf 720652915320127496) (lf 53331750412305) (lf 53331750412305)) (node (lf 134705544077493) (lf 107764488863812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573011789929414664) (lf 6641539514444890226704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 819754094670823476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 7231979435594699227144) (lf 2023575) (lf 2023575)) (node (lf 3424537) (lf 8560226089090658467876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 127555966140464) (lf 40133852209159)) (node (lf 88255274414891845003001860) (lf 7822239225953552613400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 950373879980359692) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 936836692953399310) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 107212585271320) (lf 8781587035567761784900) (lf 112711552835717)) (node (lf 26941055131661) (lf 954873077803057180) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 1098994318696153126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 1098979474081218580) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 100066497396790) (lf 1220629) (lf 1220629)) (node (lf 133602945179827) (lf 810740296198815784) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399313) (lf 747685508200841224) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 1062953976402378814) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349897) (lf 810727102059282448) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973658265) (lf 927840487606960180) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 7231790286609372577804) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 8560090982201348735014) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3309875) (lf 9003056034351061729318) (lf 1597575)) (node (lf 15944730714125) (lf 954842292282884112) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685050028) (lf 927851479636181056) (lf 12685050028) (lf 12685050028)) (node (lf 6510321741) (lf 846767998806310924) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001325701) (lf 3195245) (lf 1044936280565940274) (lf 92919001325701)) (node (lf 100616656707719) (lf 819741997224149020) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527523827993837576) (lf 116011094409236) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9003074085041038983332) (lf 936849887092932622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124955783) (lf 116559171977244) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062952877763674276) (lf 756691607138664478) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 116011094655026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 93469226172458) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136316053) (lf 927851487487967304) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995749) (lf 810742495222071340) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206597) (lf 747672308155727880) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162371) (lf 8707628904894762926116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 882808892466692138) (lf 4630683653)) (node (lf 88521357582479) (lf 6346391613663047041048) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 954875279510765644) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1062926485121531916) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3506553) (lf 1044942878038360132) (lf 11476770955)) (node (lf 26940786647049) (lf 92367298560028) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906121) (lf 116011631378500) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 801728704534691860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 927848736225869854) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449436199) (lf 7600878300367170224158) (lf 7449436199) (lf 7449436199)) (node (lf 131405532684431) (lf 116012436914256) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 114359947362352) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 711647907975233552) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 581655) (lf 9002812823478508863496) (lf 581655) (lf 581655)) (node (lf 3293453) (lf 936849888569327652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 1098976173398310960) (lf 4764852231)) (node (lf 303139) (lf 7600833261072361553944) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 1044951121154342920) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 8781695091172493295628) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 79171280199696) (lf 1044949475376562256) (lf 80999653353768227677749252)) (node (lf 1044936279962468516) (lf 927841584031383580) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 1071972720797663268) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 103364025516052) (lf 1925227) (lf 1925227))) (node (node (lf 720655664502898824) (lf 107213926957100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416605713) (lf 927828391100006430) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 720654014831771656) (lf 53331750363153) (lf 53331750363153)) (node (lf 1103514964915290292) (lf 130854233047150) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261056275853246472) (lf 711647912404434960) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101717107859607) (lf 927840484519837748) (lf 101717107859607) (lf 101717107859607)) (node (lf 729173) (lf 8781587002582412951560) (lf 729173) (lf 729173)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 882809985133166640) (lf 40134926016521)) (node (lf 125905692598437) (lf 918817891968090136) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 116009215311886) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1098966279539032078) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891648401546) (lf 94568939094044) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964941) (lf 954875276826345500) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 116011094589482) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824868412175078228012) (lf 747687708834709540) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 29139004465171) (lf 954870335600754742) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 810740300225347624) (lf 12282388627) (lf 12282388627)) (node (lf 942163) (lf 103364831543304) (lf 942163) (lf 942163)) (node (lf 206716105818200) (lf 1062957274937262148) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 6789122479188201341064) (lf 810727104206766096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716906541208) (lf 900819985864589366) (lf 101716906541208) (lf 101716906541208)) (node (lf 680011) (lf 765699906978791436) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 882806693175001126) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3260715) (lf 855787294433984550) (lf 90119)) (node (lf 7969822190145161560200) (lf 819734303461523472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685041819) (lf 100063880151094) (lf 12685041819) (lf 12685041819)) (node (lf 1007643) (lf 1044923083876270092) (lf 1007643) (lf 1007643))) (node (node (lf 79791760605869320014209030) (lf 3195235) (lf 1044942872669356080) (lf 79791760605869320014209030)) (node (lf 125905692565637) (lf 7822320290746845429784) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 116010825924622) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 8707610878401625505806) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 43432789811215) (lf 4295254044) (lf 43432789811215) (lf 43432789811215)) (node (lf 11068262641749675245580) (lf 113258019799068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 1062965521945559082) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 103365100175396) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465157) (lf 107214598537270) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 819747499480105000) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 1071944681372106760) (lf 1728659) (lf 1728659)) (node (lf 8389615723) (lf 1099008062188847212) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1597587) (lf 3424567) (lf 103365501911082) (lf 1597587)) (node (lf 10478164980977407000588) (lf 774702701744455704) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 954875276826345536) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 828755799320117260) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261243017) (lf 3211631) (lf 8781695112063214223410) (lf 110512261243017)) (node (lf 1035927981128999074) (lf 954849988058529820) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035271) (lf 1071972719723921428) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 936852086116188174) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394254614662) (lf 13087014940) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228259883) (lf 774706003769131038) (lf 4228259883) (lf 4228259883)) (node (lf 61028197556295) (lf 1071972721737187378) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040927441) (lf 882798996190953514) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822230218758660702340) (lf 954876383787122766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 7600878308063751618604) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 8560036922513145774088) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293443) (lf 855774093315014692) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 8560145027595900534826) (lf 13221568645)) (node (lf 720663361889681550) (lf 7600770210677578252312) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1663171) (lf 116009886015530) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 936849886958714892) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3416479) (lf 1071971072872398928) (lf 11476885643)) (node (lf 101716168335525) (lf 819754091852234780) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 950352990869733412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258153) (lf 1098966279941685268) (lf 7047258153) (lf 7047258153))) (node (node (lf 10035389090457605734408) (lf 107212987695134) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449403407) (lf 918821190502973470) (lf 7449403407) (lf 7449403407)) (node (lf 1071970524325265550) (lf 950373883738456132) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 101167016443954) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159251) (lf 900799095143366672) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 954857687324721196) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 855787292420718600) (lf 2023641) (lf 2023641)) (node (lf 3358995) (lf 855787294299766820) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 127555697705008) (lf 10134610055)) (node (lf 1368227) (lf 810731500105793560) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 116009215295500) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 765699907113009166) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136398098436) (lf 878301993096364056) (lf 1071984267280367720) (lf 81000834017453136398098436)) (node (lf 3020251147) (lf 112155286831132) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 116011094556710) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7674647256766074994708) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155217544) (lf 94568939749420) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11289650596080848748562) (lf 6641602578033813061672) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14027448525) (lf 7010402333927667777544) (lf 14027448525) (lf 14027448525)) (node (lf 974951) (lf 127555966599272) (lf 974951) (lf 974951))) (node (node (lf 101715094462601) (lf 756683908678221840) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 900818889842688052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729161) (lf 828740406157099020) (lf 729161) (lf 729161)) (node (lf 3408159) (lf 103365233475622) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 1062952877293404198) (lf 1138821)) (node (lf 2080595987) (lf 927820693310537744) (lf 2080595987) (lf 2080595987)) (node (lf 12013887643) (lf 7822347328837284118582) (lf 12013887643) (lf 12013887643)) (node (lf 1810587) (lf 738667307924226060) (lf 1810587) (lf 1810587))) (node (node (lf 110510650499207) (lf 3506533) (lf 1062977062656868400) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 927825094444171288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 1098994317085540366) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 103363622862862) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301854223) (lf 109962102112284) (lf 5301854223) (lf 5301854223)) (node (lf 103915460059277) (lf 6346436652957855711262) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 14161477680) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 765703206855852070) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 116553870237760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387172460461703204) (lf 954855485616947240) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762089264516544363790356) (lf 6567779555349635563528) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1711436586065690716) (lf 846768000416923684) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 828760199379959850) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 900803493189877784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 113256140750912) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9002776796880513089548) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793297612932) (lf 3309941) (lf 127555966795880) (lf 7379454317793297612932)) (node (lf 1384489) (lf 810740295393411100) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 14161281072) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8560145012202737745934) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 878300893987373086) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288653839) (lf 7379508364282998194206) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644900102929432590) (lf 116012436881488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941713) (lf 1071950180540858410) (lf 1941713) (lf 1941713))) (node (node (lf 1677910035) (lf 10939760736) (lf 1677910035) (lf 1677910035)) (node (lf 101716973625493) (lf 900814488306450476) (lf 101716973625493) (lf 101716973625493)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (node (lf 3211529) (lf 1098968476816900132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 9003056036550084984874) (lf 11074183301)) (node (lf 855771350710796430) (lf 6715371531134182948888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 950350789967396872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 855787292689154060) (lf 942147) (lf 942147))) (node (node (lf 24740957888523) (lf 3383707) (lf 1099008063799459948) (lf 24740957888523)) (node (lf 128105521160359) (lf 927840484519739420) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 116011094540324) (lf 5167996939) (lf 5167996939)) (node (lf 15638257833) (lf 7231862348601457147924) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520417992841) (lf 107213658521640) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288703017) (lf 86869740617758) (lf 3288703017) (lf 3288703017)) (node (lf 44535523155985) (lf 1099005866588143720) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329169461) (lf 1098976176351641650) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 79171279880208) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 7527091336166825705524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1062952875280138248) (lf 1728663) (lf 1728663)) (node (lf 3326229) (lf 1062952877159186468) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 104466221613104) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 7822230218754297856024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 116010825908236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 103364831592462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 954852741401444376) (lf 8560172060188781084734) (lf 95117487743109)) (node (lf 1053936882281627786) (lf 8322023452) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 1044951123167608870) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 936849887495585812) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 927848737702264884) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 774711501327269928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14027432137) (lf 828743704423596040) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 882809991307231294) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 774698307187736592) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974313) (lf 918833288352202804) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564368537) (lf 6051198665889813790732) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 1062940778772693030) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 8560172046994641551398) (lf 1138823)) (node (lf 1302683) (lf 7527172381168909221904) (lf 1302683) (lf 1302683)) (node (lf 103366039781530) (lf 954863184882860086) (lf 103366039781530) (lf 103366039781530)) (node (lf 120960373571738) (lf 8707601870102859120652) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 84122371432581) (lf 3309929) (lf 103366442500146) (lf 84122371432581)) (node (lf 3691307015) (lf 756691601501437980) (lf 3691307015) (lf 3691307015)) (node (lf 57729796874249) (lf 950352989795991572) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 8781451897892126474254) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 113254932701212) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739076749) (lf 7600815249972386922526) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 116011227922480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958123) (lf 855775199403425830) (lf 1958123) (lf 1958123))) (node (node (lf 117110136283283) (lf 10939760704) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 954855486422417448) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 8560027915313891016712) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023615) (lf 765702099828031524) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 1062950678538584106) (lf 2483134469)) (node (lf 88521357615255) (lf 83569326391320) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926223028272) (lf 8322285632) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 855760899175481356) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3424633) (lf 1044939579503476798) (lf 2885787659)) (node (lf 26940786663433) (lf 918826688060915740) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 12617777235) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 738678309751390228) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 107212987432990) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449485327) (lf 810734800788160542) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967695) (lf 134154580066420) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 12617777200) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563219) (lf 6641512492847125954576) (lf 2080563219) (lf 2080563219)) (node (lf 134702859460757) (lf 94564442964012) (lf 134702859460757) (lf 134702859460757)) (node (lf 679959) (lf 882780298319101960) (lf 679959) (lf 679959)) (node (lf 3178765) (lf 8707664933691781955620) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3457359) (lf 855781789896425520) (lf 1105927)) (node (lf 10805821584) (lf 6715389545532692463640) (lf 10805821584) (lf 10805821584)) (node (lf 125907840344261) (lf 116011094310920) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1062952875548573708) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 878301992559493136) (lf 1044942878306795588) (lf 42334217707533)) (node (lf 128104447385737) (lf 100059853537308) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 950373881590972452) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 828755799856988180) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697043081) (lf 94562295316515) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288670225) (lf 7822338308443889827870) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395977) (lf 630578717843881992) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615636) (lf 114361558630480) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1261056275853262868) (lf 6715326490739862650896) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717107957927) (lf 819754096549871668) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004269683425430) (lf 7674701293364533772296) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3490073) (lf 9002947946860493013028) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 129754989428784) (lf 13745036271621)) (node (lf 88255274414894044026257412) (lf 819738701508034584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 1062965519932293132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1044923084010487822) (lf 7047258181) (lf 7047258181))) (node (node (lf 774698310208405636) (lf 89620801110044) (lf 9003056057440805912656) (lf 774698310208405636)) (node (lf 59926672416811) (lf 109957605818396) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 116009885630506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1098981673104474132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944596496403) (lf 107214598045750) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 7527082322370501181480) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 765699906710355976) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852597337) (lf 1071961175657136190) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307817394313) (lf 7379508356586416799760) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717040857256) (lf 954862083492184116) (lf 101717040857256) (lf 101717040857256)) (node (lf 1007709) (lf 9002677717688710758412) (lf 1007709) (lf 1007709)) (node (lf 3260709) (lf 8781451911086266007590) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3326259) (lf 8781713119864653971494) (lf 1204363)) (node (lf 1279038238836817932) (lf 954842294161932304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 954873077803057216) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 8560036924712169029644) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370117) (lf 3244397) (lf 1062950679075455026) (lf 110511187370117)) (node (lf 127005875314855) (lf 86865713807388) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 950367283447365652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1044936278150021134) (lf 1892455) (lf 1892455))) (node (node (lf 711647915559436422) (lf 116553870237724) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1062944631225090188) (lf 6641602572536254922782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 950367285460631602) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 801734202898137130) (lf 1958095) (lf 1958095))) (node (node (lf 117110136283269) (lf 109964249792584) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995733) (lf 7822230229749414133804) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 828753600028393480) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 8781415881189735350308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 936852087995236394) (lf 4630814725)) (node (lf 105014166282391) (lf 6641539518842936737816) (lf 105014166282391) (lf 105014166282391)) (node (lf 581699) (lf 112158508318796) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1071933684510490636) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 3539321) (lf 1062957276547874884) (lf 13624254603)) (node (lf 57727649128485) (lf 819749693805658140) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 114359947386960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 101165808386068) (lf 1908841) (lf 1908841))) (node (node (lf 10035244958226898321416) (lf 954870333990141982) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228210703) (lf 7822239229252087496734) (lf 4228210703) (lf 4228210703)) (node (lf 1071971074416656582) (lf 127557510332520) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1108019665060905138) (lf 127554087092272) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671562903) (lf 756683904920027152) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 900814491796176940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 974871) (lf 103366442156040) (lf 974871) (lf 974871)) (node (lf 3326221) (lf 1044936279626416164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 12617973808) (lf 9597689991)) (node (lf 319523) (lf 7822194189957278826520) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 1062965519663857672) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 720657313769357326) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 89620398440472) (lf 1062963873886077008) (lf 81000833945388945089052676)) (node (lf 1044928033423917192) (lf 954863182198259740) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8634004080183119200394) (lf 1098994318561935396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 855765297221992468) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674566190327676371080) (lf 927848737165393964) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737416572945) (lf 927828392979054622) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 6272532570977943535624) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1103514964915290292) (lf 134152767930484) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 6641584550441164013584) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 954862082686713908) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 9003056017858387312648) (lf 5973385241) (lf 5973385241)) (node (lf 3473693) (lf 846770199574429734) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 1044939574134423600) (lf 40134926082057)) (node (lf 99517145063557) (lf 927825091357048856) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 950349690858405902) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 828752500919402510) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 98966985670684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055082509) (lf 112156629106716) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 950363986388828202) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944442740780) (lf 765702107344224292) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 15944596496389) (lf 100062001020963) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308953267) (lf 819747495453573160) (lf 16308953267) (lf 16308953267)) (node (lf 679955) (lf 855771899257929736) (lf 679955) (lf 679955)) (node (lf 1693418338862825560) (lf 1044949473497514064) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7969714099905612644488) (lf 810727106085814288) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819341491) (lf 918834384642506806) (lf 12819341491) (lf 12819341491)) (node (lf 1007699) (lf 87970325856268) (lf 1007699) (lf 1007699)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 882808892198256678) (lf 155655)) (node (lf 1269787) (lf 819734305340571664) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 900819987475267638) (lf 12819259563) (lf 12819259563)) (node (lf 104576584825608356753915930) (lf 1062937482385784844) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79791760605869320014209028) (lf 3260771) (lf 1044949469739221040) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 7822338305145354944536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 116011094360078) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 846770197963816974) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301739535) (lf 10939269148) (lf 5301739535) (lf 5301739535)) (node (lf 103915460059301) (lf 116554675683356) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 1071972721200316458) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 855774099891798052) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 113262784528448) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 900812289283194920) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1098966279136378888) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 6272640672762163413028) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 1044928579018031146) (lf 7158066364012550996100)) (node (lf 1279072873654419468) (lf 810731499300290584) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819292319) (lf 112156629106752) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 846770197829599244) (lf 8389369933) (lf 8389369933))) (node (node (lf 6198790635083801870468) (lf 3244399) (lf 9003074055346641010738) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 86867861291036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 1098994317488193556) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1044938477173276686) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 10939760668) (lf 1187857) (lf 1187857)) (node (lf 3288686607) (lf 774706005648179230) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929465414) (lf 1098994319501459506) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958097) (lf 936842191719497770) (lf 1958097) (lf 1958097))) (node (node (lf 954862087049461892) (lf 113262784675918) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447589) (lf 7822239236948668891180) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 765686706665242632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 1044925280483147812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 8560172049193664806954) (lf 10000375941)) (node (lf 855771900802187414) (lf 7822131139562495524888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 950337595827666952) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1044936278015803404) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3441021) (lf 1098992670636671056) (lf 13624500363)) (node (lf 92919941079177) (lf 98960341893148) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 116009482977316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 738671705970737172) (lf 7047028777) (lf 7047028777))) (node (node (lf 79724190736521) (lf 107212987924510) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449600015) (lf 927828389891932190) (lf 7449600015) (lf 7449600015)) (node (lf 1712209) (lf 1062965523690389572) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 103366039699506) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546503) (lf 918813493921284112) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 94566322274348) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 882808890184990728) (lf 1777815) (lf 1777815)) (node (lf 3178773) (lf 882808892064038948) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 129754720993328) (lf 11208351879)) (node (lf 1400995) (lf 7379508360984463310872) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 950352989259120652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 87970460073998) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 89620398735384) (lf 1071986466303623276) (lf 95117487743115)) (node (lf 10994736873683535806474) (lf 113254932676636) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162573) (lf 950363986120392742) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8707664924895688933396) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 107213927448620) (lf 3422724115) (lf 3422724115)) (node (lf 11289920813158069854242) (lf 6715389554328785485864) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 14027448521) (lf 7674485120582419595272) (lf 14027448521) (lf 14027448521)) (node (lf 974903) (lf 129754989854828) (lf 974903) (lf 974903))) (node (node (lf 88520954912905) (lf 756683910557270032) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 7600977391653600460852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 846754804666581004) (lf 5973286937) (lf 5973286937)) (node (lf 3440927) (lf 855775192826642470) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1071960076548161574) (lf 1204357)) (node (lf 2080595979) (lf 954842291477413904) (lf 2080595979) (lf 2080595979)) (node (lf 104466222563498) (lf 927841585239539766) (lf 104466222563498) (lf 104466222563498)) (node (lf 1728715) (lf 828752500785184780) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325703) (lf 3178857) (lf 1099005860212703280) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 954846690329395224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 116009215361044) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 936826793187737614) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 109964249595932) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884139) (lf 6641584558137745408030) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 12617146416) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 91270202916902) (lf 7449960527) (lf 7449960527))) (node (node (lf 83418980840616371656237060) (lf 116561319460928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1387172460461703188) (lf 92365419708456) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632852) (lf 828752500516749320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14020088513050675347548) (lf 7674593222366639472676) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 8560090984400371990570) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 918817891967795224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 113258019799104) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832795852) (lf 801717702841729036) (lf 14832795852) (lf 14832795852))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 129754990051436) (lf 7379454317793767399558)) (node (lf 26940786663461) (lf 819747494782369820) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 116010423418930) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 9002947934765865107470) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 819744752982736926) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449485351) (lf 7527082316872943042590) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644899552838074382) (lf 127557510299752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1908945) (lf 1098971778305130538) (lf 1908945) (lf 1908945))) (node (node (lf 2080579607) (lf 13087244384) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 918828887084367916) (lf 134702591025317) (lf 134702591025317)) (node (lf 974937) (lf 101164196954120) (lf 974937) (lf 974937)) (node (lf 3227913) (lf 828760198977306660) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 9003083058147849257002) (lf 13221666949)) (node (lf 88521357598865) (lf 756688304577249304) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115941660810297348) (lf 950352988990685192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 882808890453426188) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 89619861569552) (lf 1062953978281427006) (lf 42333143932939)) (node (lf 128104447402121) (lf 954862082686615580) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 950363985986175012) (lf 5302214667) (lf 5302214667)) (node (lf 128108608430249) (lf 7674584206371291693076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697059465) (lf 954855485616971816) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477613) (lf 7600959365160463040542) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 1099008065611399276) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676543674628493180980) (lf 12617973920) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13745439023113) (lf 79173158928400) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 7600878312461798129716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 1071960074534895624) (lf 2023623) (lf 2023623)) (node (lf 3375385) (lf 1071960076413943844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 107764756545584) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 810731502253277208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172895966150788) (lf 116011094343692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 855771899660582926) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 954870333587488792) (lf 8560226103384309628990) (lf 112709673787525)) (node (lf 1417261) (lf 918844280247222300) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 1062965521677123622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986469458493610) (lf 1062950677062189076) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013723795) (lf 98966986031156) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 774711503206318120) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 9002677715489687502856) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023655) (lf 936853186835775550) (lf 2023655) (lf 2023655))) (node (node (lf 119307280490633) (lf 774698309066784784) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107974297) (lf 7822347327737772490804) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564270233) (lf 828743704692031500) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 1098969576328527910) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 8560226090190170095654) (lf 1204359)) (node (lf 1269907) (lf 918813495263854608) (lf 1269907) (lf 1269907)) (node (lf 104465551409306) (lf 100063880413238) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810525) (lf 747674507178983436) (lf 1810525) (lf 1810525))) (node (node (lf 92918464454789) (lf 3342697) (lf 855785096216035378) (lf 92918464454789)) (node (lf 6912663591) (lf 774706000279355420) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485877828) (lf 950357387842568212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 103366442205198) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 113262784528412) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884109) (lf 7822176178857304195102) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 116012436029488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 936839992696242214) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190661) (lf 13087244352) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 92367299018792) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 9002749773083725561864) (lf 119311307415701) (lf 119311307415701)) (node (lf 1958079) (lf 828755800930730020) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1098979475557613610) (lf 4630618117)) (node (lf 88521357615247) (lf 83571205439512) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028272) (lf 109959485063240) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 936825693676109836) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3449251) (lf 1098982775032021054) (lf 9597722763)) (node (lf 57727649128487) (lf 927833887449874460) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013001) (lf 14161510560) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 765699907515662356) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228210727) (lf 810734802667208734) (lf 4228210727) (lf 4228210727)) (node (lf 113813078204559) (lf 116011228954686) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 104464342564912) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 6715299469142098378768) (lf 3691241495) (lf 3691241495)) (node (lf 134702322458773) (lf 94566322012204) (lf 134702322458773) (lf 134702322458773)) (node (lf 778311) (lf 936823494652854280) (lf 778311) (lf 778311)) (node (lf 3195149) (lf 103366442385444) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 1044932977064558640) (lf 1006706695)) (node (lf 88521290481808) (lf 774702703086764056) (lf 88521290481808) (lf 88521290481808)) (node (lf 112713432342661) (lf 950363984107126792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1071960074803331084) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 107212047908880) (lf 1062957276816310340) (lf 42333143932933)) (node (lf 128105521160329) (lf 900819985864507420) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 1044951123033391140) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 801722100888240148) (lf 15638012073) (lf 15638012073))) (node (node (lf 114909770817677) (lf 94568939257900) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362477585) (lf 918821191845249054) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 828739306377019400) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615604) (lf 127555698163816) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573011789929414664) (lf 711647910256951312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669491) (lf 900818886352961588) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 8560145008904202862600) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 9003074047650059616292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 130854501072944) (lf 22541666230281)) (node (lf 99517413531813) (lf 819738703387082776) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 1098994316951322636) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 1062937482520002574) (lf 7047258149) (lf 7047258149))) (node (node (lf 918813498284261508) (lf 107212987154460) (lf 9003083092232709718120) (lf 918813498284261508)) (node (lf 24741897609229) (lf 109959484866588) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 950357389318963242) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590572) (lf 9002947938064399990804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29138736029715) (lf 918841538581725238) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308936883) (lf 7822230227550390878248) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 87970057420808) (lf 1728595) (lf 1728595)) (node (lf 1693418338862825560) (lf 1098982773421408318) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119309428072601) (lf 7600869285471334072336) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717040857240) (lf 954862085371232308) (lf 101717040857240) (lf 101717040857240)) (node (lf 761883) (lf 738678309214519308) (lf 761883) (lf 761883)) (node (lf 3309861) (lf 103366442401830) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 9003083055948826001446) (lf 1335435)) (node (lf 10478164980977407000588) (lf 79173159485456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 109957605818432) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 8781397853597086302220) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001391241) (lf 3309933) (lf 1098979476094484530) (lf 92919001391241)) (node (lf 127004935774343) (lf 900806791724777500) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485861384) (lf 950373880517230612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1098979473678565390) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 116561319460892) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1062952877763674252) (lf 6715389548831227346974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 950373882530496562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 101166479573034) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 927853686511222860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460787) (lf 810742497369554988) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206549) (lf 846767998537875464) (lf 134705007206549) (lf 134705007206549)) (node (lf 3252619) (lf 801730896981262372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 1044938479052324906) (lf 9463472261)) (node (lf 105014166282383) (lf 6715326495137909162008) (lf 105014166282383) (lf 105014166282383)) (node (lf 614467) (lf 954876379022393422) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 828760197366693900) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10403045515) (lf 3187075) (lf 1098986073566904388) (lf 10403045515)) (node (lf 57727112224777) (lf 94562295316508) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 129756533358700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274569) (lf 103364831641620) (lf 7047274569) (lf 7047274569))) (node (node (lf 10035389073414974177288) (lf 86867861331998) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449436175) (lf 819742000042917918) (lf 7449436175) (lf 7449436175)) (node (lf 936862535504150670) (lf 129756533588076) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 129753110380592) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 810727101253779472) (lf 10268893319) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 7822338316140471222316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038938879508502) (lf 936849886690279432) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3375377) (lf 1062950678135930916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 104465953177648) (lf 10134560903)) (node (lf 352291) (lf 774702705234247704) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 1071972718918615048) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 828743704826249230) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 107212584484888) (lf 1071971073140834384) (lf 81000834017446539126980612)) (node (lf 1044936279962468488) (lf 100062001020956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 950352991003951142) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1098959680723877908) (lf 7315742795) (lf 7315742795))) (node (node (lf 936828446616682632) (lf 94564442800163) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11215908654132547092496) (lf 954849988864278558) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12396644407632502259728) (lf 639585917098639368) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 134705476960436) (lf 104466222415934) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 101715094462613) (lf 6715371526736136437776) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 98962489475124) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 720654015100207116) (lf 6510288969) (lf 6510288969)) (node (lf 3490077) (lf 9002776811174164250662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 1062953972912341040) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 954846689523925016) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 950350790370050062) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 846766899428884494) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401540) (lf 107214463729692) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926672416805) (lf 112158508154908) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 950367284923760682) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 90170691289124) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004497941) (lf 100066497658934) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 7600878305864728363048) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 936836692550746120) (lf 1745107) (lf 1745107)) (node (lf 206716105719896) (lf 1098992669026058320) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 7969822190145161576596) (lf 819734301314039824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819341483) (lf 927841584031465526) (lf 12819341483) (lf 12819341483)) (node (lf 679963) (lf 101165808320524) (lf 679963) (lf 679963)) (node (lf 3457321) (lf 1044936279760633894) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p38476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21fc419926b884610ca899c0a1226549a689788b2a4cf02540448026a3a318c42f0861d23a1208e4668822a4cb22cc3bd4863919a218c2df52638ed61dbc3365261a3d210da41ac837106921564558854a4bf06043a291d2a4bb034c880860304452d9e5b68b6716d22aac92dc6312492496643e887f1066495e20f8432a4ab06040ea52538412494631a85e10c3e18ec43a88cd0fc6440e2129102a49f1d1c3bd524d8e3a11dc925c4d10a7949262f0861f0c7545168a28412a48f10ac88652458336169a921c5830c29490605e8026a47f15ac2a1523d8b72127291dc17f044148e63468288a46f084401352358bbe156c31c52338c3e47828fcc82b1066233443f87e310fa47e41165231a2e20932917d1e1035e220411687ed906e1fb2916c8b7104948ae30f85e323c248a60ea922790f2489645b87d2a44746ec1165221918a230c3c6521f905620cc466887f0fc621f411685f70c7547ce38e853ca3cf47cc3f1473d8b061cf23f5c7eb23ce10d290ec33f20ed486e2158798a433045c29f52178afe18b42d352158afe169a2d1c4530b45484e7a08f1b06763c3a908c833239208ba907c0cb04454836080920b84464826065815aa40f15fc2d1520590fe21f2901c2212403470c3e851ff838e02c623d85d4815f02bc00580b0a3fb0d5c21751fb8c6a040c11851f98b6218ea8fbc36f0822103c10c8daa8fb715e43ed51f58e2a1c6433651f3919a21d28f8c87f0fbe08828f7c213021e09128e9c5dd0af2474a8f6d10523d710cc8f4c87d23cf21fc41951e586de0f928ecc18723b1478e21381c9221947862f1863aa3bf11dc26251dda24e1e2a8edc8c51185217e463858f116e217a8ecc62523af15e42ec858f23ab44c488251d38b1e075442e88c50fa11f6e2c7885f116e1f6c11051d18f1618ec893d1271185473e0e081fea39b0dbc20d51cb8c0a1e2a8e4c87f0fd5471e20e822ca38b44a411051c3918a1f628e0c77b237f21f443f88baa37b108488791bb88661f8c466882aa37307043b883e4a36f1f8c46687d6a36b06f48864271807a09c28d9c62d08a616928d8c5e903b11fee05d8daa8f5702043fd88bf0f551ade35c86b70ba9376e13286b91bb5468e13283f507ba175435c91a2a35f011c07e51ad91761f5643f87d4a35720543f751938752464a8c1c6950b421d7a89fc68b227e1b62407c80f0fe103fe357918281f703ec00680fe8a3f1ad4375851f055546a634a8756a34f04748d2c0650ba9468e03682a6a343030417646478c8e1be28cfc43b09d211428cec615017a13f407e519b84d20e6439c8380907f21cc41f5199a2de1fba8cbc4ff0a2618528cac4790989368e1598da2a32707a41fd519182da463e023819ea31b143c30a518b88f6009a8c4c0b501c5461e21d8589089d45862f585d4a2731c043364ddb80da0aa26d6c04f2271359e6b38dad1b6e45846b38dad1b6e0ca43cb8dda912722bc44951858432085c013518380ce0aaa3dbc8c10f6d1e6e3cd8008a303019c176865b055545fe10b8410a2fb22bc44e446f88821444237517b887619fc2c48450a2f3098c02683b1051d22b628684fb0c29205645f88148e9f1d3c0c687a71159226636e869f0dee193c44c88bf110545de220846ea2eb01b42ea517384c601241888286a2e3019c153480f9182203a450c6fd0f531ea4450516f917e1fea3fec26300a21a6414646fb8cf210ec01b84e908a21d3437d479f8f3e1ff28b6c64f0f52222a6b3cd671baa0ffc6e45165888601a429d86b30901359e6db826306660cc46ed8d670dd603048b282eca2d71b9430a51698cda009c150866d004e1dcc8b3c1cb07d145961838dc8a2c71ce43ab5161864a37528afc00b001a0a9c32d82ec90331b9c176436582ce0d923d1c7a31031457622080510d3211aa8adc44100a21a6423647cb83161e9e3d387ca900322fc400451f802a0bb228cc51f0c1614628acc4d50a35455e2f784c4a2ab08fc1285153913e1eee43987baa2a31ee48a7c8af1079453644c86f8a297098c02886990515452644e87f3915e1fca8a3c67d007209d23dac7b51072038c0c38450a28b03046d5c6eb05d9369e37c8801117e22626d0c7bf024723343f14121824200540914d999b4236646d3832b1b5536868a28da1064a366a8a2c337064636ca8a1c0c70c29450639c8d658d121d526aed1411aba36ac1938d649abb0cc41928d5ca28336cc6af833d1b4d365e06186149b2b10dc45a88b7105d211e45c88ab108d35be15b82af1b2935a66b48d6f070a365a6b4c389070e35a289fc4af0942175289ed111049a44ee1098026898f11e423d82aa8983131c2e184c0a27311042d0869508dd44de3748614a26b17bc10051338bde080a898c877225f231442e512d84260322895c61f043e18e4894c7d9224f231443b5125899613b2891c4d90a89448636b84c4a23f0fcc0cd8200a23b11dc26885630a7d446e23b8542a233134428a51179b62367c1958dc4a22b18d42f481af0462444e0ec82058fc623343e741fb840a171c0fd511183860844126510f8c6a0824883510d842a091a885c5cf0b8a029426151098bd21dea883c4212205441631885d90c3218ea881c1b70459440630d855909d943fe30d86310ab218de2f18636817b02e405e8614a1fb05b41c050fb84b609c287cc04701ed) (ReplayFast.packedGroup 6 0x231443b8bb5043718c4919419da4d21df206bc5d7176a4afc12c82531292175c52b8bb70c6248cc43e887f117621e445b87d30c762eb42b98877118a21743ec8bb30afe212443a88cd10de17a44aa895712b2256c8fb842b042a1b0436292f70ef61cfc3a38741173606542d385a90c16111c8a59219176246cc318862b0996152c27684eb01ae1e1c379864f111620a43fc827519a63b3c10d8606832b18c40b98195033a48ac0d5824d2627043c0898026a5ef10ac5db85d714ae18c49198877118a21743ec8bb30afe252443e887f117621e445b87d30c762eb44ab87610b7a1d9c8ff921b24562e8c38c817f03920a9c5cd836f07d546ce8d98baea57f2edc2eb8a570c6248cc43b88c510ba1f645d9894910fa21fc45d8879116e1f4c31d8bad0bd247dc989922b03b205cc95f80770ae627aa95fc57f1292295c31d8bad23662ebc2f492bf0ef61cfc3a38b9b25ee169a989c1ab035e491c59052f78afe255c4ad860b257a2ec42a58f5507f21dc4214836f0f321cf494091f5075211642d452bf8d7a17a44a485bd03b201c416082bf0982452c77f51f78c6248cc43b88c510ba1f645d9857f10fa21fc45d8879116e1f4c31d8bad0bd2255c4ad877f25de1e043b085bd17461cfc3a3922b08522e6c0b9879906de16a438a87190e7a116433647d98bd218ac8fb463b8bd201f436392f68baf25243ec85d70bda17bc5da8bb3175a1b1c5db86310c5618ec43b887d118a21fc42e88bb25de2e8c95f924517351f8e46687e322054c2631592dea60f06f492347d98fb22ed2961c6310c751f663ec8948a4bb49145d147d9976e178431586310c7621dc46288490fb221d446687e3260e2ecc2bf930925861cfc3a38b9b0336491490b85a917462ebc223931324ba27aa989c24f26232c84987c20922054b0e5db85e10c5618c431d887d10fe22ec43a88cd0fc64c1c5d9857f12ae1dec3c085bd0ece4b0c3638ba3175a491423b841b17362ec48a28b0d16421814086822aa6132edc2f0862b0c6218ec43e887f117621dc462884910ea23343f19307176615fc984877b0efe1cfc3a386bd0d8e2e6c5d6819b242e16a45d78447261627ac965855901a6159c986d12517614c2e2b980a103fa174426253098b7a1d9c5d1924523c6106c5908209045a3cd4198822aa60f1784318862b0e8a18ec43b887d118a21fc42e88bb257e2e6c922930597464c0e3b3877aa60323143ec8226a35b17a403e86c703b246b43bf52ff87de066c94252fd8c6a06bc116523984c648e297dc1732429211645b8844a5f3489c0e848378fa622dc41784328fc320dc3f052f7a5ce076240bc8af102d4bd68df877ea5974b2c4f552f38b0a1752978c2112275486623b856924314bbe3b3877ea5db032c27852eb81de009a2c6c5790b19296e0868a5aa5d31d2c8e9527b8c6a49ea973c5bd0efd4b968e1882c904b1f9c45b8825252d4b8e239849ca57f189495f47db8c4a1f6a970c26307754b7e0c387daa58b0eec96283bc8f4b002443987a4a48b10a492252dd8c3e0824917c635245d4b6e20782191b57099c6d552d98d0e19b296bc1af03a9471e31a91c6a5ab0864969c4d50c294b46050857302c5471e3b085bd238e0f92967c0cb02bd4b3603b81d8a5972ebc07d80d30ab2380a926c5470aa615645d8924d175d4b2643b92c7918a1f641115273a4e607f2962c04d05154b0e3b087670baa07045d152c18196087a881c63522054afe2bc81870e96163a95ec47723e54aee25f92b98ba207f23e1c8370f85213e466884e903300fc07a41db84ce20620e8c1db0b62074295bc29325420f4c95ac82310554ace30285f504414ac6912882ea557154c30f863109964aac3df87c1119a22ac427887b0a5216b431c52af8b6216bc1e952ad8af2176c0c3874b0c4a163a2d1c57f0b454aae069854d02814aa62bf91b2a54f1b1c2f2807b08e6154424e52a591024a8e41a8438a5430d4c217c41f085d4a7e31891eb24914a7622a8518a48b0dbc92252618c6249828a2c771228a486a94dc41f05263f9a92ac5dd24a94a66318924910fa21fc419835308714a5e14983d2a237159c88d5261a4c2492294ac353086d4a4e0d983d105720762948c1af251f108c911c635244549161f791b8918715fc92243e387c6230a908c63506ae040c9088434a40318ac0bf923b240207528a2c429042a45145b3528d82fe1d1c945c5e9251549f62f4862b0af206043a2858f246349a43bd51f78af2060493e4b6d8ea21d4c3364b69833a06540134b6783922d9610a824c961b1d1c8e84aab89a218524a4cb670ee22d945b68b690c622524555924910fa21fc419841b08520dbc3cc87190866108c58681c9042a48c41f54b6f8c2614725b5c32b1d052d965b38771251a1e643868b6d16d2178431889491556187c924887510ee21f446688c510fe213c4618833117647dc5b2843308722dbc3a3871d0ef61e2c5b585b90c020cc429751c18bc244143a591c0a51b10a45b3528b83aa46b43bd5289830e18943a587da87c7231445943e187c2174c1f147df8fbe21fc46452878e8e1e2a942c1c1250717b40ff52818c1a104293fc57924fb1d142c7527b8fd608b293cc3a907f549de1ab8438a4eb18c49369248a4e705cc11052718bda485a937c0d3044548260809208a3cb10a48f2526d90fa)) (q (ReplayFast.packedGroup 6 0x60455f46c3976a1b0c45a8a57263a0742361c8b5032a475c09382ad1eaa35fc16b82d101463df47848f3b175a1b0c01c880fa1f6203c1af4f17899614a245ac195176a3c5c9928b2100e2295c2f18abf249221d443c884f244a07540b281630b76032c0808117116a2ec4996c6030a514c9652b85e3035e4c940ea4f17a6622ecc0388a57176a178c0ca91d702e6073c7aa9335164232f45da8631176e187431c8875109e4cb479d8163175a040408b8bb108e6218c296876706660cbc5d18f6f07b23c5a99ac19514ae073c0388bb5157e492410488750246058c999c10104554cc65da819514ae2afc0c0861914ae178c8eb8f550c7221dc43c912f244a163c0ea874b03662e6c88fc3ed1745358630c87450c7244c42c74d57838605c20cad11f032a055c0ac8151157e049c8eb82ad14ae25644aa8bb50c3e492431b8879036606b40d89225174607440bf817d17360fb46d78d571ac202cc3d2881306bd447e52b8253032a054499881b3223d4cc652b8abf176e2ed49248879244a21c443b884910ea187c3188253032a05442f481d502fa05d488f932f909e17a44ac89550ece4c6c3bf87430e8215cc5d680730916124c35f88630ad615c42fd8bb1175e13b42758527019e1b74995c7a510d54c568d58368a2cf122c43147638d1611aa388d22510e217a497392548e1f053404b913c832b065455f8bb70c56295c2f491d712ae256c5da8253249218dc43c81ab0b7a06cc438877b17461d1c5cd83ed1b7e05340458097085a44f2342c29b22cd133e98a8776832b2edc55f8a57176a492443b91c3032a2e6c58686051151065652b8abf176a094c5db932b1766475c4ab895b099e073c0d98ba307da085421381951dd9133e8eb8abf176e18ac0388a5726562ecc5da924910ea21e41c19225240a18c412985e9055a07540b9817d02ea4cb45d68073099e052488f80cb249221e44388877238621d4318862b0bd21d9c3bf848b10c617fc11144cf909e25644aa815f0202045c5d884730a5a1c3c3888529099217ec26584cf10c62ebc3d287630c5a145c28d87f710d6111c378826d0e861b0c342532d90ee212443a884f0bd61b5c98692a9098a13045d88baf08e2111c265852909da0404967532b8fb244bc43b924917691f1e3cd87c6a6531d1498d530ba6160762993c0510d320a3a992ca57263b17a4985d22526154c562dc8496a61721e431f52df8bd218fa95ec4cb0a4d492630f931ca46b481c915c04f08d5487e268853ea3f309fc13e9176a3af035c55f519f88ee12f28c0c041008a16928afc1cb228f018c2ea512b8e7e05cc2d4511f96ce2e8a6b7c1c5004d1ed621d87b4919b18cc98a487d8bda21f2462c62525bd2306318922a917f18c490f48b78c6247e245ac631225522be2f7930a915718648eb48a98c5648ea451c5672579226e318923484e31a0c13848978c624922446c2672301222633d919e8a3f099c28f4887856a35ba1b2c26106c92216133915e9107096c8a3487f8bda447a117c635045d18fe318863e86db09841b6436984c20da21b3c26106cd0dae130836a85cf097c173444d88761132227c43b089d114621d845084df096c137427584b609d2294c6330a51163e2bc858e8b1715e42c5463d8c6218f2119c635046508ae31a822a846318d4118452f8c6614ba296c6330a59149e31985268a5718cc295427384b609ca136c25b04d91f1643f87c48f3b22bc3ce47af915e1eba434c8c110d120ee460883a8fe323043f848739182226a425c8ab10951f0645587c08fff22ac3ff4843916e210a438c8b71169219e462886690932314424481f918a207a405c8c51015181e466860682d323340b4480d919a2032414c829112d2106414884088eb21cc23a485b90e6216a3d8c8730f611f2645487c890db22fc436479b917e1e6a437c8bf11451a1644686848c9f221c327486d9106193a435c8890c9d21a6442864e8c0f21bc303486790e2181a2dfc8690b7d219643685be9087219c2df47c590d616fa3d0c8650b7d11d6421847482d31f140b440098f4200223cec79d00114c8e352829984ba0a62990c6890ead4c7e0db822d8c6a08b298ec5e30c7318c431c45a38bd618b42d1531b8ece4422883c635220d45ee01d917a81ff099407f51a184ce46828b8c26522e11fee13387fa898f0994263428f84c60a3a146c2630519119e220846688db110423641718b0a05c2144c26305110a2e131828a850f098c14342a984ca0aa2155c26505550a9e13282a6854b099415242a384ca0a8a2d5c57f0b5516962bf85a48b5315fc2d444dd888a1372234c44108d111ae220846a8903110c24042ed84ce0bb26c9cd671b250e061348380a1fb09a487e4b67884e2d9a98cc76b0e794c5e0dd81fca62b08ac3018528a61b11dc2b484c4a613132c27552f7836618de2f1863103b2489c31b52e989a2146a95fc5470ada159c9868baea467056405751f78ade12fa8f0c1b307a546ce0c192e8a2fb1aac36c4cd388ee1752445c38b1f6d21f60ff82030326499a42fc42703920f9242ec447109b1bc428c45a78e9a169a41ec6f90fa745f441e46c58e9a4c222ebc8c910fe21322d3c5790c561e2c0c3885e81af2edc31589490bae295c06b85a7176617ac5da8bad0d8318c48f0887d10f221fc45b88bb0fa618ea2d3c7d910ba) (q (ReplayFast.packedGroup 6 0x4b0c43a88770246470c4ab895b03fd35e69c38bb1a2524b0a5d7d1d7176e126403a80d7176a02945cd81fb0336106c7a74b9b8c3a01d41f98b9b0bc21d1c98288bb1747481496149eb816e03d224cc0d7176a01d45db861d26222eb42ef92c310ea21dc09191c3157e255c24c895b82e6066c5cd92b31619255e6bc807489332edc8eb9311175a2ed42ef861d258621e44388ba3157e22043e1884500ea035c2f6820100e2027c04d808f13d609542ad821512ae040409f80d309322eba4abc95712b64dd224ccbb50bbe01d406b85ed0afe18b42d28447093211cc5558bb0974701d41f98ba30e8e2e6a988d1d7176a187403a80d70bda1b5c05285e1258621dc43c91c310e22afc988887f17361d1c5869305256605cc10053918b9e1312982c07507e24c129c7c4770a794e3604781bf03f94e2e43b9335a386476c99a53898c0213c2267c871108a133a9c3c20904414e162658606a70717142e981fca7031a6c9bfc04b08d14df62e981fea6f7184c28d532f88e64af292ec09f05c1482630c85d90aaa1124904514da65e163a88cc46d0d22146a5d9c0670555256636392ee92ab041c294444b8aca446206bcbb501ae2eb45d9910510f221c443b91db225e18642ec895912aa2edc3a29343267e112c55f92ad173649743bb86bf22994dd6215913ca29b47443c887830f0a21b48a646df8dbe181a5d1c0750f021dec363876712920fc45d1521f8202487a92ec0750ece49729b7d1e70c714cc604f81faa6030df439e52cb8f3208e430a52bf8b86174410041cf835608aa06bcbb5176618642ec8075157e035c95f81cf02e64cc45d792cb0a8e15cc31c89eb01f621dc069912f255a2e6c1f98dfea5972afc45a92ca839f1b5c03a80a50bde18642ec81fb03fa0fcc2e88b9b098a4ab42a381cea57f2afc06b86d700ea02945da8bb30c32176498892bf02e607a49988baf26de27ac06985590c724c0443b536f8dae15cc26082e1009e4d1634c9176a6631b5c03a80a50c3217642b684c1088e4cc295fc075014a4afc89a53118bde17440de84c50ae6095295fc07507e60fc45cd8ba30ece47028a0c3b922820f0a43dc85510f549360de8202a49316ec2944e098a964af26bcc1c1037a4c445d14b2184fa009a52bc6030455065603082da80eb295c5da85e3157e06544f5924d249221e49128075175a01e490c8ba310ea048c52b819513d62afc9a291e3164101d65da8a57157e06544f5924d249222043e1887710924dd430f934523ae0ab424186d71af22ebc96580fb01a6159c95f8e05176219d43938e090d3e1b24448883b089e041c03a813e9af3295c55f8bb5249221e4438937517664d142f585a30e7e4aa40b98d79263606bc9b78ba296432c849bcc1af04124d9a92ac1b324a94dde2168246a6eb2afc52b8181176a178c5db924d1ac14dce918858ea6e3012c235524d832a27ac2ad924d17594dbe8f18b20a6db211424c536b8ee210b43cc53698b721dea9b3c10304554d9642587dca6c701740545361802e067a9afc8550fd102c603280b0a6bb142c07c535b83aa4d662de877aa6af011401f8518a6ab011c07a5353a55a1d2c91853518eda0dcc39e534f89ae1c5c29e534d8df221cc4484487890e1dda3d0c579098a130423884470f4244bc2c5534b803a067a98ec1c526394d260608daaa68f1f9c42988cca68b065412c52fb8e7e4bea29cd1370a7213729a1c449267d4cde26a8516a43306cc0ec4d6f88e614a2434c86911212db62698614916b028c36b816502c613040258205816e03f20e9c1cb1add06560ca854723ae2ed40e98baf0aaa152c5d68bb101461b5c98684c10bd608140b2804b22ee1a4438e8730840b06545da81d3175e15545d6854723ae028c36b84c10a962ec41299219022e13640af804b01f9074e5da81950a8e295c45a8bad0a9e2ec499b8abf040a01c430f84d10bc6255c4ad81d3258605cc0c0817f10ea2ecc5cd8123268614fc2a085c308fa1c5c5b69216a687040408b8b21268306bc104822a840b187c2f181630202045c59081af04094cde0ca8bb5116a2eb42a78bb109a2151c1298117266d22d68eb8bb5032a151c52b80a30dae13042238453176618642f1910510ee44bc45a858ca67f18643a29105267b44c42c5533b8c3e0816961820910ea048c11541d38bc64cdc0808117164206bc10481d3040a08aa99bc71d0a814cc62c6932fa25e21dc96152df85220b7291bc1010a5548262c681cfa25e21dc31c4195832a295c5da92df10ea213c0e781ab0b7606cc0d78ba3164210b43b8824b0202045c5d886c3a6621e620e7c1cf14ae2ed436192dea23f48241154d7994ae1b0e2f19228839f1b0c0ca91d714ae255c4ad81cf00e2022c04b814f246e2ed42f1930a839f06548eb8a57157e05fc5cd932f039e06cc88f8d78a65f295c55f817f173605d40be8195265e35e452b86c3157e05f40ba817f17364cbc2b89336a65f2ed430f8a570d864b7c43c922510e221dc42488750bc618c48eb83ed03b22e8c9978bb6a673070c01353378d8606548eb85730e5e2eb47ab82e1092645747a95237835606bc59091ef246e091299ad2b30f154cc6386852ca64b0324013531d86e205c2934c69508d54996934858a8ebf11cc29647598ebe19543ac4f7d8bba1d14311858f23a644bc2de9264916b) (ReplayFast.packedGroup 6 0x53c634682d529c7010c14542cf859e538aa77c09f04a553b63fb87b100fd53ae04094e98f621fda5dcc4e91771539e35782a887bf0f7c1ec83bea9cb1cd40b38368a9c71abc03082a8a9c31cd40b3931504e9537e35a82a4a9bb0e5420854db80ce0a8aa6cc4e729af1b7437c54d580c20a9aa69c0610545534603094cf8d5e0a9aa66c2a7003619b2a65c10d045d532603094c78d6a0a9aa62c0590531530e24a86c8a983049c09054bf80ba0492a0cc6770d3e506413754bd8d3e1b22a5dc0b7024952e609380f68d5b168435654b787de080a10fc2090c3e087aa5ac5e10c7d52ce35a9170a9630304a57c06702490f367e190cb057a41aa1e5c3cd0b7a0f2aa56c2bd057e36baa55c02f21f552a633e94a3294f452437c54a58d3e19dca0c94a3806a43ea323c4ad22b919063208646a94321043d9549f88e6153c294549d8e720e02a2ac03f028e515238dc71b08fa14f2a4dc4b30d16011423654998bbe153c31c549782d602fc0135495866a0d147f454938bbe18fa44cc671113152462b58730a91f29e42d18a7aa91b019ca24548b88324c423bec7670d8e1df2a44c5ed012a06640fe54879c663e8c1819074a8d3011434584b308d5366e184804901f9362e008801f01e936266c582bd056e0b046c44d8b9b160afc1598d9a9b1751a46c55485801e03daa41cfcb1ca60bf48395481808202b2a3fc0190036498a5d9c69317660a2aa3ed06d1f8a0bfc867547b808651e6349828a9be700e401e80351be551de3e18880a8eb034c0a254739f92394417e9070a8e3012414352c7a58e1f92a37d36f045551b61c48ed2981b1c74606546b811e009aa34c2b91f1147c61498f109043187c10493870fc71f8c3eb438f871e47c4410509f817a44ec07a4ee1a13e3b841c58faea513176c94454678d260a22a32c047034d2ece008801324c5089e35a8bb2843b08742fb8226a8c7178496154618a56517e2f98638a8bb1b5c9e2545b8c3618e2a2cc11b0232009aa2bc04b28ab02dc07b54538bc6156c03c863f28a3489c90c544f912a1b22434c8690d915136132826305b9512e02680510b494bd697a8638a8930aac3b786b50f31511e04b82dd00920592a22c8290d91510e22993eaa883109497dc02d25fa08c42ff8209041e083402b8843031a10f43e352a990e2489497d528b8bd6168c954873f02e64a2aa1fc25d04c20f42039c6bf00e550f62f593c4a877187431c54398fd221543f38635020a11cc42185fb0a5150de2f481d4a5f717a498d92fb03a94a2e3b3928aa86b1a3c3ab5431a40e50c490a54338eae1a542d25431809e067a890c573224150be2b9915ca85b002c07b542b8d6e0aaaa14c4d9004d509e2a185410ba2184c12654258bd64aa2372c6e509b9508e091882304620cb41e954218bd61312a0fc6bd0efd50766bb84931e714c4e1968f18a277011c02585a48497501c9898249a80e092c12481c722754f6e04b808b004d4f2602493da8de702dc08f44eda7d62f92275c5e3258501ce2aa861d0bc618c431b81d5005a122c039849310c617ec2be84ed09d61bcc43587a72791506e0518162a8331b2441487f8a82f08249d69104a82b0854124541382464c3aa08c56f098146fe98d91bf0435503e0d793bea81b11fc08a853ea5bf1af496f540b8cc21d6a9f5c0a327d550267a38ebf070a3c12a03c2110386091a455c74d1155453630c914ca80b475c226540385220f4aa00c57302c9355e1088d5687c71dec1f18790a7ff06bc9d953fd8d9202049fdc7b111294fe62b988b4a7ef084430a53f5836623029f9c03f01ed4fc62a593ef899614aa9a9c5db26a54ce60e393388f8b1f143bf52318e8a48c42c54e7b825e39ea3dcc7f30f714fb637a878ca7d71b5c2b984c0a7d31d1c3a28bf4a7c74f8c9f593e920494fae17882fd1c4d4fa617b8e32a7c73e8c9f18f98a7cf0bc417f9040a7cb0be483a53e385e638429f0c697051d4f7e006801d034912d62f084b48d5b013c8bb44b58bb617a454744a5896a12942ea46ab8d5a1aac2ea53cfa79e3daa9edc69327b54f7635e82dca7b70c5414752298c324dca87fd22921fd4f660d981d4a7af1d2c3109372a7ab1d2c4fe53d38ef646fc31c53d18bd221c4912877f0b7a07529bac5e926e94f3e7a383871e094f36175866ca797176c3a2862326e54a2e0d9928aa793063406787a4a78f377c6ad81351ccd4f1623b856709892ec62f08bb0a78710840db88bf08654dd630e874726ea4b0a9e0c17f03a947ee38e924aa26306dc8fd41a9a2624ab20d1c1a9001e068a9dfc18111814ef643d852ca7771d143bd53b98d5e0aaa9dbc7450f154ed62b8815ea76705fc46053b1809203d29d7c0c1004d2236060888c9efb06047be53ad8fc621d29d5d12904354ea639c875aa74f15942a053a5888a18529d1c6970ea94e86994939fa37e44129cec07b028547ee21291faa7371bb406382eca7331a4c9cbc049051d1b5636786d50cd94e5634793938dc619b29bad1bf26354c461b78410a60b45442264a57820a295c2955249820a08aa8ebc8410ff12ede348846a976b08241164baf890217525d6c19d0b152e6e438877e957f0fcc10147c58f8a22ea4adc7d70246213c4abd24904551266081822e81af19743ab4075893201d406b85ed176a2edc30e91d7175e2eb42ef8abf1736)))) (q (q (ReplayFast.packedGroup 6 0x8249485203a40650dab0acbd3237a2b42462c209118949ae41a926a9f0b58047c256138a963dbab08c7670842572e0db95ca9e2f152c78b4f858e8a4cfc7bf84e31f0a583e3b884292c1b1c7c3cc53c38bc24f0ab05c71d2bfd18862248620ac1309dc19046218bb618842c55607917a20d42195605837e56a2af6d5ed0c2957c6052945ca7d357c49f48bf8ac070c2407c56018e4e57fe3b884290f3157f63488466abf707041f88200abf31e643fd8412abef070405283f1226957d61f89330abe7189c9f655f187064fa43a58c42975b176c5d652ed86360c6437892ecabdf36543bd55eda286104c376c6ed09b957ae2a69124abd321c49ac4497888e125aaf3c70d0f3157962eb84f2abc706bc3f555e184ee0fe28c5c4432315577e21195dd869e10daaedc7b70f59576641784369b4336840a055d782020502aeac6d70e61016e02d820d041e00243e48188aba706dc91155d1835e17a431a8433244620ac416882f0c0a048c8ed93b725f54886313922083af075c3f352218dea10cc911882d0c0a4882ae7c76f0f31573621087cf244a048c411882f2b9708c41e9832d086d1fae1ab87eaab93189c9eb55c7909e14baae2c0a3098955fe38e957eab8719a43ab55c18e0a1a5c18e40d78ca2035aadfc6570cce1d5aadec6b505bd56ee35b82a881ff0b6407f82e0a6e7176c9b955b98a8a1c9c29f55b7816e56d602e811ca8030284a00534580a24d12ad9c3ad2b63013414655af809a5622ad6c0b7023956ae15182a500d61adaad4c47b22c145a61318267063113d6134837b22d113be27785f309e91d8e2558762872f05b41cb8380ab4f176c93f55a58d260a32ad1c5c50b8e0f92ad0c47b0126130aacfc6530cc21d5aacec1050a51566e02e80a6ab33194c3308754ab2f0b6cab182e0ab2b06bc92455938e72559aaa2d54524cd564623d84c4ab1f1d1cab5558d8a96516aac5d12f24fd5626349828e81f302ec07c558785d2104aac2c5bb0a5d560e08e805d2789560634b828caaff15ac2a0557d824644c2abdc68f0ea955e63b38871245a4c6c1e7873f06c20ef2abbc16706d555d623b9160887b10f4a274195832a0b82ab9c5e10c361d2c99e49f58aaa15644fa55718e8a1d1c5e8556f85020c820cac195015155b637a80d509e143fe0d990feaad71784961887910e248949ad556980c202aa99ec55508924cf431c55678d2e1d5a8a1d1430825559637a8788aac7018415555618d8e127aaafc75706fa1042a05c653281555763a5858eaab717a40ec877f00e21af416f5559a5ae489c27553d78866488c416860523b64a1a8d9d3d70b7a46caaabc00b001a04723f5c10308461fac1185389886e4ad41e741d784ee06cc3b38871245a075c98d83cf02e61cfc1b083c08beb17d49c451b38c4246caaaac5e90efd554eaa987470e8a2f72aa9cbe10e9630caaa8c4430b021752aa6d54d0a962bc2aa7c0e701da009a98bc5ed03264c5a8fcd1f905c155362a48555160549962ed9264a11b1cbc396908caa970dd4aa355498ca6196c36c5547837605c29bec5c526f901be0df806eaa8b09a413283e6aa8741bc83c85891db54ae62e192b8aa83131425f868b22ed54fe02e803f0155246e48d891f004d193e4818901004d021e0cd8930810b1e8c3274001810a000404354b7838252da3bcc7790b5e1e02932d2650f0154f60e0809f07e2080a498c3f3266124be4978931004d54ee3b8876b070154e6313844924614f5e2f4818327ad506e2b9941a83af06cc3b385e910e24894916921903ae0f4c35e807105220b7416f827707ed533613294cca8330af4a0c54a9860652a2937c62924dd4f060d993c0a687177c9a15211884648429f2c42929154e1e17893e4a67f176499f531188524c4290cc5e925dd15f62f4921888eb187c9c341698afa05a221ec43d08e9168634a85a09b3702ec6cd537783924dda138c25b04e1222601b8888aa6f0ddc98c525f8c56497aa9ac5db0b4d54b60c3952caa671fac11754298a86150423f942885370dbc13e829aa2c315fc8b045278a9e11cc29345398c2a030c29c51e58ee24792a8cc5d10b8e1b5c39384c480c7018c25184808d8b54641e145a78d8a18142d35531842a0912a97c24f037a080c8f79266aa5b18642ec8d78aa57132ca4f55298ae2145a7d3c56f2a393e4622086670cae17b42d2920703361d5a6d2c10100e2056a6c4c5732a39221e6c48fa7110e3e4415d8da48817102c30a5527aa4a40d417f9022aa4b0bc417c9066aa47060c77955218b02110c75dc7711d75547e8378ea3064e40ea4cdd51f0a9615544cd551f933e153c4cc551d8882110c05085ef097d546e2b58feb888a110c8f94fa79b1236e47d382b11fd53aee0e085d49d6b07241f443e19d760e1c75a429b87c20a6c8c28410a33f106413b83ba8223044426c853e8f1f470c8ed92b30f1d1e462b3919e8b43168423647898f1217d43c84d618bc235828f3c63d23ce08baa8cc3b90e721d52237c04b0d2211baa8bc557183d5456281915caa272e343a28b90aa23002c0068124aa1f0e84208550d84d2099c20a550b8dde19b2a84d1ab06d5541e03080a6aa0b0d3c4a45503802203f2a3cc04928f15406329828aa9ff1a34a7ec049051553ee0a98254a9f31abc15254f78e6a0daaa7ac6af07b20a92a79c6890db1) (ReplayFast.packedGroup 6 0x303a02dd2fb244624840e6866907062b7c02d8b070cd2248491192fb15be1d9c0db92b7010e1fac4e652b795be2ae40db8421256d4bee49092dda48a19a23e5c36502ce1f2a948c5e12c3e220441a88751046048cb08526d8d7e4caa512c357028524865128921041246f4911929114e9488e2f0926c9eef108c96e4921944a19a47bb8a35070606bc2f48adf12421d9c21095cd25ae46c40d792230bee57427bbcf770bc2587c440883510ea208c0918a252c2228a27bbca250cd20e0c2f0961f10f221d4091882325f606bc91281d900e2108c7bb8231020204340b1856b15b54bee2f081af244a076496b86350ece10849d092fa944b2894ad395bf0bd249b6936961eab7f19a421484231e6e3d441a983ed1571569eb0b8a24a87f1d4c5bdc45f0b55296e3a8873c94b315c40b0485d90ba1e22512c6690452580421487710f321c7438f8a5b14b228d45188423267e04347b78f37088e39bc2a5834f024228bc5bd8a2494b3188c2ed8209287e587c99f8877088e470c11180cb0a32296252dc6690452296c51a8a331462108c0868f6f1e6e39bc2a5834f024228bc4fa8a2494b70824a1f85e12c3e21d409184231e6e3d7c117834f0832296a7b9c4c90a4d29662118f6f1e6e3dcc7af834f09ce106452c543f88463cdc7af834f0832297a97dd43f25f5512e33b827480b71d1431185db0af218d43b38421036e4c0c91893cb116210ec01d81231046218c8838231287e016a932c44724c9473e1f791cea8471fac4e5464586d6191413a47cb8f96206a426d1c323b6088c3c480cb109950461f691e4a6db0344111532f8e1a57fa969c0a302c94726033811ca3030fb41534f778fd627027b8d13b01ed014e22d91812276512c0294f6d819605826bed3e505da105a65cc549265d2fde2f0961e97e7188cad34bed8d8e1de25f5c453014250425f2c83506ba10e25e6c5c90c292dee078851893fb114c2f5918b011a12fa4fac5710c5a1c1c078851b02c2059426a84d1297d1bf627b86148cd31bf43348bcd17aa1d9c21081b717f2178445f843713ea2fdc882942310e927d637e8669179a2f545fc84210bc206dc45f843713ea2fb4114862d0fd62dec4fe4bcd93ea1bf43348be517d92dee2b88353069e2dec5e68ba097cb2fe43b884292c021e6438e961908462fcc79b85530a9e0d4c1a789fd17ca2dec5d080a317cf03c40b24bcd8e0e03c428d816502c21354268896f81160492334c6fd084619a4b0a87758bc225ba334c42308521dc43cc87231ee219a43ac8f770eea4fa44b7c43323d2587a334c42908461dc43cc87231ee21c7c79b87190e3a58044fa86fd179a0d4c1a786690e7e1dd4980843310664814b0f896f12e22de45cf91f508be09ec34d46699ee23dbc7bb86691ea22f9c2299425098217ac02081ed097a0fec0cf85d1059605b41f54669ab7e18b465c848d092a3db46be85950d2a11848af80630eae175433481d3230a4b4a5f3cbe30bc2584a5e6cbeb0bc2587c43a88810246208c427883517ce2f343b395ca97cf10a43b887990e1a1c745f3810d045e08c43019584a22b461430a4c3da6da21e237ed35913ea30f437e911508464a7c88e47498ece06dc3a4511da7862b8288acc17237a2c2a3a4c3cf104e48148e4911c8dfb1d2421487712c021e6438e87190e3e1c8c37e911508464a7cb1651158ee210a43cc87230e3a58046208423021a3d447b78f371ee20d4c24a8b97222a0fc454946fd8452108c7a88f6f1e6e3dcc7b8834f06ae0d4c37e889d113e224c42d86c90aba04343528e6f1e2a04840339171024a0b2cb03c0b702c930f69ac8c3d2c521794b03962b182d581e2109607260558b67b7854f160958a661e85e526b258a4b15c4232c2710cc4179613117d58a63b884290f321c746208423021a10cc415882f024621c48d48230987b4d644fa8c3cac4f4c0c45888bb0246481488ed1070bee4b0a61ec423086620ac417812310e246a41188101021a30f42f088be987b30f461b911d1881589630085f3250d587e30e92c2ab9318749e9c5e127a5571e41793d790e21de29acc423258d4a8e95188bca58f1d1c219882f10e246a49eb85f7244546a62d89358979f587c911438f8ee207043cc85d50d6612048af806d25720fac0b98361071d27de2d291a9242927d6ae489f515a2571c4fb86270bc24b0c440883510ea208c091961115892f2e1ab8f3493ef10a43b887990e3a1c9c2118f6f15a2152c56649f5ab92571c3138229041246f496385e1258621d443b8123109e470c11180cb01a627d45e589f108521dc43cc871d024227dc211810d1cdd2f2e2b9962702c250040808a63035e08aa4facbcb13ea58644f84bcbac4e2f2cb148bcf0ad65892b14c10d2a55589eb00962582c20404b11c423045d4b1e1048bd308521dc43cc871d0e3e1c9c5f88423021a3dbc7b9822f09ce4b1aa5dd4010162553a968c79325a2500405894ba92b70414265895b04455726ae384230e8e5724b0f8432ac4308240d785e92401587e41796138b6257a2ae3d5c724ea584ab0ed1650ba9584eae393c315c210a43b887992c021c742119613160948461049210ab8f2c2c10491bd182e10a43b887990e1a1c742118c410866488c265810d105616ecae3561b8412108c1165619885258042118f6e918b176c3a588c4ac2f)) (q (ReplayFast.packedGroup 6 0x18ac3ef544780b601cc482920b180606bc92f8c31041217a49008bdf0ece577c5c7842522061f9c4389225245a1dfc0ec83d30d7a01c4148816502c60b74a2380b704ee03f2ae2c5cf0b8a1b5cae255df8afe016c0398c030ece06bc0e682ad235a0fe460f85eb23e30ab460195ab23e14efe3168614a417241403985e900b6482a9bac07102c91f7e37a86690fbe1e32905c62b041206bcb00877108521e6438e8c2d021a444c11580710fca05948e1920e920b01cc0eac05b15d501ce02d890500e6082410d8875024607547b6d103180936963b887990e3a32c60868c2e920b482c03941d580e608240d7821b10ea048c115810110ee470c30f890880e7016c57685e92c3e21e4912887110ea048c02d8905035e18d40ea81d900e62b549ba93291b4901ce2f4961f10f248940d781d900e2073403988750246016c48589070ae208a421487710f321c7438a816502c603c407480ef0202468409281d30456019c10383eb239a104a4c6c3311e752426b008f6c80e701cc02d8ae5145624249ba8ad52c022632484c61d00b628ac2758879244a21c40d780730bc218d44848ae3277e2b543b393290afa48646588ae900e21af442185eb08e257462b984c4a77f016c5728573131b3d542a584290ee22b9c38e87989213016c30e8a2b09d621d44278ae5268624242aa805b2c0210a43b88f3b0f323dbc199871d19722b9a039c05b131a0e0c1fb80732c424cceae68a7a80e701cc4c6838307f6028c1fb87470c3a178402d8ae5145613ac8d9887510f22ba442788710bd61de43bd86bd0ec216e49868ae70852579c704498d931a01cc02d93bf14f61784b0f8877238621d409182090c3a016cae683f914e2028c0db9333281d57362f0961f10ea213c21487710f321c3438e8a7d2883152c08693eea81f15cc907815ca77f2634905c5e12c3e21e49128877238621d4091861d24154eee39f85a8a417082490795d0931b01cc30e85e100b628ac0d784eb10f221c491281d900e226345748745267e4e843bc844715aa1af4b0084c0931b178402d8a2b035e18742758879244a076443a81232776241431a8587131a2b546d2c767288126362f0922503b201c4563836f1216241c2b9877108521e6452d872323ea262622c84c08c6f1dc421495de80e718742f0805b0c6e482c6d295cd2c3e21d443b8879109221c4912940f2c2606bc36093bf171a30944c4898d07da30043b38073237d584e53d934314fd503e53c940f18395736572956595d24d0c57146378c3a17841c1874707ee18dc104961f10ea21dc43c8123238621c4b0082232352032c7bcc22b0202058231bc7470c3a016c5728a2b15c615540d784eb0c6e21dc43c807123b621c4ab2877900ea124cb0081651efe3de407692689b4b3694905c61d00b62b1c5328bd907ee2f5c10481af0436155443a8637024601c411581012c02058a6d2c5870bc2016c9058da512125734b0f8879244a21d409182092ba258468818a70ab9b1784b0f88772386082430e920eaab3440c5fe49098c3a2b94484890514562b542aa81af09d61d9c43a887710f24f4c4248871244a01ca6d2c61d0bc20fb4aac85550c7221d443b88790246470c4388845244a5734104920f1b49577e8fa87989b4b0824ae88a4f0d8e1dfc2de85b90456369424e55d1841206bc0ec8da50455573655886c11455482e30e85e115c629e410481af043621d443b88790246470c912822b03b20404038920aaab329ec3608b88a797556445d52bb8bde18742f093cb24624f4c0b984470a8e4aeaadfc5790e8e18742f086352b7d572e04f8164ab7f1d9c0db930327a648c4458848510c5551693185d4a6fb0fbc0e081fb26fa5512ad3c555183955669028bf6aa97118428b5113835e444c11555018ade114c28b51f981461b5c8fc93eaa34b01a48d253518ea24d42917c61d245d532e23d8124a7771874aac4073a4321d043a18072a6ff017401352fb8bde15bc26252e58bb64eea96ec5e52a7125662f28958a51f15c40b251bb8bb6467e3a29302a23310d497282229edb3db41114f77842e552a608d1190a2d2f3e17082d9037e4ee2549c09b032e07ea546c50526fd22fe35e877883af075c97e474980820682334c62901b2088a02dc7490cd2016c60b91bd00b62c2a334c74900b619a49228bcf08522a4c1048423035e49ec7a8835307da2e5a3a4ca8d0e92225c43a81230412108c1178101221e3ddc02d926106a604340818b851822281c2b5809f02c51d267bb84230bc2016c3348ae1036e1d24b1388bf06c21cfc21b95df06a62b0c55d83f3233d441e02480bb061254041764f7780b6441c44b88750246443c7bb8a76a20f108c8dd85e100b6441c02d88751102208c41a961115c149ae1a98abaa20f4b0c2fb92fd220e29da546d2dd24d61dc444b88750246082402d8f7708521e6438e842329962a32935c05b1b4319a45e7c42908463cdc7a8835307da2aea490cda1045d016e97d9223124219a402d8209237a2f3c0b9819b1826176c3a287da979f488c97d805b237a08245e78c130bb61d14947877b24d622f2947c5bd251d4ade2b88518979f19a4490922325f6016c8de8209179e4adc5c18087242228125e7c73f08462f3c21952b7924217b491192fb00b646f410492150c16108c90883532a662814080810d2afe) (q (ReplayFast.packedGroup 6 0x4c0422a863683af1d147c241cf810e0e3c039805b145608242b885db0e8a188c540961f02bb4cfc43b84471099021e02d838f1212021c5748209186218742f0961f10ee470c907887910e221d40918571039e30740eb8c01036e25641158b8d0202027c0ae41d79212021c02d8c3115d21784b0f88772386073c60e887910e2075caa98bed08ea482c5c641d7a48a24220e7c877238617bc24b92fe810f0e3c02d86350ae2457c4fa81d70c563e442f28087039e2f7c6018747036e1d9c98188b11166476c3c585fd115f218c238847323f630b20e7c08700b60e3c8af857113ea075c7c885e50c560824b0f81cf10ee0fd48e1809f241e0592043c05b071e457c2b889f503ae3e442f2862d0bda021c0cd921524ca2e3c60188af1eff1d9c7bf52658e7e1794104805b2c3e21d443c812327ae1b1c8818b7c9f2308245fd8c1f0bc24eb4b0f41d7871e15c44fa915f0c5a3e442bf805b03aa241c56a861d0ece2b8c0eb8ac70e8e4f4c2a78ae709a21c7430a957f2496086410b80690ba2522401341d795aa1d9c2f0808703ae3dfc55849f5a84a06640cd89f4a41b1c1c19049f58b462fac4fa86892b853de62688615281a46124fac5ed0c5a15fca1284530142064c25f918b017a1354a80490980e6016c53f805b00e628ac1048a81241a29e42f2961f10ea048cb08838f0ae2016c0398a2b04122a0430e920d14f21794b0f88772386483c43c887123b621d4091862d04523de49328429121211d43c481730de248542d289f50a361a5420d86132abd242610485e500e6016c48486c7149e0584080822b03565042484c2090eee16f4115810112114996540873f092e485a7bcc05b00e62a049068a790bca587c43c887110ea213c2e285c71ef210a49328a65161a18043cc870d0e3a149c53e526586de0f941f687790d8e293a7bcc5c3071e15c402d807314560824540861d241a29e42f2961f10ee470c9078879108a21c443a81230e7e1d1c53292971ef21b1c52783ed1eaa153c8fd8a7c9ef315c4039805b14f2179493284470ae229e4038849b0b763de294bc62d092e16aa932c15d02024b9c115520d871e01cc02d942502e62a0451585e12c3e21dc8e18474a3e34ae493284be9eff22c441188b4890f22c4459886323b617f43c5438f871e016c2438c310bb61d142bc81d50c56309c0398a810c6a3dfc60181b70ece47c42b980a10bde1e8435e8777175a22c4223886308e212fa8f8c7671862176c6139539183d3dfe2ed81d50c56082402d8073150207047bf8c1f014217bc0fe817324fe2184a0087e125813dfe2ed874503aa18ac104805b00e62a04224858b10c244bc3f088b3248a2f7c0c38bed044a2e3c065809f2c020592243c5e1071e016c31a91f11efe48345728bfd184a06dc3b385790e8a4cfcb0f887510f24b444318871090e3062906c5e1241a587c94b92d190ee44bc8e188750246082430e85e1014217bca0792ff020205cc115927f036e300294bc5e12c3e21e4438861d252e1d1499e930317f54a5e2f0961f10ea048c104910318014836574956515aa1d140508f858ece4aea7bfd1f10c3a17841c7805b03823dfc5728c2504121d142d3961f17b221d443b887907de048c897887106de44cc93f91c7183205cc3bb93310d8e2e227bfc1c10c3a178402d92450eb2554cb0f8cc110ee44bc3b88f850ae602842f78f7f03fa334c2a5817324fe30aa7c2d6011f0a569c7bf520b82e657d28f8c5e1071e01cc02d8a7b14fe1d14882887910e257349818a70a23f4c5c01348b5836e109494b48af92b24bbc60f86bd115d073e104807300b61784b0f887510ee21e409191c310e24b440e785ed013e4cc410181730356447c10f449782e611d21c7c497241618ac2bf807300b60e3c96d8a81132626446018bdf0bda06dc3a391f1013e4c5c90693030bca307c2b9941b116a5714a5d520d841222c445981232386483411551f187ea47c45c752db80e6016c2f0961f10ea21dc43c8123238621c496881cf013e4b6c31582090e8e088c8d4911ea5b708248818bc8839f18ac10483f525b6028489981cf281d4b6e96d874726062df45f68bfaa5b72f5c5b9895917914b465388a65104b1d1c981438f892e482c31582090afe01cc02d8229104a2a045ef85ed0e8e1dc421487990e3a4b441c74825904a457e2f681c10afe08a43b885d52c0210a43cc871d0e324b448b2848122be058a412c07300b64cca24bd20b041201cc02d92db092e2a0460180870ece2e3c3c0c1b7084a2094881449780e6482c96d82090bc2587c43a812322061784b0f8879108a21c4039805b14e22ff42f6808703362df497f8bfb0aaa1b1c3c0877f0e7e16e424b85a8a5ff21dc8e18875024618ac10480a1281e07f40e7c101039d4b6e02d92ff14f65734540520b80e6016c0ea8a2b15ca1784b0f887510f2213c43885e103ae2b1c3a3930315aa1dec2dc876108521e64386871d1c122b9a0ebc08725fe066c5588ad525de256435e88af15c501ce02d81d700e630d2482c42926220dbc96d879883af075c2b889050412482c03985e9035e016c60191030c561f943f391c3244a483c9ba81d883af2414104920b00e617a40d781cd00b6309c60192010ece2f7ca2385470ae6307c8d68b8f26ca01d420c842503ad4d9606c86f50fbe19a49b285f48fbf) (ReplayFast.packedGroup 6 0x530aa5dc6830fe220eca5d8272a5cf154c9734861a55a061c43087e10439521e006811e9c23521c708557d842a486c9a48412aa1f0ec4a875571a89252340e3824c918717b446154338bda18b4a199216aacb14f42a0847f02393b366d58015054d384e1d795809be70af4a514ded9be63b346f6803b1c253b3601980371d9955867d08fbd056e3e2a764cec907123f0aa43d561290e0bf472a556186060bfc7194e119f9a3844a434f579e660af47ab555f9f060cd473a555d8d6e2eba9c2c61b0ab218f290fc6330c364e12433c16b033d16ce2bf921e8a4b16cc2928866aa7f1dc43cc553d86f60f54013827905b954e62e88244a977060c22747b58cf613a43da54b7805619c4274946189261132a2fc30b2b11511e03280690baa07c41fb5439884206dca0dc20924f5505e37391a0a487490c1de540f8c3e4b0a9cec1cb07c93db6118822f0b623db27e9c84f02463f4a1aec35d273937663f48dd910aa16b429652e78c3a18f22f9c55325ce21d42f9477d8bca1df2905c217241547c62ec91f0a6031db49805401828e54fa5cdc5e517350a6e131829aa13f15fc84f535b8bd24d6a3dac0370f691e3e315878ea7af1544a1c52298bb648a2267c5e5099d4eb630e889aa747134c37745f3820a154c9d1863f0bee17cc2d6822f26be56729d3c0c12391295e0828553274618f420e88750f32048c427870d14ad2f3638e8bcca74b156ca4953a38aa618f49738874a73f1cbc3948518a6fb1c1c9bac56d0a354d9618f95a5063138461808e10a6670ff41f44b7ba7c22dec14744f586fa13d2998c10d293d37a66f481351d1d4cb62c2858307014a762b7929ca573043495c52fd8f9e4894091887925f94c2e43d8528a5ff04345c552fd89d617dc97e52e7909e048c0828231045e16ec99652db8bc6587a5e6c4d10aca2f3492546198bc21862968c3ed23f1457e1f9915ea4ff1b4493f52c18092580a95dc5e125ad4ae62118230a52f108c94a527f8d9619b2939c4d5019149a62c093a4a2671c74899526583ce0b7a921d3a3077149062a98c1aa43f160c3ad520b86f6551a8fdc0912269186630c955ca24f449c3c64bd5aae230543a58bd4a3e318642c551cf89a2159428d51c786b60d744a4515f814a44d2899c4d1274d43d62bf8aaa92af213c09186050c02255a38dc4610b49112e26885650e36112c38186ff1edd3e9e2ad80792615295e7d3855314ad3f4e0828a571f4f16ec296456389a2158c9c74f918fd2048c42a887528be14a27c2d57d10e93dde427949e9edf490c3364f6d8bee18e26ecc7e90246215443a94609ba313442b291f29b4b13444514d798ad647ca6b0c6cb098130f630f8d7882e30dec0b84be78a9e30f4a4c4bad9bb23f4c1589016833b06742c74ba38b9a06fc92041a983524412549c6c70efd27d698c91f4916b1d9c45a40878146021a498d2150b5617ac8ae49098d2245da482c5ed271a16942308026916f00bc33e8272915f01340d345a1809e1682426c833240a524a3d0c7711209127e45b8434893b1a64236449b8b4a49a490a448588e6524c43a884f1c110e3e5d1883286e320b421c422583223dda0ebc1b7084208c2029c5ef0332014a0eac26904ca0faa0e7c3ed044d05763cb8f6e822309a4133840e810f15bc5f34073835e586a011c05b004630d402d802300e630140438c33282e2bb2039c05b004601cc5418087186630d4576910510f2211443b912f255a2f841f781c1226630840ae8c2910e2470c43a8123041218642ed89970ae2073c2c781731262473c0fd8b910b8601c436387770b72471c24e83710a9e4df40888c2e839f15c40e092ad17c20fbc8998c210412176c23a8173039e24c43638b90839f0fbc0b98589239e07ec2e18071093e126c2a785bb185e487c115415d8bb648242aa844902e624c40fd8b9100e25582043c05b004630d4576861f0bc24b0c43a812304123db4011805b00e62a0c576861f0bc24b0c43c887110ee470c43a8123041217b40e0953d1722021c61086c70efe16f4115822d083a3692043c61f04120284939402383aa0e3c04385db0e8a15e402d85710046075c0ae81cf18061d9c11288b1260508960db8635115d073e02d838f010e07540ae802303ae15c410481cf0e8a188c2428bdf030e4ab4430912f0fc222cc1128bed0196572c5c74485a48a073a0aec57104121d14311815d2209008e1c7857103aa073c04385db0e8a188c02d8635014217bc0118485180606dc3b387a10d7a1ddc8f888b302e6562a242c58725a24412011c1cf0bde02841c78fa70ae2021c2ed87450c46161c0e094b703fa1d640b9927f225e22cc3bc86bd0982115422b81a7004605b498c863683af07540e780870bb6016c7c885a7248a2f5a0eac38f039e075404387450b0e016c2b881d715c612143ac8ac72b7e2b5442686c71562027cafa816502e603c46b0841b092a3742426c5710bb61d14426876108521e6438e872315ce153c87a44858ae2242c48387450c4618d49228ad5036e1d9c24286bd0d8e2ac404f83f3126205940b182df152606440748067004d12162ed85790eee2eb445888bb10c648142428638909b4e7c3bb41d7871e15c40e781d500b6242c48380870bb61d143118587014217bc0eb8ad5038252dc0fe875902e64aec93f8761225e22cc3bc86bd0982))))) (q (q (q (ReplayFast.packedGroup 6 0x224444a916f10da1e6c41d87b1298a15ecb1c9461089e020c04081b306c61da427085dd02f205043df87c1109e05a429585f9087a16fa5bac67b0d9112761d882f51e690ec67908f1f22f23c9433d83b12d7a3bf437882ef074e5adc24e82d105a635d4b508f292d8e381c5bd96c8893b3cbc1d3867b09060a1c8b982890016003c02680431bf6194432a868d1d6e35d42748f290b1200ec41c916f102a12747978b7505723c3415483c507aa539478e4b7596ea168c5bb4b7b91223adc0248b7a807700ec8c351799e3e5af477e805105de1a6414783a71e412dee41d8b7a893b0e2478e8381078a0f54786829980b21a9415c829887635af477e86f105de5a8470380491e425b0417796bd1dfa1bc4b508e0700923c849f08f2f0cf25b0c6ba849d22f20ec434686991e523c94b668b7b8062124c22794610b0e137c0d3801d235d127617796bd1dfa1bc4b508e0700923c84b618d751d6e5b1c792915d093a143cb5f8b7aad8f0bbcb5e8efd0de25a8470380491e424f8479786792d8e5b3641f88952d923c7ab65c68d272d5b2615682c505a63c3479486a509261b22b63c02d05de5af477e86f12d42381c0248f2127c23cbc33c918709263ca41698f1ead875af477e86f105de010cb508f1b1c0e3c84b6182c71e1a0cb473296c5828e27aab61c2ef00865b0614396bf874e3c7ab5ec2ff05f23c6ab5dc05f03ca029ab5cc01501e953de0b394f6ad6f0bbc34b93972d6b5a8470354bb91222254a5d87b101055ace1e281cd07f15ac60228bb6942b139409b8a14ad5f3c8417b8f049f0313a42c48a869ef73e042498f7aad5b0bcc79056ab85de1a4c38556a9ad4a3c6c6fe82f71dfe3cd4177841b2d4f0e9c79956a585de03eab51c48301514f861d993e08e9f059c39a83890e9d5a86b50830105f63c6ab50cf2b05e63cfa703cdfd1c0e0bd46fd569f912e5a76440883524ed5a6e1048498893f082430f849ea55306cc95451d7a3ae09c2b4cc067023d5a5e12c8255037a2d92b4ad3390ba955b6265956cad2751dc1ae484d909a10da9f6c62b27d959d61a89674ad23107c1ab92608b1b06042c6568f84a6008ab46c32b1fed5a2e1a78438a29b1d148a645d78bae1e32af9c6690c0a57caac7c62b02fe563ab44c2150c295a1e2068614ad0b18141115683802a03da9bcc12326f14d9e0919366ad0315446b7567f8c52034caf5567d842a06f41278246acf7026c1005679a54a225ab3bd5e70c79256e10480d30a9a256ab3ac0d1028959c604f82008933108c24c55d9a44a57624fec5b12c3d15beb3886130c1a15bca12950100a605ac43380e913fa2da2b39c5cf097d59c6309860d0ade115c0778516a8af1414a2b559d8d2e5672a30c67528c159be10a842b08253e3eb378f8f05722eb2b37c26b057e2eb2ae7c2a529be573ab36c62d08a6145297cd2f9258559ae8f5821aacd305fc3a3935aaccf472c1115659acbe5962b32c26904ce105a423c847254d598e0de824493ab016c4ea5659acb22cdab30c0c3023d597e3a3874b16c159766fe81291aed596e313956cacb31d1459953e785f63e529c3d38713954f563a2874716652e8e0dd8ba2a70f1d149ea4f999f324f9c9c390249f333e8c7e682f51f313ba6109824491173ba444590b2a12b3edc1c39094acaf024404e9587804e4614ac356558e2e4e3ab28c1c104020fa404480a12ab9539e04480a103ca2eba8e2c53b0241468e1279306a3330b34a734a1d83ee078c2ea4a1b805e53148cc90fa941f468cad549cb9396283a50cc2e9004d280e0d3820093f305fc8e2821a93b31b1c2a792f4871f0e3c21a49cbaca2276450d8a1d0bc2272c44b887510ee21e4440884f23b621c441a8a1904b206f42158b650202495c50195ff248a27e250cca1b1396225c44088352ca227648f19257140527e6386871d13f22864b29d24f2c4a16e429756518452593e12a805a96db2db4336564da8225422b25c06d054d5926381866c97cf177c2398be6ac8f03ac0798026aa1354fc3b894b307d5190e32186492a1209d2b22c32306520c9c7888f5b296639aab21c6af22e1542e2c085830c1e542ab20c68b08d958e6271848f08991576291855c9e17171c1ed9638902f0e141c48f0a8c8b200c3f988170c89468e1ed91a2ac7f1b84173563d8d5e58e2b1dc7070a3158e66ed82a900d61752b1bd14904e94c4eb1b8f41262639e2b1bd637066a0d1478756379cce398e1978e62aa2f545c50850a1983e15446164fb1802a00340554ef5861653c2771cf051e6a0abc7894ecb9dc63b2c7e883891f613b8e8508ee3070e3bd2850c38b070a4282b1ac12d1bf958ce0b3818a86d31cd41b456318d020e2c01c8272ac5f515ca2a84beac5b0434b15c1b7046158a634586d8ac4f17bc8c58027012212fab10c05d0de5586e1088244ac3306fc12781130489014e05085ef0c5a114ca12856f00a612fc0c9918b01d24cda0c4c1670311585626b8544ac27005c00e811ea5eb178497a421f8c3e087c8e188770c7958463fe828d0d1a130aa37c2090bc2187ca3756038bc24cea8f3c20923cd57d69c295e7a8ee05027abcf571e05577e1a99504ab9b19d4249800129421132ae2d5a5063e0a1aae1c09d004d56fe02195b18d1a0a32ad3c5850afe069aacec3b72b61562e02b802b02520202ac0c6710d4a) (ReplayFast.packedGroup 6 0x24dc65c952b0e1a1e6420e8935066a21328e3c8f70c3a110422287d9127a18b428a85170de2032cb42878c8f1f11142a3854b0a9e24e449b88f7043621dc7be893d0b465094b36873f02e61bc43c75095a49224f27e9c209045d3cfe0b48f3e8b5f152c30d85af0b7218e443d92bc9f23028489a490f80e21af497148a9841222a2242c485121d25762ef8cb9109e257277dc41f2cd5376630f82090aa604146ec8fd31df53b8616995b29d9317bc75d4bb58ae203c4b1d49558a92132c23989549353160422185ed1d75269e19f83351e3526962b687072cd9267e08f824c930f034496445d98bb24cf24bcc4730a9e3e424b6d2271dc20e1c764495d90ea563249dd0952165245e9b78bb491d7471c47589a70bc6261c4d4961f10ee476c8e1893b122e563cb358f7d12da269499b82150c5a267caf9895d27ca107c4bc493ba38e261c49d92c584a6016a8e3c9a7122e225c43c887110ee44bc2f0844113524e2c49d91c712da4ee44bc876726064b9496253b98042006c8f18b67049e047a8e3c747249e4ab49818761134a25e42f691c6a71726a44c391bd12f249149ac896c8b4b17b42d25337842a49a28a6c5e102e64532970c5e122994b164d292838e7e49262f69248a44f3b8477983851f85473616a95bea38f0724aa851878a8e54744cd51498132059237bc6dd0cfa1bdc8a494aa9c4b383c71282f91c91459eaf38638a2731c1489c51298ce6124c01d50c9843605fc9c54df1847e56d25e3d187066e0c947f14bc58256354a5e1c0b7285a1bca5e0c1a70016521a5dec1b3286e489ca314bab83364a0a5d0d2e125892c9e6c882b51f192b0e19490c895270b649dc82e094c3526423993bc93df06cc03c85e72bb207624b2c4c50982115c8c547eb96ce08548e695fe843f087c5e344978c26145210fc21f0fd6087c5308ac30436220441a84971756072403a896508720d4ca08894892cb125c5d58965083645124b3c3fb29660fa224bc21f14c22b0c5e380752cd6107c03a444b83661d9c90c91670af9087e03a94e513de0d5c10f8bc7220a220441a844b085e2eaa227c76d06fa0f92225cac3043e2f1c92281a91741087e5e394e513de087c5e0938510ee470c225926f1585112e2278b2704122b0a10fc44f164e2f1424b8bbd15862f1ca128193033205cc316845312ce25942258df1043d112ea7289ef178e259c4b285470aa6589c5e18219089516fea279384889f2f1ca7289ef178a2b0c24b8bbd12ce25942df844f02e606640c987d31782114c3168a9310ee470c10e8df1819615b499b96269527225c5e347d381a64e14894821c889f2f1403a87d31742106c22747d3978e53944f78ac3037a125c5de819b284a44d48af8bc100e2471c2ac938528ee51d22dfc075178e53944f78bc51586187c0de8497177a16fc1f9819b238e50949308bc1083a15640698b65020259da2dfcba10836113c0f49306889f2f1ca7289ef15862f1424b8bbd284a2f0407d855901a64e147288df110ee159c39687270e5e06144248bc31caa395c729967f0dba19c437b87d3089d125ea7289ef178e4e945e394e513de2b0c24b8bab2d2201d224bca931292125c5938bc729ca27bc44087c30ab65a84038809b011e01d459381bd29ca27bc4b389650b7e44f40808a24ad430fc40de887f083658048554a93978e53944f78879108a21c42ad85df00f62a4a924c19b0b51125ea728ac30452095424b4a938d8e48f4549449790ea048c24b92492d422eac8878074ad4353944f78bc707e201d48e39678a49353944f785ed249207fa24bcbc710ee470c24b562d82e630f2914c74b0ece48a2a72c07529ca2b0a3f5cb272d1e2c9c5308075035e1fac4f755bb82064ceaa72d4e5178d5576abe8b64a9cb53941279275164d539601191a3164d4f5e0cb92bea39b45149a491cd082d49260e081bd175644c459350458e7e230a756d3d7108617fc9244e899d120c9c19890449d133ab41928e88a8c345d4aae51b7841211d48db822ca7ef16149fb544fa25249ba9e0d0031f160e1c7f852cd9f160e147f84fbba0c63ff41578fbaa40336bc6ce82af1b1d43e605b90f89243034c49051af8e2a1bba8cec09f04a9461e82f83231ff145e67ff82bd1fc543d6212962c9df708ac43a85b10c710ce67f28e8d06724092703c2bb1df535d61ec94de834b01040d24b7b8bc64f025bbc5e316eb06cc966495b8c5a43d2448c567271d223e32e86d89077060c30c47bf8c52256a2fcc209035e48022dfc42d164d15ee91393d889c35594090449d8a0a1d8a1d8c04b233905e6345937082d305e40b483b105f60bd4b5e82ef1e6a3bfc6fe83a7272e1a6479c443d8baa0f74add416987620bec17a96bd05de12740b481791dfe0e9c6fe96cb1e7905a624e83b105f60bd4b5e82ef02d2124c0bc8eff074e10f48b982870086354a21ec2d11aed0b962f6920682f30ec417a8f3282d312741d882fb05ea5af40b48eff1bfa5a9c8b9416987625af40b4803105f60bd477f8d77058e05e419c8f0e82d30ec417a96bd02d21a94172416987620bd4b5e816905c90d8e41f944e85cb3bfc78782c51e6505e61778eff1bfa399c02196c482d30ab433d83b105f61b8417a825f05ca0ce419d81691aee1b24448883b089a137c27196a91bfa055479d41698cf610ec02c8b75111e)) (q (ReplayFast.packedGroup 6 0x6846554e2b807e16042c280b726fd06862bf858503ce068242cc13109c6216270ad0751c660bec8124e0b9c160bf418082f31f35382e7058e1505e238aa705c2f505fe382a918c2fd06023362913c4e91a8916ce34785b2a41b139c6a3401b8036008408e520191160ff44b64e49841254ca50ac48f142914de2e485370c2918ee43892250c75390e7228e4909c6390a8f3d4e90105286e3538a1a90b3450c247914f10b215728e3cf3b1e723cf477f8dfd09ca12344ce4f0b842a1042310c7450c4114d605b814b0a6a5a622dbc5d31e1514962db8524a30f10acabe4fa7806257322f3c5e71f4d3ac63118eb0933b00f44ce51798bd24f624b1c62712c537c60608df08bbb08a4129458d8bba16328a1c67b2c7144ae1d583fa9be70bf46f945d98c361762228c68308a144861c494f6a1ff052ca2b50f1828e56da33fc4d72ca900ee33f803aa12b0b34a7a50918e6e4c8280ec31528f11bb606386ec9fd73fac0124fedaa3600927c5c35706a201d2796d1710cb64682482c62d12093c660d99578833b176c0ce4f0d8bc643fa14dc3ed05353ac62ed92309d5f17a49274e918432450a742c0f12419387e05191209bd718b4a804451807a11426f0c2db03e60b726d7c2ab00d645d248bc61f122d36762ac95f491375a4c44d4d8984124db26bec1bd2912092a4d4c1b7236d268e01f89ea933f00fc05d815501e92676341940504e1266e33e90fa93330ad4900471b8c5a1c6a4c2c9851b3a3f8c1608ffe930b261415a82b71b8126166d782b920c925ee4c2897b2ac126168bc8f8a92f70abc159906492ef099c0068021018209224b5c67d2955258e2a6956c928f16a431749399272407419a8e8492730cbc1968eb0926f0c0449b832f065a37aa49bce1f066a3782497cfed21220d14748492d870a3d1248dc91b1e320ca4786491b865e0c8c79649119e263cd41978f6891ff2d7c3a28b6291d72d343a28b4891c3187c8f3478fa48e174c90d475581e21c1c2b88bb50e62526c0af4663834e009c0df887c8cbf09dc1f982d8804b009447587550cbe225c43a812304121e3c0db866311e625d2331c8eb0eaa0094104865f112e21d4091866310ee44bc8e1861f0452008400d812511c123ce086962291c30824114858108863aecb0088e100b609540fa92cf04451e3e4758755004a1e3c32f48f187e659c2331c22904a6008c02d88e92b2a235a32fc7550cbe08a496289928cbf1d540128993237a23c44c1464f836e1e3a242c27722811106220873f0e8e1d1447f9249123d009649287550452004c33186670b02009422180210cbe195c00d8485121624a4948805b0c9e094c0e095ff0ee210a475d92450e4628741f481f5051e0b84a6644858eaa08a4475844100260094010801b1252242c948805b0c9e09541298bb51b12461c488932f090923c692289a912e223144d548e1a48a26a44b592ad131d1e3e08696028eab1e3c49288e111e226bc3aa8f7d13551d563c788e10eaa23cc4c188f103661d9c4d78925042a264c946897108564cdc316841f24ae268c415882d1046470c8ed83cf2be60d844b18419082123ce3c789af124a23844788755042a23ac3338657084e2d9c080891b11e635f43ab491b802600946be819e91e711042d485ab0bd618b44ce89a308e61524265852910a2214c8e191db10e24894af98963291659a44b848e191c21d52472c7670366218a3c7c78f0ea906b60d6932a91a75a5ca0a478fa66e185c2f08441258621d443c884f10e24894469878f11ca24e44948903128e209498188df250623fa472d3370c2e17849618875109e1e3c469887910e2004c0128021003624a448191bb12351e3e3c7933691a74cdc30b85e1258621d442788d30f1f07245b3936b0ee224bc080870d2aa218bc2f5878e91a723cc469842b042a008400d892d266e185c2f092592585234e21582150042006c46988e491e723cc99b86170bc24b0c440883510f248944388875109e23ac22089370c5a24e44a3897512ee132c2a58881106a21d4427966b08720ccc198852a928f4c6c89593d892734cdc316842b042a17142e385eb2436093438681010f1d24de4c7925712f523ce99b86170bc24b0c43c922510ee44bc2c3862f125e23cc92a87d9130924be21584410cd6008400d8b670fd62ed408f492d91a623a2479d3370c2e1784961887910e22384479919f11c9238621582150042006c469c1bd2346267a460c7450f111e3e475899b27de14b423989988eab251c47589450f1e23040128013003600843aa892f0bc2187431c887910e22094496876708824c0c972873f212923062a9854f11a6362449b475591d625143c787550042006cb0084292a4249144d481250bde596449b854f21e23abc198908a8eab199c32b89a90ea91e3e4a288eb00260094010801b11c2251c8e3878f2c0224ba3c7c8f70c3a17843c7863910f221c498d873f265224f40d98441118205cc2d592270c5a24e28e3c94511d6251c30e85e111c21e3c31c8879244a21dc8ed912f2386004c01280210036471c49c88f7257a24bc8df93d90e7e05cc91352bd91c2251447589470c3a17843c78639110220d4010801b2bfe24d4129812502ba10e41988e729afb10a41b78663004235f2913c61d0bc21e3c31c8877225e1f6449e8875109e11042d485c50bd6) (q (ReplayFast.packedGroup 6 0x1c6628cfb005206941b191cc834b001c6628029008633ec67a860f0b0615fc2c286091a06157c67f857718ce19046848cf9034a0e9c1688c952b4a1624682851d09d22e4c5f482b70712337c67b83d5070119062c1857f0d2e0ecc3ae45778aee001c662802919f645cc1688cf88aef001c662836319f5157e0038cc519f61a642af831106c64e5a2afc57f000e33148ad8029095a4d1467d860f0c12146c189932706c70e9c67c402999f633d40038cc50c1e15fc3048c4f005207342bb8d030abe0b041b1831318ce341409a86410ac233fa320c4e91f4d15de0038cc519f633e41d38c4f19ea183c2bf86090d1a14d416981b11a1245cc91c87fd2b66002c633831319fe147464a8d0509d216245c98be9056a0e2466f8cf707aa4662014c007198a33ec67c83a7189e33d4307857f0c1215dc346853505a606c4684917324721ff4ad9802918ce0bbc1898cff0a3a325409a8d0509d216247c0917b17d221040bf87bd01c915de0038cc519f6313c67a8d0305820d8c633855f05de0c4c68286710aee33fc24994b709d220fc44f88950c821b222bbc007198a183c2bf86090ac34d149ba915a8abf340c1b18007198a33ec67c83a7189e17242e0932719fe130c2498561259256bc684855f1929158667f8c6719ea183c3048d050a3a0c045dc455f989e001c6628cfb19f20e9c9938cff092633d42bf858917760d3c60e436399ea313c1608007198a33ec67c83a700920c44546917325060a3c9f09327058a32543378d0919fe337c89486a506c512762b684c485671c8c357950a84df15fc2c285cd0b82280a0d8c2d32b6106862bf85c90b82130c26285052689029e2bf8585115d00f6241915a800f001c0d08c94800f32ac67c81b103e600f464080071a1209bc1358cf5014e00fc0a9832d19be09ce1659506807b001c6848039007a340c0d8826f19f209ac1398cab03e633d415e93370ff220a4053803f1c564d8c1328483015e337a139c147014f0c64964831c800f06c400380a7029a32aa053c00704de0bbc01c803d1a0619dc1c582750fee20fc0d880a719fe00ec2468d0102b232aa053c1b104de184430785810b0a01141398cdf04ca0184aa79324800f09bc1778039007a340c33b838b04ea001c67f80a719be09ce01e8d03036201143fc882904de09ac2bf8cf5065a3204139846d090602ba139c6590d2238ac18e40a78362011467c82cb00c209cc05340af8cee0acc5ce400784de0bbc01c803d1a0619dc1c582750fee20fc3fa87c90fde45bc0d88cf904d6160c2bf85850b1245ec01d89cb090602bc15682cb19ea337c1968c81093a4d8c01f8c6701a606340038167264633dc1e2838107260c6224eccf903620b2c01e826b1bc232aa057c4df0afe02bc4e5403d836209bc1778cf90afe0b5ca4d8cff007a1a0c24e81a1192a33ec29a8d090b12272c1c582750fee20fc3d3917b0076137c24180af815e3ec40e6818f01a64fcc6334535875649520d0c1b10082068224ec1b1093a15fca4d8cff195609ac67c826f036214d464a8c67024e00f41778159029a340418e83191902139496480b31a12037c8a8917a8a6b15fc2c281ed0e9112767cd81b199ea313c0178cf905764cdc3fc88290a6a34040d88d07065e337c1998cfd212a340c33b933c8363313c29a8d01027600bc15d93370ff220a43fb885b0f6233e46228577093a340c33b84950abe1b2495e80810002178c35286a30d4232040d88cdf10c6089c45887cf10ea0f5488494370436587c882874f19ed127662785351a0204ec01782bb266e1fdc3d8857f0d52127497182650022337c02c80810906123cb208cfe893b313c29a8d01005e0aec99b87f70f6220fc137826b0afe17242e08d05063a450c67f868b009612742369541039a03c412c8caa8a6b313c29a936f1a061c94627853526de340c9bf8d068a6b313c15d826f04d614d418e938b0e56340a29acc4f057600bc99b87f70f624af464085351a061c946818cf91a0e0cbc2b04535857600bc99b87f70f624af464087f9105219dca5e8d070a6a2e7466f538b84de0bbc1358c67063a1c84a528d06a6df09bc1358a8d26de0c729bfccf9065e337c16686af066a45c4640456199be0b34b21455f82760aec0178677092a4af4364855f010200042b0869f0d461a842f484cb0362210c429852ea6df15fc241849319fe140cafe533d8d3e530a99bc26f05de43ec13686810cee0e0c68492551a054cbe35492e2951b15fc54653298b1213a45df41a58afe16141d481ed03494c561ec94d2a5930eac2d94b9d8d4a1b22139c1f3195509be67c857f19f609bc68483ab0eb109be67a826f05fa0bfc6338d0504e60ab415e82af0576340c66f94d1189d09ce139838307164a0c64a4273a5921a0467d8cf904e61fbc40a841b07260ea49948cf684df33d410f868119f633e42bf8747173a09bc1c983a9057a0abc15d8cf7192a340c66f8c4f0e6a00e40b382cf04ea0f1498a426f8d0233e42bf826f0fde20545ce932f072633da997ccf90afe2e741d49329a24232525cec74517394b8e2c185810d0e4e4a964c57f007a00d467f846f18cd2a362418493092a33fc5468d00a57b015c0978080893b15fc0259641093a120c680813b00014a0e02395a6a4ab160c9904f9b82a632aa608c60f0afe182460884688343) (ReplayFast.packedGroup 6 0xeac3418d2329c2353a350c57f29360e0c33e88830dba1fe43d486f909d219146958d4507de12e49198cba8abb1e9c62f43df855a590c66d83bf866a31f21b1c67b0df1073e13385830b020efa01dc3b90d1e147c156803d0022001c1c186a1039e0bbc17e923106b23cb466d8cd718fa332c1b183ab199233740b3855d06d2206c41f885b0076334434883de8abb0ab43e7403b8d8e00ea1efc57f008a11b44848483095a137c2ae8cd4839f1a3c35083b90a3e00cc156803d07060f7c15e8d2f07260eac69081cf1a9a059c3f7881506d21f3e1e294d287bf1a841568cdb19960eaca6983df0d470ccc66743b98d1e0ee43578ccd057a34f2350c6a1057a0aec62d46a198960b0466b43b98d1e0ab401e8011000e535415286a30d420f6420383b88d471a8c1998cda8d470aec1998c5e8d43333c15d8c568d1f1a3c2bb8011000e1a3c3ce82ad0f9e1a8462a8c5d18c20c1c180914b0d463162350c7cf0022001c347879d0a3e0ab41608805060e0e9c8a58d351a6234ac18086a0900b00cc0658d3f1a8634a469e83952c861e8c68d8c871a7209840b380b300ae10ec2c4879b107222223e7c3b3075e34a23d3c335188d1e8e307857f0c124d148ad84ab0a351e7613385830b021b9c349866c8d1f1abc34782c11a5e0e9c69e468f8eba0ab400880070ca2010c14585810b0a099c030802701820c1c64382ad0022001c328804305160c1c01e8681866a350228fc03d0022001c13383830b021614652851f0d1e1abc65082c11892010c030802701821a02347c3830022001c28f803d194a0ab42bb8c4905823284b218681866a31e228fc2ad04ce160c2c0857f0c9a324417e82bd0576328462496430d5e526c63c8c9d016604ac34182750fee1eec06f86db077f1b9c96c403d8022001c01e83bf19321a3c63c82670196160c2c0832d19261ad428f841922720c821dfc011000e00f434083be84bf0abc12f468f807a00440038681a692032c20c86428c930f54a6f46438e3e0c821dfc03d0c9a0efc32186490d020cb463e468185de0e0c157826d0fde20541968c8707260eac6418c8d02ce0da41e38797191119261968c848c870efc01e864d0022001c065841905de1bac13383830b0616046948ccd19ca0c8435a932f0cda190c69e81cf0d220f046a187f71a720f5441f9129054a0b2c62a43bf807a19340088007077e1924694851f19c919261c1864907260eac28f8cf319c2330c17e86810f4609d228fc6b51b56147c00a91808c93338c201868e877f00f43268011000e0a443ce8ccb1a520bf420186490e920efa3cec2670196183c2bf86090f3a0abc15a82b7199a335c62583ab265e526c66e923119b214749948cd08f3b0e0c3ce839307560cb463e8c83191a0bf413687a38fde2054890403d8022001c37582670f461e9c1ca83af074e1f3c4028d1b1a86326c69e8ce5056e1e7401982670dd61e8c69e85810afe161406093490502009c890805500ba206c3ae883f0f6204d48948081007a34e2402c2c51ae91f3e3d383a7072a184420847a78022001c694830708064d243478c85065a338a3d1c5830b021aa4346866c8d1f172c2e6868e8f3b0cb464346db994613a464e468f8a3e0ffc1f2402985fa3332008c0290e4e0042324c2db12f625221b1c39b0726332a0e7d44b04ea1a046a64011802200a4324839b0726073c39183631a5d193601a803319210d8e1b18d3119961b8415e94a88c9715fc2e485c10c9519263248c9a8c972424afe80450989192601482f3016a00cc0e78d3b1a7e04e437084e701be1ef439187a91a7a19c437c464589ca48321b1cd3109ce34b20e7c71f0051004601481cf192e346c1798033016a19143fb87bb0afe17242e083630e4e347c09c80df09be139c69189092bfa0044022932f098919163228d1886c702d41798363199200cc1c18d1d0d0609d43fb87bb0c92037c09c87271a3d192627284e91a461c8468f4363874e34620d2cd350b1234aa014c1cf034a0d8c1c980288c8b0e0c1d383ab1992349c34082748c87160c2c093948aef0b1ca6a4367847e094a12fc2b719ad073e0e7825f06ce15dc1d3836b864633921b3c3231985097e17980b5070609ac01a836b02ce0d9c64c41cf85e602d41c1825f039e3264665803302ce0daa0e7c25f05e602d41c183670066059c1b5832718fa073c2afc32919b5073e35a81cf22e10dae321864505cd0d9e17980b50706326c64883ab006a329c34082750fde0d9c2af425f84be32641d38c9a84bf09ac1b082f3016a0b8c12f80cb0066059c1b5881b0f46201419482e70c960c943d280550c9219341d383d91a6d1936194868f1a65192636d82a3058a34ca1b5c16700660bcc05a825f070644841b583650c9a192417388030f3a1e9c162827704fa34a49f08d348f4f0f1402a82a28ebb314c1d38c548db70994308860f0b02161435a822705520324590468f84be206c3d188052c7e0b9c36d864b06460c943d280550d1e1e5c673468f8b06160413286b5054e19b413f83bf0d1e33621b3c801102a0b9c193864906460d9c1b583c502ce31e41138c928e93160c2bf8d648d43032c30484470c1e14742bf86a08d47032c30484470c1e14742bf8c5d26523122350d3291a6115de1918ce28abf0ca46524363865234ca0d2c3291a4900a61948d40800f)))) (q (q (ReplayFast.packedGroup 6 0x3316a368ff099874b347694caba9be376c91f4ca789ce390a652c323064e3a02651c1170ad61c74215942685f7178c97c42f785f640d471282f71f7d150608b856b0a8248fc309953899431d9c97a43cb85260f2a64fc1f929cd325e1c5905a99233244664838919b9223e32a888e992b002c00a80fc9927016435293fc991b170c2e286ba9917410c19a8e8699130bcc81f4c859e0a3c841788f348a7b110c222853d0049320e16994fe990341747208301215d31fe1ba917e98fb14f49a4939b0a7d31e6366866c98cf007ca8149178aaa245a630ce8b016638c262fce1518be31841798e5498c3410462fc30105ea389a62cc32d1fb92f0662c8bc098bb005c00581a698b741447d782ff21392f065e08fa09763011c024896c85f3382c17c48c79daa40dc1c4902c8607187c5d842f9918e0be418193e685f3383417c8e2098b3549c7cb82f51f7d315e35586d898ab3e8476c838520a1313e00e800f01e92ec65d88222989b079c625c041033d31261808d0c988f0c047df4c4580860a1a5e0d52520452efe09d812f1bd10d2608082e306912eee22e84c097731cdc3cc4b9d8d6e53525c9c2a5054e1dc49ce4b21837e47ea546d06505763ef2501c46b0b5125462f7930c8f1b584c5e046df8f0a1b7c3c6494f840207ec0de8254921321dc9c248c98c56480a463ce0b1f5240a417b8e3a915f0d5c20f9388913f489478c817322f12266951877e912b2f1c818421985da4e6c10c861485f7389417d83031f2d222674882ec910b41ac7d0838720a1220e1f9967a8d871d842dc86c290d718ac99a485b88563c2a226c67b006e113241fc0c1023d201640281330276356a402cd770262399a3e7cf3b1afe04d470147cd8cee0afc87d47a79946139c64f475d86f21cf23a7c62d25d1175e30186050bae13c239ac75324291b6e4f5800b0de51a8e00593608d431c1c078851a8d1f061c0bf8a7e8d0300349a5464d838251841f5451d8a3a24ea00dc443004a3fb400d95b88c8b4d9c3eb458182fe4d6a2b0c5e10e8e15769e593028a3f3dfc977451d83d23b2a240c18315d1119e0c1874b1de50f7e0838b04839f073c1f543bf801e02aa1b4c6b71b5d0d8e3a392871192231c3ea887126b509d6359848084db019ca15425f86a6417212ecfe5068a41da0e7c3f1141d069619a8f3482cf0ae4839407f805a1d3a01ec645244e352a01dc67d2c6e1be2002c1a5000900a61f78200802308fc0a88254800b00140088007005200ec20385830afe55ec1e0403b9a6e00f41998d40805300a4002803b00fe00f4065832102ce34fc12f81cf09ce13a412e425f929215fc34581cf09be1b5c23341cfa9521b746a041679a7e00a401d800501960c841c1864d00fe09b43fc87a9007a00440038681070619f42bf8d411a7a321c36e81cf283252a469c848309be119c32991a080ff00146668005007a00440038cdb07fe1a8a01dc2fd000a0044003923105de00f466d9417077d00160d2803b007a004400385c90b9600140b382ef00fe0ee20b3c005034a00a4008800712920c2c69f8029000a069401d803d0706097c1ca83af1936350c6a08d1b1a7a1cd40b382610dba19e4019857f0d3e09d43a2894f22da1f3440e96332d660da213ac951113100160d2827504fa00a401e8011000e099c2c0858506c60304013805d0196183c2bf86090ac200121b1c03d06c60b141ef8cf1065a322a1efc32f066a31fa1dcc3011a7d0d8e6998335190909d601d803d0022001c2e485cb0f3a1aec162825f9a52069601e8011000e172c1ff879880ff1a4c3ce828b110a1aea01dc03d0022001c065860f0c1200ec3d1851d04be0c1c1d983a729e234c418081a5194a312464e86db0dba01fc1b141a59a5615fc27481a5177d097e06586090076183c3d1851d005200f42bf825f05aa53c41778d3f1936350469c867b039e00cc274889d1726453c2c4844d1a86120ca7986af065e339212fc0cb00761e8c014803d000909763978d4480ff00ac09a889f0f760cbc06f8c9301660b24357917118f1001669f8c551936350469c8301026a00ac33d84e9039e227444f914f0f5e1eec44480df01ca00140c0807e80771a3400880070196183c30486e70f3a0c2c366872b2296145c3854029807a004400385c90b9600ec01483b9005209d4394825e805300a413a82b5055e00f42bf825d1922097c6658cdb18963364a4d8cd10cf613a40e7889d229e45ec66e83ab1999097613a82b7056a097401e8011000e032c3ae83df193634a469f8d411a7a0e541d786dd0d4e1e8c68d8d431a721cd433c8589087621ac41f888887bf0c1c1d394f11a5d00a61808029246234fc1d38d3080530d641778275056a0abc1568011000e15fc1ef8c9104be332c625802907563374a4d86870dce032c307857f0c1233442c489cb2a521c2a1efd47b0eb909d601d827519ca0e9c67143b98f3a1ca435d42758076324c019803d19e20e0c2bf8cc305fa0af415d8ce319da3134a4d8ce90d0609d43fc87a9039e33bc1dc84e50e5633aa1dcc3831986324c019868304ea1fdc41f917b19e60eac67241cf8dba13a437c403b855a00f40088007070615fc28f80330d1e0ee401d96430d5e073c91883df05761574167949b078a1e9c44186a10fee322c6a487bb016604ac27480de8f4f0e0c6988d470726) (q (ReplayFast.packedGroup 6 0x29ce2158215082d29ae6548cad065a31ea534c4f90a121852533c01703762eba523ca6b14ce25745344979821a25e4479401b888a006a4f7d1dd2c3d26ae9ec92b1254112962529460924310840db927a9157061c45548ef936e443c4d948378c5e14e22c0c83727b10836477820d0b02291c211820904a62a3c011818d1396040c1ab8559124116064778253041a33745af818d112e220441a8879244a21c443a84df18762d8421c8b3d0b020d5c1a995ff13962c5c386871d25a2048c427807316b232e45a848ef841a23bc547818d112e21d4440884f106a26ac92b8a7293572d9caff81010e1a1c749f88a8a91df08542159665041a27bc477818d112e21d442789ab0fd6478c5b395ff27ca040438693f119da30fcac78bee9357225c440883510ea213c43b842b042a3054ab8958f16aa10e4b358bd1174e0cc4199832b08324fc4606900e91df085421596651356304c0e487eb23c62d9cb0095ff27ca09640a4871f03462fd49f4875902fe3bdc77c8df52602139c47789a093df10ac10a83c52ae23bec3b381b3083e310c946843317ea20ac417882310e248941e992190afa0a4c35e8071041e2e5248ec3570bd2107c0d9876713de10dc45795ef105620bc4118871244a0f4caaa93d916ea0a5c3398ceb224122a638e856b022e509a106ca7f041a30c4129891c841b30c40c6842b042a29fc61988a917ee21dc5aa807527ca08346004ced822e0962675d445103933a6383873086c718ac0bf836299cf10ac4694b3386c22a1a57dc82315f5160659993d50b01339626b86ee99c70b04977476d8eda0f92670c1bf0405337eb038162984b4de43eb4c1d80165a0a608c0d31b392e06309841096ab476c8e195f2927b3fb449e44858f2e3da20c6c18d090a2ba45aa8b8113960d5caff92450e4e1c745678b090eb22c043a3855321152e065aa8b81154a302612791e297032d545749245159e4d645844b5595d22b7420f8b5506ae10dc419920517ee2c225aacae915ba272c8d193c315492c8e36991f52a7d24f61278571049602540778164890b06344d0893d090928661f9827d14312a4637f964894a303ccab74a1981360b62242c4851432491454891e3049e2942548cb3316c24a7cb2c8b0d17ee1784aff860110ea21e4440870d0e3a213c438883516b21dec542c439146716e4198852e94332d248f18b67049e04044e592450c3e17849618875109e30cc5ee8b0d0c0257fc386871d1856154c2954485943212145198b3d23462946b4f89ca9467107cb48926113960d3c1a991a31646302458b44859432187c6008b49042a06f498391a30856272cab888d3112e040443b8879238621c4519848500ea3e2c0689677043a156c0b9915f183928ce4e58b8d12b20a4c1aa8c1d1b4a15b461585531fd112161f9841904ee197c6f081e7090928665198a192346272c1ab9691182a4a945fb4a19a4b62cf24c7c08f013628624c5c6010a5d24f60c689a1127a49d4104861f1316263c44b887510ee213c8e195ff0e1a49145ee8759186658041119301161a1c7438f80cb0c6e180461585190a4e115460e4a3398022f742b08c32927b49d49298c00923f2ed43fe8e848a8b151401248ed81a259da14dc56d2ba906364d0818d0536247c47681c9042a478c5b3842704b205440a48a6d127923b65198ae904a62a940d7802328450a6e476818d13420a6c0e4821523c62d9c2138259022e05440a48a5114db0dbcb264a51804a24f63ac930111df1dc4aff96650e3e47d495b845508c617c48b28c110ba922a6619958f17b90a6e129821b10ee470c47788a9123a086c440883510ea048c039893d087259ac1a7835306ae10745918b171396106414d8e84915322a402d8b32923b178c5a481af2676008c08189ca915330cc5ee88a91691246643b940e91df086c30f88ef02fe21e491292ba91df2d84b2f90c891db06344d088ed123208548f1842704b21fac9f28a6d2bfe2d9c08b8a8b23c605240808a9111de23b430f871f096a1d649618b0d260221d430091f5109e527c94e8a84923329fc129805b148d06364d08b5514a226840c68add0436220441a8c0108720d3c1a98357174e30945c0418d831a2c2457485e324b2587a3e3c0e925d5063677d818d08560854106d571043621e49128871042a48642be86bd00e20834107c2df05ba0e9ca6e420d843621e4912857d00e221c490c86bd237e544c0ebc3f9130906360d985e3070630ec48c891d16122ba4552961f08424bf443a92d703b248bc091802d041a083c0eb818d00ae1f1a61dc21b10ea048c9878efb169130e60d987672ab52976282832094a328cc5398a7f083e49841a7835306ae29745288c259396302620c82771d092d565aa8acf16122dee2b08adc96ab2d545bd8c152b1e2f425bdc21b10f248945bd8efb17b92fa6a09887496ab29b4548856114e52bee1e7836110b52a1e20f83ce934326845aa8cdf184926864d08a8723462bec61289cb2d3e30e24d0cafb1872309492d8c09085608544d08c3b0fd6563c9f28be892a302844a84cdf9872488c61d4cdd8046578c4e54cdb8dda102a66cc3dd07b6518229bc0690b92185429b966088a3475c2284cd7a65a5a2266ac71f26d5334602495b0999f0f541fb468f8e3a5242240c68f090228aa664c55529251506127871d0a81) (ReplayFast.packedGroup 6 0xa560ea87ea83730a540dc48e391c624844dbc8971367220441a968a924310ac53a82152ae20d3c20f8d4491c724841a588e30fd524861a58a5f24b62952464c92104b2389c4d9889710ee470c43a81230c3e24844648259136e0d6c9b682092c16376c52249b786965a6c51d49b3924221845244921919223be12c91e2919326cc49089b3112e21d409188ef2d22232451f49218696297c53a8921149126ce4d98897110220d412c834b19ce1e3c9a49257136e295451cc71f1e7d26ce53a841f1a810d2e430834a91930824114849911dd218611492c48f4f1c9c0af445d81e24a3a0dcc1b907a50d2e1a5841908ba29b41298f4f1e6a0fb451c445d869626cc22e8a4924b628fa22ec419042a10acab88c7907f24174b4690a8869726cc52684292a7e582c3868723069611748f18a49149628f452285e1112e2c3443a8879110218044278871106a2a14927445d885254fc391871f0e1a5804b0587711fda094c10a81c916ce5994089810f029a259c5318e4110b629cc1f583070b2208343ac81a313ea355c34d8d1b08ba118c41b87a7148e29ba3d3d53510c2061c3d38a888b232d9c0878429042a59940e4960b0ee23fb42bf859119e223242c9859b27d65182678c57f176a510c2ca846119e129de415882d105e213c8ed88712c4a14bc2d685b9249d0d2e214953f0e1a1dc47f68fb104a607245b381010226043c0a6896714c639042198a7307d620ac1718291101a0d2a531c429042a59943b8885f14a70b841be827b0c6d29364d98fbd14a6293420e83f7042a55c45e3841f14ea29dc53188970e8e21e44408871106a1de421c86bd06560b6c7fb83071fb5294e1fb8fb10866094c4198215085655c490290a920be3fe45e3889706a60cb48188a531d323d7e183814d01fd26ce12c8fbf070610647af8bcb13653d7e20c82591fe23d7c7dc8f34a053339c923878f038e1c7441f4ff184b210ac5248e272d2228fa7dfc2591f623efc8f1960b1c4e29141ab8dda9f7f09641fb8fb91e653ef65248a4b147a158451f4fb9883e26da7d8cfb123c64a7c5244fb187ee3ec251cc3531471293620f8a4d083e0d4cb3c8a749f6310cc7a888330856481444b8a489f53189431489a09f4b0fcc82e4bbb81322eea7c0c6251f0126d620f8b28936726d453689b29b2b36549814f9b8d8e571c21c4f8f89925a027c0c1811f013dfe3b38f7e9f03474c2de93729eff4a8c3bd4f23a79a104a6bec24f1af9226e2ad889a8a7b14f4a144df581d237d242cc03110b13c660a489ea8b6f17342db4f0b857256023e6c02f0f991136274844c9347051c4d14ed38746564a6f8c14d1be11636312858c9d6b00c48a14df38cee37ca38dc5ed0e3519fe2b3867e9d231c6438a871d004a19b2720d44d2a79112e2f4844a9c7b0444b2b47eb884e1faa01cc039297523962f488e49c7701c47c74d898c563622713c05b13652f169e3965d025e2f12521cb2f06c6290a712d18b09890ed6a1283b50b4526de1ab89b68053070401448c9842a2d9c29c95fe86c71d1c1b1817f0c0a21ac46488b3235138561ba8d569c1b064c9054e0b8ada280cb364df58ae245624bcc5df12f1376e0938521020e048473347178e2e0bac6724daf885257fc3b8966523ea0df469e4d758a661752501c4d5284a114c2b681932c4d224621585ed0836216cb3791872a764d249cd80c105da003c0c98d090ca6567c4488a029acb11c46b24d238996348a6b2c70d0a5d2f3e0cd85ed07e62f3a6a7c5df2c3d352e2bf85370e6a5512591c771039210b40ea8b229a934c042ca85d49a8f16ec11086030a5d350612c842b042a234c3c792471a8255c438e81c71e2a20fc1918f2298f310ac10a96651fda106458b885b05d20bac1ba837727b6599410786d318f11646aff87230e3e1c745b382150ee215fc980863704f60b7434d845f08b2119429c859119e1351682f854507ed35062158f368a8b417c8368fe707560e9c1c983a9052642047d290551dba44848d596308887110c22285449a7b07040e7c1cf07c92f3e4788277013e2f3a69bc75308ca4922699c4530a3134b607f815e9a4f42dc7dc8387212d349637793a30c1648d490a46a18ae21a82691c5491add347e37a80d90fbe4fb430195e48e37066438d4d1ba30a009c1748416923311d48db91c30b622462684d6132221341e8e191db239649ba3e9d3850fa616fc683887702e6181422391db27761e2a683c0d3270a16fc43b860310924402682c5e3071d340e8f593848a7701a429d883e9a03041c9554cf78a9633dc9f84cffa5ce154c9de4cfd88b616a267dc45b098133e61a9906299ef21ec31e4cf58326551a679c4590b5133c601282652672518261fc423187d33be2f795f099db4674afd4ceb87fe100c1f24cdd813e57ea654cbef07d131ee592834f1e7d30fe1a7838e86e32ebc1b84c3b8aae01eca3a4c1581964ada606c4f901f52fd604a809f02a6499c174936497df175435b964a975f061c5d74bd1883e47f25d7c74d10d52e9e1cd82f8972b1c7488d492184120d3c4904b758ca21b4cacb4b6181f6374436d48839c6a38f41a18e16832f065c4414a6d885a29b25acc41f0b0129b60e48a6d16cd2d468888380967b1dc42168eb495172a2c90d4b17883259ba547ce8d243a409212ec25d1d192a2e21585d316c9))) (q (ReplayFast.packedGroup 6 0xb8460985db0e8a04243ed410b81060d2c4ed8b63167e18ac1a783530ece2c9458c827707e6027c5e782e116be23fc35e819d021305cc20c91408013033c1c181850c6a0824211943912fa260460b862b1c92506c88c84350212042c2d885b50b7a06d4415882d105e470c89791db10e2088436f803300121e6c3e4883903161d149db88c10eee162c3c1867124da11320c2c0cf01062d8c0418b3f0696020c3b3841f086220bc43892e516be066c2f6882b10461f2c4ed818516320fcc478905f20ba06ac3cb83ff07a641a419d9022830b0d2c0418767083e10c4417887125ca2d7c2f6882b104620b44a28941052625649578b531b2a1dfc05080530ae61cfc35e8b572a6e49242628b5508b211e45928e9122721cc2067c7cb019d05ee05095d0819f020c067817b2c9e0a5c041834b003621a45fc89ad118a0d3c1a98c43043e2e5c2bf85ed013e33740cc83f10ee20612434d5ff0e461dc40e0842903aa4d641a78353173e2de41f8809f14a646e214bc209052e108ca99810d2c16310214bc42326b23924086960b17e105ee067808313b62d8c0bd834f06a62c9458c834b013e0fc40418b35128a25043b8953516be15fc2f68cdd0332061621495ff0d0a1c8c8c282e104f636ba0bdc083166a2d8c3a3894512821dc41a581c12a6a10e45af882d105e15fc2f6886b10e217540b987792c0210a4aff86b319ba1af469e8b1917de0df4b058f9b07d218dc5a98c9f1311033e0678423237a2f4c9638c16819f020c1a5893f1286250459a89db16c62cfc31595350e8e107c3b3925716be20ac416882f1046470c8ed886b10e206e49438789030a05ec41287790c0a1e143c186710bca4abc1118b53052e014c99580cf16ad202e35e910a8f97020c093825506ae202c156834b0f960dc443483f31e6521a69088b63127e250c59a862b083e21a492b480b86ae020c093825506961f2c1b894391632107c92b8293105620bc4118871255e4c0c47f857f0bda56ac78747cb824e095490881272bfe1c740908b5b020e399a1b8c05b167d0c166d881291d1903ee39f89608107020c4db80fa85e3522488f40fb8696468c07d42e39e6a0bbc17882f31e0a4e6470040fb8856224453682152ae2339c041834f05de0d2c07d83f3130603441718e351c2e220c19b93491c410b8e4d180b727620b6209ece570686386a07dc42b14da0854ab88ce707060d3c177834b01f6260c068813d0726461c71985cf16c104f606882ef19ce040421582152ae20d3c53982e326920304176921b03b60dc42e78761105a20bc41891c3101621c43e08141043a0c1409e8547005e1cc49a786bd0db61dfc71a8e171c5e176c1e387ca930728144c1854481f70bbc1a7905f1306034471880fb13461b6c4f593d71ba1260e20f8a049123020c1a582ef112125fe07d862d213d224610a842b19ce106c209918710b64e6c2e585cf2a7618546848dd1112218ba46ccbb706412356363807b0585020e041834b11aa085421396652bfe1dc49228c0923c62d9c44b8881106a21dc89781bd2c161c8c39387eb004a25fc59e83eb24ee0fc40fb81f306fa18dc46c89cb255a4a644ee497fac160094aff871f0e461c646048b6700ce52cc41f86f307e20c742bb8a6292bf1cbc16f48d581060d2c4af969f08560854ab88225042a10acb3291a3112e220441a929924ae277c46a89e90cbe263c58b49618c5a230a4afd1a319ce040444b8881106a21e4438887723b621d442785e12d3e10e4219925713e2281cb12924f06661d842dc852f24361c7450048db83d24992041c34b11b6020a490c72f05c1236e5368427042a59943f5842718122d9cb0587712bfe0094391871f11b60fc459e8a630d0a0b1c41f86f30639236eaff872318122d9cb058025042a109cb32960123c606f4a8494b306fa2cf431b81f703e623649f48759119242047f79079066e100c81548d98afe3aec4c491649133507c17040838696468c041843924ae0d5c5024371919210e2041c42b042a0dc415680831752257c4b089ed083e55c41ab821f0c5621a42a28b9e81070d2c0de8b65020220b4415884f042a020c502835711b22f4c44c8c1691b310647d248998c56476c89792ad0e8e5894609886b1a0e05cc605895b284a303cb408c0681070d2c20f88991056208c3b381b9055a46d44178871042a55c40418357143e236446d89fb0c5621a244cc41907e642a2434c82f10e220b48ed882b10461d1c94388250f121de43c287830bca4abc33886a510d1020e20f82ad20be15148368fe703ee07a40f982971dba36cc016889901061ecc41489210d7a1b5c3bc8be30e8e30da490c2ad20fa378436483130ce241fa44cc7670906179444c93030d7a124c39f93e91bc241ec471d21722b90dc61a581bd08562d94a6d83711752577c94d894886e30d2c0de842b16ca46d441887c1105e21c410a88e3182e28145c188c906e22f4c58b841905d6248490d853b20ba344450e4921940a25fc4c181bd0b8a1d8493192e51826066c6a587530c5a16a460584591876301a1b8c62b105e21c441683710e8e304c4358d0717da05cc6059425180d238e1a581bd08562d94a6d841f1192417c2a283f491930d5c1a989e48697238c46482531242008c1a589b71475248647182531192008c52448e38696238c21381c90ee2) (q (ReplayFast.packedGroup 6 0x241a78439105a476c8e18a6d042a006c0e68f7d2be60834605857f0c5a18549cd8a732cde0e741cf8393073616ac1d888ad05ed0426041834f042a29b42159571003606049cd8009069e10e441691db2386085421581cd0212305c7be95f31a2a08349df8c0a830310ac539966f0726417a084c42b0a89020e10a842b14da55c400d80091752495c20f81b30ece085421585e9105620bc4118871244a0f4c977857d05261af4038820f129100ee041803b112e220441a801b02125a2c58e41098012006c0418363112e220441a8439069e087a01dc01b085608540da8109112e220441a88790c3e006c00481cd253e05fc01d8439083a0bec9e8820700e21af41608181036b59943f5418187ee55c416f95048213225c440883508720d3c00d80091df62e62041c0090106042459a836316c5042621487710036072414a40738ece06cc543403b912e21dc8e1861f2476002200dc009039a01cc129803b0706006c1a5889710ee470c30f8109078a0bbc1b796012bfe4f9420c87230e3e081c7a38f651ece3d8c110822306ca19c427388a1103901ce0848a6d0077006c1a58897110220d4084803b253e10e4b058333112e220441a8009087259ac43b91c310ea213c091861f00e60cc459b837116b900ee084936b0e3a009439181c9085a006c3b8834b112e21dc89788790c3e00240e68b6723c606d44b38259041a20ec0c087110b1a0bec223849309d9006e24c801b001207341298431069659ac20e8f7d041a563c0848771112e21dc8ed91c310ea187c31882ef06de5804aff93e50832296c38f820702223d9c65a8f630c6e088411186df09ce0a0c0be803b1e0912662188a6d021110c61a580092cd6107444b8881106a10e40e68f7d041a563c084877110ea213c3cc870d0e3a1c9c38f843104a6016c598929906ae0cc458789d327e2290c31680f108ba37d44b78160886304243b8834b001259ac20e87990e3a009439181cd1efa06d41064371a76605fc6a3434b82120d2c00481cd06e2094c02d84191e9e3cd41f6835316310dc60848a6d06970d2c00481cd041a4fa47c0434b821200240e6834b06c625c4aff8723036a094c02d8b348697042400481cd135e57fc39181b52c2e2d8a0dac4292bfe1dc40e48b6723c6259c12c8113021e053453185911c820faa0c2c27705b9042e13d8b748213042444b8881106a002421c966b083a06140e683310656042c0da425f80e2025c04581d9049606ac38741d18d7a0a5c3b095548217106408582531cda5234789410b88320854085957104b23c4a0dac109112e220441a8009087259ac195841d030a07341fc84192b9e3fda0c2c109112e21d4091800924b601cc0e683f7110220d443c92252cd610e420e929906ae0c94198832b030a06d49d9836302fe06ac5a081d127a22d9403886bd291a0b7a0dac9f116520854ab88fdb1d023fdc7af8f10830b00245b883631709042600481cd0106042420c8185036a042c1298370836b09645e58a04830b0fe412f8b82821710ac10a957118f104260418009021209dc0d9876724ae107c415882f104621c491283d32aaa15f414886bd00e20b72084c1cd07f2495c20f882f0832227a041c00901062f4c1b18c16810700242f491bd010604240bf8b58821306cc3b381cd07ee2cd410a9257085655c44178871244a556a041c009039a46f41fb85e901060d8c0bf89ab172d020e5bc8b35042a107c149842b2ae23fe2004c08302160d2c0da83f30012225c43a8123030a108c2184083836a002444b8875024606142118fd3020208241168881106a577424c88f3221e21dc8e1861f01060d2c084809f093e2e94111856b259d127e1a5810b013e0fcc2de8009112e21e443885e104ee22620dac185036a0d2c08583ef0012225c2118875024610c6104822d035647920dac009112e220441a818508464a5c43a81231fa60404104849911e6443c4ef8b7f1956002444b8881106a4a5c43a8123041223cc8878b7f084657744a48fd30216127c20c8335065a1c748074185836a061214bc6d31d221e620dac10b0696491414b81b487cb18143788447182a088a14bc10b0012225c440883501060d2c21c83f324ae0d5c1a7833102122c7c04f841904ee03fc74b41b5a53e00220c2c10b069649140418009112e220441a8433083e4a64588410b821606120cec3f10bda33b49424185830a0024041834b033a24ac21495ff2c024a64b058723161e2cc41f891b906fa3a440da8297013e0b8413d869908364fac83790711b62123c596429784aa376c4e941b5869e0d5c58e89d304f649720cec1852bfe1c8cb058009253e10741a581c10ee207543868897110220d421c887910e221dc8ed881f10ea213c2f0808325320d3c1988357033a06d404f83f107ca0b841b0837d04d63a441c6827b0e8e087a0dacb1b2ca62c520cec25513a204841f88e6a830b002493a81848317107c1a78b1e830b002444b8881106a020c43c887110ee476c43a884f0866107421c85e1136a495c5a09625249e0cc419987610b7214bc3cc871d1675042e93a8008821309544ea40cf85921cc2004c0cf0696491406787cb01060d2c004810b0846593c0848c17069e0d4c3b381b7221e087c5cb87e704ee0fcc04f922d28060b62084c209237a0d3c1a98ba9170609dc1f9809f179e) (ReplayFast.packedGroup 6 0x2ce44dd8f7d28a62e645478a9f076a2d1259ad1e32c1626ec5a38f8b1bb50e9e2f0800904520824a0783a7130e21d4b0589b9024610c49a043a7912e21dc8e1887502460e4e0048d891669097e177800913222d4c5cf8b4b0fd610ac10a957100122a0460181b30bd2264c4c882ef24be30c42bf8ba507260e9c1fc8a73273618543168c2716aa22cc3e8921904be4f725d2c0090366497c618857f05de2f1c5d28b55184e18b430a939b2062408c1958fda974b1d9c0d988b30fa248642be955b0d7a01c44c28b8e96a7002454082ef04b228445a98b4b19ce1e3c92380650e3a1c7c9a486f32d692e7e114968e930f18ac4c38bf68c8b36240db86448ea717ac67e45aba24e2fda1cec62d08be1d4c90385ab073a568a5cccbf716aa21da5c2c5eb19e52e0e316943e96ff4eac1114b798ece4d4a3f1c7e324dd2dd65d38a7296e304345b8407780ee164403d8a2c96a32d9c5a84077839a01dc2c84b7188e6179431a81b70ece3ab49a34b05960a00246174b63969a00245544b61841a2c22031c06313692a965a48009154926ee4eb800913752a7e5a18009153d2d7e504800913892d763e3851896b3008c5204b53984a36225a0cd1718a204dc6344817902e3d341c58f009677272c3a589f2966f085c20b4b35a61e27fa598d34928292cb653d83b514f12ca61928f1e964f57fc5b3870d246d2c963b391e0963f10849634b1d86fe105a58dcd771e72124c79e4b17801227041ad8abc962b04cc09c8d50962304dc6f14b0f96aa2ff2547c20d15d1188e31193b695132b9c4e1854d15c91e9627387a4894f19dc25387cc950f1254a7587cc8db3120c36c4a59835e178c99d49dd93ba296240dc3db103515262a485550a96306a531c54d0ab230b2491ca6312452a160a3962094b3436c6e4849321a52956191832b2071294e52a8a5314b129d6021828c94df0bcc7284a638012264252fc1c32c35295652a8de694b33a34096907094ab38cc0998e5094a704e40958ea4949b333468882fd18dd292e18a80b726b925be4b78d1092a7254c6d88e33026e41c22a4cc1f0a9230b24e8d6af1c0123164e888c51fc9291e0a48a4694931cdcab3492b92562a3a523c067047e56b249fc93f20b923ce4798fa31b620afc83949b7847e4e9a434c869136e36c2522c0091415290e35a8ecc947f094c7b3494980165ae2176c2ef05d90c164a48304947b3aa417a8e869477054c9f94a1f8ce23c2c370934c940f02ec18493b0922f177c48b49b7936e41c24a0c9411e69280601794ed12d5260602f91468673260419c49fb82a63d9a07ac2ef01e9125e306849693a323144e88fa292e301644b849f18c1a4dea4f6c1bd049927a627e918c93bf5a548d349dd93ba435424a8dc693bb12342478dca93ab1714b3949d3a802159cb1049d1856236c2182c3051c6526de0988e8c936b07d40f085d4935f0e5439e49ad802a0034056498fa2ba1d3c8ad497d931e0d5c1a989bc92a725f44a949ab943a0fda4c7cab106aa270a4c4c36515d9260e99c824c9303260474383231d0526061938c5892fb04ec09a8e5090d321a46e481331ac525064a08e6c81cb010ca8340e181c2000c0724971805602024b7c00518dd254e6ac81391acd25264a48d590256358a4a4c12f026a379a4a2c2b71b3d250e6a18d390b12326a4a0c12f1af524fe85682c11b7924ae6458329064e3aaa47fc2ff21c510f6030803f02aa10f2479c8f31b220b047e548f3857a0aec6e548c5964e0aec1578d9e918337c47b348a18d3e1a9c80548998a421c4a448c67d294e25aa441d689239121ae241846a903b124c40e4869827604bc752484782ae3d9a3dcc8470f72528a423c0352311037618487fa816700ac059958b2bb6037241dc1f304b112ae255915c9073019c41f481d806219d495e93fb2979206e1ee85d4894f1fe441494bc887b5aec05584a7096e10f23edc3dd2b551f2e01b813909ca4c14072444d806e0c04274844d22a203923d2c0e522a6535a3cdc69126e11c4615696428b632be40868aa08b2326f45118079156516366018293171d11266138c310892307a2c0c675297913b601f959a893f041c5734499937229e403d8a4e886310c4081810d141910c64eb8107168d0e6e081810d13910dc65508a9f08922a921b2c74515d10d2e0118b4c852b1d1453f420b82d23d9a0e8c2fd1e0906e617e8c46836b05b4a32418b8012034406c8a0a82eb1c6c70540cd866e4092041c0f114b100ee01d89e100fa282201dc07900ee2e1a00dc84717d90026004961702ea225c440883508720d3c0ba8009003659ac44b8881106a10e406681cd0106094c01d9299064a0cc44a495ff07da1c5478f91a11cd505d600d8083164a0d3c0048439105a03340e6825316c63df45aa820d16ae15fc31695ff0e2a1c7c10c8c7a819b033444b8881106a020c00d80092cd6062c21c40cd8106006c00485e9164a24fc4a18b3f069e1d9c0d9841f24ae16047bf882b105a208c8e181b9079e2d8c004817d02ea18ac890881b0f4a03341058222810700ec04189b7085608545369571042a10acb328897110220d443c922510e2006c00485e9039a087c77d843925323df44a98357129208344f4825f041e0744084c76b06ee296a041c03b14da042420f8083182d06062e685cb2ab9020e084841f0106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac9b645f7852226622fac555141101fea1b857d220a01fa2eec70701e215c44f845d7924a00244c945ab9806002456f454581da15122abc55318451536394897a8a8b15cc8a444f39696002455344758c1a2dba20cc1bd17550f8e1498b38876b09a41338a7286b7099c9d7913c85ef18744f740fb85ee0d6c00480fb08322b021d9c5eb07650b0e4ac86c700f622e43ff82c28767028c70f86d7098e06121cfc7970e610d6e07d835b0832087a1b2d5f716420a9c35a936a86b70d6c17b80fb17ee220441a839f06c90eae12a83a980b626ea1cfc00924ae10649228abc86cb00244308419152d0d6e5fb8881106a0bdc00480fb24ae10645368abc85ef03ec20c807483af533c39840fb81f6075c1ad82f7073e468c1b242f781f6075c1ad83a900120bbc49387eb0856085417b8ae0875300245cf8aa886b7075c07d82ef06b60d3c1cf83650bc2002449387eb15c23dfc20f91ed0e7e0e3c584861711850e7e07d81d700122c2a1b2c0091552491488e435b873e075c07d8009146e273caf18aa883af03ec4ca8c3505de2bb41ad87eb08560854602836523462a0cab8889710f221c491292190afa1af4038820f03ae2e421b2c2ef186a2bb430f85e119ce284c08080d11f16459c6ce855b0aa630a46108da516090d6e07d8c3515da2d341ad924524a630121adcb4d150617741ad834b8696284a1adcaed186a082430f80d116fd0bdeab883aa81f70bdc07d930706b5062e2ad8559183103ee07d82f717ee220441a835b049e49140c5925717ee220441a82ef162e10e20c5c2f706b6093c6738101042a491407d8bf710ea213c0c589c315aa0354572836515d215fc31683b5155618545718f8f15cd0d965fb887910e217848cf435b81f62fdc44088350bc2187417b818b248a0d6c92b8c3f15350d6e5fb88750246187454e8ad5220618142d591d10dea1cfc1b2896115c903ee17b835b260e03ea1cecaeb00b62a9a1adc2f7031603ec1278aeb19ce2734922842b06b62b7ca4683a881f70bdc0c58aeb154e491456f84212ba606dc21985f70c0a48844168afd23b6188c3c580fb160d0e4e2a7844b020217ec6b742f785ee062c1ce8393042a29b4215957115be0eae1a783a9883e15121cfc2ef04b22dd21cec2f70316094c02d8aa7072726cc5fb42f787260bdc0c582ef120e28ac5cf8a9d085608543f5957115aa0e7437a839f15c90e9e9ab8164873f2fdc9d0887915d221c491283b5243215f457186bd0d8e01c41078ab0873b1d9c2f0861d07c60d9430e863117ee16ac43a88790bfa21c491288e52432112c2be84710d7a2b8c038857328410e4e17b818b0c3a0bbc12c89c31f162fdc43a812307262a74673878f269228e21c9d13115aa1dc4aff8a570e3a2b9a06acbf710ee212430e86f501aa15642fa85aa85ef062c575425f96aa24220c5c2ef04be0bdc8d1821519ce04041c98bf710ee2d540c5839d073e06321cecbf710ee476c89791c310ea213c3158009276e181430089870446032c1d4856d0aca2824a4f8a0c83172fdc43b8b5523b6470c08091a30c560024177818b1416088c30291d10c461cfc4d088c30c163e2cb3b85530ab6308c4518c1887270bbc17b82150856599412f91a319ce08940048a1101a20e4c613839d18620e7e2bf819b0bda18b490b8615073e4e6c539439d8c5600242ed8745073a470c8ed9666873b491460188b326050e4e0688009132618ac37a83a70c0a175c68f85470a9a155c2238c2d183e046c08c85ef08ee570c25f42f784be4914004839d07260bdc1d58b3881b31bd406c862b0c7221dc42491db0bea4fb21d5c7670bc200245fb887710f22d544388b450ae211d40cd85ed076a485c54f873f07560ecc4ac877716261af492e447597ee21dc8ed912f238618ac00488eb154a47441d48605241d0bde1c9839d0bc20bbc12f92450c560024104940f10ea21dc09191c3225e476c5aa8475044605cc06595590ae20ea40c685ed242e18b439f83ab07661e24378851b27360bda1c9c39d04be00245fb887723862d541c989bb168a03444c3821d0c0a05cc8e8873f24e223aa1c9cbf710ee470c43a812304be49141c9439d84be4914315800918062d2c104839d074e309c2b8930f0fca1f9c8e1912f23b648b41108223116a05cc0658b8f07e6027c0af80ff07660ea49388c308753176c3a2885d0b150e9e315800901b21bd433487df0fba1f84300884b119613cc3c484470e7e1d149248c30873b00245a582090c8a284212fc25f074e0e741d4842b042a55c4004889710ea21dc4278b5516a62d6453d857107ca15fc596862d12b6185459a8a7c87cb225c43b91db238618ac004820d052a4edc99f83e50f112d6644b8879244a21c421582152cca00247be93f5237e48642be8a8f02e61cfc35e80712a6e083c1fc898517122e0c90b8e910b8a486a5a9c89710ea213c0048bfd14e215c47be8a8f0afe18b41da895b0c2a2fec5ff8b358992153c2939495293d0ea65cf86310012094c5ac8b39112e3df443a887710f22a3c5aa8871244a2d1490c857d0ae20ed454f844b092a32f21cec25f074e2e7c7f68009085229b41298b591266225c7be8877151e2d549a88b450c6e2e0c1d4839c874f097c177800904b20e9c59a8b5316eb339c3c7924700ca4d2438e871f0de62dd25a9c0091482) (ReplayFast.packedGroup 6 0x213c21580d90f16154c36183b5044a03ecb3780c1004a065c43c8845248a066c2f6861f254e21f43a9873f27a51d4e0be842723460ed46738101037a10ac06c878b0aa6089407d966f0182009442d8377042a066c3a98b85004e56a43b78f230cd121f644b88810f8621e443885e10c3e00245fd9303027e1cfc90b844a8f1705f40de842700120ed411291a319ce03ecb3780c1004a065c3c58b8a832f17b443f819728d51e2e004842702fa49145ff889711021f0c43c887101b2468c6738101076a256409f8c1b0c86308a06cc42702fa468c673810101f659bc922821500120ed40cd8a1313fe28342f0889710ea21e44278871121228243218a0b2606152c06c93ef0e7e01d43868b85107e0baca3f921a884f002443e95530bc2225c43c8871084e1c7490d87610ef5109e0be889710ea213c004887d084e468c673810108561e2c0c68bdd186630ac2ac84cb0ac22c9c600478b912e21e44388877225e21d44278009255a1e2c5f085530d864b9243ec42702fa468c6738101037a00241da8215044a491443e871d243617142e78dd10c5e49a4a2c8197112e21e444088710f8623b40c68c01027e2e32476c17d037a468c6738101084e21f438e921b0b9e37442e28009076a089410a862f24d251640cb889710f221c43b092451326225c44087c310f221c400492e5180a04fc614487d82fa225c44087c310f221c48d180fb2cde339c41c9245084e0404004883f00ba21f40c68c01185623b409f865f171921f60be91a319ce03ecb37883f00ba25fc41c8427020221f432f866890fb05f48d18ce700ba25fc44b887910e221d442785e101f659bc0609245044a109c080842b00122594361887d13274b945c8487d912e22043e18879108a21c42f08009076a05f495392e5180a308409f92ef0bde21f24bfc17d112e21e443885e1248a109c00485590aa606344b2cbff233e30ba213c17d234600244e584271426178444b92450e8a21e44ff8871260525861f88684874b0e941cc8b20924b15844ff49098afe527c69184c9277e282a3c5c0090f1523be4ad847f25e123b67c58d00830f061c90446698c3e002403a8f8b11d9109e00489cb13e62cec8ec4373837a109c1f7836f06e619a243ec6bd185215b44b242f1842a06f412791ef1812522443e961905e2009c04f822507e91f4e30f87d28f172f6c4558c2e8c8717bc2b6862d08a6111428b89a512fd0d961b28b3c8c3303ec528444b98322ff45c48c230ece27620cfc91b242505fe0058017033d05f60be844b02fe09649d981ab248d112e225817d001218620bec00902fa29940bf89f304b2086c43c8871244a112c5e48b7716e61e3c673822707ee30e2225c17f11dd0bee13d866c85cf1b846d382e683030024ac78c0482ff112c0be861f001206041fb864302fe086c9fa82fb10f201c410a842b27a255c435e898505be2df2321c0090896060430cca710ac22a0a0c0c44b02fa0724216877126d60754386821523c62d9c0808151022e05244b386430c320094080870d0012060438f86390f16563c614478b8afe1dc428c944308be45946a486368c3305f4225936b0e1a08545b38101022e1dc40e4842d12ce190c10d8877225e05fc30c820c8c87002453e88970c7221d443b8a7b109e44bc9568a7f0afe18b430a84c90a4e510c53c444b82fa0024532821b10f221c4912844b179215f490c80710d7a0fdc2158215001255c44c282df16e5112e2158215001205f4532821b10ee44bc43a884f03921dc49b58b670e1a040408b896717b618e45ec8be10fb22f742bf862d288618547b98bd6852b1c745ed41818012563c617417d81f659bc0be8259205105f60c080fb2cde0bac174885b06ee0d845368215085655c400483b5052a086c43c922510e221d4411861f0c62049c63c8fed07f2190c48481b3243245e42be878b0ece46fc339817d07a21b141958d0b089524265be86c117f649fc4bd8985050205344c1446588ca1a6a14ac29504b203ec3b6d0292cdd0a5600485e1042a060407d8a83085629b442d957114e20d845fb887510f2208c427887118f20fe4527895926060f2c1498fe30e7e0a541998331291e1db47404643885603ec125878f050203b432148d9878257841de476d8202045c9f88a7c87cb053412c420fa2ba23620c0c0fb00120f942f1821b10ea21e44118871244a08542158a6d10b60d84ab88181180a1d9c90c857d0d7a4a4c038820f1721060610a80fb030259bc004842b27361854536957107ca086c43b807516aa24245ac876c9213086c43b912f0c5a1f6410643e5801201d407d861f0bc20854215966f1196060412c8a8325864e6c43b861516aa29ec31683e48edb00245878c04830310ac0c0437386e61db209fc0d30ab217846088ce3027d232e3c78b312cdd1dde0aa89d2816704a4059443d859610f2222c4450eed227e07d8ba090bb052c525481d85822072425c671297905ee2f7817a8fc303ec1fb47a181f61e82072c2c701c913b60a384ec8fbf03ec988479b81f64c821e0c0fb07810ef607d83bc878703ec1e143bb81f60eea20dc0fb0835198e288879a8b6703ec2d9419f8cc6067a3eec6531a491c3e045870e8f1703ec44f47778e36280a37ac58514cd1b1615c8c928cd303ec921464581f61b1231cc61b19ed188e1588a1a8bfb)) (q (ReplayFast.packedGroup 6 0x9417d48ef804a23ba5a9c0252c8d2cee0129458832f00940cb43bf804a0efa178c02505e10d6e012835a93bf00944ef4b35804a5a524c1c02513052cc60128f2282eb00940ba4b2f804a2db2591c02516452cb60128bf48f8f00943e349f5804a27d2548c02515211c3e012870e964300946be4b17804a44e2587c02527b515be012856e95fb009499c4ac1804a38f255ec02517452aae0128e40952f009493f4a7f804a3dba482c025120918de012863689eb009427a4a79804a553a0e9c02503a5299e012952e94cb0094a4b4a51804a4612125c0250495092601282488dab009436a49fd804a499a4cbc02516d125d6012926292d3009489e466d804a19b2013c025004d24d601285710c5a15fc7bc492d9596004c59748ff9f9623fc8394929804a2d7248ed4c70e61245e2e885c723ed242e5a280091541240e01285cd00ca46146cb8026920344445b3949c91fb00942ea9695047644b247dcebd125a3c0a47ac2531d7a3c0c1c58f5c830f002447a8b8f171a061c5c348f5801223d45c748f78eb24c6247ac009031a54b458948e986523f02473cccb1a6a0e1c68c48df81f64fa2468ce4b070e38fa3bad037070e40b2134ceef213a0e2486641b9910a316c0dc8e4b070e383a0eac269124625a40ea88e7120e004c9ff893283ab09a44ca826912d2248c2b081d512e509a600488fd0eea09a49ac88f484d30024114826704d229cc47a47758012249a335c77104ca09a421681c907d5199e00489008caf099c131916927c601d218dc31b1f3201d22ebc82b1066048c90289fd0461110e89b87dc8883009413393ae822b11fc08a806e82ff0064044817f03f50ed65ef800915a105fe012801502fd01fe0d9807e804b009446f8996804b175c7f680250cce19ac32b8e912c16110c080844104aa234449a890b076a25d2220c0252c16175c00987750882087c48148d18012016c47b47759fda096446885d70eea004c8f1890b123a240a46fc0091251235e0db891691a323a400488de8fd712346eb477591a2002446b431f98be0c7c03a42e39f3e3eb41c48ec682d305a47b382e31e41157600484231531087e2f0855c80eb294410f80750eea108c54b477580ea087c3ba841f15791dd647d87ea843f2b0403a8775043d297694a92b50795294600480748963128c25885d483ab1dc40e0842903a9292e613800915f928e60048af8839f1dc40e085ed0afe073a4a5c9910026241a47ec969001223f240dc06d103523e64a5800911f1286e13393cc942f2c4c0048a94941b283409581331c89283674d81391bc9282e71d8bad1b46364a502c3871e05280e9cd861493df15fc31680ef22290e861d183a093b3178c2ef8a2c93a715c467443b381f609dc74283b323f126ce801906b055e0ad415b8fc31b86473486549a58c5a0b924ccc32f1fed264e0818107154525fe4e38013142d259613d827909e925364e0801314091ffe3ff8bf29263024cac84925804224268c2802708220dfc79148ed811e3382471c3c302da0eea46ac56d1a6522e63c08b3c8fff05cc3224781abfe52cc5b345418ece15023bec7670f0104fe3be88b90ffe04fa161c355058521f61498a9a90170eb4498478b8a0629723a9c73b072d19a615282a30cba005c1c0402180420054006801d077d150614983d088972abc2b08aba884f0e0449d43bf8222561a1dac1b72c050e861d088e30b510e962f181af2b7505f618090708287005c1df413f86aa0a4c46a40d981f631fa009c17d037a00242138013042a03642a08143076a10ac9238ce70e3a582c4ad8101243655c43b0876f0ed6178444b8879110221c43e183a5132e3014614813f0efe2e4435e8de105f6156433442fba2721c5c17d43a581b205f400982152c16109c4ad8009028617b43a941438a8227ccb05892514250366009817d084e17b42bf81bd0c3e002406c8127076a10ac67381010286154c31e887510ee21e4440884f109221c43e186c30bc2112c5938529074a11c432185d50f163014614813f2cfe1dfc5c8844710151e2e0be84270bda187c06c81430aa618f443a884f024e339c080844b00120ed400983a50c862c9c3a9c7d317b215845fe444b8286109c00982150afe002430084c9099618543168bd9161a30a21d2cb27293e2f5c5fd85611841050e06c812719ce109c00483b5002605f42f6857f17b630bc2b087d317fe308caff8ebb0c86459206cc01302fa109c2f6857f0012468c6738a1313e628340808bf70ac22c3443a89ff0c02213caff8d651d75004e0be84270bda002407d819b076a085421591a319ce216cb37810106ee030406c871d12b6486c3b783a50896062c0a186690ea6004c7f5894d01ee1cb4b044753844a085407d94591a6e3c8a225c5670cfe228c7f592630c161cd20a1c42702fa225c44087c3074a085406c895b2346339c080800903160d540a18c1100f630621d2c427042a05f406c895b2346339c07d966f018206f42159245044a00241da85ed1426235c4ff8a0b0bc2225c0cb887710f227845aa887112b24bbc03a8a090d7a38f49e240d9884e05f48d18ce701f659bc0608101037a216c9228225042a00241da861f004a036444b8875109e065c3c5887d08961d4c1d2883e889715fc5c396811a4613249df844a90fb109c0be91a319ce04040de889710ea) (q (ReplayFast.packedGroup 6 0x26fc55681c926d6478c5b3960b2c021c3c38f872302922b349f8892d01060c7417082dd080605da19ec0fb1656002454c42f7a2622f243b88295abfe295c14a41778e1a08a40ea8acd15a618e44968519088e4cfc567857f2886117c66c859513e902162f0861d2c3e1d1c43b887905ee55ac8ed88710f0a1e0c0bb87891d5e1de41b686710eca0212094cbbf1bd204a471b42479d1a41b419e9024810f2c0451884671599020e1318571010e091c38385dd01e211740af8083073e0b544c1879713a5020e0438571048e03c40af8083049e11742ee826309f626b427fc42b130513ee123870701e22ed43fe80fb063e0ba40438571048e2ed4229875508ba1774131879713050e7e2b88263002a00740748df51252057c316839e88bb0124021815e84ff1a343984247810e091c5454275883624aa123c247083603a438a82ed2cdd091e043857102be091c13a827f256e2dfc1cfc0a322b509fe38f8a8a84eb2f3c2bf862d0a361bfc10c42478ae2021c20d815f00860c7c1db82c708360ce2043c087048e053427f4247821e021c383827f0a1a144c37f86930c5a045c089857104c6091cae593eb02ca010c1638275051d0dfe35d866c84eb18244ba85f104e9091e13f80870a261c1c349857118860592043c27f0c5a15c4131808708360dfc1238b7f0a322dbc5d4839e848f09fc316808708360dfc123810f04c609f457e924686ff052495b831f16fe456c5d3829a86f300240098c34848f021c13f860d0ae22fcc28c8be30d1a091c398408784fe18b4087811304c62ed4028869922b6009c1bc82770536021c12781a31aae098c1bf8e9086f3043c0898263176a014427d802684ff09fc1bc845d176a13ee3fe842b01b1117613f8379001e0edc2b8826316fe0a2c28c868d02921cc43cb824a876f1a4c145870686f315c413f826302261f1c087802700a2010c5da85190e3e316c2698165047e2e8c3cc427f821e044c2b8826309f609fc0138051125109fe13184fb0ae209fc39886cd0d1a0de435084d30cda184c16a810f0226003c147845d047e2c721bcc113021e13ec13b827d04c6009c108858512ca09dc07d831f0292082a13fc4fb021e044c2b882630dd22cd407d827704fe09f45d38027063e31644d18c670cda25d41bc83b70e79319e36695bc966b1c6427d86a10c26091c13d827904c615c4374866d021e044c0138797163b24241838b1c848f044c2b8826317e61464494814903861e5c12346a18ae21a845f985148dd3043c08986e918cd13ee27d85c50e0e15c459a93c91766010c0b2823f2c192cd608780fb0e0e076cb3743b7876e3b4c6ab44fb821e1c1c37f8693022e044c2b8826318ce183c27d93eb09fe010c163814d051e25d413acb3504ea03ec48844ff8226043c38386ff05da15c463c8c670c2613fc6344c79821e1c1c37f82ed0ae218342898c6982ca08fc20d841298cf4fdc62dc263004e1f1c62d4c5f8e3e1aea62dc0510a2d31661d683951aad19d633a84930d8931460b094ef02bd24d68ea91f0804b18b42b584d1281a24d4012954a989f10ac1df4a0380d2009a177c2ef28e125961778a0280eb259403a4a1b943601d24e9c9d300e90ece1d98074988f4df403a4909921201d2492c92500e9042e085807485f70bec03a4b5396a601d230cc61900e91a8635080748f171e2c03a4021804201d21dfc3bf00e9236646c8074841f083c03a45458a8a01d2465c2ef119517762ee807490330bbc40c4a4385de290a622c2ef1b152526177894898870bbca714c4185de53f2606c2ef181930fe17793548e2f1c5c03a4083810601d20c2c18500e92cc6598807488bb117403a4c3b98f201d2596cb2d00e9076e17781da840b0bbc1024c3785de3112612c2ef18cd247e48f8074982f0bbc64a4c1585de320a609c2ef18f9304617793b084330bbc10c49a385de268a607c2ef189d2226177888898170bbc78c46db85de1b6a603c2ef1e59267e177899e8cbf197c03a47558eaa01d258bcb1700e92fe6177923897eb0bbca0b4bb5976a01d21d8c2ef07612fce177932697e34bb403a4be385de4e5a560cac100e92f4e177918695572aac03a4bcf85de4e6a5e5ce8500e92f1e17795f8810f021c03a47a185de1e825dbd5c100e92ece177958881f30bbc07c4a7994f201d25d6c2ef29e12ea617794fe974f0bbc9a44ba585de36aa5d1c2ef176527ae17789ea97430bbca334b9985de4fe244fc2ef113d2e0e1779144911b0bbc44647fb85de1fea5bfc2ef22950c4e1898074862b0c5403a427984f201d2140c28100e90a3e177828e862f0c5c03a4311862201d2184c30900e90c36186807481e703cc03a430f861e01d2185c30b00e90c1e183807485d70bac03a40eb81d601d213bc27700e90a26177828885170bbc145428785de0a1a380c70100e91c1e38380748e170bbc38540fd85de03f2190c32100e90c7618e80748e131c2403a427b84f601d2382c70500e90a16142807485070a0c03a4319863201d220dc2ef0835039e073807481db03b403a42e985d201d2078c0f100e92dde3cb8ea096eb3ba40134b6f81de092a3bac7751f2d2db64f2801313792da686e8fc905fe41c25aecf671e0a0bfc79a4b598d4652024f7c6eb0cd9009601289ee92cb00944b24a1b804a286a484c02512112496012892485f7) (ReplayFast.packedGroup 6 0x77401a80ff01b60dc418783170e3e07bc7ef8329203d07be15e81ed008219dc0f794a3064638b20f7c6a50ff220a419686c909064d8c1978eb283bb0dc418781770e3e07741c3902b21260cec7f741dd9fc2416419d9020832b07b40f4816481b700d407f830f062e03ec396871f14e657fc49483f52b960fda01ac371079a19dc1878313062e05dc44288d10eea0af401a94a3016a1fdc3dd8195024e203c00480da832b0dc407d81d5032a1a742f8419581fe0c4c1e686bd0b660b8402082db062e0dc40bb888511a219dc15e94a30ff220a43648483032a07740f7831302ee239c07d81d50d6e17c698c8b168b6703ec18b8313079a0dc40bb888511a20c3c3ba8677057a528c19487f910521c1c0ea86b90e5a1c7c98c8b170d3a1b2486281390aaa278a1b8c71f06e203ec07180ff0b660f3435e831301ae17c42cc86ad05c1166607d87590b32035c2d987b90fc20aac0ef91748d5b57fcab145f1854e0a9440b881b0d590dc618983cd0d7a0dc416d85f101fe05cc187871f2bfe29cc4104683892612346df4371879a03fc07d86bd06261a0c16e81ed06e11a0e2f880fb01c603fc0b980fb23260fec1fa81df07d6478c20e86e90f8e24640048b128be303ec07f85b3079a1af418982ad0be223244bd45f1855a246c156899d29590f3607f831301f61a0c39485f1055a0f342d9891b133a2a346e0499d81ae535248dc817141d0f36156817701f60f341c3909b1a42283c0f89278879b0ab407d8d4d211e0f3415d8a0f1bba07bc93c45f18e5217c40bb891b070e423c187904d06521c7c87b491b8e520c3c82b902f06521c7c85245f18e5203fc383830f062e36b42f890652176391c819891b21821c8456146ad83aa01ac03082e1102e1adc5f78737162d17c62d986830e5203fc07d81d50be21ab4036806b053e2c5c39b85d5102f16643ac46ad8d0616cc35685c50ba60f74a1546ad8d0603ec35687b987b25832356c0d7055517c607d85f101ae0a9a2f8c70501f61d5c03080670e0e36b432e82a507b21cb4383830f062e17c474484c1210e38e48428a151b711a0e394881701fe1c1c187831702ee1ab482b8e39204e0e1c01a80b5211e41946d690850d0613944ed8271133a1ee43fb848300121eec525818b01bd276e18982ad1193221c0f6912a8d5b205c07f870706260c5c0bb86ad1fe638741c3901b1ffe36b480a891b055a221c0f692788d5b205c07f87050e0e0c3c0bb82af1192246c191902f070e1ab248dc139006a1a0c2728271101e1fdc00487bb01c1232618783171c520cec38f8e5a902f1ca43788817211a421a40bc8170e5a405a40bc30f06460cbc824872120951ae64648b8e81ff03fc1878a7281ff1cb407f4131826604b46aa4129826204a22a6cde902762c4207fc31302ee03ec07f825311f60dc6b0783f681ff0dc407f81c10b6603eca1a87590e6e06742f68bef08520faa07fc31301f603fc2a683f511ad13ee27d8e608a9b03fc3838313062e03ec1fa86b90142534c2a688168d7305dc62a815f29b61ae43e386e900122df42b08b908d7317dc66140ff86260c5c35c88d718a2027c07f48d782ee095447d46b9855a0dc42d98707061e0c4c18b80fb01ae1d642f686b904aa4e3415587290e3e0b7405296b11236471a420c9db1e111ae6ae58c5103c609b43948de08c9715542a58b4e86e30c3c539831302ee0f8407d81d50e0a1c04189897513ea05dc171896d0e0e0c5c129825503ee078c09395ff0e5a1cf439483f5055a378435b86b90afe32443258e1f108237b4341880f00120cf41b8473d8e7a2c5a171c2e311ae3b5c1c38ede91af0e1464b48419a3a0e1464e466987aa19a240bc6e90f8e00245898b7d17122e1c21288d6830f05dc0c387c687c3205c1f08ec490431ba43e38009162620845be47c7952a0cf455847bd9b1e35b41c58dc2857f2a343e382bf1f4116267ae8a051e89038e39b9434806f00dc8bd858910821ef40718acf8012063461849db9d860e147a549ad82a2095a356d0470d5a4132496c77107d524a60f482528f8f0b0454647838f063f547d983891d9d1e0e3c190a3070a3bda3c2cf3b1c0604ac7394783870e0e2c77245f5aa2e15642fa476595ce0cf45514755943a095a374cb19067a2e3a350c1772a5a06322f8c31702bd144e5ad833d185914365ab833d184d13ee72e83851cd1119e4ed833d1421113e6b48d8c87cf397c73e83851d250e7e99983e6867b113c233833d001257fc386960b15762c14211839e889f119c19e886107e207043b88ceb0852113caff80fb03aa582c31b82970e3e106c582827b05c2108c086831d150a3a62233c423258e05da1cfc353021a10d4a99882b0c06048c427958525710cf619e800902ee4d64570436d8326009a19ec00902ee4f0c58f8b0a82ef03ec0bb83b485ef15cc969417781f605dc1b689f3073e0cf45f0861d17ee21d409182f686db0db4009833d0412187c07d817717c22fdc43b91c30446032c20d8bf710ea213c09185e1261e2f24aff960b0e1a2f6ca20810d17b24cec5da85bb088e14b4297933f0a9e13245ee8deb17ad11760098ac6873f004c1b6c17701f62b1a0bbc00901f62b4c0bb8bf7110220d42ae843282ef10ac07d82290836002456981d517ee21d4440884f106a10cc21c925706ae0cc41998353158a)))) (q (q (ReplayFast.packedGroup 6 0x3db42dd930a876b002446583b52c9e2a621dac00911962a642ae8ac90bae1ee456683b50a9e25e4a4986031eee21d23dcc00911962a6456893c32c162b122ebc00911962a64080810d159a1c7491f8ad10b9e4f0c3cc84291589157600488cb15321574080810d172a2b322aec00911962a6448d8a27076a4f0c56285ef014215740bb8ad317ee175c43a929502462ab411793eb07e2337470f86d7040e460c170847908524c045f986990f71246e00488cb153207345cf48e988e2150a465c8cb00122b143b38ad315a223a40bb91a310b6289c1fb836103664b6c43a8879104621c491283d1243246c414882b918722ab2474c009137e0d5c568800911962b1456988dd97ee47a421748d188565052465c42d039207540bb800911922b349b587270e2a1c8c38f8ad1119626fc468834f06a62ab438781c9248e2d9c42d80210292044c555807506412346004817711922b349b5872715a2232c4df90710a962b2c40b86a89197154c1ab907091931c749b5470f812e1c3c12543e596ce0f948f1449984ca126244ec38317a9220e2a88b7090bb571418c4675806219d242ac0a125f5205e3358b828abf09942af43cd84ce0f3238bc7010e2d045604481148ea7012442e42f985f20c7218cd3e306310f5e1eb8752901f012418a851101f9201606088828fd3075459647b982222cc2190ce110641199632c82630cca1c2c7cc4785983600245784773800e344417a8d3e8e7b03cc2a646b7960a154435b4077824e00ec00480768d932dfc1db85188d730dd41bd83f68d6f2bdc0048c208d674d7c29746ad976a456c5e546a981062f2a177c7fd05de2e8428c4499ac26157a01dc03b09311a966668d3f05fe3442096ca0d1c623a2c09690628d3b0174220464d8f0a19346ef81391ccd193609996348c33201479d8e73025e35fa267cbcf174a5592098d08321e60cbc80941298252359c26781311abd1816004926a8a9b09e41904129825215321b7c3fb06de0fe22f8cdcd1b620bfc6c841d19e6a074470045b3962e19b436987308b5b35cc6bb82af1ae109fe349827e8b33004c558455f816e019c013441594a21052267c4cf177e359a295cc6d189234c2267cbbf16290f3635489ee86e30b4461b43178856232a189ca3514560c4c9b58a29146e49645fb4313946a28dc3868317020217841898a2914da289c3a38bf723a221d443c8601109e21c49b4852e86270c4c38c870d062e044c08088dd0ac259bc42d8a27174e0ddc1ba8639189e2c5c30c8a2e862f10ac5b38b65145206ac3b38a2b146a28dc5fb8561083e21d40bb8afa85cf300c0098ad48547284400989c285432e9c0b040038df20b9c44e80030fe6266a0cac41b006906060bb8181054257fc214870d032a004c5b38ae702022fdc3a3887510f2474442788710c0214bc29585b90aa63abc4e1967d1455065615095ff0e1a05dc5fb874710ea4744091884f0c0a18040ca8765153a0434ac2822a832b05dc3a391d10c0a0a84aff870d0c3a0d8ca9a819514822e7c4dc8dd914f90a861898ad505462ffa0c0c3130c3a00d40bb960b0e3a2b541508181112e2c343a39535020229c443b88790c0a30048998b950bda470c8ed8bfd17f6088c3c485550fa613a426789ff0d7a5242150c17700260c5c15042a382ee004c15082a3062f178444b87472c0657a443c43138ac205da187c12310ea1fa442a958d0b5a3c5a151c17700260434150c5611671065600995ff2c021c3438e8195031a2a94615810d0c710656aff8429002603ec2bf85ed1d76073c201819504aa10c48e28e671cca0c94737419581f610a40e7857f0bda3aec70695ff0e321c8c386877105420a8c3b884292bfe00d407d81d506fa100c0ca8e90854711c407d81d501960c440738a79044627f403687d7110e0b744278b8b1c122e220cac5ed0afe070418e8bb70d3209ec2d48bef032a0fa2150c5ed0afe00d407d81d50bba05d45da862d08be19341be8b2e853f082430f89f902ed0a767a48f07070a3b02139c153063907be50d841683bf00d418e8ceb2b2d00d607d81d50e021c1401a80ff92ea5832071c5ed05ca48ac90a40db9fbe0cbc82740ad890602b201ac3fd06260c3c01a81ef01c609cc06d8035061e0c4c07d81d50b06001c58b86b50abd038e06d80ff01f60754071829f26322c5c0ef829d07ed0a7e50781f107f5038e07d80e301b6166407f427384e60c4c07f80351f42331c06d80fb03aa4c6458b81df07ee0a7493c41df83be07c435b4273862603fc01a8fa101b603ec071859883df3e5c7d0871f11d107761fa83f703da0b7206dc71f006a0c3c18980db03ba3e4c1918f9c83bb0cbc1948f8681b73e547c4833b1f5500d618980fb079a1af401a80db03ba0b741fa837101f607542f883cd0d7a07743b98c5f0d6657fa0eec03503ba07bc15194c707b254fa0f7c1dd006a0dc407d81d503de0f74150873c83df03ec1fa41dd86e203ec0ea81dd053e17c20eec1dd006a0fc407f81f103d2077c1b88177285632bc1c38cc083bb00d41b880fb03aa07741fb83dd053a1cf20eec0ff24f200d206dc0db006a03fc02081ed04e600d407f81ed0082036c1e6830f062e05dc0ee81ef070e1c7c2d9869d0646388a34ec6a5057a19dc6f9832d0ff220a43648483065e4d8c74a45b39fea0ca47ec41ef879a) (q (ReplayFast.packedGroup 6 0x107415283e28eeb05dc07d865521fa221432887bd063906e632880fb0caa43f43ba817703720c7444287bd87fe2e4c693832b27811dd60bb81b9110a03ec8c79465061a26943ba8c1d21f20aa465241b983722f045d880bb01e900ee34586890d0e1a3432a865301f607540bb896d11c60e043978723152e1b4c0bb896d08060be40b7801d01f64cb42028bc10f32171443e8143040200ec3de487d8b8a16a42e78177176a18bc30a84dd1946150c47a814921e24e0a410c2551ea90f8e9e0882110fa1634493891907c5249e1498ad490fb002419e887c91c748040bb40379c6231848358ed920c2419c27480368a9b03b42a645d991d62d145a18b490bb22d2a3f1c2090fc51e8ea9f95708f3b0cd475447739c960e2471f475381f609649bb83f68e4b030405b82f88dd73d847b48d7b1eca3cd440e8e6c8d9f008c0bb84f3154a48a454d4697880625b2320cb8f00122ae2304c02f23ce52aa2fac26304ce0c6a2c8c5d30b8a206461f820080fb27fc4e182a313ae2fa403e425793fe284c2b08a1080fb270c44b8a1080ef095c1fc8f4e807701dc01d831516be002403e85908b832a2415180130b33298c525442787ea238c2138294897f17142e784bf22f914ae30586ee87770eec14a451784aa14562cc8b8e831717d4256895b03161432256d0a10ab6490224ec0bb01f90ee637586e306350e6e493800913290dae218800907350c564dc800913610ace02e8026834309648f189bb067a26e414f89c280ff178420f807e8193023c013403d807a31c463a84e318e5029e517800914f5024e053809305660c541b58b7f05a20b4c0d080c886d70c5407d80a700a215fc9a2860f0b0a18246238d110612001c1938c870abe0daa18ac0a700a2024c2bf93450c1e18245f987fd03620b4428b42b3814e0144049857f0b0a0eb40d34093814e01442bf934501260edc05383b901262dfc18a8309000e098c3fe80fb0d323444159836a8773029c0498b7f062a15fc9a282630b0a2d4c07881a11c560184048825914d50c56053809316fe0c52049c49d0afe029c9a28263012603ec5f98311006a14ac3d182de8127127405380510afe4d14131860f0b0a182428a85c107721b5c16f84ad0126146c05d80268b83145424e80a70afe4d14131852b0dae0b7a295c60f0b0a1824256809316a6146a28ac49d014e15fc9a2860f0c1211bc62380a70b92172c1dc851518be1e7224ec57f014e4d142e485c105920b1c24e43158afe0c5228bc1a1188d14560538b7f07721b3c3ce43b98afe001c3b9846f14190c569a2860f0c12311a053c0a701f60c541d68d28873f31bc1dc8d1086e30b245d44315862a145c0534315814e03ec18a839f000e0dc41318e2b14290e7e1cf80a6862b029c18a839f8a2a032218ac0a7073e17042e484bf0986001407d826318de0c543b9932f0ea624aa18ac0fb000a31bc34b8263062a1c921cfc0a7073e145e07d8d10873f0dc405380fb1286145c1cf8157196d0e7e13185850b92170425f84bd175a0e7a28bc0a701f6098c2bf85c90b82272c28b84bf1a7638ac0998c868a2f15fc4e5851506a2001c05380fb04c617242e0831505060c9c3928c871c56130a28ac5151b350e7e0468a7886e3029c064c0fb12dd029e5138a8d0086029c5d983710a55029e1318a27151a010c2e485c1239a12f454c8307158e001c01a8641014e184430785830b0a172c2e68ac5051a19445618091004e032428b81f30022105c1c09171073d145e01a8516958f18443078585011a053c0648026958b02940518ac384b2145a54cca8d00862a64ad282d11a512a665138a8d0086098c2c2831f153202441748026953317242e08a8d239a12f465b815904b12a3654c85c10b922a342614a998b82172425f84c30e5617042e484c31532289c18f85830d1a1b2c50d4a998b821724261868d097e098c5468035060e1c92226c57f193231b46988d0d1a561204004844c951b1b5c5fc4a6f98c631dc1c48c6a8e4b1c94365950a8a2f319465f8cbb09d2145a513c0490b92170451384c30dae5842513c5c90b82473425e81550a2a5a9418892c1000e098c7158d11062228561938c86941f001c506cc6f05e6344228bc57f18ca32ec6608c8f016a00da28ac56d0c1e172430485c10a2a145c25f84bd175a0c52502c41b196d238e44588e302da24ec14a49f9a07a29bc83849f393e62bbc2ad89c693e715642aa89c493df125436243c187823b2c14a49e395162fd420d966e93b7066c2d2488b8786222c14a4683892a1a0c85c4977a21a25dc57e499d979e102a4bcc6e72d55246e1da8ac68f73049c07a40cd819a41b222ec50b2d4910de3958320852b0ed45ef83b50f722f2414a845d16550a561da84370ee22f8430e82948f730ed42f084370f722cac898812310ea587c5f04437876a246c5958ac7086e2f7c4bc889710ea048c427930f1792582caff8bdb0e1a1c9c3918be1021a5104b018bd90b7614b42a78bd717d602845ee84c11337111c99f4979876a246c5958b9f086d246e1da8ac700262f7a465c1d325e6009a3dcc3b508b91bb62a59308886f0ed44f9407f8366002421b8d95105620bc419882310e2489490283cf0efe587c339807e8af7178c2bd92da8dcb02ec17645d78dda1b9418d455d8ece22ba187c4cb0a96108c086830f0462) (ReplayFast.packedGroup 6 0x5dc92391a30856234c16b95ff11925804386961305c615fc2f681cf1d76100c1be806922ca18dc3798459176e130462685a885c703ec0bb82d72c02232421591a311a604040de9247042a07543ac878d260218dc17185ef06ca07cc26084c508aa18bc29b42e382ee0b8c58489cf0e961adc1ab908a85c717840bb874717ee474443a8879110218044278871106a1dec21c85b906ae14bc4e442d7a34608540ea85e105c6158416b89cf06ae2f4420f8833071e340c902861715fe18fc3218bcd0d6d0b8e570894d2d3a2fda16bc7670ac2470458442af94ae30ba154c4d9004d06e620d81b885333704a568d8e84af20e416e41f1813e30da0d3c1a703e2429c1c28ef883e30e2c1c38ee6834f3f5c76883891f69050e28c85390e6104c602c87ab05310456004811515524f0c58541158e8e2c7c10f84f281c728ac0098a8081b714542c68013124d02f60cc836c809b19ec27486f922a60382023c0490d1a0a3a01dc0db06520c8c80f4033808e0ff439195ff01c6013407d83f72cfa0fd436b82cd0e5200cc023840305f21c8c39780bd007607543cc841b0b8a1d844ba80f10e2e1f740bc81150372554c12b81311f524f4c224411582ee0cf4b2f826881c71ca43918047006600ec07d81d501c60454a9f8799265a101420188d30ed61dbc4ba953b0a560be43928b2f290904561fe804681c71c8c023804d01f609540a183f507ee0b5c0d383d72705021e0438176808f013415780e305c609540bb8033017a0f840f887290e46045401d80fb03aa106caff83f50dae1b340b7831d078e011c15442e38e5e0abc07180bd009a00cc0bb831103d207cc171878307fe04ec151835300122db44e683f1129a15844e743ff889e35a46dd838b1ad50c4698382af809a03ec0a183f684470474989416b885a05aa071c115017a0134019803b01f607540bb872f0e461ca420d95ff07ea0fdc36b86cd234619b40b7852b0e2e0c749d183c701da038c111878304ae002419e8aa10c9613ca12bc41b037217642a486a10a19088e0f882ae822b4c6405ec04d006603ec0ea81770d7a1cfc3cd85350eb2567c39c8737083600d43978723177257fc90d90950fc210041ff83f519ea17b418e82d7017a095413482570c321c94ad680692aae277a05ec0cb083603ec0ea80e701e229e408a84dd0c2a185c13481b90ef222cc45d91c3240a088c44b820909e5013605e804d0e721e6a026c0bd006600ec07d81d50836100c1fe80350e5e1c8c18e95ff0f324cb42e285d30ed61dbc4ba953b21fa46bc29584d309b6005c00789f722ee03dc155831118ae12fc0268f9109da2a2a188c0fb03aa0b6404f870f030d02f601d80fb03aa106c39180bd05d60ffc0c5c9750f3102f639195ff01f61cbc20d8035006600ec0ea8a7305f20f1c3cc840106221e6c3a480bd04a605fe78f8f3306523d6a05ec0fb0eb2106c0ea85ed19ea02f407380f114f205fc51d81bf2c0a0da416c888e817b03ec3ac85ed0e7e07540bb88d7104209a42cf82570c2a02f47b88445031505fe0ea817f14f10c46539817712da2ec418883e303d616221f1c77502ed0c460bb896d02e6239c3cc841d14e657fc18886d72c7a0f8a1e3c79512ea105c30991ae862305dc4b68173263229ccaff80fb083600d43cc841d05521b3435783e285530754157866c82df286c2019318809b03ec1c090fd02de3e440c3403381f601343fe8033239a00ec3978723097e069e1fe8798830703ec1fd8f1f2c8a3cca05aceb9064a3ada043c9bb067a095a026c72301f60b4c1648033083600d418391cd007607540bb872f0dae3b4caff83fd0f3217142e985cf0ed625d4a9d87dd269e43f410082a9016a34242408009010e0c4c0c18b6116f62c1a019c41b06220c1c07d803b03aa00cc770804d2b62569c164872f0e461b5c3668a730552069c3cd90910eb2567c5dc85ed0b3e064c2008a7f078e240c0618a030ba90f1e62882552625069e1838a7301f607540268035263216cc17d91af274614ac30984db01c6105c0d387950dea03ec07181eb18ba049498942af8a560abc3ee8ce50dea069a157d5a710ce110c0d142a984a63ccc78f83231e2100ce07d803305a6050c1fa403388360c1c35e80330e7e1c8c53995ff04d206e43bc88b11176048c90288970b564c3c279426980120cf42798b63043e2a6a0dccaeb01bf060457640b59daa3b641948ef080670c4401a830701f647340bb81b904d2231c05a86e12c7e200c40388091002453c3dd87a9006635b47798ed9005604d437d80df1dd6137c27384ab1dd900ce0bb8307118e0c440dc80b5006a09a43da8177062206e4019803504d20c1c46380b501f647341548dc320d642fc09a80df09be139c25590c6855303ec0bb838920a242643fe82c9064633120dcc7731bdd061e47a817682d70724496403b8076050e39195fe807703ec01d86d307e900ee0bb868d0d1203ec32a803b21fa221434586870ca619440ea8a970da606e400b82a927820abc0a185f70c8205ac3de844b19ea061a157c177278205ac442817301f61ef467a91a3030e0abc2fb89b31f5e079c44e88df2cbe1b3c1e389a88f7b05dc07d8b590bee1904225877584a61622225c1770026112a0dcc1b9083605dc07d865521fa05cc32881d50eea463ca32830d0bda299c172860d082e))) (q (ReplayFast.packedGroup 6 0x48427d864d06d626ea001c1830836006c0bb80fb000623ec1fb8429053a050c1c280b482873cc41928f1c800700d41fe81a10006069c795400387fa068408282ad02ee03ec0c3800302861ce43ab87590d2a161c2288f24800719f437080028343006c07d8f1b1e6e3ccc1fb83d5066e3c3a0c3c3fd037206840c341b987fa069e00d80fb06460c9478a8ccf1ea106860bb80fb02861ce43ab87270d2a3c9c2718f24830f006c07d81872bfe0fdc78f4187864a0ca47ba41839dfe060c1fe84031e0e0c9477e4183883600dc00d817711f603ec1fb8eff0852582cb00829d10820c9477e830d05d237dc09c816b02df0684233416b82ca52fc0b04105883605ac01b801b0066094c082816f1ead04fe01a80fb030e0f8c8c8813e82df0c1c0c1416b81f6006c1fd41058dd21f1c0828a1682873cbc1c58eb6820b0cf414f8a4e81bf390c2728ca72179021e5e78c13107d02162e4858306fd00de20d8035042a00dc00d80fb03aa00cc0bb842b07f60fdc3a9936b03924ddc1f28b672c021c640f7810f02262aac0b58a73058a04141ad8143010e1d640d1820d106e1e0c0d3808514de139c5254087806a00cc043846502dd02162158215006e006c3a980fb07ee2d9c08981c907f600cc20d83e5021e2aac539936b2c0207549bb81ef02d60b14082835b010a037a082c71901f600d4019858502e2068c043816f0d3609a42ce8538810b03ec01b801b07f600cc20d83f707ca08543a98b67021e044c5558a7326d61c6438688c902ee050c0828037003603ec1fb8b6702024dac38688c9042a1d4c1fd81770c7228c48d980851602116c9f5414381f62ed423084630eb205ba042c0fb006e006c1fd803308360fdc1f282150ea62d9c0878113155604040ea842b26ee07bc9b5870d2c0223240e483c5006a05dc31c954d1226245458291b3010a1d1c58080872145041657f8af9008b1d1c17c4037806e10ac8f194150f1e089c7a88f3306563c4201bc215006e006c07d81d50066106c12c842b006a07bc08287310e321c543c9804516ca0534087814305be089c0ef827904f613d442f414388562d9407d89672b9e26142258640810f1cc42bf80870302164c2ca8142810f15fc46a84c10b3614e2022c0fb03aa10ac12c81ef02ee171c2e8823b0392070c0af9571189601144808a73060e330c1f3832d18a9011607d8c4b0afe0754a1885a90372182c022830711f900de00d80fb03aa00cc10a842b010e106c12c81ef020a00da106c4b506f2169c10641ef8292039c0768982820b1c9c0a88a8a806f03ec3ac841b034606e401a842b042a05dc01b8b65029a04120dcc03502ee25b409fc403063904163988127010620dc9a28c531a5e1a0c2264037883600d407d81a3085608543ac8177047607240af9571020a020c1839345006e225409f9003065a3a7a09fd553083e2272082c03502ee1a5c13940878856085400d80fb03aa491ca0a878f280e17340e3871d0e3e1c9c043824b083603ec0ea8a79074e20da043c17701f61bcc08f93df010e37fc79981391ea9021e3ac8315270e548c4e5401b810e03ec0dc91a319ce06f49238009002628442158379042a106c01a81d5006605dca9a8747186215fc2f68105183e0604aff87a324360b9c3b5876f003604fc28a82fb1bc1006e60f85ed142230b400d85150e62378446d85751492485a0c0c7932c39041607d80330372106c043801300120de40de81772a6a30c42f687472346339c50881d50c86041452585c101a600cc07d81d5037a17b408291a30c8610ac01a8d091786060490d96050e4e20fc18e8e591da629ca0c0c42b042a173c3b5876f2a7607bc5398459107e01742614105aaea1c5c3c8845912e9021e0dc841b001205dc07d80872bfe1dc421496012c161c3408282af030217845a68c2f187a54b40868173186618e40e78c2906fa50ca157c70d2c1610a400481d5186a13cc61695350e8e08240868c310afe17b40e78ebb06fa11c474882691496132c115c52f10a6215c43887ed235208aa134c45f1769041600480fb03aa05dc12a8431024239cc0828c3509e6284461695350f7e12b41888c30820b106c004861f03022d341578a12810f0b5c0dc841b001209a420d8009010e03ec0ea817704124a240828181180630c41b2851306da1f8c525436d8e3637444ad847f14a10d960bb82092512002461880fb03aa220c3df8c1f0623190c52541058412002461a8c050bc216fc0db933b185204040829133185d0b5e0dc841b00120b5c1888c35180a06dc1b28cb12c050c460dc862b05ae18d420d8035001203ec0ea803302ee0c4460181b72a6a30c41b28c2d06da307c0bd857302ea11c43988a4b0e1a132c08686b3261d0db63b381770e8e1794239848726050d9601a80330d1d0c460dc841b0012060216bc1b908360024134cb6303022d2a0dcc1b9067a0b5c5b181770e8e09a40bb81b9067a0b5c5b18747154e57fcb05870d0eca0be62f08bf723a221d443c88810c02213c43888350ef610e4519843285af106c0dc803302ee0b5c58591a319ce1d1c4e6810106ae10e417c95ff2c161c3453b8b0285f306f49238357087220bc43891a91056208c21582150b5655c43b39303083e22bc9578361052629cc32083071bc10b8e5b68ab719fe2aea16bc1bd083606e407d81d50066) (q (ReplayFast.packedGroup 6 0x4034177c723065e439a138c323201908760018483092611ac86b420fa1ae03be40e90e681c3000c83a82ad0062049c070835f10221fcc0778fcd064209c4a2a90d71b9a1f3487186d702f103be00180e120ea049c156835f10221ebc07780311b363954107814d02a2373486e835b21c612544b8900d058a42ba107c00320ea049c156835f1022224c2a6803105ee083c86b821d0e5e1c9c0a790e321ce37342498580843b000c72a90dd02ca139416a8c19091a438a077c00304e60c7a070c0030062038418f831b00920812070c00320ea2e9c87381f101c22e9c44680cf23c60872067c00302920544067832081c3000c5d390e7018241d4197900d111a019c60481250ad63d9c398814905920c82018c0030ae200c45e580e120ea0c6c14c872301de09ce0a48f6681df000c3ce90e681d32e2c0048ab681c3000c19080318006020c018831520ea038410e40318006020c2b890dd024e0d946e680e905de2dfc86b92b70062123c5d48c41043a438c328866f0d8a403485783ef054903a600183651b9a020c26f8127055a41d41b6821d039a038407490d71f4e0cf487140e98ae2098c07780e906fe143c8ad827310fd0dfe14d86d72a32455c8af819123150db600183650ae234fc18f92b713e2060c028873105365904316896486cb020c1b2809f04390d9600180430ae227ec36443158006020c1318bb50bba09dc18a836521c6526c316821d1bea230c769819b2a8e27f21b2c00301060c5483a80f1063e2ed42b886bd0e620d94754832d299240321b2c05d0182049410e8951131d0c56001907501e215c49da83150e6252cc806832b0f2e433a18ac0030e46590c18a416980060ad4160900d2c86438a070c003039a15c486e84df024e05a4078891f1caa0ab404f8dcd06b6438c24a80010f5a1ec43db881301c200241af435b80060cf639182c9062b439c0f8c32f201905a600181cd0ae2137c0938bf303e20bbc86b92b71b9a0ab47d38168843b000c51f41d18666433a068c1d101a2095400196a512920024ad691330439074600180d104aa074407d421d886239b20e8c0d104aa041410e80c1001a002439681d10c9a2ecc3d0807c820b000c082421d8006034412a81db01f504f60018255062a074407d8a9112f10346001821d00120a8c0de842b042a216cb37881704be03445b280c117a622345d38275027a393213acc0f2d4a465c2c8919b04e90c56001826304ce274212fc003085617342e58bd316c90876001831501a2002412c8317067a13cc5208b630bc6187c961825f196e380443b8b45238644bc2fe821d0fb2081c0b98a8f14d2256ca1284ad1ec50cf6004831504120cf4541898715010cf618a800904b20cf41d28c34867b000c10480d1001217f470087d723865a9409188772682565410d8101226630b218ac003062a0cdc12c831713760024508807d14b2582c218433784b2270c1d4831d80061db2188c0030e9a4382186c00328e50c1e5598009170d0746001825503a10b5e16385cb01090a1e0018a3d1d1905a6001804717e643549e490e300920a1c156907305ae436c18381690292054c75389dd1b9600c475a94a125790c1e00193c9008e438c83982f5140e40fa16bc003008e4f24871907305ea40fc16b8a0685f7000c7b242d78006011c0ab8f64857f000c7fb41698006012414786530dca05a2105c00304150ace0018c84855f06fc4c0820084eb000c0438a0704ea09641054275810e01244f58c11017227b4503879704e9021e001808706350a5e001825516b9021e00182a1017630fc1e084072d4a2f3c20680870a12159436d88d304aa281430a408780060a8405d82ed0ca630fc1e0840d0ff6101c07a804b1032021c39884bf178d021e00182a101760bb43308c3f078210343fd8c0f1116101c4a48c450e620a5c2e985cf2a76021c1f9824d04a62d72150c00306410a7e001893b07750a7627084d102410a663fd87308503000c5ae42738bda44ec55e4269986230ac2a589a084bb0afc14c423b9c323fec2749000841b152c2d793d283df21ec66441df95fa54c20e5c03f016e0aca0e1c2d114e906e6129808304b1069e0f983f6834300bc54341958b8a4e4207cc505009603e20c3c38105d20a040134183974e1e9a0bfc17f1baa43ac24990ee82ff05fc6e9849521d905fe24787ea82ef099c332416f86ea009a0b5c2d11885050e0a1893704b9050e49c892e827f394c6449072820b3804b568f3481f73d9c79a83011c0102d655d8013172d010600181d0806f43a47e882ff20f100d6001888a80670a84398401b817a17b44764003803600dc129841b0066000c18380351e662ca47a840358066000c18380b48067065420d810500060b14183813f003603ec1fb8003020a0b1407d81d500661cc43b8879700824c0401a8e90805b00b4362404181f6075420d8ed304f20c1c1f581cb008104fe393819e816b1e5c0bf404194a2105a01ac41b04f5000e20d8105006e006c01980fb016a000c09f80d72b2d000e0018033020a02d417080410836006c3b8803501f633ac0e28c4a806b00d407d831d2322219c2148416816b000c20d8037003603ec1fb84292c1658043518681024a02d48c79191061a2cda05ac16b0c9a05ba001c41b006e006c0bb80fb00060c3420182e911f60fdcb05960102d6) (ReplayFast.packedGroup 6 0x17d438e81210de610ac005825912ed069e0018fa3065e3f3c3cb832b1f89069600188c481ef1b4c0c540e980060a84074831b01ee04cc39181a68267000c67382551e6a39b4393836b1ec604cc4dd40f780060a8418d80e9034a069c54580f683a3000c7d19073094e36c20d3ca8504ad0696001831b054202042fa86d301d203dc0d0c2eb030725d490d40f78006048412a8e6d034a3da2064c22501910206001831b01761fecaff8081052d03a600180e922662e5438e82a10bea0c6c07b960b03061e642e285cf0ede1dac2a195b92c2a19b4397860b179e2e0408582dd072e512400580170936466c9c0418380060a8407480f706361e54b05871d151644cc5ca81830a8656e4397860f05ba0b843aa8c1d00060aac32893710dd5060e38e80bb2c162a2c2e185d10b9211fc1b48255044503de001831b017644cc9f940e980061c7415080b701d217d418d960b0e2e03dcada81cb10b6486c3c7837512ea069c08540f7ac1605e407b82dc82f3523421593a681ef1c5c05b871d0da625d4397921b2aae0a7407b41698006437c804832f20e103a615080e1816e1c74b0580812aae03d2040c00310b6085490d831704be09d412c403180063d9c00180e120ea0204074803102d20d3c1514169869e275a070c03102d102060bc80030102439c018872320ea03848714179806209540bc80e90062060c4bf82a316da00244e681a113e6152c2f780a528ba27220d0c0030102439c39390dc830700c412c41798006060c0bc80e90062096412a82a30012068483a80030062038616080e11b99068600180e9006227340e6848309be2db40528dcd1f4e000486b87ad08a61fc44e587cd220a3f3443b8277225e26fc3a591f08307000c040818321cd05e6001808121ce05e40c1c72321c505e600180e90102439c0188b5f04b21c9c86e90af092a07cc6e6416984520952074c0030102439c39380e8829f000c02480f3174e0c6a074c00320ea437409d8dcd1ece00c4070c83b215d033e0048af48103000c83a81f10006033c6e69075010204bc75480e1006203a40e840818006020485740e98006291c4db831e8103000c83a80e901020b140f84081810200c4072c9e1001226f2067c00320ea033c1949040819f000c07280cf2019039600180e9008641d40188d3f058e018407295690bde0cd4754844103762e72067c00320ea0cac1a290cf11823aa2040c003019e000c15680811b9a05a483a408181d202043868031016e0ab402e804301562a142b193f2810303a40018031055a010cacd805d015617bc69f9075063e11040dd8b9d201a0adc04090e281d3000c074907482632f3c9c740ef809627aa074c32101d207c40018333219e291c7b340e98006033e754833520e902be24185a080b32ea41844031806203a402c80cf299e2472018c0030062435c0578dcd0e5e438c393907521ce207475481511ecd03a6001803121ae02bc6e6805900ce3aa4074872f21c61c9c077907481d3000c057805900ce057c83a90dd1d5201b40188dcd019e04c439190e7247e148c0bc80e88263000c6e690d721ba123c87184c105820c1a018c18300b2033c01881d7123900c600180af030641d40a780590062049c02a806700da01ac7548131000637348719075058243741078fcd06360a640d0420fa2ba4d140ca916083af000c423814e8307016406794cf000641d439190e700b2019c3ce417980060aec8578fcd182a0c2419f9040829f000c0578059019e05e40a790e32c86057a0bcc003006215cc8ae8320829f000c35e8059019e053c75494b30e61053e057810102bd02be00180af02b23d9a057c0af00b2018406781d6815f016403080cf298d0166001900d00b2373410e90748103000c17740598006016415a907480b3000c018808100b2120c05790d722ba053c871849521ba211c190414f800600c48ae8179064102be00181270cea123c871872f21b90206001802f00563f3472a8d9b20820c8c83a405980060164067812701021ecc414814f21c619d405786c521ae3f3433987fd21d20ebc857414f80060bbc83a40cf800641d406790e3029e0b3417b414f800642ba070c0031ecd033e00180cf064227ec00186bd01c23aa40678321063602ec83a80311b9a053c14c87fb0ae6439c40e90d726e2194c176414f800603847548057019e3f3483a82ad024e068486e8131866a1c9c87340e18006033c1398320819f000c83a80e1063e04c418a90e3019e0b14806832d065e3aa45d390e6819f000c0a78dcd0262038418f907500621af416f80cf1d52057c2b9915d0306083a067cba7111a033c39891e30ad652c20a7c0030262038418f9075058e0b54806832d1d522e9c0a787308263000c83a81311b9a0b1c806821d865a3aa40a68f668263000c13d854d01c2395483a82ad0062049c098835f10221ebc8578003055a0b4c16290e3201a08744b841318006038472a802b04f6153483a82ad0062049c85782d3058a438c806821d0262107c19790cf0f2e439a070c00320ea03841849041215e000c162827081c3000c07089fb1b99038600180e106b6435a070c003067a0c54018915d0ae603821adc003062a438c83a835b02963aa439380ee86b7000c18a833d01c341d439887fb20820c9c0708ea8867b000c1a79074862b000c19e907485ef))))) (q (q (q (ReplayFast.packedGroup 6 0xc87244118006395a207c003216110160018f688807000c8074401800633321ffc0031f9d0ff60018fc687f7000c78243f5800636421f5c0031f6d0c6e001831a87cf000c75f43e380063d1a1f0c0031db50f5e0018d10878f000c83643c5800632d21ddc0031a1d0ea60018412874f000c208439f8006414a1cbc0031b890e3e00190728713000c8564387800642ca1c0c0031ed50dd60018fe486db000c7d1436b800641c21b2c00320110d6e0018e50868f000c6ac43418006380219ec0031f910ce60018dc88657000c78943278006367a192c0031e690c860018d7a862b000c7194307800636c217bc0031cfd0bbe001840e85c7000c82142cd800640f214ec0031d0d0a660018f20851f000c7ee4275800640fa139c003204909c60018da884bf000c6b1425780063a5a123c0031cd9088e001905c843b000c6de41f1800642a20e8c0031d19069e0018d1282fb0c040184179800605f4728413d80060e7a08ec0031ca60c0483940e5800624aa03fc76700fd038660f801315c503760048013185903360018f62816b000c18c850b063502a60018f4e810b000c65b4077800642aa015d3a30cd9002e054800301660394060800b00620484aab811d2b6a148406e8069010a00ac68890771fca36c435380b5114e1e7c07094c506860f1483680770f2a033450e891081c3000c0188521016641dc7f280b5114a21cc6d88e3300160ae482e90731c261cbc070907902d219e4a6c402b800602cc07280c12b6a00ac6e7832f1b3d00ae05980e5010a002c09080dd0056000c0bc832f027a386a0bcc0031cae04f609a81d08057000c05980e5056a3fdc0018121018204740348dd100160374ada955701660394018900f1c36367c18081350056021470990110cf20744160900b0e5e05a42738a450f4902a6001800b01660394042910726d6486c42d876f0ed603a41fa80a881d3000c1ca8c810506286a072d3a726d605e2042c0b30016021416980cc81c31cbc26740dd81c20c22066c003015342c44cc905c810b02cc060800b04c61cc404282df0086039402e95b50ace15942988b3b015245742c282110c2a0374769816d243617144a340858006030404282ed0ca603345e9885b072a54ec007828e819b030417686610cb60484070813c810b000c060826304f609dc06680e9023a019404283f1135a2442042c53307ee0bac4ba80850f321aec6ba84070cda17b447b40e98e2e060a06eccf50c5d033613d826303420482059c0030016098c38e80810e461e4c06680b3024220e40728ba7018214ec16f827b04ee09e457e885b248e3a441be932d135502ce00587190e3a020415687230e4e1e5c06680dd016603a400181a716d62dda0d3c003065a0cc480240e98006002c1628e9700060cc485440b3800600c4839907120da38cc27381a71d1a294c1a08fe50aee36c424a80b3001203a20d3c003006219c47199071107203947f28db112a600ac4f740cd80061e5c38e800b063e01240d381f1093203320f8c003048d069e00181a70f2e07c4193832516ed07c60018e87066240e20ebc0030671069e38e81210267000cb3740818e3a020409994b301ca059e0b38003034e0b044a241a78006069c15a87232015069e00187231b95059e0018fe51b621c8c0b340e9854610c2040c71d0e32002c3938797010252cc09080e501d2441c0018d9916da033452a81d6819b000c0668fe481d3000c072812112a62db2072c00300ba2a1441f831e8103000c0728a5310d2441c2bb83388017002c099800301d2002c0f881a701023a346b182bb00062a2c0e88255128107464f0800912f9020600180e9001607c401881a7064202040e88dcf20ee015c15d812f140227844f289e7066247ac96d41d1800600c4074800b03e2069c33e832101021b7410e873111e6088ca5588910fde137c437833503a241cc241869f113215d2111c0030445087600181a70e5e21a410e8223866a36c210ec6dd00ae087437b8891140227844f28627066a0d1c682421d834a57fca7c41a78006069c7d141f18006087400580e903e2095c74182231fc9095eaff94d28447000c19a8331201e434421494d2843b000c00581f1043a0d141969076843b000c755832f1d1907c600581338e3a04ca0d3ce7f066a3f3a005c003001603a40d3871d29660c8454281a4834f000c00580e906421c9412b81a52c8623ca05ac6dd0439002e001810101d200c41908081001607340f88291016a1c3438e8121150a1bcc21581a700aa19f43208013222e0b8c55b84730c1102d60018321016a0484ad6847f1ba2307205ac00303e203a43c786410a2e02d45b6861d0bc20d5c1c7834320ed0876353871283e3000c00581cd0e4a0c84040831b01d200c40f88257043a088a12bc0030bea1ddc54295b528021cc433f86d10305088e00181f1201e1b747c68fe51b3e25ac44887ef0fee21bc3d882231402279400080550aaa047c80485210e5e2284389422380060d5c28b8f1283e3000c38e94b3150a1bcc7f28f8d1b3e01543938a0103af04ec804400b80060c6c07481d7001607c410ed4db0f024e9a0f8c003201e3f94199900522aa3c4a0ebc003064203a427680810062069c33e800b03ae41dc6d88623078a0fe482e41d780060cbc0eb91551ed1075e001832b21a1002e00183210636) (ReplayFast.packedGroup 6 0x28dc582854f292621d443c88230c7602040398ae116ce12041bd8cd502261534220431386f2002e189800b08560444099804519ce0d241518aeb01a20bac1b785c50ba6172c3b8897504da44342d582590f260b0c07b827b1bc10b0e04080db05850d2602285e506920dbe059921a869300244e683570266339c06084dd06c210ac08885d30ee2443456f8259083e10bc6ca882b0e8e1d14411891b160e0f2c06c819701010c4e0058313001210ac10a834903922b7c067d571019d0d261898009085608541a495ff0f46033c56f434988562d94886814d02a20524022871f0e460a84041915d00050c4e8d180e315d61374099842b042a01141898b6716ca2a2c17395710b8e06ac38f876706c6497c8d68bdf151e2e3c1d085c118750c4e2158111008a0c4c18b878f049603b4393871f0b9a0592189c1132346038c5758133085608540a4836317be29b406c82e72ae211043b381b3235a2e3c61d827d0b320a82005c313001602ce38f80b286271874009804523460d24a4c831310ea21e44408871244a20d41b7843308720ccc427854f06621d7a1b7c84f08e6153c318836f0e1a149c3af85fb020223945b382e686df213c00986312bfe2a2c1c98ad4869310ac454801315ce468c009842b115228c430e80450bae1b044408081106a004c21588a90872137492b8adb069e2d9c66a81f186f6153408983be819f468c26e83610856107c52e83c703e202041a78c3b07ed002e0998a8b0016099c4f186e70e0a060a022c045019d0c4667383490265038695292da819f033c57180e1153e0c445fd930f024621d45fb8c208623033c57180e1153e57fcb058c2106221c343c28bf7173e043443a92452c06213c5eb85bb13162c32188ca0901c22a7c57180cf0c3e30845fb887502464c3c5fd960b0ee2295c3c242f986ae2372022c009019e01142118af700124b1c9488861076a491456b40458012011456b841f153e085421595710ece13741b080cf05f2468c516807f03660d3c1a983cf0102209c4118c3b0faa22c41fb955a85f300240228ad7019e27141ab842f106648145fb8af6808b0024b05804515ed033e0678c1e85e34dac66a80b2841b0ccc17c404580121e1457a8a9f041a28b496d88751046011456b81db8ece06cc0ed404580122bd453695ff12361c34022420d80122bd41068af306222b5c2f681bd0bc224343c28bf7043e158443c873f076a21c40cd924925de485c8ae86bd15de0f0c099842b05e24c1c5b2854b07e615d441d883914160202188c5ed0afe06f4004890d0f0a1dc4216946116422cf45af83f125ce02045f28880841b002457a87850b0e1d148d18b5f25c2087c2a9817315ae0dccb00891b0eb20c420edcb3309b9020628a80090c8202045118abb25b621d44118861152a13741b0836f117201cc0ed408181024914320851500122aec30e85e103b64a4454a91a32586220441a897d085d020628a80091576190455687470102087c0ed40818a2a002447c8aad0c462a5455d87470c821874216936b19aa1c3438e8081156e24f41068ab48c47145400493591575145655885150c82225c43a884f0c46293c31381db03821dc458995ff248a1c345b981a9171a15fc2f685d517221c742388b0d17164bfc4c5462795621454589820924a21902311c51516262ac432081cd173e296408189e08c2f13741b788b88c130dac183848f089d17f624984668b9b00fc02182a086f30de457645998e3e278a2abc5990ab2155a270cb3f00b6300a0edcaaf00122df2019c2a100660c7a0dac3010e5e0e3c150857322ba113c0da84e10012076c57744e1836a0c04397838f054215cc8ae844f1832076e249830702b203ea0dac2a109be139c2e6942f02f1068e5728013149500ce0b28bad006500de0ed82ed0cc2502c0438295054217f40a48037036a13840d14037806e0a54261840709362d44aa984232cb117f60ed82808bef06fc8ba45f5847249320c2c291030917c612a81048bbb094c08244e9a172430c2748e428baf587c10d89d88b9b13a4180844e8b831fec1504449a03a082a0bcc1790891000e00189dc8287000c0a14177800605da07dc00301f51536001854c8b7f000c50745b980061baa01bc003006d04fe001813e8b67000c2fa45a7800629322d0c0030d49167e00189f8884f000c21343c180060f021dcc003077110de00184368b2b000c39e459380061ab22c8c0030bad162600188688b03000c2f8457780061aa220ac003082915260018b688a77000c48f453780062f2a29ac00311fd121600184848a67000c32b453180062422297c0031249148e001878a8043000c01043bf80060efa18bc003062d1476001893e8a2f000c479430580060c12289c00312811436001954289f7000caf644f580061fa2276c00311111396001885c89c3000c28e431f80060c7a26ec00310b5136e0018bf0899f000c56044c380063b2a25ac0031dc504460018110895b000ca8644ab8006547a253c0032905126e001947c8933000ca04431980060c62243c003279d1206001881688ff000c940446b8006386a233c0031ca51196001900a88c7000c87044618006393a22dc0031d451146001903a889f000c837444d80063d82225c003200d112600190dc888b000c86c44438006437a20dc00320ed105e0018dce8827)) (q (ReplayFast.packedGroup 6 0x123417d431386d60e3c246844e854b1ca41a442a3882e1114249841285370c9c225849308c90a362b9804484eb297c5ba424b87f209dc1fb421fa2ae01120f8c477008902ce019870680fb02cc037807c81670eac1518009139a002c19b8ce70202273c5fb8881106a07c405989cb0e8a087c03789c081670a8c00488cf072602cc4e341f1854600244e4960b19de0ed44e040b397ee21d4427882309ba0d8421582a30012152c26593f11e2e1b0c59385bb13820f441a183ce80df02ccaff4069968e0024551403d89e62e7c922802309ea10a401081112bfe1dc4b0587270e4600f40af80f101da29e44b0815f010201a423d806d008a221c3638d9b22ba3a246ae9085091e421a034c17b00de01143638069143a42d474e833120c901a6308826f0c920e9a01ec1c1024a0524033806905420fa41f88a1d0a7600f452541c9885207245b2967d09ba12040f886168457057457584cb2bfe1c340c68209021a2e7c92282950e8e54d4618857f0bda3aec238822a82bb57fc38687232c021784ac6854b12ba18e443a80450202213c5b38e0908e205ec129898d02b90636b058aed160a30d41bc861f169a08240c68aed0c5230d42f0824a831b08a4b0595ff18522c14386810d03b20e8402241678ee214845fb8023173e21dc8e184292bfe491414a81a9161a0634959857f0bda073c0b9965119ba19a40f981670101092eac6887510ee08f6427854b021a510478b89570a4900a60cd802883b315cc0ec823d120e2bb45fb8b9f10ee21e40508393225e21c44c48ae923e2111c45f84c0847b07645cf820d073617bc0508393186617840d482952c5a00a2106c4df173e17bc050820d03aa0a541c981a9159d0836014817303364b8456741d992662a745a68bf710ee44bc0ec8a4106c61f6414a8b490ade1f7a0eccb4d153a24cc26f8393159e22ac0c3d2450529038622882cd091e12341388275175a1ca418d402d801610ac01640cfa7d6028c36b857307660b7c17080cf0066131c11e820e819f2e6401993ea805b00b407085ab042a033a070c02d12460a34016892301c20de457585ab0ece093c54085e906c649f414a8a8f2516309c0ec86bd0dae1b2c3bf88b316aa0a94491818683b3093c1bc876724fa2a3c2b981d9013233ea0ecc24f06f21d9c93e8a8f251617a40d9820d00e2028c0ec87d116aa534c0c3420d8bd615fc2b98195098213148ff85d112d21e6408782370a723a44013859b0eb903860168aeb124616ac2b986d101c22eec618824b049e2a040d9925f06f103862f58459098212f404680990ba2092c0a68968805b120c093801301c22b5414d824f01c61d9c0d98aed0c3a2fdc9d08bbd10ea21e4547882310e248942f5931b243215f49548743005a0f441b0847e81c30444189824f042a55c41ae8313049e0854ab8801311522fdc44088350866107c5148adb2d16061c14a8747041a03820c3c0d909ba0ddc09982eb18762a5c04083f9130a25ec046818686bb004c5708a3700fe0d3c30286d7014630ec1fb82de862f06cc3b38bf7043e15ec43a88790e86208c438922507a24bbc01681d886270444146429b92960a3612583170a8909961e886730059037e06f84e8807b0f9c01e42438e622e9c18f424185920c4a10cc26504c6085a007d5b3001e0a347098395263a551c46c4217910e0b74040401d8dce0bb45fa800d003a14f2062c1930c5a02f45a99158806f1fec18d40338066085c0628b7f04860a8418d85050172090432987150e6255242299599006e08542068219113d090e10b80c516fe00cc28886ff04820c6210bc5b30a2214ca108c1bf032d031610886ff0e2a0a6c01986130dde031433086530c22183410a840d0816085c3cc85d304862fcc8ad819704a603ec2828731182a02a2121c2a1052e012c587846d04861d5c43f82530501090e14f8219878224a414042118066184430682110e061a6410c831a842300cc12082110a220c6c5f982431d221e5c1bb82ee848700cc12082110a220c6c5f9850512ea1cc414d87990d9a456c336840914b50906308860d043108464ba8033063e0c6428187290e3e01443cc83ad04820b7c10885f10bba314403380bf14ca52bc95f8dd08423020c00582110426090c8c5915706b90906308854d00160904258454d8be2027c2ee43ad97e6140c019860d075a05ac1628395075e4c645488c8d0a9a48548ad40338066161c2ba4599860e09c419484168b0f0f9c456454d991a4652019c59907ce00cc1bfc5010df900ce2cc8bf300a2098c2c3854d0b4e020c019831f04a6314404f80c106fe456c31688c3033621fc76995471205169e2a685a704aa03ea2d3c58701660a6c00545998a9a0a822c3cb7f0aeb153415085a71159074e13295ab03a62fba2a6c51113d216841f3c57f0126456a1c5c38107f60e2c1f3452781420112001c0030a2b1304022442d814a01121e1cb9500150ed695080808743153c530439380a6190a1bdc97b01010dce6ad8e71092639d21aec25906b90dbe13b82e086bb12141928335048d0d2639680028627552444786af0d1a19b2005c349062600240058b0a86930c4c099842b008a00240058349139e234c2ad93a50202220441a87c306ba020418e825917a22b84b0583f110722cf21a4c31309ba0d84099842b0012002c02291a31152) (q (ReplayFast.packedGroup 6 0x1ccc39c87ef073e2054abb40e98b4a096414040e186ea0c6c34483cd08361a9c01886dd07c2113c21d836d0cfa096c1dd81a701861d6c45b80e1073228641f687ef00120e7c4368a710ed20f243e240e187c20db4017831b006222dc3fa87c9031e0624286839f0d121ce41e6841b0686101c24d40c38d120db41c1838527520e7a05fc065016200dc2b696a4816300dc03e80650b1202c4b5289eb029e158c36d40b180ca00dc03e8589016e01140588c110a9102c601b80b100fa01942c480b7027630442c040b180fa162403280ef0c11020e0718a40806f00dc019806501264fac0414037817e019405880370e621b5c049403780ca00dc05880bf00ca0124061934516fe2fcc2f586d71c3e1cc42e8887f0bd6387c2e88b99040a03f412980b90f2e0932061c00327d62ea205fc5710ae602c60328083009645741d54083808a01940498031010615c400186090e460bfc058803105fe0114074848f08861524164832f06c9020e0228065012600c4041872f0e46182417f82f501c202fc06180e9888a0ff4164832f0895030e032848f1b36152205fc2ff01630fd4164821d02920c82041c0650006052c0ab87270b71019603280830062030c05880bf008a03a495b81b50e5e17f423040e9817e011405880830062030c0bc8609091e0c0423040bf81060a84058827100061a34032831f02be02fc36b8d6102ca0a24145831f01820a8417695110cc208dc11f80e9074d02fe5d381308163019405885730162020c1508b7f00ca057c36b82428163020c150803322b9020e041831901620a6ca8a829b008a020c12f813f051e02fc2498114853702c4138c57300c9097e39580b0823b1b2c0224115868e0bcc13840bf88c20bcc22840b18e52020c18c8693022a000c9a2915d0bd62dfc5f984c50ba221fc2df806502be065405891df055a059438586e3007602fc12983670f4502fe05f823702490456019800281070454032872d010504560328bf50e56057a032c07d053a0c7c08a807d060a097c2b2883900c9045615182a1063e00c403e829b060a097c3978065023a20e42b382b280cb0194018829b04be1cbc08a82b902390ace022915d051e124c09a8460854701f414ec72d04bd0a6e12f80c30e5a00c20fbc56d008900ee01d811503ee15cc2b8809305ba45740ab829a83ef07dc10b429b808a09ce19082fb092611320fbc115007607dc282856d008a09cc147c30706ba0e3a139c1f7022a00ec282856d008a0a6c393832f054507de08a803b0e4e4b040fb837508060ca414741f784e60c8c19782e2822b00ec39687270542045403e830500ca07dc14e841b064a0d0c00883c6853b04d4197841083ef0c1c1978416822b049c2b8857322ba011414d82a3022a0cbc1834115865e0e3c33a844e81870c1c180834680cb0c9c1ba813508d500ee001829d053205940af80650076090c38f8083063245745bf8bf3032a0b7c1f983670f31020e0af8bf5048500ee001829d053201940af81650a66020416e869900a245749a2943d0bd64654498803b063e0304041403b80060a7414c806501020b748ae93450bd624c4a1e848304ee0a54028869907ce0b7c0af81650a66049c38f945f0b3207dc05f80c3021e094c0e683f100021ec430a88130b360acc1af803b001204543a38ae085670dd4139c2730676106a0fbd1950107049411f853080cb020401989d30e0e0c7c0af80c10a6e020c0b282df00ca164c129885512a2532a032c0330a6e020c1f3870728861d3c092806504a607dc0c0429980060a6401980f08533024c16e8d9b03ae024c16e81491b360c94195832305310a76001807d0b12097c02580b7042e098c14e915d268a50f42f596131c490a76001825f0b1202dc407803109be00cc184829d05660e3c1ba836b143e09ca159c13b06ca0c8c166429d860e0c9c191827084bf097c14e836b026e0c5214ec13b026a0d6a12fc307067204e41a34241875e202a10ec327082e0d1412f41d382c2193403e415b82b62f1403e40e588920aca049c3ad0292054c04082f7067a039428e407785ee0eb40a98081067a147402c814903ae0cf417b83ad02a6020428e8ba901e2016434683b50b66055c35782410e4601dc04985d3066212fa03bc3ad02a6020419e851d05ee05241da87230b66090402c8ba90062055c257821d00ee0a7420740939752039c024809303a50cf617b804901020eb40a983b50b66055c709833d00061ff434c839513ea1cc219ec2f7075a0524072c0590e46039214ec6dd053a0cf419f845a867b19ec271883d1d690a76228885905390cc6049868d268a44fc25792150a5625d217bc081075a054c1e78149076a069428b83b30e461abc2db90950062055ca7c83dd05ee097c198839685ef0aec19e82f708020ffc89f885907f90f3e1d681490102054c1da81a50a2e0ecc39186af0b6e00c40ab83d706d60c1c0e8841b10b2113cb14913f095e1f6a1dad01d0e52145a1d9c21d07d60aec11143ad81020c941d6901d0e520d221d6c32501020eb4190815507661cc417d82b729920caa1d9c3ad06420204391840507660164a6884b48767051c4d38246875b0c94040807105820ad417d832b0d5e1cbc8b8816284eb06f413a43ab893a0c6a1c4c38904460adc15f435d8926113a1a4c3fb057a0bea19bc0cd089a) (ReplayFast.packedGroup 6 0x85a0c3c07d01ea002405c84f3148246fca29873f11d601142d185eb0fa6242a0c2c0f50c5600245cf808306c602e427985e303662ef414a8767043646fc0b9887510f21cfc4118871244a48642be86bd00e200c446c836125260f440c2808082eb002439f81750b4630c20bec07d2bae339a0b4c4df001202942f78169159e18942ed8b7917be0fcc0ba858f0b1605cc2239135122e253a0bac74501e905a62f78009132215fc316942508a6168c39f87790d7a4b54ad080bc80df03d45fb887910e221dc40f82950e8e08a40b495ff0e461c7c04387592c02582c07a8bf710ee476c3a3822900de1e2423181752a6a24d4271802303b22b920bac0f515d209a41068022810f57fc38a871908525804b05877103aa15fc2f68e0d039e0d841be8e9102ea05cc0cc817d010e0efc2fb8981042d05f6135839082eb38342f6857f038206740408ca917da011422c8b8509823b4c64f8297099d05a607a8bf710ee476c8e18875109e0a543a385610c3a08a456a8baf04122c34600830304421e2430085ed019605cc378817d02ea05a45fe417583aa05d43168045239e4cc45ff416981ae1bc4065829501ea2b545d78c010412187406984e700fa0a845248023047a58142b98bff05561c740b4417d8de2032c1c085a9242e09545fe84e7054250bc23141298252057e0af807c826f35dc3e781371bf90196260804502fa061c0328db6830f123424a8db482fb13040be804482ff11841fe82fd089d053e11a814e82fb421c6dc848f2109053e11b823912d1050651c8c2282632b942ac8aea822b11840be844e804b0e3c0be84668047011407a8d4f10ea21e4091884f10e2008c07a8b9f022a153c012411595ce4c3c5ff818715ce177c4558747185630f45f685ed02e633740404025821a11cc691852d21ea2334294870d0356180c117841d06660d0caff8bfd0f3215c42e285cb1d1e09b47f44023804a03d40228d4f10ea048c38e80232afe35e408085cf1fa610743cc40238e3a008c012856b01ea01146a788750246182c307861309ae045408081491fa614cc20e83a90f3213b43b5876f12ea2c5c13f82a0822b1344307871d004a03d40228d4f10ea048c987856b247e170c2e885cf0f3210747e995ff06d22ff42aa949521120cb480c40258ad603d40228d4f10f221c443a812300460094572934315d2045430581312c162b52098cb9f0bda08a40228561036e10944ac891b046202044ed819b0e6a04049b88c50822b1c74abf8d790202173caff879915aa1074b154025920e44cc012814d006103d607a8009186a0de430f8b63041204c402285df258621d40919103180a045407a800906f22d8c1048c350c3e04c402285df258621d40919103180a54fc386871d160a04341d041318282107407a800902622f841bc8b63041230d444b81a910ea30cc0919103045a08bc60281ab021a1dc4aba8b04828303d4004813117c20de45b18209186a0e6c9ff889703522a0c43a8c330246213c2bf9103180a1dc4a9f81c11d921c34aba8471160a38241c98c28826303d4004837916c630d4098825315062964081834a826303d40048131248a3012098c0f500120de45b1820924a230d208ac0f500120de45b18209083a08bc081818d00f903d607a811502622d8c016831c82632c2c08a8ae127862bb208ac0f515da04546d08b62822b478c07ac11515da03d45b1800b0bde2c2c127807d02622b844648b050aa652d443a8881109e1f0c0a7870d07be0d5c51293f10a5a05040388aff08e2032c2b68b411d75053e09895ff15c103d6114825515da04540988ae12bfe10a4211877107362c2cb05871f0e322c141878aff01ea0f1c1a78605004216541f8868504f614c2098cb0b022a2bb40a783570261053e08a8aed0736053c0938255001610bc4199205220a4e14584839315fd053e5768115026301f412793c316c5045608a8253005a096208ac25304b20f940188b67022e2c140808b0b2bfe1c3431c857715fd03e60d781cd173e179c03e40f58542126c07840ef9b0e39ec7a140e98ab2186c8b340e18bde0112067c2d107f103261659314804b00942c940c3822214c205fc2e104ba020205cca9b00122ce2058c0830012288204dc2db06f5024e150831b0136160405d80931031026e03880308127054c140408786361b94150407982fe145203bc09b019101968418493210d015e192832105820bea01bc5c90b061b54262403180ca00c401b804b0a22198c237857f0bd65a946128c1701fa081405c805700f2337c2e8847909420ec42cd859d00ee0a6404393c9058a23c41298cd5019e25a2043c03507820f54155407980ca00c401b85112d4a198c23785eb1c3e024a02bc72d006100e66168009160500de01b8031054a01142b98038806f00c401b80398e52000a01bc03108ba0192018c057006e0194018803906e20a3c05f8044806f02c401b80650a0a5a9202bc03706a201f201cc0650062012401b8a0713d6075a018c03700fa0d4418d806500f21fec20d80b1006e03e4227836d017616042d080312d4a303461f8509100a0f840e88057010e0a3c29a85170072212a043c72f016101e603280b1006e0c6c07c844f06da02ec2c0807d0062069405f804500f20a3c249849109125a9407a8c3f010214241f082d9010e03a406180e1116e)))) (q (q (ReplayFast.packedGroup 6 0x76606e818883af21d443c882310e22c9496f9218839f07c429f4127824e5a8a055c1270155047e093811e8393049c12a4165824e096203ec16500f905860b0807c82c7058c03e4181830201f204cc09900f90716146807c8147028c03e408d811a01f20e0c52700f903c6078807c836b15c403e41af8ad601f20a5c14b00f905460a8807c82af055c03e4149829201f20acc15900f905560aa807c812f025c03e408b811601f20a3c14700f9044e089807c822f045c03e410f821e01f2073c0e700f903b6076807c82a7054c03e4089811201f20d5c24f00f9025604a807c829b053403e41a984ce060a0d3c2c717390076133801c834b085427f4111822203fa072c0e50209068e30d86ec833b25e418541998d1a3b82055c48301550656241846c831b120c2344045898a01120c4c4bd0089061e2b38044830b115c02241818ad2011204cc099008905f6251804482f71b5c02240a3814601120bac455008905c6368804482d312a40224167897601120aec4b30089048625c8044821712dc022408d811a0112048c0910089027604e8044820f17ac022410388f6011206ec4790089034e0ea866c80132ff40048ad881a329c40048a28814329f40048a30813f2ffc0048ada810f199c4b9406f855a56aa029d2db0bc6514201ec2c500430b4c01d4013838a05c2005c03d002600840058068807b00f4005d60b001500f601e80210072002453e8b9f074a01f201ec00b0042002401c8023a48a01ba009c0130016008446480388043008403e81070a42014c01082f100150086004802100462d2c0868991001603d4aff871f173e08ac0e09245184e2f7ca9a8c310afe0e4c2f68e0d0c5a060401e92d5174a0a1a011c00b2bfe1c7c0e440218016008c07a80130012021c041958f052a225c43b912f0fb22a949a889332bfe0574b0087df0c6e1c7c010845f092d021e07a8013112e21e44388877103e57fc922871f0e460a544558747006f021c5524023821a082400580f502ce580c44b854b0b6a21d44ab921e804300240d1890a8017008400580130046061401b80810142027c0188009126606640c4829507e609dc0858d2d1526063407380a48043002c0098023030a00dc04080a1013e00c400489330c3e066401085470ae615c431e890b10ee132c4248189052a0fcc13b82e109b62a4c2ec84370176029600b821081430024005801300421484218805384aa048412340378016004c0108521001200dc03e843104aa04841aa8e66806f008c0cc80090016004c499861f030a17840c492c3052a21e4438895926064bbc022873f0d7a17bc050857302f606548ca8031098e221c4c288eb05060e5452d89f5005b2c5c398400b830a008c27981bd001226440cc800b005a17bc06983930ada014c618871516f20a5406880a50dae00dc01889312856197a068c1850012264401184f30016034c1c98c310bb605d40688199005a01f4040858d06aa4c0c458880d0621034e0688021004613cc016807d020e14840c280090346155c31480d327de214442b88490f8657ac22380dd01020d540be40dd801617bc36b95a119ce20fc09940d1804613cc016821519ce10acab88185004613cc386802d00fa00240cc80530346034c0108521178611ac197831480a700244c8876700160e4c2b6817501ea30c43158b79052a3ac49b9844702e63854068842b2436133c4ea4023804218cc0c280090412043406e807d004606dc21282330fce1fb443880530ece1df4040809f0206011423985e510ca061c2bc8295186221fc1f981bf152600c413b41038102027c2f786d71c3e131c01d40538c9e0082011c0dd00fa08240108185001225cc2d5861f112e21d443b823d17fa03d401180a100a600c4600899b17690376010810d045214840938255024203742d58dd90be60ccc73340dd804208240c28009084a44c42f987e50fce44bc438877d11061efc040804502d2309a010c185004201142f7800901ba159c23b8da5172a228c677860b0c1e0204ad5810303320a4c0ce802d034601f4b1780d308d506760cc80091696178444b818910f203d414a887123764c0c8228aa48333002417380b8820706146778081114613643078b95020219fc2f78009045208243be89730b56580c0d58cd30ed62a5c4a8958281bb002401c80dd17fe494c03440218bca120c0058185001200845a585ab007208243be930f01021f943f391c3225e21c40c3829501ea040c6c48031031f027c03e4187904a03d2081c00913220fcc084827701ea042c3ff8c308043120c00581850012187c961818710f225cc5ff80b90e3a063c03e82550ab6040ca3788e1035616f420e80d10f32008403785c517361b1c0408077157d063e0048022830f187c241800b030a4b0c43a88791102048c43887c3261e01a44ac808103120a540c3803100e2027c03e855b2ce9061e1f98009126609dc085818d0213066c2f6857f07e6042c13b871d0e2e25d408482af0cda2a4c23e809f00ee061cad69122831b03d4552914d0c8906262b080f4830f09dc03b82e9063106160c2802d04b20c720c2c18504a201f40048187020606245388a5909c106260c2807d030e040c10480f500121d9c0db8425261e1df4b0187e50fce020454091c310e248b42f485f92226362490c83d3052a01c413b86bd0522) (q (ReplayFast.packedGroup 6 0x10b443580f5005200b406e861d17ce031c2b2823481bb042c063c357064900b60c7842d049a156c06640298d32014400787fd085a21ac0ca808f0386067c13181bd04ea07fc0c98b5308821c1c18f400f8352031c9a2869900a221ac13b802d001e1af40ae8029010203d406e810b045e07942f0851e81bb037427985ab024322d495a92a081bb17845fb8879110221c441a92ef252e02e2007c277009200b40d480c7268a1a64028886b020e09dc1f3826302ce00a4ad580810392261412081e30c1a0714007820f0242173c0818131004e2c5c073812c805b031c9a281a903361a64028886b020e09dc1f38263037a00b41d787510b3606fc0ff8201013a06aca34864702fa084c112873122d625d2016c0c7268a06a40de819b0d3201444358107118618340e5802d02ba03720e5c1a9037a031c9a2819b0d320144435810704ee0f9c13181fd03fe598c102817d012231640e58441063e1c044ba402d818e4d1434c805110d6041c0d481bd033600b432380dd84020e5426e402d835206ac0639345037a066c34c805110d6041c13b83e7005a03742e7873b008a07cc1de40dd80a20f9c098817d040100b613182590baa0374748802c84b3098c4ba87930e021cc2112d1370d6219b20d4c6990351080e1298004835309dc040800504c6094c10a842b074e0ddc748813305d606a20dfd59d0746355a0dcccf5004d04c670989ae825b0c7c0608128818f06e4112827700a20edc063812d01d60ba418f412d8d3201440cf8263004e06fc096809d032a04c45d5412d83fa56cc10140c784ee01441db81b90d32067c06383e7039208544f4831f06fe089412c81f30d3a04b212cc22b047e04a2115c1bd042a543c1d38395040106e6063827702df02040b28004818f09dc063816f029a01220b7c16f01e209dc02880c7076e0c7c17481b504c601f40dc802706ce03620dcc16f018e044c115416f84ee03c40638051076e0c7c175869907ce098c0cf8225088225d48d240c7836a031a098ce132b66485a063c0f104ee01440b0815f076e27c40dc80f100a21a641f38263038208940448195077e009c098862d018e102a098c41524e605ba00fc01f023d002e005813084ab002c24f425180162622127c00b13250936005839c8487002c2d8423d8016241a11cc00b15b908d60058ae68467002c5834231801628d2117c00b15a908b60058ae8843b002c51541e580162a720eac27b0541035e32e865103aa035c748873081af1974366872301ae079466895ff084d07960f2851883f3072406640398aa200e201dc2ad007507963fe82a083a74c5c48241bb82ca12620cfc0e10bda06520ccc5f712bd0646162803a82db0594054416987e605b204ec09d02d106262e881e1008905b6216836e82d7028c0bd836e82d302440134167839207020adc693188500e62ad80388243037402240fd800a03f4090872f0075048607e872d024104d6281886a8243056c0338005010204d4164832101fa0c7c07d80c104f609e408f8565030e21ac0908b1a82771cb4150413585421cb407e4121826a0d0207ec0cd024203f409d807c8273171c2e88188826f0e2c0b684868257028c03e410b80162baa02cc86b01da0162056c11702c5025e18d8511063102160058ae480b301f4051809710d501260408005810a00140248723033d00160428049055a0014056805902161cbc090cd531aee01f409c8d7e821700141568049010a02b402c810b1e1e37e409a872f00f9042e15a8005055a012404280ad00b21cbc07ec13700f902b62d680ad05620ad477f40ad810a381c787405f817652e2002c005010a12d2002c005015a32cc02f40ad855a012402c91cd0086059c39781d300ba1a7411280ac80bf0ab4024805900864734002868d0242017c07e869d0e5e074a02fc049055a02b402f810a8243001402482ad00b22eb477a815d02423ccc7ac8f531bfe3d5433d800b0f9503f60c881bb03fd001602491cd175a010c1568059033203f40028169025604840e9869d044a092a095c0430256079402f80ac82d32eb40fc824a82571a34085c6ab0db10016656800518c903f6024872f009247341f78043055a016413381d300ba0304056816702d20872042c049010a03f439780e481fb1c4402440e58c32058a064c7290501021615694d10091015e382811080930c941a4800781520ab4117822d00924074349800701ca301c0b5815a800f0ab418582ef07b2001a024c049045a08bc0548057010a0c2406482ee810b015c0548049045a0c94156831f29a6535432880610086098c1ed808514a2003a042c341010a0184021869d048e04ac0d3816103f202b40854049845a0c94156835901ca290c07d80bb0e6201240da80fc845b08b4192422f81520e5419282ad0cd208b619582b705f50136005804c800f536c12394df064a001c190812f05820aec1178f291dfa08b478f4007859e0bec15e80a9059e537c1188007067e1012003cefd000e407421e873084630c7c1178dfb02561cb40b0422f86521012116c6af0d1a56cc2db83f90db20812115c0f1036a094c03e40b383ee1cc40598514844307c40c391f2843b1dc446540ab80c202aa0bec9810baa02ac0be418183e206042a1421b8846084696380f4841b071428a40298bda00a2104c1170785081607081c103f9) (ReplayFast.packedGroup 6 0x1bc0758565006a01740168295007a03d200dc29501ea07ec00d803d98ba1d643a3811f01dd00b602e8017006a001c285806f0b66159427c850901e603ac00f806d03922bf401e808b05c20b64137806103d600b4252909105c9022e14a83f103d216943ac8cd7098500f602e82ad007a01bc00380f30a1616cc075806d00ba005c01a84f90a12007c13781c915fa01840f5802d05ca02f45248198805b317401640618402171439392ca80bb005c003806f0a1616cc27c850901e603ac036808f004e16140168017000e01bc075850b01e600d4284801f0b66023c013829500ba0b44054405d826e02a40f685a50eb1005e003806f006a0a540fb80f300da059402e812700c2005c351808b016a06ec1c596012335022e168816c80bb1cbc036816503ee007c1394035800e142c03785b303ee159407980eb003e01b413b808b00ba1cbc3938035004e047c0b28a5f049e0dca01ac2dd02ca2c6c0338373066a00d202ec00700de01b4045816501e607dc093806100ba1c9c98940b58e5e0b6a045c3f300de09dc490806f000e03ac28585b300ed007e037802e802353ec002400780da07dc03780110e120754040807b0aca001c1aa831f00760c1a003c06f00221c24150800700de004413d8081050a1a3403681f702ca0c14055801983e60e22003c01100de09ec040868d000d00462b28019002201bc03694c1049e1c1c39382a1000a03f47338e7901020b1c73140198aca0044037802f00da07dc383847505420c7c07e803b0086598c12281c7024d004603681c900221c9c54540118aca01b4008806f00321c1c393831f05d6062a00cc019003d01be018808b0086098c036835100e2151c03781c902ca06f405a80bb01961ee44d1801512d210742b281d1028a09543e08831086902ee396831e816b01b40458bad039202ec283815b0dce1a4c39082d7016902ee036808b02ca267c2b2803b039206f40fa813d034e1c9c0a140b5979e2674b438215074d022e05a899f027501be037872d01f501be03687b90176142c105406d836a022c29980990066146438186ff01fe10ac036808b013200cc28c939f00de00c40ad818f04a617745fa816080db022c03680998e0e0262062c0af024a07040af40af8406094c095808080db022c019851900da1ca418c820d0e3e2fd40e08a8b04a60582036c08b00664e7c036820d01461b22045c0f10116054c018408b811603c40578163175a0322057c0f1134600c2045c0f1006600c40a980af0102022c1a68064815f0cdc051409980c61462045c153009101be186817f091a129a036c099030a1452035c1c901c9017e348868b0e6100be017872d01890156211841f0171013e203831a8097019c10b40359cf236140978f40805f0714007800d005e055c09d402f801e00bc069400d801e148c007800d005f012c09d400d809e0034017800f00be03144358695078200d40c6857f0ec6017c1338547088e06bc15080cb21fe055410b83d5080e092402a85ed27064c5c2fb802680ab093402a94b510ee212403593c301f20342035c90b00d2186c89240558216079407c821c809f003c027804b0631013e02f831a801b0034035402f80aa00bc027806b80be003c06980e70541015602785010b3a0632017c04f00be031402780d70ec6017c2a3800f035e0a8487f8155001e02fc10b804f10d619640ef831b0542032c2c8866f031a165c2bf80af01ea111c66d968701160154036806b1036175403787610bca093427d943b0c621874ae4820710ea21dc97a87411092476c35f8321091603743c383c507c60fec12386070dbe218c1308a01005e090c21f84cd0359037673b84ef0485035e007852281a7017c062c00f0a460142045c997090e0a52031c00f0541017e348813480a30a8418d804b00bd00ee060802980ba047a007c051001e00a43fe869900c6458c01d84dd011502ce06e810a80c70ab401e80f5052a1d1c1c34051801e00a434c81c300a2018c323408b84a602a2031c16d0369014634c800f038600a40b68699001e070c3fe82c705aa014413180a3011621ac0ca862d01e21c1c8e787310a36135401382bf04460cb412b814d024a1e5ca03402d8392053c30a4029801e00b401484f70a02141402887fd07ce098c0da861514a2023c07e81c9046e0c12014c02d001e03d414a869900a2067c3fe83e704c600a40318747016606543169271018a023c06b87310f26034c8d285f701e2236c07740d7801e1ff4016869900a202cc0ca826300c600a493880c5011e18b40cf83e7036223b439180d3061203c427e89e9235e07242fa80f681a7034c094876b234902ce00787fd02f6003c3fe842d005a018c06b869900a2067c1318045020602cc3cb852e80c71c1c0164029805a1c1c00791830eb22924769800f005a035c014869900a2067c3fe83e700c64694094858901e1018e131806301e203ac5a981d31aae0722031c26313e204b40dc4029805a003c3fe805107ce098c0c78029136a018c47781c881a7035c28d84d301a500ee16982c5007500b6016800f0ffa1a64028886b085a03d414a819f055a1d1c0bd813103220e1c6d68200826306f40c481c9038900b600787fd0d320144435842d01ea0a54156803d005903762b0822e805b1d1c0fd8dad1eb900a6007869900a21ff42238071031e))) (q (ReplayFast.packedGroup 6 0x23a2009c007002e004c00d80290032057c0808021010a08bc30d85e10ece4b0c43a88790246208c4389225003a07940d580e309ba2ef40d9803d24310086009801902be005c00d8029003f001c0808085045e332443a8123109e348c11a811703ca0076212962a8033001c00d80290a8e06bc0e28151292621d44278085046a348c4ae810d0e1a2a2c0f24017802600440158019001e0a8438280168033001c00d80850052582caff82350e1a1c8c4ae820c802f10a408840138022005c382802b0026094c21581108027001c00d80850a660044014818f03c202240f381c1012a07cc0408a51199221e443880190026009c17491e509c900664ac822e802f001c0ac801100360a84007801703e6037c0424017800e005c0a68071003600a40428253043a33245b3887905ce48942be401780220c7c174814d02b201c400d80290382023400c8017000e0214062821d0c362d9c97b82e68033001c051808d03820044150800f029a006c0c094c7010a094c5b380db049608ea00bc01b0052005600380208023001c0bb801d006205640a9814d0b9a0044150831f175a1cc40128ba5002e00540e080a316fe04e400c401d800e006c014803102b2054c0a6801100660c6438f8085003a007a019c00702b62eb40ce80430d26028c09f886b091a12aa00dc033035600a42f080350c3600dc96181c5038221e44408871106a006c922960b2bfe0a5407a870d26b2493c2d780688037038402a9295010205ec0988515008a172408180312856003c00d4037805200d430d8033035633242aa8881106a00dc02a92950102063c01c884d19420d3c35e80f50ac20a541f9836e807300cc01480351992220441a81ab006e015494a8081031e021c05c830f013e084414a80f500624d0c0848238806f332443c887110ee207c92295ff052a03d4391871f2ae61d1c9ac8036806b001c01981ab0052242c21193c30012491410882948067001c0148253006a00e401980a7001213741b08073104e208c90287d5116252d42be8495243100ce0148253006a332443a884f0066348c65c81010e1a2a2a019c029006a332443a88230072094c023803303b60282025c36109b9011e104809e807300e4129403584a600e4003802904a6178401a80a7001213741b0831701e900d60148035038a178430d854b2b1a21dc4248047014605ec28a84470346449437880cb02f2018a023c08107f233e201ed31b0afa0d84132403584a600d401ccb67029219ac26e86172bfe12041be871f03aa3a4201ac007038a00a412985e10066027c0a080a100fe107c30d834f06a64b0c040842b0146075c0bd800f00f100ce104825280570bac380831e8053042c01484f3005616ac0198295163e03d2019c0f5000e00a4279802b0b5606dc085842104a6292c910803302420202019c0070b561d9c4918a4b031e0fcc13b816b15264b7400a80a5046500ae0148253248a00a4279810b04360a52014c1ab0462042c21584dd06c200a45b386172bfe0f94240837d0292043c0898b230e2a1c7c1508aab00e900a62d58073104620ac92b4021810a007e2a5823480331e5c4b480ae802f001c150848d022a1a644354011800e167c186819d02f1001e0088019000e0262008c0170042006438385b3003e03ac079806d005600a401c8797006610b404e808122220042019c1650492093c123402b8e3a007a00bc01f0e3a0064015800f0e0e007c00b82170d6a0ee427e850f004216cc00380eb01e601b401c879702ea030c53f8067042a01aa015c021002e001c03680650a2a156c1ab810a8043007c3cb800700da07e400c80eb01e61c1c2d98afd003e1c7400c80eb002e01b45b28215075200a408f83090095007e00380170e620064383401b813607cc10b4019802e001c01980190a2a006c21680e1012202040ec801f03e60a9c1c4401f8032001c01980170a2a006c21680488037006c03681650649006e1a8806c803301b41a8800700660c4c00bc0170042006a00bc017003207cc015401980421c8c00c87290b6602040368355003e05c403d8306803f001c90d801f097d00b610e805b01610086036802102ca00ae00c87230f1d008600b80f50d7a01b41f983f1052a1d1c3bc88bb117a481441a817b275a042c5e885aa8033001c00c806c802f001c0368017003307e40e48005010205ec2ad824c802f1c8c00b80072496173c90d4017842a12b401087230032005c003806d0e5200ac01c85488057007c9cf8ba9008e09f45458c0b0f1d0086003809900420c2409940218e46006438381a10635007e019800f0342025a00cc723002e085434686890d0e1b4c14f800700da013c3d180391f76020200bc723042a12b40bd8171023a001c00c8a91002e00cc28c8c410125006610a84ad02e219840c14017943600aa003c06d002e02040fb807b06aa1cbc00386c71b71001e036800700de03cc00b808103ee1cbc00f80ab0032012200fc017003705bc0364017800e01bc07a850b09f21424075806d0aca16cc01a8295002e0174016801b07e2022c289801f03a61d6408f829507e20ab40338cd70042130a00fc00700de03cc28585b301d601b401a802d002e159402e801b07e2142400f803d262e0b9403080bc81170934059856100b602e2030d5a70a26157ca2390911492077201ec06d000e) (q (ReplayFast.packedGroup 5 0x5940de800d045e08f408585e1010a002ca2d887910e2209414a887710920384008818703e21c741e18221269e08fc08d860f0992062ca15965b02e2003c02280db03e63ff2008c007001a08bc002810b0bc20214000800b28b621e44388825052a21dc4248875109e208c12a82351e2e258c2dd800f0102012c2a0400f82f605a2006c007010a0004005800502161784a2d8875109e232412a823527de1c349b54005800e0004006800b000a58040fc400d800e000407a81c9049a2fdc440883500b6242c2ac8bd1001e07e2002c007000202140f2810b045e3e149c24001800e004c008800100e2001407a824d00b61874485800d005a0054029800fac0202e2006c5e100e207040c78cc90aaa020443c86c7108a48f497a40058002004446891e30f1e4c1c0a380a90e3e033c150400180220034000817b00910006018800d0432083400780bf042e00440e2816300fa03b42af8067041a003c002832105f60fec33b87cd0fee1fe43d88829000252f40e684850d7229441d3400d8062004400c80050102003400d800f002e085a00dc01900221132006c011089a001c006868b00fa03b443540178022003400b816300fa089c38e80b700ce478c092401980220064066801b003a1cbc3938f82803b124c3938d848037004400c80cd088e00c400d8493283a1cb46c186dd009a354c0a583351ab5006e386801100320334223803100361cbc58d872d1ef61b740268e050296557a00dc72f1b010066008848f0641005e003805f00b1005600280cd010215540514013800e021400982350216005400880cd038a006c4ae83350649004e00381af0026042c0428011000a03340408555031e05ec0f8821e8027001c042810b0c36005c1178011043a004c0f284eb10ea21e409192250afa01c400c81af02c6040400e40198026042c10e81e50022005407c81c50199004e00c80110026052c4684013800e042c10e85e30032032c04280110026007c1048234803f332443c884510ee212443a884f0aaa186c265801b197213c4080870d0de2058c48787308027042c0088021003208f400881170026073c52f803f011a0aa200cc019052a005c05980f48033004400c801f04ee02040088004803f005c008813b00fa058401181170216007c0e080ae8047004409d810b00430054066401b83de348a00cc00701f604140ce8040802f0044b0595ff0216005439380cc802700440d780ac8023006c0098029002205245b3825300460792008c0070052006c0088013010a186c11e80e701da05240ab8631045e06940f28425036e17843b392c310ea21e4091931f21ea17fc11a88430e3a) (ReplayFast.packedGroup 4 0x70002001400681bd01ea13742158b6506c2002414a874700161784b0f887710f2207c8ed8871071a1e243bc924f04d61bc435e876124360144150872728aa000a005c00701ea002414a87470016001426e8361001a06f42158b65026600041ab8439105a20bc40f91db10e20e343c491a90ef209ac37886bd001e16ac464960100760144032400f8aba0002004c005001a06f42158b650266030426e8361042a12b407a800b00021f7c06c80090b561d9c5e8841f105620bc411887107964b940408197046500260038005042a1f7c07a800b0002003c17c8008801f03d42f0961f11021f0c30e8005085600340de8b65042a1f7ca4681010266002c000855901aa0bac02b8357144a03a403880cb0cbe020444d80e104560a82006c00102ca031c005c007001a08bc3b380850002002c08585e128b621dc424861b01ea003c0088013043a03349e98f0d030e1cfc1288173046a041c4b1802f0b51004e007930700090046003800f001a08bc002810b0bc20214000800b28b621e44388825052a21dc89782290586514c3108083045a0fcc20c400f800e00341178005047a042c2f080850002002ca2d887910e2209414a8875109e05940de800f058625549a18235045a0f0c43f811900ed003e00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38476 : (runProg 6 (evenMask 217) (s38476,get4 s38476 0) p38476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h64 h78 h87 h88 h93 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s38476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7527 u28 28),(R u1 Z3 1)⟩,⟨Z615,Z4842,Z615,Z615⟩,⟨(R u93 Z1495 93),(R Z5666 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2309 45),(R (R Z6923 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z164,Z3764,(R Z7665 u88 88),Z164⟩,⟨Z926,(R (R Z5016 u96 96) u112 112),Z926,Z926⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z7085 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,(R Z4142 u78 78),Z300,Z300⟩,⟨Z1111,(R Z5172 u78 78),Z1111,Z1111⟩,⟨Z1980,Z6426,Z1980,Z1980⟩,⟨(R u120 Z2764 120),(R Z7296 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z472,(R Z4495 u112 112),Z472,Z472⟩,⟨Z1304,Z5357,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7388 u16 16),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R Z7567 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4904 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1578,(R (R Z5759 u96 96) u126 126),Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z6959 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,Z3817,(R Z7703 u30 30),Z185⟩,⟨Z982,(R Z5065 u78 78),Z982,Z982⟩,⟨Z1866,Z6214,Z1866,Z1866⟩,⟨(R u49 Z2577 49),(R Z7137 u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4169 u78 78) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1147 u88 88),(R Z5212 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,Z6514,Z1996,Z1996⟩,⟨(R u120 Z2869 120),(R (R Z7323 u16 16) u30 30),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4626,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1341,(R Z5441 u126 126),Z1341,Z1341⟩,⟨Z2201,Z6798,Z2201,Z2201⟩,⟨Z3323,(R (R Z7424 u28 28) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7601 u30 30),(R u65 Z63 65)⟩,⟨Z762,(R Z4927 u96 96),Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5845 u112 112) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6992 u28 28) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7754 u28 28),(R u65 Z232 65)⟩,⟨Z1008,(R (R Z5097 u78 78) u112 112),Z1008,Z1008⟩,⟨Z1886,(R Z6286 u16 16),Z1886,Z1886⟩,⟨(R u60 Z2637 60),(R Z7180 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4234 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1165 23),(R Z5256 u126 126),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z2046 u111 111),(R Z6590 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 Z2947 60),(R (R Z7340 u16 16) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4756 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1358,(R Z5486 u126 126),Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z6843 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3395,(R Z7450 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R (R Z7645 u28 28) u88 88),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4964 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,Z6022,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z7053 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z271,Z4056,(R Z7785 u30 30),Z271⟩,⟨(R Z1041 u88 88),(R (R Z5136 u78 78) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1949,Z6358,Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z7238 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4351 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1254,(R Z5301 u126 126),Z1254,Z1254⟩,⟨(R Z2075 u56 56),(R Z6738 u28 28),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2999,(R (R Z7363 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨Z596,(R Z4789 u96 96),Z596,Z596⟩,⟨Z1407,(R (R Z5615 u96 96) u126 126),Z1407,Z1407⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6887,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3458,(R Z7501 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7533 u30 30),(R u1 Z18 1)⟩,⟨(R u45 Z622 45),(R Z4859 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1504 93),Z5681,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2314 109),(R Z6929 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z172,Z3773,(R Z7675 u88 88),Z172⟩,⟨Z931,(R Z5034 u126 126),Z931,Z931⟩,⟨Z1841,Z6138,Z1841,Z1841⟩,⟨(R u113 Z2550 113),Z7102,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4151 u78 78) u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1127,(R (R Z5181 u78 78) u126 126),Z1127,Z1127⟩,⟨Z1984,Z6442,Z1984,Z1984⟩,⟨Z2779,(R Z7301 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z480,(R Z4565 u96 96),Z480,Z480⟩,⟨Z1317,(R Z5374 u96 96),Z1317,Z1317⟩,⟨Z2175,Z6779,Z2175,Z2175⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7399 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7574 u88 88),Z35⟩,⟨Z724,(R Z4909 u78 78),Z724,Z724⟩,⟨(R u127 (R u93 Z1611 93) 127),(R (R Z5766 u96 96) u126 126),(R u127 (R u93 Z1611 93) 127),(R u127 (R u93 Z1611 93) 127)⟩,⟨(R u45 Z2338 45),Z6966,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z189,Z3823,(R (R Z7733 u28 28) u30 30),Z189⟩,⟨Z986,(R (R Z5071 u78 78) u126 126),Z986,Z986⟩,⟨Z1873,(R Z6238 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z7141 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,(R (R Z4184 u78 78) u126 126),Z354,Z354⟩,⟨(R u23 Z1152 23),Z5235,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2018,(R (R Z6534 u28 28) u30 30),Z2018,Z2018⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7327 u16 16),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4668 u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1345,(R Z5449 u112 112),Z1345,Z1345⟩,⟨Z2205,(R Z6809 u30 30),Z2205,Z2205⟩,⟨Z3328,(R Z7430 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z7618,(R u65 Z67 65)⟩,⟨(R Z774 u111 111),(R Z4932 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1742,Z5962,Z1742,Z1742⟩,⟨(R u49 Z2499 49),(R Z6997 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z244,Z3878,(R Z7760 u28 28),Z244⟩,⟨Z1019,(R Z5118 u78 78),Z1019,Z1019⟩,⟨Z1890,Z6306,Z1890,Z1890⟩,⟨(R Z2651 u56 56),(R Z7192 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z381,Z4254,Z381,Z381⟩,⟨(R u23 Z1171 23),(R Z5271 u96 96),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2050,Z6642,Z2050,Z2050⟩,⟨(R u60 Z2961 60),(R Z7345 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4761 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1374,(R Z5588 u96 96),Z1374,Z1374⟩,⟨(R u107 Z2232 107),(R Z6850 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3417,(R Z7455 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R (R Z7649 u28 28) u88 88),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4983,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z6054 u88 88),Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z7057 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,(R Z4084 u96 96),(R Z7792 u30 30),Z277⟩,⟨(R u93 Z1076 93),(R (R Z5151 u78 78) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z6374,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7248 u28 28) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,(R Z4430 u96 96),Z429,Z429⟩,⟨Z1278,(R Z5317 u96 96),Z1278,Z1278⟩,⟨Z2082,Z6749,Z2082,Z2082⟩,⟨(R u43 Z3015 43),(R (R Z7367 u16 16) u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z603,Z4801,Z603,Z603⟩,⟨Z1411,Z5626,Z1411,Z1411⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6895,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3464,(R Z7506 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7537 u30 30),(R u65 Z22 65)⟩,⟨(R u109 Z657 109),(R (R Z4863 u96 96) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u93 Z1515 93) u125 125),(R Z5691 u126 126),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u109 Z2324 109),(R Z6937 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3794,(R Z7682 u88 88),Z176⟩,⟨Z936,(R Z5045 u126 126),Z936,Z936⟩,⟨Z1852,Z6174,Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z7114 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z330,(R Z4160 u78 78),Z330,Z330⟩,⟨Z1138,Z5196,Z1138,Z1138⟩,⟨Z1988,(R (R Z6458 u30 30) u88 88),Z1988,Z1988⟩,⟨(R u23 Z2806 23),(R (R Z7310 u16 16) u28 28),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z488,(R (R Z4570 u96 96) u112 112),Z488,Z488⟩,⟨(R Z1332 u30 30),(R (R Z5380 u96 96) u126 126),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2192,(R Z6784 u30 30),Z2192,Z2192⟩,⟨(R (R Z3184 u30 30) u64 64),Z7406,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7589 u28 28),(R u1 Z39 1)⟩,⟨(R Z749 u16 16),(R Z4914 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5774 u96 96) u112 112),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6972 u28 28) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z193,Z3858,(R (R Z7738 u28 28) u30 30),Z193⟩,⟨Z992,(R (R Z5078 u78 78) u96 96),Z992,Z992⟩,⟨Z1878,(R (R Z6253 u16 16) u28 28),Z1878,Z1878⟩,⟨(R u113 Z2612 113),Z7167,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z4208,Z360,Z360⟩,⟨(R u23 Z1156 23),Z5240,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2026,(R Z6554 u28 28),Z2026,Z2026⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7332 u16 16) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4733 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1350,(R Z5466 u96 96),Z1350,Z1350⟩,⟨(R u43 Z2214 43),(R (R Z6820 u30 30) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3357,(R Z7435 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R (R Z7633 u28 28) u88 88),(R u65 Z71 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4946,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1756,(R Z5982 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7003 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,(R Z3980 u78 78),(R Z7773 u30 30),Z261⟩,⟨Z1029,(R (R Z5122 u78 78) u112 112),Z1029,Z1029⟩,⟨(R u109 Z1918 109),Z6322,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2666 120),Z7198,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z388,(R Z4307 u126 126),Z388,Z388⟩,⟨(R u23 Z1204 23),Z5279,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2056,Z6713,Z2056,Z2056⟩,⟨Z2982,(R (R Z7354 u16 16) u28 28),Z2982,Z2982⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4768,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),Z5592,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2239 107),(R Z6854 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3433,(R Z7459 u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R (R Z7654 u30 30) u88 88),Z141⟩,⟨Z906,(R Z4992 u96 96),Z906,Z906⟩,⟨Z1784,Z6074,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R Z7061 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,(R Z4104 u112 112),Z7806,Z289⟩,⟨Z1096,(R Z5158 u78 78),Z1096,Z1096⟩,⟨Z1967,Z6390,Z1967,Z1967⟩,⟨Z2734,(R Z7254 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4452 u112 112),Z455,Z455⟩,⟨Z1283,Z5340,Z1283,Z1283⟩,⟨(R u120 Z2091 120),(R Z6764 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7372 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z607,Z4826,Z607,Z607⟩,⟨Z1447,(R Z5633 u112 112),Z1447,Z1447⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6908 u30 30),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,Z7554,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4883,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1550 93),(R Z5753 u96 96),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2330 45),(R Z6949 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z180,Z3810,(R Z7690 u28 28),Z180⟩,⟨Z960,(R Z5060 u78 78),Z960,Z960⟩,⟨Z1859,(R Z6194 u28 28),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z7129 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,(R Z4165 u78 78),Z341,Z341⟩,⟨(R Z1142 u88 88),(R Z5203 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1992,(R Z6494 u28 28),Z1992,Z1992⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7317 u16 16),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z500,Z4592,Z500,Z500⟩,⟨Z1337,Z5431,Z1337,Z1337⟩,⟨Z2197,Z6793,Z2197,Z2197⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7414 u30 30),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7597 u30 30),(R u1 Z43 1)⟩,⟨Z753,Z4921,Z753,Z753⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5823 u112 112),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6977 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R Z7748 u28 28),(R u65 Z225 65)⟩,⟨Z999,(R (R Z5083 u78 78) u112 112),Z999,Z999⟩,⟨Z1882,(R Z6262 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z369,Z4224,Z369,Z369⟩,⟨(R u23 Z1160 23),(R Z5248 u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2038,(R Z6574 u30 30),Z2038,Z2038⟩,⟨(R u113 Z2928 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4741 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1354,Z5473,Z1354,Z1354⟩,⟨(R u43 Z2222 43),(R Z6824 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3375,(R Z7445 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R Z7640 u88 88),(R u1 Z91 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z4958,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1771,Z6002,Z1771,Z1771⟩,⟨(R u113 Z2510 113),Z7025,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,(R Z4029 u112 112),(R Z7779 u30 30),Z267⟩,⟨(R Z1036 u88 88),(R Z5130 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1931 109),Z6334,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u124 124),(R (R Z7228 u28 28) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z397,(R Z4331 u96 96),Z397,Z397⟩,⟨Z1213,Z5292,Z1213,Z1213⟩,⟨Z2064,(R Z6722 u30 30),Z2064,Z2064⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7358 u16 16) u28 28),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4778,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1391,(R Z5609 u96 96),Z1391,Z1391⟩,⟨(R u43 Z2243 43),Z6869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3452,Z7490,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R (R Z7658 u30 30) u88 88),Z159⟩,⟨Z921,(R Z5012 u96 96),Z921,Z921⟩,⟨(R u107 Z1818 107),Z6102,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z7065 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z296,(R Z4126 u78 78),Z296,Z296⟩,⟨Z1102,(R Z5165 u78 78),Z1102,Z1102⟩,⟨Z1973,(R Z6410 u28 28),Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z7288,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z463,Z4488,Z463,Z463⟩,⟨Z1290,(R Z5347 u112 112),Z1290,Z1290⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6769 u16 16) u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7377 u16 16),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z611,Z4832,Z611,Z611⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5645 u112 112) u126 126),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2305 45),(R Z6918 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3496,(R Z7523 u28 28),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7529 u28 28),(R u1 Z4 1)⟩,⟨Z616,Z4843,Z616,Z616⟩,⟨(R u93 Z1497 93),(R (R Z5667 u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),(R Z6926 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z165,Z3765,(R Z7667 u88 88),Z165⟩,⟨Z927,(R (R Z5019 u96 96) u126 126),Z927,Z927⟩,⟨Z1837,Z6126,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7086 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4144 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1114,(R (R Z5173 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1981,Z6430,Z1981,Z1981⟩,⟨(R u120 Z2772 120),(R (R Z7297 u16 16) u28 28),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z475,(R Z4496 u112 112),Z475,Z475⟩,⟨Z1307,(R Z5358 u112 112),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3111 45),(R Z7389 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R (R Z7568 u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4905 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u23 Z1580 23),(R Z5761 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2335 45),Z6960,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z186,Z3818,Z7721,Z186⟩,⟨(R Z983 u87 87),(R Z5066 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1867,Z6218,Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R Z7138 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4170 u78 78) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1149 23),Z5216,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2006,Z6518,Z2006,Z2006⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7324 u16 16),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4632 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1342,(R Z5444 u96 96),Z1342,Z1342⟩,⟨Z2202,Z6800,Z2202,Z2202⟩,⟨Z3324,(R (R Z7425 u30 30) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R Z7602 u30 30),(R u65 Z64 65)⟩,⟨Z764,Z4929,Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5855 u112 112) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6994 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7755 u28 28),(R u65 Z233 65)⟩,⟨(R Z1014 u28 28),(R (R Z5100 u78 78) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1887,Z6294,Z1887,Z1887⟩,⟨(R u60 Z2642 60),(R Z7182 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4235 u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1166 23),(R Z5268 u96 96),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2047 u111 111),(R Z6594 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 Z2957 60),(R (R Z7341 u16 16) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4758 u78 78) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1359,(R Z5492 u126 126),Z1359,Z1359⟩,⟨(R u107 Z2228 107),(R Z6846 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3399,(R Z7451 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R (R Z7646 u28 28) u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4979,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1776,Z6034,Z1776,Z1776⟩,⟨(R u113 Z2516 113),(R Z7054 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z272,Z4062,(R Z7787 u30 30),Z272⟩,⟨Z1042,(R (R Z5148 u78 78) u96 96),Z1042,Z1042⟩,⟨Z1955,(R Z6362 u28 28),Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z7239 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4352 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1270,(R (R Z5305 u112 112) u126 126),Z1270,Z1270⟩,⟨Z2076,(R Z6739 u30 30),Z2076,Z2076⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7364 u16 16) u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z597,Z4791,Z597,Z597⟩,⟨Z1408,(R Z5620 u112 112),Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R Z6889 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3460,(R (R Z7502 u28 28) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7534 u30 30),(R u65 Z19 65)⟩,⟨(R u45 Z627 45),(R Z4860 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1506 93),(R Z5682 u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2315 109),Z6933,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z173,Z3774,(R Z7676 u88 88),Z173⟩,⟨Z932,Z5036,Z932,Z932⟩,⟨Z1847,Z6158,Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z7108 u28 28) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4152 u78 78) u96 96),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1128,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1128,Z1128⟩,⟨Z1985,(R (R Z6453 u28 28) u88 88),Z1985,Z1985⟩,⟨(R Z2785 u126 126),(R Z7305 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,(R Z4566 u96 96),Z483,Z483⟩,⟨Z1327,(R Z5375 u96 96),Z1327,Z1327⟩,⟨Z2176,(R Z6781 u88 88),Z2176,Z2176⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7401 u28 28),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7576 u88 88),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R (R Z4911 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1614 93) 127),(R Z5768 u96 96),(R u127 (R u93 Z1614 93) 127),(R u127 (R u93 Z1614 93) 127)⟩,⟨(R u45 Z2339 45),Z6967,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z190,Z3830,(R (R Z7735 u28 28) u30 30),Z190⟩,⟨(R Z988 u87 87),(R Z5073 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,(R Z6242 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7142 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z4202,Z356,Z356⟩,⟨(R u23 Z1153 23),(R Z5237 u96 96),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2020,(R Z6542 u28 28),Z2020,Z2020⟩,⟨(R u120 Z2878 120),(R Z7328 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z512,(R Z4676 u112 112),Z512,Z512⟩,⟨Z1346,(R Z5452 u126 126),Z1346,Z1346⟩,⟨Z2206,Z6810,Z2206,Z2206⟩,⟨Z3351,(R Z7431 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,Z7624,(R u65 Z68 65)⟩,⟨(R Z775 u111 111),(R Z4935 u126 126),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1745,Z5970,Z1745,Z1745⟩,⟨(R u49 Z2500 49),(R Z6999 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z247,Z3879,(R Z7761 u28 28),Z247⟩,⟨Z1023,(R Z5119 u78 78),Z1023,Z1023⟩,⟨(R u45 Z1892 45),(R Z6310 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2660 120),(R Z7193 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z383,(R Z4274 u96 96),Z383,Z383⟩,⟨(R u23 Z1174 23),(R (R Z5272 u96 96) u112 112),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2051,Z6658,Z2051,Z2051⟩,⟨(R u60 Z2962 60),(R Z7347 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4762 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1381 u28 28),Z5589,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6851 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3418,(R Z7456 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7650 u28 28) u88 88),(R u65 Z128 65)⟩,⟨Z883,Z4984,Z883,Z883⟩,⟨Z1780,Z6058,Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R (R Z7058 u16 16) u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z283,Z4096,Z7797,Z283⟩,⟨(R u93 Z1077 93),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1964,Z6378,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z7250 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4432 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1279 u29 29),Z5320,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u120 Z2085 120),Z6753,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7368 u16 16) u30 30),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z604,(R Z4803 u96 96),Z604,Z604⟩,⟨Z1412,(R Z5627 u112 112),Z1412,Z1412⟩,⟨(R u107 Z2270 107),Z6898,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3465,(R Z7507 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7546,(R u65 Z23 65)⟩,⟨(R u109 Z659 109),(R (R Z4866 u96 96) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u93 Z1516 93) u125 125),(R Z5693 u112 112),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u109 Z2326 109),Z6939,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z177,Z3795,(R Z7685 u88 88),Z177⟩,⟨(R u23 Z941 23),(R (R Z5049 u112 112) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1853,Z6178,Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R Z7118 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,(R Z4161 u78 78),Z331,Z331⟩,⟨Z1139,(R Z5198 u96 96),Z1139,Z1139⟩,⟨Z1989,(R (R Z6459 u30 30) u88 88),Z1989,Z1989⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7311 u16 16) u30 30),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z489,(R (R Z4572 u96 96) u112 112),Z489,Z489⟩,⟨Z1334,Z5391,Z1334,Z1334⟩,⟨Z2193,Z6787,Z2193,Z2193⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7408,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨Z750,(R Z4915 u78 78),Z750,Z750⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5777 u96 96) u126 126),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6973 u30 30) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R (R Z7739 u28 28) u30 30),(R u1 Z195 1)⟩,⟨Z993,(R Z5079 u78 78),Z993,Z993⟩,⟨Z1879,(R (R Z6254 u16 16) u28 28),Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7170,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,(R Z4214 u96 96),Z363,Z363⟩,⟨(R u23 Z1157 23),Z5241,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2029,(R Z6558 u28 28),Z2029,Z2029⟩,⟨Z2893,(R (R (R Z7333 u16 16) u28 28) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z522 43),Z4734,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1351,(R Z5467 u96 96),Z1351,Z1351⟩,⟨(R u43 Z2216 43),(R Z6821 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3359,Z7438,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3683,(R (R Z7634 u30 30) u88 88),Z87⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4947 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1768,(R Z5990 u28 28),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7004 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3984,(R Z7776 u30 30),Z262⟩,⟨Z1030,(R (R Z5125 u78 78) u126 126),Z1030,Z1030⟩,⟨(R u109 Z1924 109),Z6325,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2667 120),(R Z7205 u28 28),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z390,Z4324,Z390,Z390⟩,⟨(R u23 Z1206 23),(R Z5280 u112 112),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2058,(R Z6715 u16 16),Z2058,Z2058⟩,⟨Z2992,(R (R Z7355 u16 16) u28 28),Z2992,Z2992⟩⟩,⟨⟨(R Z587 u16 16),Z4771,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1385 u28 28),(R Z5593 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),Z6856,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3434,Z7474,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3756,(R (R Z7655 u30 30) u88 88),Z150⟩,⟨Z907,Z4996,Z907,Z907⟩,⟨(R u43 Z1789 43),Z6078,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),(R Z7062 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,(R Z4116 u126 126),Z7820,Z292⟩,⟨Z1098,(R Z5159 u78 78),Z1098,Z1098⟩,⟨Z1968,Z6394,Z1968,Z1968⟩,⟨Z2742,(R Z7255 u28 28),Z2742,Z2742⟩⟩,⟨⟨Z459,(R Z4474 u96 96),Z459,Z459⟩,⟨Z1284,(R Z5342 u96 96),Z1284,Z1284⟩,⟨(R u120 Z2094 120),(R Z6765 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3045 107),(R Z7373 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z608,(R Z4828 u96 96),Z608,Z608⟩,⟨Z1453,(R Z5636 u126 126),Z1453,Z1453⟩,⟨(R u45 Z2299 45),Z6910,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3560,Z7559,(R u65 Z27 65)⟩,⟨Z676,(R Z4889 u112 112),Z676,Z676⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5754 u96 96),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2331 45),(R Z6950 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z181,Z3811,(R Z7692 u28 28),Z181⟩,⟨Z970,(R Z5061 u78 78),Z970,Z970⟩,⟨Z1861,(R Z6198 u30 30),Z1861,Z1861⟩,⟨Z2574,(R Z7131 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z344,(R Z4166 u78 78),Z344,Z344⟩,⟨(R Z1143 u88 88),(R Z5206 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1993,(R Z6498 u30 30),Z1993,Z1993⟩,⟨(R u120 Z2819 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z501,Z4596,Z501,Z501⟩,⟨Z1338,(R Z5433 u96 96),Z1338,Z1338⟩,⟨Z2198,(R Z6794 u88 88),Z2198,Z2198⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7598 u30 30),(R u1 Z44 1)⟩,⟨Z755,Z4922,Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5826 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6978 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7749 u28 28),(R u65 Z226 65)⟩,⟨Z1001,(R (R Z5086 u78 78) u126 126),Z1001,Z1001⟩,⟨Z1883,(R Z6266 u16 16),Z1883,Z1883⟩,⟨Z2626,(R Z7177 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z372,Z4228,Z372,Z372⟩,⟨(R u23 Z1161 23),Z5251,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2041,(R Z6578 u30 30),Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4751 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1355,Z5475,Z1355,Z1355⟩,⟨(R u43 Z2223 43),Z6837,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3378,(R Z7447 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R Z7641 u88 88),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4959,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z6010,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z7028,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z268,(R Z4031 u112 112),(R Z7782 u30 30),Z268⟩,⟨(R Z1037 u88 88),(R Z5131 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1936 109),Z6338,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R (R Z7229 u30 30) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z400 u88 88),(R Z4332 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1215,(R Z5293 u112 112),Z1215,Z1215⟩,⟨Z2067,(R Z6732 u16 16),Z2067,Z2067⟩,⟨(R Z2996 u124 124),(R (R Z7359 u16 16) u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4779 u112 112),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1394,(R Z5610 u96 96),Z1394,Z1394⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6871,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3454,(R Z7491 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7660 u88 88),Z160⟩,⟨Z922,(R Z5013 u96 96),Z922,Z922⟩,⟨(R u107 Z1819 107),(R Z6106 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z7066 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4130 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1105,(R Z5166 u78 78),Z1105,Z1105⟩,⟨Z1975,(R Z6414 u30 30),Z1975,Z1975⟩,⟨Z2759,(R Z7293 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z465,Z4492,Z465,Z465⟩,⟨(R u93 Z1292 93),(R Z5350 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6770 u16 16) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7379 u16 16),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z612,(R Z4833 u112 112),Z612,Z612⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5663 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6919 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,(R Z7524 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R Z7531 u30 30),(R u1 Z8 1)⟩,⟨Z617,(R Z4844 u112 112),Z617,Z617⟩,⟨(R u93 Z1498 93),(R (R Z5670 u96 96) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2311 45),(R Z6927 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z166,Z3767,(R Z7668 u88 88),Z166⟩,⟨Z928,Z5023,Z928,Z928⟩,⟨Z1838,(R Z6130 u28 28),Z1838,Z1838⟩,⟨Z2548,Z7091,Z2548,Z2548⟩⟩,⟨⟨Z309,(R (R Z4149 u78 78) u96 96),Z309,Z309⟩,⟨(R Z1116 u30 30),(R (R Z5176 u78 78) u126 126),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1982,Z6434,Z1982,Z1982⟩,⟨(R u120 Z2773 120),(R (R Z7298 u16 16) u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z476,(R Z4508 u126 126),Z476,Z476⟩,⟨Z1315,(R Z5361 u126 126),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6776 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3113 45),(R Z7393 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7569 u30 30) u88 88),(R u65 Z32 65)⟩,⟨(R Z696 u30 30),(R Z4906 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u23 Z1589 23),(R Z5762 u96 96),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2336 45),(R Z6961 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z187,Z3820,Z7724,Z187⟩,⟨(R Z984 u87 87),(R Z5067 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1869,Z6222,Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7139 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4172 u78 78) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1150 23),(R Z5217 u112 112),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2008,Z6522,Z2008,Z2008⟩,⟨(R u120 Z2872 120),(R Z7325 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z509,Z4652,Z509,Z509⟩,⟨Z1343,Z5447,Z1343,Z1343⟩,⟨Z2203,Z6801,Z2203,Z2203⟩,⟨Z3325,(R Z7426 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,Z7607,(R u65 Z65 65)⟩,⟨(R Z772 u111 111),Z4930,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5903,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6995 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R Z7756 u28 28),(R u65 Z237 65)⟩,⟨Z1017,(R Z5115 u78 78),Z1017,Z1017⟩,⟨Z1888,Z6298,Z1888,Z1888⟩,⟨(R u60 Z2643 60),(R Z7186 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4236 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1167 23),(R Z5269 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2048 u111 111),Z6630,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 Z2958 60),(R (R Z7343 u16 16) u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4759 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,(R Z5497 u126 126),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R Z6848 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3401,(R Z7453 u30 30),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R (R Z7647 u28 28) u88 88),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4981 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1777,(R Z6038 u16 16),Z1777,Z1777⟩,⟨(R u113 Z2517 113),(R Z7055 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z273,Z4076,(R Z7788 u30 30),Z273⟩,⟨(R u23 Z1045 23),(R (R Z5149 u78 78) u96 96),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1956,(R Z6366 u30 30),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7242,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4362 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1275 u29 29),Z5314,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u120 Z2078 120),Z6740,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7365 u16 16) u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z599,(R Z4794 u112 112),Z599,Z599⟩,⟨Z1409,(R Z5623 u126 126),Z1409,Z1409⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6891 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3462,(R (R Z7503 u30 30) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R Z7535 u30 30),(R u65 Z20 65)⟩,⟨(R u45 Z631 45),(R Z4861 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1509 93),Z5687,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2317 109),(R Z6934 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z174,Z3782,(R Z7678 u88 88),Z174⟩,⟨Z933,(R Z5040 u126 126),Z933,Z933⟩,⟨Z1849,Z6162,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4154 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1129,Z5193,Z1129,Z1129⟩,⟨Z1986,(R (R Z6454 u28 28) u88 88),Z1986,Z1986⟩,⟨Z2787,(R Z7307 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z484,(R Z4567 u96 96),Z484,Z484⟩,⟨(R (R Z1329 u28 28) u30 30),(R Z5376 u96 96),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2177,Z6782,Z2177,Z2177⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7402 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7578 u28 28),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),(R Z4912 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1617 127),(R (R Z5769 u96 96) u112 112),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2360 109),Z6969,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z191,Z3848,(R (R Z7736 u28 28) u30 30),Z191⟩,⟨Z989,(R Z5075 u78 78),Z989,Z989⟩,⟨Z1876,(R (R Z6246 u16 16) u88 88),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z7147,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z4204,Z357,Z357⟩,⟨(R u23 Z1154 23),Z5238,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2021,(R Z6546 u28 28),Z2021,Z2021⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7329 u16 16),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4702 u112 112) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1347,(R Z5464 u96 96),Z1347,Z1347⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3352,(R Z7432 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z7625,(R u65 Z69 65)⟩,⟨(R Z776 u111 111),Z4940,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1754,Z5974,Z1754,Z1754⟩,⟨(R u49 Z2502 49),(R Z7001 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z255,Z3881,(R Z7764 u28 28),Z255⟩,⟨Z1024,(R Z5120 u78 78),Z1024,Z1024⟩,⟨(R u45 Z1899 45),(R Z6314 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2661 120),Z7195,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z384,(R Z4276 u96 96),Z384,Z384⟩,⟨(R u23 Z1202 23),(R (R Z5275 u96 96) u126 126),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2053,Z6682,Z2053,Z2053⟩,⟨Z2965,(R Z7351 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z565,(R (R Z4763 u78 78) u112 112),Z565,Z565⟩,⟨(R Z1382 u28 28),Z5590,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6852 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3420,(R Z7457 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R (R Z7652 u30 30) u88 88),(R u65 Z130 65)⟩,⟨Z904,Z4985,Z904,Z904⟩,⟨Z1781,(R Z6062 u28 28),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z4098,Z7798,Z285⟩,⟨(R Z1091 u87 87),(R (R (R Z5155 u78 78) u96 96) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1965,Z6382,Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z7251 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4444,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1280 u29 29),(R Z5322 u112 112),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u120 Z2087 120),(R Z6754 u28 28),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3041 107),(R Z7370 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z605,(R Z4808 u112 112),Z605,Z605⟩,⟨Z1441,(R Z5630 u126 126),Z1441,Z1441⟩,⟨(R u107 Z2272 107),Z6902,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3467,(R Z7508 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,Z7547,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4868,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1517 93) u125 125),(R Z5696 u126 126),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6942,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z178,Z3799,(R (R Z7688 u28 28) u30 30),Z178⟩,⟨(R u23 Z953 23),(R Z5057 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1856,Z6182,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z7125,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,(R Z4163 u78 78),Z333,Z333⟩,⟨Z1140,Z5201,Z1140,Z1140⟩,⟨Z1990,(R Z6462 u88 88),Z1990,Z1990⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7312 u16 16),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z495,(R (R Z4582 u96 96) u126 126),Z495,Z495⟩,⟨Z1335,(R Z5403 u112 112),Z1335,Z1335⟩,⟨Z2195,Z6788,Z2195,Z2195⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7411 u88 88),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7593 u28 28),(R u1 Z41 1)⟩,⟨Z751,(R (R Z4916 u78 78) u112 112),Z751,Z751⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5781 u96 96) u112 112) u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6974 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R Z7743 u28 28),(R u1 Z200 1)⟩,⟨Z995,(R Z5080 u78 78),Z995,Z995⟩,⟨Z1880,(R (R Z6257 u16 16) u30 30),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z7173 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,(R Z4216 u96 96),Z365,Z365⟩,⟨(R u23 Z1158 23),(R Z5242 u112 112),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2032,(R Z6562 u28 28),Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4738,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1352,(R (R Z5468 u96 96) u112 112),Z1352,Z1352⟩,⟨(R u43 Z2218 43),(R Z6822 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3372,Z7440,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7635 u88 88),Z88⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z4954,(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1769,(R Z5994 u30 30),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z7005 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z4004,(R Z7777 u30 30),Z263⟩,⟨Z1031,(R (R Z5128 u78 78) u96 96),Z1031,Z1031⟩,⟨(R u109 Z1925 109),Z6326,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,(R Z7217 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z392,(R Z4329 u96 96),Z392,Z392⟩,⟨(R u23 Z1207 23),Z5286,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2060,(R Z6719 u88 88),Z2060,Z2060⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7356 u16 16) u28 28),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4772,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1388,(R Z5596 u126 126),Z1388,Z1388⟩,⟨(R (R u107 Z2241 107) u111 111),Z6857,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3437,Z7477,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3758,(R (R Z7656 u30 30) u88 88),Z152⟩,⟨Z908,(R Z4997 u112 112),Z908,Z908⟩,⟨Z1807,Z6086,Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R Z7063 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4122 u78 78),Z7835,(R Z294 u78 78)⟩,⟨Z1099,(R (R Z5160 u78 78) u112 112),Z1099,Z1099⟩,⟨Z1969,(R Z6402 u88 88),Z1969,Z1969⟩,⟨Z2754,(R Z7263 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z460,(R Z4476 u96 96),Z460,Z460⟩,⟨(R u93 Z1286 93),Z5344,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2097 u112 112),(R Z6766 u16 16),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u60 Z3066 60),(R Z7374 u16 16),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z609,Z4829,Z609,Z609⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5638 u112 112),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2300 45),Z6915,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3493,Z7519,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3561,Z7561,(R u65 Z28 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4892 u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1572,(R Z5755 u96 96),Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z6954,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z182,Z3813,(R Z7693 u28 28),Z182⟩,⟨Z971,(R (R Z5063 u78 78) u96 96),Z971,Z971⟩,⟨Z1862,Z6206,Z1862,Z1862⟩,⟨Z2575,(R Z7132 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R Z347 u87 87),(R Z4167 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1144 u88 88),Z5209,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1994,Z6506,Z1994,Z1994⟩,⟨(R u127 (R u120 Z2821 120) 127),(R Z7321 u16 16),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z505,(R Z4604 u112 112),Z505,Z505⟩,⟨Z1339,Z5437,Z1339,Z1339⟩,⟨Z2199,(R Z6796 u28 28),Z2199,Z2199⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7599 u30 30),(R u1 Z45 1)⟩,⟨Z756,Z4924,Z756,Z756⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5830 u112 112) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6979 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7750 u28 28),(R u65 Z227 65)⟩,⟨Z1002,(R Z5090 u78 78),Z1002,Z1002⟩,⟨Z1884,(R Z6269 u16 16),Z1884,Z1884⟩,⟨Z2628,(R (R Z7178 u16 16) u28 28),Z2628,Z2628⟩⟩,⟨⟨(R Z374 u16 16),Z4232,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1162 23),Z5252,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2043 u111 111),(R Z6582 u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2942 u125 125),(R (R Z7338 u16 16) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4752 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1356,(R Z5479 u126 126),Z1356,Z1356⟩,⟨(R u43 Z2224 43),(R (R Z6839 u28 28) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3380,(R Z7448 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R (R (R Z7643 u28 28) u30 30) u88 88),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4960,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1773,Z6014,Z1773,Z1773⟩,⟨(R u113 Z2512 113),(R Z7037 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,(R Z4050 u78 78),(R Z7783 u30 30),Z269⟩,⟨(R Z1038 u88 88),(R Z5132 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1939,Z6342,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z7230 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z401,Z4344,Z401,Z401⟩,⟨Z1218,(R Z5296 u126 126),Z1218,Z1218⟩,⟨(R Z2072 u56 56),Z6735,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2997 u126 126),(R (R Z7360 u16 16) u28 28),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z593,Z4786,Z593,Z593⟩,⟨Z1395,(R Z5611 u96 96),Z1395,Z1395⟩,⟨(R u43 Z2246 43),Z6876,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3455,(R Z7492 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3762,(R Z7662 u88 88),Z161⟩,⟨Z923,(R Z5014 u96 96),Z923,Z923⟩,⟨(R u107 Z1827 107),Z6110,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7072 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4138 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1107,(R (R Z5167 u78 78) u112 112),Z1107,Z1107⟩,⟨Z1976,Z6418,Z1976,Z1976⟩,⟨(R Z2760 u56 56),(R Z7294 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z470,(R Z4493 u112 112),Z470,Z470⟩,⟨(R u93 Z1293 93),(R Z5353 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7383 u16 16),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z613,(R Z4836 u126 126),Z613,Z613⟩,⟨(R u93 Z1493 93),(R Z5664 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3501,(R Z7525 u28 28),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R Z7532 u30 30),(R u1 Z9 1)⟩,⟨Z618,(R Z4847 u126 126),Z618,Z618⟩,⟨(R u93 Z1503 93),(R Z5675 u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2312 45),(R Z6928 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z167,Z3771,(R Z7673 u88 88),Z167⟩,⟨Z930,Z5030,Z930,Z930⟩,⟨Z1840,(R Z6134 u30 30),Z1840,Z1840⟩,⟨(R u113 Z2549 113),(R Z7098 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4150 u78 78) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1126,(R (R Z5178 u78 78) u112 112),Z1126,Z1126⟩,⟨Z1983,Z6438,Z1983,Z1983⟩,⟨(R u120 Z2776 120),(R Z7299 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z478,(R Z4564 u96 96),Z478,Z478⟩,⟨Z1316,(R Z5373 u96 96),Z1316,Z1316⟩,⟨Z2155,(R Z6777 u16 16),Z2155,Z2155⟩,⟨Z3163,Z7398,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z7573 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4908 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u93 Z1610 93),(R (R Z5763 u96 96) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2337 45),(R Z6962 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z188,Z3821,Z7728,Z188⟩,⟨(R Z985 u87 87),(R (R Z5068 u78 78) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1870,Z6226,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z7140 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z353,(R (R Z4182 u78 78) u126 126),Z353,Z353⟩,⟨(R u23 Z1151 23),(R Z5220 u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2017,Z6526,Z2017,Z2017⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7326 u16 16),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4656 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1344,Z5448,Z1344,Z1344⟩,⟨Z2204,(R Z6806 u88 88),Z2204,Z2204⟩,⟨Z3326,(R Z7429 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,Z7613,(R u65 Z66 65)⟩,⟨(R Z773 u111 111),Z4931,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1731,Z5958,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z6996 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R Z7757 u28 28),(R u65 Z239 65)⟩,⟨Z1018,(R (R Z5117 u78 78) u96 96),Z1018,Z1018⟩,⟨Z1889,(R Z6302 u88 88),Z1889,Z1889⟩,⟨(R u60 Z2648 60),(R Z7190 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z380,(R Z4248 u126 126),Z380,Z380⟩,⟨(R u23 Z1168 23),(R Z5270 u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2049,Z6638,Z2049,Z2049⟩,⟨(R u60 Z2959 60),(R (R Z7344 u16 16) u30 30),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4760 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,(R (R Z5501 u112 112) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R Z6849 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3412,(R Z7454 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R (R Z7648 u28 28) u88 88),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4982,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z6050,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,(R Z4082 u96 96),(R Z7791 u30 30),Z276⟩,⟨(R Z1067 u29 29),(R (R Z5150 u78 78) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1959,Z6370,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z7244,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4364 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1276 u29 29),Z5315,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u120 Z2081 120),Z6742,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7366 u16 16) u30 30),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z602,(R Z4797 u126 126),Z602,Z602⟩,⟨Z1410,Z5625,Z1410,Z1410⟩,⟨(R u43 Z2251 43),(R Z6892 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3463,(R Z7504 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7536 u30 30),(R u65 Z21 65)⟩,⟨(R u45 Z633 45),(R Z4862 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R u93 Z1514 93) u125 125),(R Z5688 u112 112),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u109 Z2322 109),(R Z6936 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z175,Z3793,(R Z7680 u88 88),Z175⟩,⟨Z934,(R Z5042 u112 112),Z934,Z934⟩,⟨Z1850,(R Z6170 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z7112 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,(R Z4156 u78 78),Z328,Z328⟩,⟨Z1130,Z5195,Z1130,Z1130⟩,⟨Z1987,(R (R Z6457 u30 30) u88 88),Z1987,Z1987⟩,⟨(R u23 Z2803 23),(R (R Z7308 u16 16) u88 88),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z485,(R Z4568 u96 96),Z485,Z485⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5377 u96 96) u112 112),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2178,(R Z6783 u28 28),Z2178,Z2178⟩,⟨(R Z3183 u30 30),Z7405,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z7583,(R u1 Z38 1)⟩,⟨(R Z748 u16 16),(R Z4913 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5772 u96 96) u126 126),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6971 u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z192,Z3854,(R (R Z7737 u28 28) u30 30),Z192⟩,⟨Z990,(R Z5076 u78 78),Z990,Z990⟩,⟨Z1877,(R Z6250 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7161,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z4206,Z359,Z359⟩,⟨(R u23 Z1155 23),Z5239,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2022,(R Z6550 u28 28),Z2022,Z2022⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7330 u16 16),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4704 u112 112) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1348,(R Z5465 u96 96),Z1348,Z1348⟩,⟨(R u43 Z2213 43),(R (R Z6819 u28 28) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3353,(R Z7434 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7630,(R u65 Z70 65)⟩,⟨Z808,(R Z4942 u96 96),Z808,Z808⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z7002 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,(R Z3978 u78 78),(R Z7772 u30 30),Z256⟩,⟨Z1025,(R Z5121 u78 78),Z1025,Z1025⟩,⟨(R u45 Z1905 45),Z6318,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2664,Z7196,Z2664,Z2664⟩⟩,⟨⟨Z386,Z4291,Z386,Z386⟩,⟨(R u23 Z1203 23),Z5278,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2054,Z6694,Z2054,Z2054⟩,⟨Z2971,(R (R (R Z7353 u16 16) u28 28) u30 30),Z2971,Z2971⟩⟩,⟨⟨Z567,(R (R Z4766 u78 78) u126 126),Z567,Z567⟩,⟨(R Z1383 u28 28),Z5591,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6853 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3432,(R Z7458 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R (R Z7653 u30 30) u88 88),Z139⟩,⟨Z905,(R Z4986 u112 112),Z905,Z905⟩,⟨Z1782,(R Z6066 u30 30),Z1782,Z1782⟩,⟨Z2522,(R Z7060 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z286,Z4100,Z7803,Z286⟩,⟨Z1095,(R Z5157 u78 78),Z1095,Z1095⟩,⟨Z1966,Z6386,Z1966,Z1966⟩,⟨(R Z2731 u125 125),(R Z7253 u28 28),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4450 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R Z5325 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2088,Z6762,Z2088,Z2088⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7371 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z606,(R Z4811 u126 126),Z606,Z606⟩,⟨Z1442,Z5632,Z1442,Z1442⟩,⟨(R u107 Z2277 107),(R Z6907 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3488,(R Z7510 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,Z7552,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4878 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1518 93) u125 125),(R (R Z5700 u112 112) u126 126),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨Z2329,(R Z6947 u88 88),Z2329,Z2329⟩⟩,⟨⟨Z179,Z3800,(R Z7689 u28 28),Z179⟩,⟨(R u23 Z954 23),(R Z5058 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1858,Z6190,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z7128 u28 28) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,(R Z4164 u78 78),Z335,Z335⟩,⟨Z1141,Z5202,Z1141,Z1141⟩,⟨Z1991,(R Z6470 u88 88),Z1991,Z1991⟩,⟨(R u120 Z2816 120),(R Z7314 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z499,(R (R Z4584 u96 96) u126 126),Z499,Z499⟩,⟨Z1336,(R (R Z5410 u112 112) u126 126),Z1336,Z1336⟩,⟨Z2196,Z6791,Z2196,Z2196⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7413 u28 28),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7595 u28 28),(R u1 Z42 1)⟩,⟨Z752,(R (R Z4919 u78 78) u126 126),Z752,Z752⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5809 u112 112) u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6976 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7746 u28 28),(R u65 Z221 65)⟩,⟨Z996,(R Z5081 u78 78),Z996,Z996⟩,⟨Z1881,(R (R Z6258 u16 16) u30 30),Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R Z7175 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z4220,Z366,Z366⟩,⟨(R u23 Z1159 23),(R Z5245 u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2035,(R Z6570 u30 30),Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4739,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1353,(R (R Z5471 u96 96) u126 126),Z1353,Z1353⟩,⟨(R u43 Z2219 43),(R Z6823 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3373,(R (R Z7444 u28 28) u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R Z7638 u88 88),(R u1 Z89 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4956 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1770,Z5998,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7006 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,(R Z4012 u96 96),(R Z7778 u30 30),Z265⟩,⟨Z1035,(R Z5129 u78 78),Z1035,Z1035⟩,⟨(R u109 Z1930 109),Z6330,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2673 120),(R Z7227 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z394,(R Z4330 u96 96),Z394,Z394⟩,⟨(R u23 Z1209 23),(R Z5287 u112 112),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2062,(R Z6721 u28 28),Z2062,Z2062⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7357 u16 16) u28 28),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4774 u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1390,(R Z5608 u96 96),Z1390,Z1390⟩,⟨Z2242,Z6858,Z2242,Z2242⟩,⟨Z3451,Z7484,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R (R Z7657 u30 30) u88 88),Z158⟩,⟨Z920,(R Z5000 u126 126),Z920,Z920⟩,⟨(R u107 Z1815 107),Z6094,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z7064 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4124 u78 78),Z7846,(R Z295 u78 78)⟩,⟨Z1101,(R (R Z5163 u78 78) u126 126),Z1101,Z1101⟩,⟨Z1970,Z6406,Z1970,Z1970⟩,⟨(R Z2756 u56 56),Z7281,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z462,Z4484,Z462,Z462⟩,⟨(R u93 Z1287 93),Z5346,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2102,(R (R Z6767 u16 16) u88 88),Z2102,Z2102⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7375 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z610,Z4831,Z610,Z610⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5641 u126 126),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6917 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3495,(R (R Z7522 u28 28) u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,Z7564,(R u65 Z29 65)⟩,⟨(R Z693 u16 16),(R (R Z4896 u112 112) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1577 23),(R (R Z5756 u96 96) u112 112),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2333 45),Z6956,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z184,Z3816,(R Z7695 u28 28),Z184⟩,⟨Z972,(R Z5064 u78 78),Z972,Z972⟩,⟨Z1863,Z6210,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z7135 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4168 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1145 u88 88),Z5210,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1995,Z6510,Z1995,Z1995⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7322 u16 16) u28 28),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z506 u78 78),Z4624,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1340,(R Z5438 u112 112),Z1340,Z1340⟩,⟨Z2200,(R Z6797 u30 30),Z2200,Z2200⟩,⟨Z3322,(R Z7423 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7600 u30 30),(R u65 Z62 65)⟩,⟨Z758,Z4925,Z758,Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5841 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6982 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R Z7752 u28 28),(R u65 Z231 65)⟩,⟨Z1005,(R (R Z5092 u78 78) u96 96),Z1005,Z1005⟩,⟨Z1885,(R Z6278 u16 16),Z1885,Z1885⟩,⟨(R u60 Z2636 60),(R (R Z7179 u16 16) u30 30),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4233 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1164 23),(R Z5253 u112 112),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2044 u111 111),(R Z6586 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2946,(R (R Z7339 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R Z4755 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1357,Z5482,Z1357,Z1357⟩,⟨(R u43 Z2225 43),(R Z6842 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3392,(R Z7449 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7644 u28 28) u88 88),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4961 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,Z6018,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z7043 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,(R Z4052 u78 78),(R Z7784 u30 30),Z270⟩,⟨(R Z1040 u88 88),(R (R Z5133 u78 78) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u49 Z2687 49),(R Z7236 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4349 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1227 u56 56),(R Z5298 u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2074 u56 56),(R Z6736 u88 88),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7362 u16 16) u30 30),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z594,Z4787,Z594,Z594⟩,⟨Z1397,(R (R Z5612 u96 96) u112 112),Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R Z6885 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3456,Z7499,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3763,(R Z7663 u88 88),Z162⟩,⟨Z924,(R Z5015 u96 96),Z924,Z924⟩,⟨(R u107 Z1828 107),Z6114,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z7073 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4140 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1108,(R (R Z5170 u78 78) u126 126),Z1108,Z1108⟩,⟨Z1979,Z6422,Z1979,Z1979⟩,⟨(R u120 Z2763 120),(R (R Z7295 u16 16) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z471,(R Z4494 u112 112),Z471,Z471⟩,⟨(R u93 Z1299 93),Z5356,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7386 u16 16),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z614,(R Z4839 u96 96),Z614,Z614⟩,⟨(R u93 Z1494 93),(R Z5665 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),(R (R Z6922 u16 16) u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3512,(R Z7526 u28 28),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38476 ok38476)
