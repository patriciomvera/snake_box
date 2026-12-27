import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s29912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 12819243175) (lf 1008919575893114958) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192783) (lf 1004399483054063624) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 114354578489356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1138699) (lf 107212988088350) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 8855392002071987912728) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023635) (lf 1004400584578973734) (lf 2023635) (lf 2023635)) (node (lf 66528306159701) (lf 792724797909237798) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295408773) (lf 1135014319085289502) (lf 14295408773) (lf 14295408773)) (node (lf 35738222010417) (lf 900825490133680192) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353229) (lf 1062965522885083192) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 882806686598266936) (lf 2072701) (lf 2072701))) (node (node (lf 1581201) (lf 1135039060579942512) (lf 1581201) (lf 1581201)) (node (lf 128106595147913) (lf 8855365002464456196160) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 7231889363602151653384) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 1153052360450097232) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780697633505422) (lf 7084261376612771282968) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085556937) (lf 122606552645644) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 6494001589552452780046) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215988393071165446) (lf 123154966773795) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8120639543) (lf 1080958479173025822) (lf 8120639543) (lf 8120639543)) (node (lf 6510288921) (lf 1004403883382341674) (lf 6510288921) (lf 6510288921)) (node (lf 16980582645) (lf 1153051258119880742) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282224791) (lf 1008913531129298998) (lf 12282224791) (lf 12282224791)) (node (lf 581699) (lf 1080976072298594380) (lf 581699) (lf 581699)) (node (lf 876647) (lf 130856849883196) (lf 876647) (lf 876647)) (node (lf 25636552766) (lf 8560226100085774745656) (lf 25636552766) (lf 25636552766))) (node (node (lf 15369347237) (lf 864777999537930270) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 7822347338732888768584) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 8560117987306438590472) (lf 136904835899593) (lf 136904835899593)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3228021) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1135001674298916888) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1004392886386851854) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 7674638249566820237332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956873) (lf 878307490654584856) (lf 9731956873) (lf 9731956873)) (node (lf 4228358195) (lf 9150449838557864919070) (lf 4228358195) (lf 4228358195)) (node (lf 679963) (lf 1004400585250062384) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 7010591507102250238000) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393353) (lf 927851487487967304) (lf 12416393353) (lf 12416393353)) (node (lf 125908377215173) (lf 7822284278442500816950) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 1071984269629177960) (lf 1597603) (lf 1597603)) (node (lf 1157563658807279808) (lf 1071971067906097212) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 3825524745) (lf 131952939237488) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 8855365009061525962828) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443023509) (lf 7527172385566955733016) (lf 16443023509) (lf 16443023509)) (node (lf 9003002017000365523092) (lf 950356289404665892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107210014928) (lf 9002803831672416895012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 819744752982736926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 8855364983772758523934) (lf 532543) (lf 532543)) (node (lf 2056347) (lf 140751649767472) (lf 2056347) (lf 2056347)) (node (lf 141303956283625) (lf 8781587024572645507120) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 954876383787122766) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 9298239977124063477814) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 6789041405042750504968) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 9003056047545201262654) (lf 3178765) (lf 3178765))) (node (node (lf 15772000427) (lf 1116998270368809024) (lf 15772000427) (lf 15772000427)) (node (lf 12322920481182758551622) (lf 9150593983432754987092) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104396091627) (lf 140748628738060) (lf 139104396091627) (lf 139104396091627)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 16040583345) (lf 1008922874427998292) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192777) (lf 1004403881100640264) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 140750239547404) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 105564056191040) (lf 5033517067) (lf 5033517067)) (node (lf 135802505322663) (lf 9150593950447406153752) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (node (lf 13724936103172250681444) (lf 1153018272770555942) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2080579607) (lf 112161730093132) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047669808) (lf 1116998272247857216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 1099000916973879352) (lf 1827023) (lf 1827023)) (node (lf 1711436585663037500) (lf 140749836877880) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1008911880251703440) (lf 819738704729260056) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 128107668906181) (lf 9298113881832055013440) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 792708305234821128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 1153051262549065832) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731336846) (lf 7822131139562495524888) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085556881) (lf 116010422517772) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 8560081961807954444302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113809185431691) (lf 131951059927107) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524816023577) (lf 7527091324072197799966) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272277) (lf 1004407181917274154) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 1153019372550635562) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 1008919577772163150) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 17181696060) (lf 1925349) (lf 1925349)) (node (lf 141304224751841) (lf 882809985133166652) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12282290311) (lf 954849992085504030) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461640) (lf 1153022668803866632) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178801))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 7822239225953552613400) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 950360685974847502) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 6789149506826970382372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940559) (lf 954852741401444376) (lf 14026940559) (lf 14026940559)) (node (lf 4093992987) (lf 7822320294045380313118) (lf 4093992987) (lf 4093992987)) (node (lf 1810643) (lf 122607358148656) (lf 1810643) (lf 1810643)) (node (lf 1117028513516142774) (lf 936845484885508144) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1269787) (lf 1080973874818842696) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 9298023804341949300790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 140753327775852) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 140753058463804) (lf 3187075) (lf 3187075))) (node (node (lf 3288637449) (lf 900819990696493110) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939109294114947140) (lf 9150539935839179931724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1153035862943596552) (lf 16040943787) (lf 16040943787)) (lf 3277117))) (node (node (node (lf 9740205143286557491204) (lf 3441023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134152365310100) (lf 8855337958876459368472) (lf 134152365310100) (lf 134152365310100)) (node (lf 974931) (lf 122606552842276) (lf 974931) (lf 974931)) (node (lf 9445818464106941382832) (lf 1153022670682914852) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1243006692703223812) (lf 900827138461597726) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228309023) (lf 9298113863140357341214) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1004407182454145074) (lf 6510321741) (lf 6510321741)) (node (lf 141303956185305) (lf 8781695110963702595632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1288063580368977934) (lf 1135020368882270286) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 44535120437257) (lf 7822320312737077985344) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 6493992579054663139336) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 8560226106682844512324) (lf 3293453) (lf 3293453))) (node (node (lf 130304007577771) (lf 954873081829687368) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 9298276022413756923988) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 1044931877552914444) (lf 139104396091621) (lf 139104396091621)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 16040419495) (lf 1080987065535823968) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595533) (lf 950367282642059272) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 140751447654412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 147335430619140) (lf 109960827043907) (lf 147335430619140) (lf 147335430619140)) (node (lf 9076626847213796245654) (lf 9298275989428408090648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 1098994318696153126) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 1062940778772791334) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691241495) (lf 116561320181844) (lf 3691241495) (lf 3691241495)) (node (lf 17248559295) (lf 954873083708735560) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 116011630624828) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719085) (lf 8707718987882426777656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 417827) (lf 927825095786348568) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 9150666030031676768320) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161865) (lf 8560081958509419560968) (lf 7584161865) (lf 7584161865)) (node (lf 3178789) (lf 1153055660864077932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 9297870665461944008728) (lf 12953460909) (lf 12953460909)) (node (lf 132505178546321) (lf 14965768204) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722499121) (lf 140747018305550) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113810124972175) (lf 136352529252472) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 9150404802561591132190) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 1044957720505810986) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 7674728333653995716650) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 954870336271843392) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 55531042086981) (lf 1135023665873649748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 950373883738456132) (lf 1925351) (lf 1925351)) (node (lf 141304224555201) (lf 140750239547452) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1035927981061849222) (lf 1134993977180651550) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 8855446071655795523656) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1062924286098374664) (lf 1925227) (lf 1925227)) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 12416606357) (lf 9297978751853001097240) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632852) (lf 1044957718626762766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 1153012775078117412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559497) (lf 1080953530968047640) (lf 114910844559497) (lf 114910844559497)) (node (lf 1414164371881738266) (lf 9298059819944828796958) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1827019) (lf 950373882396278832) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164280) (lf 7231979457584931782704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302683) (lf 954875276826345507) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 7822338321638029361206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 140753864745076) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 140753461166140) (lf 3260675) (lf 3260675))) (node (node (lf 7046733833) (lf 1116992772810670134) (lf 7046733833) (lf 7046733833)) (node (lf 990906280989769924) (lf 9298167931624653324364) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930661) (lf 1153051256106614792) (lf 68727060930661) (lf 68727060930661)) (lf 3408193))) (node (node (node (lf 110511187370117) (lf 10939924547) (lf 110511187370117) (lf 110511187370117)) (node (lf 34638307680295) (lf 8265060162915189489688) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 1044951123033391140) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 1153025969217847332) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575607) (lf 9150666011339979096094) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 116010825252920) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812360888) (lf 1153052358302613552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302673) (lf 1135023667417153620) (lf 1302673) (lf 1302673)) (node (lf 99135164195684672269221896) (lf 9298059838636526469184) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 8781388844198808289288) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 1153051260133146692) (lf 3244303) (lf 3244303))) (node (node (lf 1062946280693907620) (lf 1135017066924834888) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125265038) (lf 9298276037806919712880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 101159096745996) (lf 132507057627309) (lf 132507057627309)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 12819161231) (lf 1135039057157390448) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 1044951121154342920) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194319) (lf 140753461166092) (lf 16175194319) (lf 16175194319))) (node (node (lf 1207006482449645572) (lf 113259361976387) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362543159) (lf 918828892587393054) (lf 4362543159) (lf 4362543159)) (node (lf 8120901717) (lf 1004399485335765034) (lf 8120901717) (lf 8120901717)) (node (lf 16980549875) (lf 9002866883166711824422) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282175639) (lf 136352529481848) (lf 12282175639) (lf 12282175639)) (node (lf 17248559281) (lf 1135017068803883080) (lf 17248559281) (lf 17248559281)) (node (lf 17248821457) (lf 127557509644348) (lf 17248821457) (lf 17248821457)) (node (lf 1153060609606910172) (lf 7674728341350577111096) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1466531) (lf 1116976280136253464) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 7822338331533634011208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 828737102253850632) (lf 132506789404873) (lf 132506789404873)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 16174686353) (lf 927836091439497240) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 116012436029452) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107241) (lf 8560226076996030562318) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 711652306357305368) (lf 10671480967) (lf 10671480967)) (node (lf 12953526425) (lf 7600923336363444011038) (lf 12953526425) (lf 12953526425)) (node (lf 16711884953) (lf 1098994318964588586) (lf 16711884953) (lf 16711884953)) (node (lf 974963) (lf 1153049059365027882) (lf 974963) (lf 974963))) (node (node (lf 12416393367) (lf 1116999922857476160) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943859833552900) (lf 1117024660526923888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1062965524495695952) (lf 1990891) (lf 1990891)) (node (lf 141303419248833) (lf 1071964470836232252) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7046750245) (lf 112161729937484) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710789) (lf 9298239987019668127816) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 8560145008904202862600) (lf 7449960491) (lf 7449960491)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 16443138197) (lf 8265006119719660945432) (lf 16443138197) (lf 16443138197)) (node (lf 9003002018649834406084) (lf 116008409333780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 7231916400593078714404) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 94568603475998) (lf 3422724115) (lf 3422724115)) (node (lf 173731159212093) (lf 9150503881753393463326) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056403) (lf 1062972119417978928) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 8707746005082144538672) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579275) (lf 1008918479804039244) (lf 10671579275) (lf 10671579275)) (node (lf 15503794375) (lf 8855446061760190873654) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 882780298318807048) (lf 15906709733) (lf 15906709733)) (node (lf 3416479) (lf 1153029269497610302) (lf 3416479) (lf 3416479))) (node (node (lf 7046897673) (lf 927847086018904128) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472298815684) (lf 9150593980134220103758) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13429734148749317144652) (lf 792714901499052044) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3547567))) (node (node (node (lf 900799099506311300) (lf 83572547936280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107957927) (lf 8265069170114444247064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 950352991003951142) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 1153035864822644772) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295441557) (lf 1080950779504255006) (lf 14295441557) (lf 14295441557)) (node (lf 1581121) (lf 954863188104085558) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1004410481391730744) (lf 1843421) (lf 1843421)) (node (lf 9445854496202495295672) (lf 140749434224690) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15100797073) (lf 1135030264486920288) (lf 15100797073) (lf 15100797073)) (node (lf 128106595147973) (lf 9150503900445091135552) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 7674593206973476683784) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 8781695128555888640080) (lf 3227925) (lf 3227925))) (node (node (lf 11879669927) (lf 1080976070419546188) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412365) (lf 1004392885984198664) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 1062950674377408524) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 11879637135) (lf 1080977169931173966) (lf 11879637135) (lf 11879637135)) (node (lf 53331750395977) (lf 950357387037261832) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 129749620326412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1006739467) (lf 13087637648) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 9150539907251877609496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 1004403883113906214) (lf 1728663) (lf 1728663)) (node (lf 68727329415253) (lf 7010555472807673069606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1745045) (lf 105564660326464) (lf 1745045) (lf 1745045)) (node (lf 11806208975238779568176) (lf 954868685662224448) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810637) (lf 1062972119954849848) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 936849882932019256) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1843345) (lf 1135043458626453624) (lf 1843345) (lf 1843345)) (node (lf 119311039013061) (lf 8265096213702441074752) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 7674611221371986198536) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 1153055658985029712) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 1071961176731369638) (lf 7379409281792660979736) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178579145) (lf 116009885581324) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 6494019603950962294798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1216014781350232070) (lf 123156242235488) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 66524279136281) (lf 1116987276192055326) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901705) (lf 116009885728810) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 7674638261661448142890) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 1117004869317623884) (lf 614467) (lf 614467)) (node (lf 942187) (lf 134154579509308) (lf 942187) (lf 942187)) (node (lf 25636487230) (lf 8707800052675719594040) (lf 25636487230) (lf 25636487230))) (node (node (lf 1026915284114751620) (lf 900806796556959774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302231115) (lf 8265069196502723313736) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 8707691939896383438856) (lf 136905372803273) (lf 136905372803273)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 11289920813158002606098) (lf 7084369463003828371480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728707) (lf 1004393985898496014) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1062930883168141332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 97316511015049) (lf 900827138058944536) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228358187) (lf 9298023791147809767454) (lf 4228358187) (lf 4228358187)) (node (lf 614427) (lf 950360688256548912) (lf 614427) (lf 614427)) (node (lf 16712130743) (lf 8560118009296671146032) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563877001) (lf 954873085252239432) (lf 14563877001) (lf 14563877001)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1099005866588143720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157561459784024256) (lf 140751447654460) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7046897703) (lf 136350985748600) (lf 7046897703) (lf 7046897703)) (node (lf 59928820162573) (lf 9298086866831360507980) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 101167016476820) (lf 7600959361861928157208) (lf 101167016476820) (lf 101167016476820)) (node (lf 729159) (lf 1004399484933111844) (lf 729159) (lf 729159)) (node (lf 9445818464107210014896) (lf 1153018272636338212) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 878301993499017246) (lf 1220629) (lf 1220629)) (node (lf 35738356211743) (lf 9298086841542593069086) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 140752455073840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956283577) (lf 9002947953457562779696) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1288046537603203086) (lf 1008919579315667022) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8486430125394151096454) (lf 9298276005921082507318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 6789068426640514777096) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 1153049060707205182) (lf 3195149) (lf 3195149))) (node (node (lf 129204227498123) (lf 1135012668878323776) (lf 129204227498123) (lf 129204227498123)) (node (lf 12322785372643846045710) (lf 9298167936022699835476) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057873069) (lf 792726996127137804) (lf 132507057873069) (lf 132507057873069)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 16040468623) (lf 1080980468466057300) (lf 16040468623) (lf 16040468623)) (node (lf 12396716465226540220488) (lf 116007604027400) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211023) (lf 936856480001851404) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 105562780491840) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 9298167903037351002136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 1044957720237375526) (lf 2023623) (lf 2023623)) (node (lf 13724918087124272316500) (lf 7010591501604692099110) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691192343) (lf 112163273670732) (lf 3691192343) (lf 3691192343)) (node (lf 1441187618913452080) (lf 1135012670757371968) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826975) (lf 140751649833016) (lf 1826975) (lf 1826975)) (node (lf 1711436585662906428) (lf 7231979461982978293816) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 303139) (lf 864774701003046936) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 8855446067257749012544) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 7010555456314998652936) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1153052362060709992) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 8264852997332330070040) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 116010825220108) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 9002803819577788989454) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956871) (lf 131954482741360) (lf 9731956871) (lf 9731956871)) (node (lf 8120639513) (lf 7822239229252087496734) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 950367284923760682) (lf 14564368585) (lf 14564368585)) (node (lf 16980549861) (lf 1062942977796046890) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 918841539252813888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1613893) (lf 1008922876307046484) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1044957721847988286) (lf 1990885) (lf 1990885)) (node (lf 141304224751809) (lf 936853181466918972) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503646887) (lf 1008893187614048286) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 8855392028460266979400) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 882780298319200264) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 133602945163411) (lf 8264961083723387158552) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 1004403881503293454) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 7010510435711887654948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114910844559503) (lf 954870333587488792) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228276267) (lf 8265042151815214858270) (lf 4228276267) (lf 4228276267)) (node (lf 1810635) (lf 1004407182319927344) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 1044931877553012784) (lf 2039929) (lf 2039929))) (node (node (lf 2080595987) (lf 1117002671837872200) (lf 2080595987) (lf 2080595987)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 140753327874156) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 1071986461069115452) (lf 3195139) (lf 3195139))) (node (node (lf 7046832165) (lf 954863186225037366) (lf 7046832165) (lf 7046832165)) (node (lf 130305886871749) (lf 9298113888429124780108) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 8781695088973470040072) (lf 15772246187) (lf 15772246187)) (lf 3309885))) (node (node (node (lf 110510650499207) (lf 3473791) (lf 110510650499207) (lf 110510650499207)) (node (lf 134152767963284) (lf 9150485864056349065240) (lf 134152767963284) (lf 134152767963284)) (node (lf 679959) (lf 1004407181514620964) (lf 679959) (lf 679959)) (node (lf 9445818463007429755056) (lf 1062939679261163556) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182981044251920580612) (lf 918823944785068062) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 8855446048566051340318) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 950367285460631602) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 1153049059767681072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819095703) (lf 1008922877850550356) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845)) (node (lf 3326221) (lf 1153035866970128452) (lf 3326221) (lf 3326221))) (node (node (lf 130303739125925) (lf 1008916277358231624) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 9150666047623862812768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 1062946276330831884) (lf 132507057823917) (lf 132507057823917)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 12819193999) (lf 1117015862554853472) (lf 12819193999) (lf 12819193999)) (node (lf 114912858316945) (lf 936823494854443016) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194347) (lf 140753058463756) (lf 16175194347) (lf 16175194347))) (node (node (lf 1207006482449645572) (lf 109964250185800) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651826838) (lf 819749700785061918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1099000915765919782) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 140748628918310) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893331) (lf 123156846370912) (lf 10268893331) (lf 10268893331)) (node (lf 12953526449) (lf 1008916279237279816) (lf 12953526449) (lf 12953526449)) (node (lf 193520556802136) (lf 122608700391484) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445872513900345131228) (lf 8781505964177399201848) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 954846693550620696) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 9298239982621621616704) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 8781442887394336833544) (lf 8121032777) (lf 8121032777)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 11879686289) (lf 819749700382408728) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966728) (lf 116011227922444) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129454063665) (lf 1153025967741452302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892722831) (lf 138549405024380) (lf 13892722831) (lf 13892722831)) (node (lf 106115288719513) (lf 9297978755151535980574) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711950553) (lf 1062965521945559082) (lf 16711950553) (lf 16711950553)) (node (lf 8121147507) (lf 8560172049193664806954) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028832560971784) (lf 1008913531800387648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926090784102505085681668) (lf 1080987067414872160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1044951125180874820) (lf 1990887) (lf 1990887)) (node (lf 141303956250849) (lf 936856480001851452) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 3288653861) (lf 100067102031926) (lf 3288653861) (lf 3288653861)) (node (lf 13893197963) (lf 9150593976835685220424) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 140746615652360) (lf 7449976939) (lf 7449976939)) (lf 3227955))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 16443187379) (lf 7527136356769936703512) (lf 16443187379) (lf 16443187379)) (node (lf 119311307415701) (lf 1004392886789505044) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347153) (lf 6789194542823244169252) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14027202705) (lf 1080971123154092056) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371881672730) (lf 7600977379558972555294) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 2056415) (lf 1004417077924724784) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 8560145030894435418160) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269907) (lf 954875282128011340) (lf 1269907) (lf 1269907)) (node (lf 5302198343) (lf 9298077847537477845046) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 792708304429219848) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 140753863868476) (lf 3285391) (lf 3285391))) (node (node (lf 3825606665) (lf 1135007171320184886) (lf 3825606665) (lf 3825606665)) (node (lf 1062963875027697860) (lf 9150666036628746534988) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930637) (lf 1153055654153191432) (lf 68727060930637) (lf 68727060930637)) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 107212584542232) (lf 110511187435657) (lf 110511187435657)) (node (lf 93696104730989123407855638) (lf 9150503878454858579992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557378146326) (lf 1044957720103157796) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16846332147) (lf 8560226089090658467876) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220755) (lf 1008913529518686238) (lf 1220755) (lf 1220755)) (node (lf 12953575583) (lf 9298239963929923944478) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 122607895019576) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812229816) (lf 1153055656837546032) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1581215) (lf 1080987066810892384) (lf 1581215) (lf 1581215)) (node (lf 99135754527527676485877768) (lf 7600977398250670227520) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 1153052359644790852) (lf 3293455) (lf 3293455))) (node (node (lf 129754184655018) (lf 927853683088670796) (lf 129754184655018) (lf 129754184655018)) (node (lf 8781650092016033906830) (lf 116007603634184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 855785088431357964) (lf 139104127590573) (lf 139104127590573)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 16040583335) (lf 1135043455203901560) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353743) (lf 1044957718224109576) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 140753863868428) (lf 16040911055) (lf 16040911055))) (node (node (lf 147339658502148) (lf 113262785069134) (lf 147339658502148) (lf 147339658502148)) (node (lf 35737953558553) (lf 927836091842150430) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 950357389318963242) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 1153029267886997542) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546515) (lf 138551552737404) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231119024) (lf 927853684967718988) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9445746397716005191888) (lf 127558314950716) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1139548161054703836) (lf 8707746009480191049784) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1351717) (lf 1134990678645768216) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 8265060189303468556360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 7010591485112017682440) (lf 136904835915977) (lf 136904835915977)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 954857689203769368) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609772716176) (lf 127557509644300) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363565) (lf 1153035863346249742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13892706439) (lf 711652308504789016) (lf 13892706439) (lf 13892706439)) (node (lf 16711688377) (lf 7822284265248361283614) (lf 16711688377) (lf 16711688377)) (node (lf 9150593986187708924056) (lf 1099000916034355242) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 974951) (lf 7674647272159237783600) (lf 974951) (lf 974951))) (node (node (lf 101715094462601) (lf 1135014321366990912) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747322053) (lf 1135043457082949752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 140752455336016) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281824) (lf 140750642249788) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 3825606695) (lf 113261241565262) (lf 3825606695) (lf 3825606695)) (node (lf 42336231399437) (lf 9298276015816687157320) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 1153025967338799112) (lf 7181262891) (lf 7181262891)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 12416491669) (lf 8855301930079440338968) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 1044957719029415956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314353) (lf 7674638258362913259556) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 94568940027934) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9298077834343338311710) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1071979318672736304) (lf 1728667) (lf 1728667)) (node (lf 141303956300009) (lf 1153029268558086192) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269909) (lf 1080976073842098252) (lf 1269909) (lf 1269909)) (node (lf 13490512007) (lf 9150593966940080570422) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 936823494652559368) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 8560226103384309628990) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 954868683783176256) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9298167932724164952142) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 882786895388639244) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178821))) (node (node (node (lf 900803497552822404) (lf 107212585435160) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015777091751) (lf 8855364980474223640600) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 1004396186532397094) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876933) (lf 1080971123556745246) (lf 10268876933) (lf 10268876933)) (node (lf 35738356260921) (lf 1008906383632629814) (lf 35738356260921) (lf 35738356260921)) (node (lf 14832804045) (lf 950373882933149752) (lf 14832804045) (lf 14832804045)) (node (lf 16980599027) (lf 1153025970157371442) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253521) (lf 1117024662070427760) (lf 1253521) (lf 1253521)) (node (lf 110514274869385) (lf 9298077853035035983936) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8560036922513145774088) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 1153049061915164752) (lf 3277077) (lf 3277077))) (node (node (lf 12819243179) (lf 1117004867438575692) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434573) (lf 1004393985495842824) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 1071957873766367244) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391829))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 16040468647) (lf 1117005966950203470) (lf 16040468647) (lf 16040468647)) (node (lf 62127843418185) (lf 1004400582565707784) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 130849266171916) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 100065222352950) (lf 2885787659) (lf 2885787659)) (node (lf 105015642841255) (lf 9298113859841822457880) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 116009617293350) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 7674638259462424887334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 107215270019136) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 1008911881190768704) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2072797) (lf 1071972722139840568) (lf 2072797) (lf 2072797)) (node (lf 68727329235005) (lf 1044936275599523896) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1843393) (lf 711652313672171544) (lf 1843393) (lf 1843393)) (node (lf 128107132035269) (lf 8855392024062220468288) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 8560054936911655288840) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 8781713156148537688168) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 1071953479747289230) (lf 7526983234382605828120) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724066449) (lf 116010288283660) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946225) (lf 7231916388498450808846) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1216014782356905994) (lf 123154966773827) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 4362543129) (lf 1135001674701570078) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 122606955495466) (lf 5973286937) (lf 5973286937)) (node (lf 16712114405) (lf 8560081977201117233194) (lf 16712114405) (lf 16712114405))) (node (node (lf 6715326495144419672198) (lf 1135014320695902262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1614019) (lf 1135019267827138636) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 17180549180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 210014640652350) (lf 1153035866164822072) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1368103) (lf 918821195066474526) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 8855365006862502707272) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 8781478916191355863048) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244331))) (node (node (node (lf 882795696851320965) (lf 3309941) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12282388627) (lf 7379517368183718068248) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 950352989393338382) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 140747420958740) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114908697059465) (lf 918841536568459288) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228358171) (lf 7527172388865490616350) (lf 4228358171) (lf 4228358171)) (node (lf 1558296054108602394) (lf 1004403883784994864) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 16577880247) (lf 1153022671488221232) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139161) (lf 1008916278633300040) (lf 14564139161) (lf 14564139161)) (node (lf 125908377247941) (lf 8855301946572114755638) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1099005867393450088) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 1062977062656868412) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 7046750217) (lf 138550009004156) (lf 7046750217) (lf 7046750217)) (node (lf 51132458639373) (lf 8265096220299510841420) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846282987) (lf 8781587002582412951560) (lf 16846282987) (lf 16846282987)) (lf 3178813))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (node (lf 134152768077988) (lf 7822320290746845429784) (lf 134152768077988) (lf 134152768077988)) (node (lf 974937) (lf 1004400584444756004) (lf 974937) (lf 974937)) (node (lf 8892402629997261095088) (lf 828752495416639524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46730922074131) (lf 864780749256523806) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592311) (lf 8265096195010743402526) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 950360688390766642) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 1153035865627951152) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288063580369010710) (lf 1080977173353726030) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 1153051259730493502) (lf 3244301) (lf 3244301))) (node (node (lf 1053936882281627786) (lf 918844284810657864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322920481182758551566) (lf 9150666041026793046100) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127639725) (lf 882802288551657484) (lf 139104127639725) (lf 139104127639725)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 12819194023) (lf 1117009265485086804) (lf 12819194023) (lf 12819194023)) (node (lf 114912858317001) (lf 122604673794056) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449960527) (lf 140750642249740) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624500363) (lf 107215269789760) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 9150666008041444212760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 1062965521677123622) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 8560118003799113007142) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080563219) (lf 113262785298510) (lf 2080563219) (lf 2080563219)) (node (lf 12953575609) (lf 918844286689706056) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 140752455139384) (lf 1843297) (lf 1843297)) (node (lf 1711436585126035516) (lf 7674701319752812838968) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 319523) (lf 900803498022076440) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 9150593972437638709312) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 7231916385199915925512) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 1153055660595642472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 7583834161) (lf 8855148807692109463576) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 122607894986764) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 1153018271159943182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113809185431687) (lf 136350381768824) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 950373881993625642) (lf 16711885013) (lf 16711885013)) (node (lf 16980549845) (lf 140748897353770) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573011789929414664) (lf 927848738507571264) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 46734412161093) (lf 1080980470345105492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1099000917376532542) (lf 1876163) (lf 1876163)) (node (lf 141304224686305) (lf 1044939574134423612) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503515783) (lf 1080950781652107294) (lf 15503515783) (lf 15503515783)) (node (lf 15772262603) (lf 9150539933640156676168) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465800) (lf 936823494652952584) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260721))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177395601554) (lf 8855256894083166552088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 122605076447246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 7674593222366639472676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879456905) (lf 1008895936929988632) (lf 11879456905) (lf 11879456905)) (node (lf 4228210715) (lf 8855337962174994251806) (lf 4228210715) (lf 4228210715)) (node (lf 2056413) (lf 950367285326413872) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 1062946276330930224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080595979) (lf 1135017070347386952) (lf 2080595979) (lf 2080595979)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 140753462091886) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 1099008059235991612) (lf 3227907) (lf 3227907))) (node (node (lf 3825508361) (lf 1008906381753581622) (lf 3825508361) (lf 3825508361)) (node (lf 130306155323589) (lf 8855446073854818779212) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1153049057083326472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 1004410480049553444) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 140748494700580) (lf 1990771) (lf 1990771))) (node (node (lf 1243039678052057092) (lf 918841536971112478) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516127) (lf 9150593953745941037086) (lf 516127) (lf 516127)) (node (lf 6241820749) (lf 1044957721042681906) (lf 6241820749) (lf 6241820749)) (node (lf 136904835801273) (lf 8781713125362212110384) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140077751713934) (lf 1080980471888609364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 8855337980866691924032) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 738665109706276872) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 9003056050843736145988) (lf 3162383) (lf 3162383))) (node (node (lf 130304007577765) (lf 1080973871396290632) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 9298240000213807661152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091597) (lf 1071953475719790604) (lf 139104396091597) (lf 139104396091597)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 16040583339) (lf 1135030261064368224) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 950373879711924232) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 1071986461069115404) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1207006482449645572) (lf 112159850332227) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653868811560468630) (lf 864785697058848798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 140752454991910) (lf 6510288981) (lf 6510288981)) (node (lf 16712114419) (lf 8560145025396877279270) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671562903) (lf 123158389948512) (lf 10671562903) (lf 10671562903)) (node (lf 141300197695665) (lf 1080973873275338824) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556802128) (lf 116012436029500) (lf 193520556802128) (lf 193520556802128)) (node (lf 1153060609606975724) (lf 9002866893062316474424) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1368227) (lf 1008889889079164952) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 9298276011418640646208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820872) (lf 1153018270757289992) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 864785696656195608) (lf 16174686381) (lf 16174686381)) (node (lf 8265082710607389065360) (lf 122608297689100) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 7674728318260832927758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671480971) (lf 138548129792067) (lf 10671480971) (lf 10671480971)) (node (lf 136902151184567) (lf 7379562407478526738462) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 1062972119015325738) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 8560226092389193351210) (lf 991351) (lf 991351))) (node (node (lf 84122774184073) (lf 1080969474624847936) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 1117015864433901664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1062965523690389572) (lf 1892547) (lf 1892547)) (node (lf 141303956250817) (lf 1044942872669356092) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 3825524773) (lf 105564660170816) (lf 3825524773) (lf 3825524773)) (node (lf 8634004080183119200394) (lf 9298167929425630068808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 7231979435594699227144) (lf 7315742795) (lf 7315742795)) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 12013838485) (lf 7600923333064909127704) (lf 12013838485) (lf 12013838485)) (node (lf 121510330671253) (lf 1004393986301149204) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347121) (lf 792723698397610020) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 936845489248256136) (lf 1116999920173121560) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1414164371210584090) (lf 7822338308443889827870) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1826971) (lf 1044957720908464176) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 1153025970023153712) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269899) (lf 954875276826345539) (lf 1269899) (lf 1269899)) (node (lf 5302181895) (lf 8855392018564662329398) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 828737101985054728) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 7674728344649111994430) (lf 3318163) (lf 3318163))) (node (node (lf 7046897713) (lf 900825488254632000) (lf 7046897713) (lf 7046897713)) (node (lf 1062970472298815690) (lf 9298276018015710412876) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110016824881924623630630988) (lf 792711602964119564) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3506497))) (node (node (node (lf 684626317392527492) (lf 83572547674136) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93696104730989123407757334) (lf 9298077831044803428376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1071979317867429924) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8707800041680603316260) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 1080950779503992862) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 9298275992726942973982) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1004407182856798264) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 1153022671622438962) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1843359) (lf 1080987068958376032) (lf 1843359) (lf 1843359)) (node (lf 99135754527527676485861384) (lf 7822338327135587500096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 6494001586253917896712) (lf 7986798631) (lf 7986798631)) (node (lf 3326223) (lf 1153055658179723332) (lf 3326223) (lf 3326223))) (node (node (lf 129753983303844) (lf 954875280852942924) (lf 129753983303844) (lf 129753983303844)) (node (lf 1712209) (lf 1004380791356112904) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 882806686598234124) (lf 130307497500845) (lf 130307497500845)) (lf 3490127)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 16040386703) (lf 774706007527112728) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573265) (lf 1098994316682887176) (lf 123709085573265) (lf 123709085573265)) (node (lf 1080995317913796814) (lf 6493920524759159963662) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1171471) (lf 116559172468820) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 954857689606422558) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288969) (lf 1004400584847409194) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 8560226090190170095654) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 900827140072210486) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 954875282731991116) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 129756532932668) (lf 876645) (lf 876645)) (node (lf 1153060609204256988) (lf 8781532985775163473976) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1315106069256880132) (lf 94568604368926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803301) (lf 7231952413996934955016) (lf 136905372803301) (lf 136905372803301)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833297) (lf 1008900884732313624) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 17181597708) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 8781713106670514438158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892837519) (lf 878288798956634136) (lf 13892837519) (lf 13892837519)) (node (lf 16711622809) (lf 8265006123018195828766) (lf 16711622809) (lf 16711622809)) (node (lf 761931) (lf 140751649718314) (lf 761931) (lf 761931)) (node (lf 974903) (lf 1153019372953288752) (lf 974903) (lf 974903))) (node (node (lf 10268876937) (lf 918844280247222307) (lf 10268876937) (lf 10268876937)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1062977069569114216) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 1044949469739221052) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3288653833) (lf 116559776448596) (lf 3288653833) (lf 3288653833)) (node (lf 59928551710733) (lf 7822347340931912024140) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235)) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 16443187365) (lf 9150449835259330035736) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 1004393987374891044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506789224625) (lf 8560081973902582349860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 94568603738142) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 7822347315643144585246) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1098994319367241776) (lf 2056395) (lf 2056395)) (node (lf 141303956299961) (lf 8560226095687728234544) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1810581) (lf 1117004870861127756) (lf 1810581) (lf 1810581)) (node (lf 15503843527) (lf 9298167919530025418806) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 140746615259144) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 1153035866567475262) (lf 3547567) (lf 3547567))) (node (node (lf 1342130965958639626) (lf 1008911879311720512) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523139655) (lf 9298276019115222040654) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590604) (lf 792723697592205324) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195205))) (node (node (node (lf 900803498022609030) (lf 89620802043934) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015777091735) (lf 9298086838244058185752) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 1004399485067329574) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 8781713118765142343716) (lf 2007157) (lf 2007157))) (node (node (lf 14295441557) (lf 1116999920575774750) (lf 14295441557) (lf 14295441557)) (node (lf 35738356260913) (lf 1080963977670688822) (lf 35738356260913) (lf 35738356260913)) (node (lf 16980353237) (lf 1004417078461595704) (lf 16980353237) (lf 16980353237)) (node (lf 16980599019) (lf 1153035865762168882) (lf 16980599019) (lf 16980599019))) (node (node (lf 1581209) (lf 1135039055815114787) (lf 1581209) (lf 1581209)) (node (lf 128107132035271) (lf 7822347334334842257472) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1153012773199069192) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 8781713142954398154832) (lf 3293461) (lf 3293461))) (node (node (lf 11879669903) (lf 1135019265948090444) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412361) (lf 950352988990685192) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 140749836845068) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3473749))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243151) (lf 1135020365459718222) (lf 12819243151) (lf 12819243151)) (node (lf 62128917192781) (lf 828737103797354504) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211051) (lf 17180360716) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 107214598701110) (lf 2885804043) (lf 2885804043)) (node (lf 105015642742935) (lf 8855446045267516456984) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 122606687060006) (lf 2023647) (lf 2023647)) (node (lf 68727329300565) (lf 8560081975002093977638) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237015) (lf 109964250415176) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702576) (lf 1080969475228827712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 1071979319209607224) (lf 1843423) (lf 1843423)) (node (lf 1711436585663037532) (lf 1062950674377441336) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15100747921) (lf 94568201715736) (lf 15100747921) (lf 15100747921)) (node (lf 114912455598217) (lf 9150539929242110165056) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 6789194527430081380360) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9003074085033454960744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731369614) (lf 7600770210677578252312) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353741) (lf 122607358050316) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 7674638246268285353998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956875) (lf 123158389719136) (lf 9731956875) (lf 9731956875)) (node (lf 8120705081) (lf 7084369466302363254814) (lf 8120705081) (lf 8120705081)) (node (lf 8120901657) (lf 950363986388828202) (lf 8120901657) (lf 8120901657)) (node (lf 16712114389) (lf 1153018273038991402) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 900825489529700416) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 954876382243618894) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 17181597756) (lf 1892581) (lf 1892581)) (node (lf 141304224751857) (lf 1153049060304551992) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10847144912192639614982) (lf 927828394321231902) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996939) (lf 9150512912042392404040) (lf 5167996939) (lf 5167996939)) (node (lf 1117024664621465828) (lf 9002839845076273135624) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 7527091320773662916632) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 1004399483456716814) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 6494001601647080685604) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456911) (lf 927848735823216664) (lf 11879456911) (lf 11879456911)) (node (lf 4094058539) (lf 7600959365160463040542) (lf 4094058539) (lf 4094058539)) (node (lf 1827037) (lf 116010288382000) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 855780690384879664) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822186296669536392) (lf 1008916280780783688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 140753059438696) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1071984262045827132) (lf 3162371) (lf 3162371))) (node (node (lf 3825606693) (lf 864791193677463606) (lf 3825606693) (lf 3825606693)) (node (lf 59928551661581) (lf 8855392030659290234956) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 9002947931467330224136) (lf 16040943819) (lf 16040943819)) (lf 3244349))) (node (node (node (lf 4899151881) (lf 3408255) (lf 4899151881) (lf 4899151881)) (node (lf 134152768077972) (lf 8265042148516679974936) (lf 134152768077972) (lf 134152768077972)) (node (lf 729111) (lf 1004403882979688484) (lf 729111) (lf 729111)) (node (lf 9445818464107209818288) (lf 8560118002699601379364) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46730922074117) (lf 878307491057238046) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362592287) (lf 8855392005370522796062) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1004403883919212594) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 8707908134668730171440) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288063580369010702) (lf 1117005970372755534) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 57729796874309) (lf 7600959383852160712768) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 6125057697579801018376) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 1153055657777070142) (lf 3260685) (lf 3260685))) (node (node (lf 97318390292645) (lf 927851484065415240) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758518798) (lf 9298239993616737894484) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 130307900154029) (lf 936845484885409804) (lf 130307900154029) (lf 130307900154029)) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 11476983951) (lf 1135023663994601556) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 1004407179635572744) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 1044949469739221004) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 909820593553129611) (lf 109962102702152) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076653869361651925142) (lf 9298239960631389061144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 1062972118746890278) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250566740) (lf 1153022670817132582) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2080563207) (lf 116559776604244) (lf 2080563207) (lf 2080563207)) (node (lf 141300197744825) (lf 927851485944463432) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323098192) (lf 122608297689148) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224768237) (lf 8560145035292481929272) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 352291) (lf 918817896531591192) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 9298167925027583557696) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121098345) (lf 7674638242969750470664) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 1153052362329145452) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 167133284139057) (lf 9150296712871999160344) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085524113) (lf 14160461836) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695729) (lf 1062927584633257998) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671497359) (lf 136349106503747) (lf 10671497359) (lf 10671497359)) (node (lf 12416639129) (lf 8855256897381701435422) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1044951123436044330) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040563618513108) (lf 1153025969620500522) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028832560988180) (lf 954868685058244672) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 55531042054213) (lf 1117009267364134996) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 140752455188542) (lf 1876131) (lf 1876131)) (node (lf 141304224686273) (lf 1062953972912341052) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127005875298439) (lf 1116979578671136798) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980235) (lf 9298113886230101524552) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621449416) (lf 1044909887320457224) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309873))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 12416606373) (lf 9150404799263056248856) (lf 12416606373) (lf 12416606373)) (node (lf 102762089264516544363790356) (lf 1004407180038225934) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 8560036937906308562980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940553) (lf 1008913529116033048) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371881738282) (lf 9150485867354883948574) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810587) (lf 1004410480854859824) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 140749300006960) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 253979) (lf 927853686511222860) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 9298059833138968330294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 140753864646772) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 140753326932028) (lf 3252619) (lf 3252619))) (node (node (lf 7046897701) (lf 1080963975791640630) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898132676) (lf 9150593979034708475980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8781713103371979554824) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339772796967) (lf 7822338305145354944536) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 1004417077119418404) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 8560145024297365651492) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678253408260) (lf 927848736225869854) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4228309023) (lf 9298167906335885885470) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1062965522482430002) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302812360920) (lf 1153051258790969392) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302681) (lf 1117009268907638868) (lf 1302681) (lf 1302681)) (node (lf 99135754527527676485877828) (lf 9150485886046581620800) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167)) (node (lf 3211535) (lf 1153049061109858372) (lf 3211535) (lf 3211535))) (node (node (lf 96768634470564) (lf 1117002668415320136) (lf 96768634470564) (lf 96768634470564)) (node (lf 8781650092566125297806) (lf 9298276029010826690656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 140749299908620) (lf 139104396091565) (lf 139104396091565)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 16040419471) (lf 1117024658647875696) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 1004417075240370184) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 140753326931980) (lf 16175194343) (lf 16175194343))) (node (node (lf 147339658502154) (lf 112163273441356) (lf 147339658502154) (lf 147339658502154)) (node (lf 1515577) (lf 900814494077878302) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 950356289807319082) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 8707718977986822127654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893319) (lf 131954482970736) (lf 10268893319) (lf 10268893319)) (node (lf 17248559289) (lf 1117002670294368328) (lf 17248559289) (lf 17248559289)) (node (lf 193520556769360) (lf 122609505796156) (lf 193520556769360) (lf 193520556769360)) (node (lf 1153060609606975708) (lf 1153025970560024632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1400995) (lf 1080947483117223960) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 7600977402648716738632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 7674647250169005228040) (lf 136905372803303) (lf 136905372803303)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 16174817457) (lf 900814493675225112) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906966672) (lf 116011630624780) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312604388730732592) (lf 1153029266276384782) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13892706443) (lf 138551552508028) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297241) (lf 7527136360068471586846) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564270233) (lf 1071972721200316458) (lf 14564270233) (lf 14564270233)) (node (lf 8121147447) (lf 1153035865225297962) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 1080971125838446656) (lf 10268893321) (lf 10268893321)) (node (lf 97926681115941660810297348) (lf 1135030262943416416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 140751649931332) (lf 1892515) (lf 1892515)) (node (lf 141303956119745) (lf 1062957271447273532) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 2617548809) (lf 109962706681928) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 9150666034429723279432) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 7674701293364533772296) (lf 7315742763) (lf 7315742763)) (lf 3309875))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 16443138213) (lf 7822284261949826400280) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 950352989795991572) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 7010555471708161441828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 8389140541) (lf 8265060166213724373022) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1062965522348212272) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 7674728336952530599984) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671579283) (lf 954875284275494988) (lf 10671579283) (lf 10671579283)) (node (lf 13893181639) (lf 9298113876334496874550) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 74770817318920) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8560172060188781084734) (lf 3350935) (lf 3350935))) (node (node (lf 7046832137) (lf 918839886764146752) (lf 7046832137) (lf 7046832137)) (node (lf 1062970472097464516) (lf 8855446074954330406990) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788193594314408036) (lf 882783596853706764) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 89620399390744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015777091763) (lf 7822347312344609701912) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 140752454975524) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 8781587017975575740452) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253525) (lf 1080953531370700830) (lf 1253525) (lf 1253525)) (node (lf 105565935550622) (lf 900819992575541302) (lf 105565935550622) (lf 105565935550622)) (node (lf 16980386013) (lf 950367285863284792) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302006923448) (lf 1062947375842558002) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10671562897) (lf 1117015865977405536) (lf 10671562897) (lf 10671562897)) (node (lf 114912455614661) (lf 8265060184905422045248) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 6789149491433807593480) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 8707908152260916215888) (lf 3178773) (lf 3178773))) (node (node (lf 129754184655012) (lf 1008918476381487180) (lf 129754184655012) (lf 129754184655012)) (node (lf 44535523156041) (lf 950349690455752712) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 936849882931986444) (lf 139104127393965) (lf 139104127393965)) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 16040583311) (lf 6715326495137909162008) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595473) (lf 140752454746120) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 6493992582353198022670) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794823) (lf 116561319952468) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825655833) (lf 1008900885134966814) (lf 3825655833) (lf 3825655833)) (node (lf 8120967257) (lf 950360687853895722) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 1153035864956862502) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671546503) (lf 927848737836482614) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 1008918478260535372) (lf 565315) (lf 565315)) (node (lf 827427) (lf 129757338239036) (lf 827427) (lf 827427)) (node (lf 25636552814) (lf 1153029269094957112) (lf 25636552814) (lf 25636552814))) (node (node (lf 11611185285) (lf 819742003264143390) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443753096) (lf 9150503904843137646664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 7674674271766769500168) (lf 132506789388489) (lf 132506789388489)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3178869) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564863632) (lf 1080958478770372632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 680003) (lf 17181696012) (lf 680003) (lf 680003)) (node (lf 132507192107185) (lf 6493992585651732906004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600770206283894702214) (lf 878301993096364056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1116998273120780440) (lf 8855301933377975222302) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 761883) (lf 950357389721616432) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 828759092486406192) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094446217) (lf 918844288233209928) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 7600923349557583544374) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 1062977070374420584) (lf 1990819) (lf 1990819)) (node (lf 1157563659344150720) (lf 1062963868517138492) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 7046832167) (lf 123156846215264) (lf 7046832167) (lf 7046832167)) (node (lf 59928820162629) (lf 8265069198701746569292) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 1153029265873731592) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 16443187349) (lf 9298023787849274884120) (lf 16443187349) (lf 16443187349)) (node (lf 9002984002601856041108) (lf 950352990869733412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419117745) (lf 8781442902787499622436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 107213927727134) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 8265069173412979130398) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1099000916437008432) (lf 1663131) (lf 1663131)) (node (lf 136905775456441) (lf 8707800048277673082928) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14765211796) (lf 1135019269370642508) (lf 14765211796) (lf 14765211796)) (node (lf 13893165191) (lf 9150666024534118629430) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 6493893499862860808200) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 8707908142365311565886) (lf 3227913) (lf 3227913))) (node (node (lf 11611234443) (lf 1080969473349779520) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 8855446078252865290324) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314358860) (lf 140748494503948) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3227973))) (node (node (node (lf 900803498022609028) (lf 86871082819614) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135802505339063) (lf 8265096191712208519192) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728711) (lf 950357389050527782) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 6789194543922755797030) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220741) (lf 1134996726899245086) (lf 1220741) (lf 1220741)) (node (lf 35738356228145) (lf 1135007173199233078) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 1044957721445335096) (lf 1810645) (lf 1810645)) (node (lf 138555311407338) (lf 855785088431390776) (lf 138555311407338) (lf 138555311407338))) (node (node (lf 1843353) (lf 1135039055815114819) (lf 1843353) (lf 1843353)) (node (lf 114912455614601) (lf 8265069192104676802624) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 6789167505832317108232) (lf 16577847527) (lf 16577847527)) (node (lf 3375385) (lf 1153051260938453072) (lf 3375385) (lf 3375385))) (node (node (lf 16040468651) (lf 954876380364570702) (lf 16040468651) (lf 16040468651)) (node (lf 62127843434569) (lf 1004396184519131144) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 104457765879820) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p29912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43bc8243058209b46db830f1ab60afc016812701d11c566d680eb1b3e0f642c58665049e365c382c705058236da382cdad042a3fba2eec0eb04b6367a28fc715099a1c72075cdad1fbe371c6ad85dd01d6147428f85531b7a3f440f58d83010a07743d087490ec21c147f08d648e0b356c0428523805a0242075c5dd07b2363c6e481d51b82193460a83d91b1e3f7c6e38523007e35940218dbd089607546e08dad063e008c0078dc90bba15940c98c17037635e4382857d0b52169c1b286cb066e1f8407587531b2e210c142868b1b6e19b416185430b86360a291cdad0bba3fcc0f58d831fc2148a382c57d0362169c02e805f0dd21b6c24845239ab617747f981eb1b0602140c78dad1aca00b416182c90a463f4a366c7a10e9220ba291cdad1fbe371c2918705182616e42dd84c5100a1d6443387228a4717742b28d5b07b2363c6d683011fbe371c7f886cd1fe607ac12a8d831aca063c042802d05b21f143e387c90e921d3c3a987a110821d9c0ee80990a460edc3468449089636f43efc32506a11b362ee83d91b1e36b41808fdf1b8e008c021803f1b7a359418f844b05b21f1c3a787df10820cdc34783650d961b346e08dc90c9a16b27f8c2971fbe365c7f88ff3007e099a7f8c5dd1b5a07ac7f745dd9fe2010c19283d91b1e36b41808fdf1b8e370c3818ff9034215342ee83b706a21df422484ab1ff609546cb866f1fee1a327fdcc151fc517761ec8d8f1b5a0c047ef8dc71b861c0c7fc81a10a9a0b643e387c90e9e1d4c420882b0bba177c29190029fe30f646c78dad06023f7c6e38dc30e063fe40d0854d1ab636f418f8031078e3fec6b282551b2e19bc802833506ca3fc43a9882b0bbe187c3178f951b82401e2bb85a89fe336f418f8d5b0062370c1e38fdf1b8e15341ec8d8f1b5a0c043818ff903423fec6b282551b2e19bc802833506ca210c34486cb0d9a37042d5857d1fe140167ef8dc71b5a370c381854d07b2363c3ef87e10e9e1d4c41488430bbe400e344861f0c5e3e543658dc1200315dc2d34fff8fc23ff641988429ff70f1c018831f0e06153422582d906723f5c3e34ff99fbe371c7e88ff31b7a00fc6b2844b1ff13fde420874f0f8e0b627f9c3d91b1e064c0d1855f03aa3702075c0d90cde06443ed87e10e921d4c3d8877b1086090c34582a301d53f7e6d68fdf07b2363c12e82571b3e365c1608db7041a3fc60dd8d789f97356c6de83d91b1e064c16081e51b6e170c1098dc307a63f2a7efcfdf1b5920be3b080908eaf1d5c417479b90aa1e6a7e5c3c71f953fb62bb86e10b4d1e763a7879c9fb717e42df85c109c506be2a18021035e150c01086c702460a4a3d1c8570f450f661ec8fed07b23f6c1618dac9fb707e46c143d99b5a3fc46db83d91b8e0b047ed47b58ea61ed27f8c3d91b8e36b40fd8fdf9b06095c7ee4fdb84ae365a7e9c09103ba2c967fa87608efb0c94021856b06991d5619280430ad60d3a1eccd791fa6367c1ec81c31b81180e3aa877c87b30f646b28fdf1fa236f422585531fe2365c33e81930abe068c0058d5b164a3fe47f98ff71b061c040428603076e3f6a7fccd5b1b7a30546e183d3078e2c7427f84609fef3f7c7e88dbd07b23594225855f1fe2365c0c981a31ab62c940058553031a3fcc6c180851fb60edc2fe85310b62169c365868f03ba20fc7fac8550f413fce2e181e4964b36b46ad8dbd0cfa194432d8dc307a61c0c1e38b25163a13fc38e4ff1831a0f646b28fdf1fa6367c06c866f04de090c3d887490fb620fc7e88dbd063e154c01a844b0d160cdc36586cd06ca37046e4865b0b593fbe1638d829fdb08046db43d987b2360c01f8fdf0326068c7e98d9f0abe37040e181f91af10f667f08dac87a70f6426583d29fcf3ee40af4fdf9fbe36f42b581ed1b8636b46ad81e71b06067c7f082c71b2e095c6e3854d1b8e1c0c6b2802d010a16dc60a8fe70bba3fae04c8fe9905a1da640587689fcf0c941db834d06a23f962558fe389fe11727f0c2551fb93f7e6ad81e71b0602140f68dc31b5a153c1e38fdb1fbb0b1c6cb4fdb80620c7c12a82571aca371c225809906723f663b28fd7908e1f7a7eac08501313f4e1278d971b5a0b1c1608d8303f636da7e8c193008615ac0d14793908e1e4a7e7c5510066067240ec74f103a14927e6c5d90f4221544134fcb845603544dc45ff8bfe14a43014fc990ca1e1a7e2cfc91f8a10141fb8a029f933f144f683fb13cd3f1e15082ab14853f164f989f907fe279258bc591162d3f0e0cf80ff04d53f060aa808d09c51fae184884d109e1f4a2d7c83b0fd516b62d785270b593efe0df81b31add3eb62848fac999f0e241bc84909867333c66684908b8f30cc61a8490873f171c30e415982ae05b40ac802087330e7c23c83989f7b0c9422b856706a1171e2e385c509c53eee25b81469f73054c0aa80209f6f203c7dac85d0ff53ece42e880e8feb0ecc1f9475b90da0f843ad87f49f6311c43904faf8a120d5c1d5840d07d93eb61ab83f09f570d5c283841507d93ea66ba8d87038636427d3c78710ca1dfa7d2c14f02ce3e8e39087f78f1a205c43647dd8fba215c3fb41578236055c0b64fa18bca17cc2a14f9f894e0a8c3694f9d85c63e5a7cdc6270c463d127ccc49509ce144a7cbc11102c93e566e28dc30c4a363a7c9c4a10a1d) (ReplayFast.packedGroup 6 0x43466ad83088f0f119c3c350cf8f9e0c1a866c6fd0df6150a865c4cf2193138438d47e9909e1fa2863c4a50261431603389b6a15f42bc09850c387ee2c7a860c6d51092218e4328862a17f35e436a50278d861a8481350bd85d61af439050bb85da405e80b90b988ce11947d150b78d860adc37b50b58d420af4378502f8b9e40ba859c49f05da405a81ec50b06ae106481e50b1854240a635b86d49fc312bc814444f887a113a22ccfe110990d0622c9035068217f23c3c3090f9e1f4c432884f0f0e21340b290af88e21b52856c2a706112c562c78593162942ae1a98372a0af12b482b50a9853208b418450a7865a0dba851c2652146099a84ac2e70d6a0a9c08484a7212a218a814c6ad20514296084812ea14700fc0d147ff902e1ffa3f8c8650fe142862bb861c826708b44e0412b8266119c09550578882415a81ac441206930562208c1490771f5c1854839907620e284fc47d091e1bca84ec6c10b2e1bba84dc58f0da942660db8d86a0af1a7c82b50978f9e0c22814c44109fa40a27d4ce8703b23ea284ac8650f9e21243bf83090daa075c09850938bda140438d485b8d6a4122146c28d10b5359616f8109060a35947e547d19fa61f42824c2ed1f4504160829048a1231234245828ea11f1cbc11b831aa0cb13ac832486390c61c82146c85d10950a2e145848f05193e8e7d18164a11b1ab422e508b85ae0c12844c6b505c23fc2843c1651aca0c223adc3a30c161d6c39250859ab60c1a841c6b50e41420635a86d2a0ff1ad47d9507d893e37162758dc49fcb11047f247c390ba1f0a83dc43d065a11323dcc8650f7140c680188488fb30b8c3ec9030a0f340441844fe388823f8a83bc86510c63fda83ac44101f212bc22e4fe1909e3f82839c507085a12c428d4fe19022144a3ecc78705ae3f823ebc7d90fad404e27582d7202541c643587f390761fca837c5030bda41b621583d4a0d71ab427e8716a0d30bbc82550678d6e0bac832c721200a144a6e3c2ed029e371a287c49d0812143a831c57d0b511c4e2cb871320c31bec38b505f883e0fc282ec6c30de5416e27a84270a351c4e2ce87130a854166237812c8e27178437e8712a097412c7cb505789fa1172810c7cf0faa219440b8787102a40840b250559fe60424829c81902ca1e3e3ec878e8f77213c3dd5051909e1e02827c5d31f21413636086bf0a85412e3fb8ff6a09303d4010504790ba216c38650458f9e1f5443288170f0e20540b29043897e144a7f7c2e51fde3fe26adcd5b10c5410608582e9207d406e80d8786a07f12840a79025a04a0592807c5590b511e363c6900f060d40f605883eca077110427d845ca073140c0af50378882117281ac33b08b140ce281841307560f42818c1111f9540be1d083d6a05b110422c502b902e2052814c0f908b9409e15886f2a027404c28950259f4e04ba03fc1091f9501f603e800900fd408e27b87168e9715dc2ac874aa043119c289501f8d2a1a942a1501d85ae1c2a80dc8651019406640682ed029e0424432878702c9405e289880d10ca371e3c388631b8d1efe3ec87bea02b3e64809c30520232054807c8170fa9403625a85a30ded3e567ca87faa0173e64804cff7200b2034801c86510c53fee28085ed0e313fe635e82e50e413fde35e82ef0e413fce25085129fe31c847f7c8631fc321943e783049fbf13ac3858fb310b6119442e8fdd901e144a7e9c85d10b53f2e16f814f02c91f9e3fd885d0fcd3ef621e849508a23edc7cc4fb38e161c8442d8f9590ba219a6e3cfb102c9371638585131b873ecc42d4dc18d221a742a14d97902e1e326c7c6d31af3205440b88509acb1e1c6adc8650f9d305e25584ff08b5305627d833b08b5304e15484a7026125fe2c385850921017e0ca858700bd25f60f085428f07214440b8782908b15642d348438ab6169a3b1c8570ec61d62420c55d199e16aa417c651104715642be85a68fc716e43f0405780ae12423e4c8330f911f8604381dc8f8f141438b47b39fea1e423d8c80b0fc506760c5819c8f4315e42a1478586b600823aec31f08960cda3acc08301211d4e30f85f88e9f333c2d4474b8c7216a23a3c18b0a96067202fc05f03611be60208fbc8de31bc423d86f88e2b211c411460390ae1d8a2eec747000d0ce63a58006861f0c7c2a9844b067103ae18780431b5a002c0758d9f033e093c6cb82c71f96360a2ebc8550f610f6609883518eba1e12187cdc91fbe371c0758d9f061e19bc1a8430f81d6367c1878351849e365a187c715061e3f7c6e38dad1b861c0c2a683d91b1e064416382c11b0636dc1a8855f0ad637046de862f063e175c10a8dc486a336b42ee8d6501b23f7c6e387151b861c0c2a68d5b005a180c224844b1b7a0c941a885010e361d2626e83d48c071a34076860310891c560758d9f1b5a064c2b281a303d6093c7ee8d828e0b1ecc42387a4861f03ac6cf8dad1fbe371c1ec8d8f1b861534381830f0e2a3704317897f12fa093c6cb866f0bae1c146e245d78b6615bc2eb4715861e3f7c6e38dad1b861c0c2a680eb1b3e0f642af86eb0b4e093c2b685771b2e37147ca81910cde16cc4bf85d78bae1494413885510350c3e7ef8dc71b5a370c381854d0bba35940758d9f0c3e1c546e086eb0c82371412785b31b2e175c0c8866f01b2209c41487490e9e)) (q (ReplayFast.packedGroup 6 0x406e80d9156a2e714042f683cea2e31a14369516f896a168c1ca516d885603528b5cfd30f1145a60458020a2cf156428f5165817a0fca3edc8050fb5458639786a10636458428f508f85e2423a8b1c41107dd458632886f0a2bf00f43ef515d8652138a8add02b1f31417e82f8d791f31456639a900ca2af139c2885155a0363e6280cc459030a40628a9c1a90041453e3dd8ff790d23fda8a3c5bd0a85406622c9019228d200e40187b1066943b600590eca2933f6419a501988b2454c22c914f229240647cc5123829e448a8a9c181130d4546178831aa29f06040b9899ca29b0724762514ba29628ec2508b2aa297126c24a8a3ca29306044df5147830226f28a2c563069942de08890b6a28704447fb91418d7a11cc434513f86560f5a89ec3af07ad44ee8158512a2730d5c1f5513790be44d68158514a267137c1ea51318ace0d3a7eecfdd08a144be1a7856307a944b60b6912b816a02e401050f3875643ca894d1190e3542ee0a790ba9037186440d51278ad61f7a4dac7f31025116622c817b13694496174814f1f2d448e17690d4a24318641f5507187c241c438f5059882e44121bac37506e6112c82c511f8a0a4476081815ea23711bc098511989ba0f5a88bc09d02d942de0a790b6a22b1a84378511390d2042c2395111a19a138a887c48b0ded3fee2f687491ff5443636282470cf5213e254908c8c2312a442743b18a860ec430883eaa21718442a151098d6a1c7a870c5330d5d1f9e3f3844c823b047487045d18ba21c1a883c32b07a540a61519028a20b0d5c1f6510389564232880c3af07a143fe08582a3026143f635a9064a1f715842fd484d8246213287cc4b30e66146a87bc4b30e52146a87ac0b307dd43ce30c83eea1e319f438d50ef89ce1a147cc8fb79f6e11327eecfb51fb943b62818fe6a1d741c439150e9889e3ed4407851090032004436411b82360082872c4a10a2d438e0478020a1c3091407050df8ace0d3286cc3ab07d542de1748fa2a1670e8c1f1509d8a223edc228486590ca1182833c55d0699412682486cea07f19f45854fcf90123f3c81f832b0cfa118282fc68516154126236836ea07f163436b50359f92203428b4fcf8fd220242c6836f08da1b527e3c3a307c13efe020834c9f7b1da404d4fa58d861bd2432c77d04d521761ab839490b700e401e845a90af01542484855868a40b2427c4f30a35213608e8020908f1c0486f434188820d02389c7270e2505662858158906b053c42d4833829e42ca418c4e71f79208624f9066903f0bb47d2481b8a12417a3f0c18d0fc1205e1538fc6901706f47df418b83163f3a121c1910485069e0c681a683bb063c0ee4335863e0cd219bc31f066d0cce18f833288a310f4228444d887a1132400c81710011d36423874c8ef3211c3bc475f908e1d7a19cc857067111ce42784729013213c426475190ba1d423f6c8650fd91f0643287c08f9b1f3441a47e58f9a1f923b9c80b0ee51dee419877a900b215440245dd90aa1772403c85510611db642a876c8a4b207c292480590361492401c8210a49131640484c49003201c26247ed900613123a8c805098911ce400847287531fb41d440078ea2001a3a6c74d000d3e7e35a8dc7829e412260bc4ab09f640d2585c6b71f3d2c2625c90b6960b110460b430f806a0c3a3f1c18f0fc51fd628487f486930c941a4434f864a0d3a33dc4450cf5038622380e08347064c0d141b1832a06c228dc5070a351186220846088b7110422d445f8882117a1dac32907690d2e192834a869b0c941a643ed8a120fb21b1c32706c507960cb81e487df14241f743eb8a120faa1f8c50907e10fce28483f2849b066412641578a16055a22cc459030626d23c0c03d07a1116622c878113692c0e09082f502db142c0b647138a0a1a8438986f08f032c143c08b0308bb12b422e4b078a0a12d435086f30de21c5c36085a121991e067cc880d10ca1e0222ec4ff0882040c22e4b018c161c8a54acf99146b2034482c8651b8d205619683708987101c2e98f7e82c7058c26183e288bb1a9c22e43d989420f647cc47fb87560f521ecc3d910311e0e084903e8f03371c0b88a948e3b1c9c28286a1213a1c5c38e90cc88b32c1451a8b090f062c2c27590d909d60aac25084590ff6144c3c08815160e205c2c788510dad240e81886d28ff71a14581844121c11e0622c84eb0556128448189050a261fec40a88111606205c427844109fe040c428878108b6438436b86d30686162c238813100c626d4218839d06b63f9a22cc4eb055612842558b030d0a2c04583858f08b12c0625587fb16051e0e5848a3521c61e0c58050e3960a439484690e2a1cf06ac2c450e5a1ca2c1286bc0cf00f91e0e35a87830212435a872c4ab21c72c0c7cc880d10ca371c86bd0e315291fee21e84eb09423e6440788151022217440b884f0ff621443c090d6a1c705c44da50e189fe19f4081845ca1af0aac342844d0da61b5c19584710b1604c403190d70731423627f84410206423222cc4590dad1c762f486ab0e39437e3a0870b0b4619f437a50dd8702124282dc50720b5436e2af85a8a1b32c04857cff3102a204440b884f10a21e0485750d7886226d2857c4a70556019c2c990ae90b7042442d4783894e0aac033859302621e0c36a50d582120592869c6a10de5) (ReplayFast.packedGroup 6 0x83406a81f3011e193c0109215045a4a0446988fb0f0625d2637d00f0a0e142c8fe91fb020632940ca80ff01e6062426a84d1090a11dc94280cf00a601ec6379277072a083419290e298df014c0ca900f0afa47846378cf903be08340108cf50602485267cc4d509a207cc0478021242a489c11683010c9a30b467e8cf90782256a90ac5070a1624cc4738a95126132960d28cf31a1e485461881d503a6086410d8ca51a3630346268d210fc647843d38d130ed24a1e0188758a50b030491151fda3fa04f48fd5283a40e190490b51fd891211dc8fe52818602074c606527f84aa0a146358cf5039a303a93ec4870912317493dc2550521495e28582f7199633d40dd81d324ad49e665082c719cd322e6458c83037e33fa645c1bb03aa322a93bccf503aa34aa93ac25523f549ce29a81ad004149c66318c0103a23352937d20724ce0894936c57d036149ae24284770afa193c1cb85aaa4d3141c39f8ce2a4cf014c0278224a44f489c69452658396346a807c2e124c20b6c26a84870912131c807926505260a3c0ca81a9048a057c12a80ff0042077c0f75265890e12248fd825b04a203fc07981ef052a065c8a9c1df22a5498e2698507098e480638b92010e35403e28582ed11cd31be26884c707a20f5c1c8842b201d31b66368c6f038e334c1e08c2698df30b41e08cfc98db30841e08c6e98671214243848908ee31b461981c719f1498617582e10a160bb4553525f8f4a15cc026879d034d49766318c99188e336c01785550f671f8c3d9819c98bb31746628c63036a31f262ed25d18ba071c641525d837606cc633525b8366325292cc7050485495e6448c0f24ab15f4929c053036135062db81dc9a0f35040ea8d06a4a3075c5fc524f862e338a926c30d19951f2e16c80910ed21f2a649cd090376324a925c70319b1490e92592431835492e0eb81d319fd49269238c7d180206dc6315247a48e06cc0de8bf8a48f2fec0e48c5ca48b16cc2ec524383aa075c604524198d233240d98c86a47f48fc0ec81cd18e548fe60d81cf17f148f660f81cd18ed48ee64787031925351669f87031a8945ee8bd822ea30f461c6945239a47248ec62e81cb191548ee0df81b318e548e66318cd5037231f291bc2c3193148d626a84c723fd447626a84c7223942de35e90b6a467131c23b825504ae40da632c2c118c948c61b28432a45f08cc9115213a426332417d8cc4a45b141c3a191990e7d48ae27590baa337466c04852298ed21d62911c4d5098e488c0af52279a1a0c0467152258a0e1c443a052238a0e142c07b8188a44300542a1521f890e122428582f704320a4290ec6f50e7d486e17b82010521486604381dca42f134c28384c70e821d0c350871aa42b321c1068d0ea4270bf417f8cf2a42316e40ee520f8a0e1cec15d8740a41b483410382011885483662782031911482e0298020a4130c4467152078aee14242de86390c39481630f91e4a407179c2a152018bde1d0a8ffc25b02bd47f607b8146a3f713548fcc4c702bd47de130815ea3eb1bdc3798597203d455e24a9156a3e747cc67f8cc50396319a8f9d1f319aa073c63151f3838e075463951f1839607446c351ef896a12e403d4135826a465a8f6c0311fb30cd47ec8092a3d702140ee51e98e56434a5e0c35307fa0f8a5d2cba5173a0ff45e051e7880e10042048b96974b0fe42018ba4a3cb16f42fc51d380a204d48e951e3895a13f434f902c8c2b18541ae83eaa223140488851e1871a157401e834ea3bf1f7c1cb51dd893a0ff428851b9893a46e2829c49d0a2d118e231846f20a614428edc4010c16476c38f846508da14444da83e0a3b721ac43687f320560f842318510a3b300f42ae838d0699475e2e1856503d617f28eac0f908b5470e8e18e671c9e07046b751c3a38606d40e68d7aa38736840db8e8c9aeb13f428087de9673158c2b3851e962f2c5c0e581bf03ae359a58bcb1703a206e46ba4b17a38635a258acb15162e2ce28e9c03900f5474613591cf81ba09328e6c9770b1a251a8e5c13d00e947260ad84e29caf06e40df8e569d5f0b1c757509d892a427280dc4952035471e27490bea38b103c28d51c3838a391a85fc49f0b1e42fc28951c1893e144a8dfc4e90a2146f627f902ca377044435b849f05de46068c09009a012144a8dcc4eb0a2146de3bd80eca36b129c09751b39f421c628d8c3b3004130562558c14a2ab029c05580209f2f45547cb51af86be02b41f651ad8d7a41927eec4e71fb946ae35e82729b1f363c28951a98a02469e2fb8718a34b0fa421b43e587f20e8c1f251a38bde1c6208fc60b0e49046e08f811aa343173c386519f8ba61c328cec063072d466e3c98764a33317bc0fb519781b604921c7c49f071d46562f781f0a04b0424812519380821f7a818d0310da90e3e24c84a714fd0df61c7837d092146462bd85790921463e8c783ec97c32a0c2508be0a31f087c1f551678ab6459a8c6c40d07a1462e35e9177a2ee14428c4c10b025d461e6a587031aa14616196844e9207240c3904d798da635e42885183894e202482886d508e204ba8c0c4bf1f4545fe585917da06242f28bdc7a30f552c161718111208a0c121a1c42501a904061a181011609457e378848b0d4a0e748af8394a2f31aac28f4ffb89ee109c7fd517790c620328bac5970de1))) (q (q (ReplayFast.packedGroup 6 0x307c0e48c768f5b11cc63783dd05760ab44158c051992306c3d6922d199607ac91b4c1b9802318c93881b718fa0c34664922d0f92338a602c47318de0f7415d82ad180a07dc9238bfb0afa15642d381b124d617c4004911d0fbd2ffe0f081df24e648840d84bfb97f6306c0e48c7297f7072c928482b87ba31bc26384d3062e1c5a3e4c57d0d191eae11085830c3911ce239879b98de493c1ee447388e631bc1ee82ad0f5649544158bfb230e1e6c18687c897f731bc18b83dc905731bc1ee831718de0f74156847309a6131c38b91df061a34ba3d5c7ab0f5b0f741868c6e8f5720ac2398c6f07ba0ae415684d509121eb40df8bff0f5631ac5fd8c8897ff31bc1ee82b9055a13542448c69190e2fee0c9819f049e096c02980e103622fec0ef927297f3160c0d847ab88e620ac3d681bf18de0f7415682f917fe301491c8c21041e08446208c750c5208bc3d5860318ca09445fc802d0eb1301691a83dc97ff31bc1ee82b9055a135424481ef0326067c127825b01c22fec1618c7a97f7014c0d880750b0649cc05382268f5b31bc1ee82ad18e6346c6958bfb03d61eb25fdc4d3098e351438d91de905731bc1ee82ad03360c5c3cd447398de0f74156825d08e633249208c6924aa4992239c82b07ba097463782ad0f3611ca5fccc530366072c62a925518b520ae1ee825f0912135412980e104ba31bc15d82ad098e11dc415872f17f248e40ca8053036207bc29385330a6a077c357885b00412fe632681f690570f7412e920f0e2207da3cdcc770366072c64a92551a8d11ce1ee825318de3304160924c87bb31bc243847707ba1e6c0c9819f08e61bd437b825704c220ac6648cc106220b04665482b891213540708477090e1bdc645924300a60c4493b828f036249cc0ef921524f207543d6c2c3196111ce5fc882b18de1eb4178857d0362014c10692150f360f74243847706221bcc12b847324f12fe64158c6f0f5a0bc42be81b100a6086410d820d1802326466d8c47010e1f8c3d38769184e2f760128090905731bc3d6831119c631bc92587ad8f3631bc243847707ba47a4244831b0dc21eb414992150f9248b491d91df19ea06ec64447c983d6481c11147ad98de0f7418d86e10f3606840c9848708ee47a4269857d0f5a1f2490a81b1002a01648fd82550cf6150c0f08227240e20ac8ef82c3196920ae6658cf503a6303a411c3a323b51f26807879a8f5b1e6c2be84870912014c65d81b08f370f7463791f318ba15b42be805303620bc418d86e104d604f401c818100e90f7663783dd23e631742be856d00a606c4178831b03ee1a3632688448adb15b43468c63039a3002346c1d3038e2fe22b6ccc518ce072460443dd98de0be48fe83dd03d615b43468ca1185a02143cd8c8b248633fc02981b10b06341c2dc862922f607723cdc79b062234323cdc79b06351a3634691fa8f37481c326882304451a362b681bb03a607541ee81eb23fa485412a868d05860b0464e468d8f360b1c6748c0519da1a34640479b99522ffc63d8cb10d1b0864937456d87ba07ac8fe9215193247ec12a82c7198111ce0e98c1e87bb0f74231c4d504c247e21eed1fd242a06840c98c6f05f2134c24384c708ee0f742249233205a19ec19284630d1a15b42398d030376323a346c4d3098e1c6c90a84d10a0e0c6c39d92570a860784652456d841a07ca239cc8b192648ec2a6847319ce320c33781bd0d1a30247fe838d23b220ac2d683b70c3e177a239c1d3037632045fd866f071a1a342d68ffd0c3e1eb2231c477098e40b4192848709a619ec81b84490e3648546628cdf19b23304381854d0cde477c3468ccb107e1e6c1638c9903c2077c1068543020a31f42b6804704de069a1eecc6f033e06848fe8cd505b6134c263871b242a48243e4925b08c60c4426984c70e360f7468644638a0e142c5ae8b57152a2aca1eec5090a0e142c1508af517de2f745f491250d7a053c08884e7092a10f43c4878b0ea211cc1ee84628f931f242d38c8b24a6490a925c31124951f2690a82f906221f22925cd0d037632523e4d1870c3e0b643e487ad8f5a08ba66ac4d3098e1c6c90a850706361cec92b8cd52496477c6658cf50376498c644524ba4d2492c66f5269a4c648ee649923b0e0606ec681526389a21214263847700a6490c32c85ab072e0f543ef5257a45a495c8ef925ba4b61c0c68181d5037635142be8c8ea4b7342464981d50afa351292bccf524ee06ec2be8c88a3bf142c8ef522d8a16332c66f8cd90e06477e17682eb156533560d891df1916331463e81c319a9477e28484d1090a142c26384770c8219642d582230452077c05f83d50182477a90accc919e607540e981bb1a36303492a8c86a3fb31bc178900f890e122465dd275051d32d665d87031969329630985cc98df403c2858c6f194a332c17b82b123f6097c9319268994b32948fd8c6f201e1214243848908ee096c12f81ef041a083c6358d2d0b8e313c8cdc55521c700bc67ec08319f3466c0ce4ca598de403c2858ca505ee0ac48fd825b245a496c63b4ca5991206cc91a8c6a98df403c28591fb18de49f417b925724ee332a637c50b201e31bc6648ccb05ee0a141068cc1058e3262637c19523fa47ec283850b01fe040c07980e30312403c26a84d1090e1224637924324ae06a493f828f243e) (ReplayFast.packedGroup 6 0xdba368c6d108ca1b5a6a3c619227135160a787ec91c709ac131867504991fd605b87f491c32384471802091ff23fc48080209a5f03e47f14d1785c20b5c68b4d2d8d6a0b9c7d94d2b8166348620c91049a371ad430590709a2f1ad427686851f65344e33e8d0f89f212a408190369a1b13b48c24d0989e2467a683c72d1ff530ce2e18c329a0706549394ba5a3ce2e9267fc55b1fd933f601c91ca99f3073c8f84cf589ce42725f0c38f17c133ce15d916099db12548774ce9894e40a2673c50320d9337e25390fe87530c8c1d44c1b8ace306a66dc4f5238904d6028813499b3140c8804cd5892a139c8744c2189523082665c4f721ed33261709082998b0b9c80b4cc187e20fbc1af91b08a1f143c2048813107218da65dcfc91f96053c23587ec86c701541bd8362996b0c9427f810308b532c616b919e99533c1c6f883c71e0132961f98432990f0c9419385350a5a12ac6434ca18e563276350851e993342dc490491b8942126c4b54917922e246a64ac3250652140c21583d0922f242c2e989169927140c63b4c6589fe3192647c4a909e640b2645c329064e107405983ec99130c9419385350a5a12c42178c878b4e0e52641c42518b532067908edd03763a7263ec32518c931ee37f84e298ef0c9419483d698eb3ddc76e86251ef131ce35a917698df10941e84c6da39a25d2628c43118b5202e58b8c511016393c0e48d7a98d708c48a84c6989c21f1a633c3f5189e319c63483f908062502634c94f07fa24fa633c325065245ca632c4af23a9316e192832700e612dc1cb4c55864a0ca428085ed07ad314e2f7851e98a32c5c6c88e5d036e3a1a627c325064e45ba626c4b9204d310e2568c4189fe116a61fc4b908860c9c3618119092130d680d8164986707a42fe4c3192560cb44984c2d855246d2054c0a907660fb242ec41710b93086279845a9837115c1a745c58aee17142a14c0fa00a42f2606c78f181321bc3914c01894e45f48144bfb82fa40625fac6170c26150a1eec25107ba11623d6c5890a85171e2e6854289ab141c263c6eb0e85121e0298074890b2fec9384477a08a0c22239c4e92175096624a900884a311dc12c825105f2121424391fb08e6131c12a921e898f4a142b64487989631341808c46890b0be4911847704b2094406380cd189e312c5fa87ad039a310223bc25904a20be49099223018e312c17d8c4c84b3094412c847705c2313a23bd23504b20be41708c6b08ee488c60780c70392332a12cc4d5098e47fc12882f904b212141038c40890b0be4128825905b6121460d8bf5036e4832242c2f904a2081c12cc259090a311c23b8c01036e086463e4485890a072c0e481b318a22fd46048c42890b11dc10c924684b3142c6208c6304b20bda23bc5070a160504060818884b3141c285827b055e0624060924684a30be42838259181a094439f82b10dc6142c17b926109aa131c0af825b08ed09466068259013a0be41ee84d509a6121c2838489098e30840af825f04a2096c33d871b08ee4984158829503561d0c0ca86550bc218ec2f48543044e006c0f24477890a121c24484770b8e34b48cd8c6a9843142c17b84d3098e13540af825f0e36096c283827b05621d0c32a864d2471307e0178cf8981b096426a84c702be096c6068c769837141c2858141019a0622606cc3f09aa131c606825f02bd30368cd8d50981309ec92a425984b230223d6d1fb04aa1eb2604c2f907ba489c91180cd23f630240c9826104aa428c2af8d0d183e07646a34c09a47a3432602c14f21a91e6e1fe905288c7157c5cb425984b2118c04e82f907ba1e6c60281930aca30242b283dd172e488c243850708ee03548fd865304c21bd43a14c098c9a48948fd82552145301604e846304b21e6c6048c0523e6319c01782f90c9a4894684855519f9301604e846304b21e6c6048c0518d2071c6644c05813a0be41808c5d23e64a0c326922519be083492e479b85f230143cd4c09985a309c1808c30980b485c91183dd180a19642af8b9701a9301626a84c723ee134c2438507098e11dc38d921c972f00ec0d1479b85f21e6c28582f7050a31723cdc4d1098e0be491183dd0ada033c1ea84d5090e1224285826504c600e407986f905ee0a440ca81a9041a023c619802118da242a12cc463013a0be43cd87ad2446034c06684d509a6121424385070912131c23b819902be03fc07982590e3619543a186f5040201842ac84d509a2121423b81fb011e008429a8325072e16a23cdc2f90a0e1e6c3a047ad890e1224285921a8f370be411c922288c7118c61a8c2d05f630c2231c4632426118c239cccb19ea0c04687446385f2488c23184731a5d118e066846303361e6c3d6923f19e91eb60cd87ad05f630240e88cfe8f5b48fc679479b81060be4283865b0e861b843cd8cf3039a30323cdc02f0f36155467c479b9a5a0bec684446381a6033417c83dd09a212142438507098e11dc2318655244a1d0c37a92830ab21eb43cd8fd1072e0f442d4882b8a6217f23cdcc6b05f6319a231c0cd242e1e6c32d8463247e319a3cdc4d3098e1c6c3cd47ad8a12134424284c708ee303468b8c691a420f7c7e88d13072e0f441e08369172d1e6e243850708ee1cfc3a0865b0de911ce68682fb1a510f761ee8231245d0f7663783dd08e61eb412e879b062e)) (q (ReplayFast.packedGroup 6 0x8a2927c5f1047a07da917c55d0b4d487e02c81b0a43b0ba482a47818a06137c3c08fb8a3d3137c673405b8a06137c7dc834707a1015e02d8056a3971a6c886505589d641528b8c49922e1043e342810ea307076c112512fa3762942859d12f07a120fe402883ea15b0b7c0a78f9d180a29423ecc4ef0d0a40722dac7d9093e20ec4078fd3101a1f047e484eb029e0b7c16b85b499770eac20983d48e0b038c8c145b5a03a32ec7e582d302ce0b44386867f0b6a043404387050485416604f898ea08702740b350118aae06723c6c78d02c935e624f82e70d6a0424836880d20863e8a6a7c49f107534b619d8c6490bb13bc80e485b855235923ecc29d0fb11f4616b87d10e151ef6808883a84e71adc08882730f7a40ac6cb885a90a3233442488511f9240ac42dd0431f39212e2f883d4907713ac2894801893e35e23c3c83b10a51c1638281dc8eef1adc14e82e3022209d436a81bf061116be116830a821f10140874361853a0aa4528435587f242ca04fc36102fe027a0b1c32d02c5043e276832d0b1a043a0b1c49909da113207cc4ff01f2057a0a6c7451a9d052e116858f054e1e1a087c4a30b5d027e1b0809f021e052c7f08a09087a13b40a682e70d6a3324400881f10de0e841d1809d0fae280482c8a11045a42b20a6c09f021e052c1b08fe1141227ac24c82a72439027e04f810f1a5a052c50a8a09142213c43429256829705ec1b0410fa396212c1b0409fa3960d84093885b109634b469784b702f6285445088a5141213c435a902909321a14433886910d621b48f48fb5077220243f98d97089a11440a5814d0d9e0cac01a83bf01d2162c3bb885d0bba28040878355013e058a697c17b13d534b68e58361109612bc697867d02f6285427882d71a59216e8e5836106ca212c42d921f09460d8427882e72106219c7da817b245e282290fc17b142943de278901c90b70edc42d814f02f641a44e6485b895e13fc790885b01f2412608c82af028d212e0bd89dc8d571aac34c854286c3472c1b09049106a43dc0c1884b13220e8c4278993087a13b4400c14f100143de4258835030643dc4cb814f0d6a332443388690fd2371c40f846708de027442789930dae0e847d5898d0b1a101485350f78306212c41a84f90e5a106c308851b132611e421e84ed0d6a053c40f8801013a43da824d1cb249e0d82425c83524a2487a3fec4b1082a146a2d7c44d0ffa3ed42d7884b20911fae2c786d08b971fac36943b58b960ed2928c183249e20d49288d171325495e2e991e985ce47a2928c4f1249e0b9c84188671fa6343c33e901ca49f20d40c1898a9e030fd47804785864e1e1291dc7d3061148de15484a70d6a0b9c48151c586ae4712917c68520f547c63a88788919b1adc14e86d286c320d40a791cb245e2964664886d1b2e28f491d8a8b23e22964153850514b233244368d9710d2202435a88cd119e3f2c7d384670456485c369858b0cfa08b44ca8a8706c217bc38d43618df613842f78505246e07dc0af81df033e06840798021219a2fd40d48360a47733244338fd30f860edc27882d7203a345c168867d14fe090491d524d8d8a2fd2925c3a30dad490e0719242a48f14140af5243857e2c2a920c4cd233548fe342870aa47b137c0af523b8206447413443618d8e0d842c45237847a07ca91ac6a90bd21c6a919c4191f5920064008cc8a45f0b7c52c522d80ce04c2913c2a92145472e0be91caa44b25fc0d852238a5a14d42d351f78a4e47da63dc53d0a760ca463d52218a5a14d42d2521f8306266a8e5c1852395449e0219126a43b164c90b521b96720d2290bc6b505da430290ac153049947468e88264a427040c907c4ff02bd40c635a90830b1e40c2906c4ff020621920f2c5c303c948260c9819703dd481e23d847d05210b560a782d4a0cf0e1483351fd8ac617042fc51f98b8617e28fbc5310bf114e602780748a5314a429c86aea3e707b42ff4fe589fe09747f251f1a24a292a8f4d01b10b21c1a8f3c5610ac611828efc3f9237d447627f8fe59fca4472585c2a30d6e20243dd8b0b04e619f41208266a3ab0d7c1f951cd830226aa8e5c8350302265287ac41f0c3243d28e2c7f507e246de05d8020815b0d7c05684df07d946d627f8460a36314148cfc717233713840af519389d2144a8c3c19f03ed46162f18542a2fb054c08e517b85da420a003d1b7000d454e1149153044d351e20b8d46a2e7158c8c9516f80a601e21dccfd31f6a13c424c8685089a0ee436b4fb788060cb47db85109b1f1ad46c7516187de0fcc1ab843aa06f13c485d486590ca40da1dcc3b90e0d21962558864a23b1df423051058326098a880c40313d943fe2578d2ea1ef0e841f6434189560d02877c50502061ab443250e989d23fca419c4e91065437e0848dc6a1470b5c6b247d18fa20c1a84ec5191e5541c628c8f0c8f0f053c16f8787205941b68019028a05b053c16f908690c7218c3e7502985ce420a7d3c2e121a23322609c2df021230147d38c12a037400c8415019894e0aa436a500f878e3b5a146c28d0e0d346e1d183531a353fee3f688369fdb0c9c2218490905721142ac882a9e43319425790df1a5d3c0678f8dfd07823c926a8c1550766023a625c199032a0a42624ceb71dfa0b1c7a147e79896312424846d7887a13b43a8436f8fce) (ReplayFast.packedGroup 6 0x1fec4ff4345854e1faa139c27300b6041c0bd849f0d6a0b9c83288511f32283a139c10702f6016c1398fe11a5a127c35a82e720ca0d0c4f8926b14310d0e406833da0063322139c1071fc2041c0bd805b18ca0c9487f8567093e1ad4173906504e60cf42898517097e0fd41fe87211166281c43683ab0c2a365c0b3809d22c61a6c8854273893e1ad417390651a5a27c2083c05b252214340b08189020e09cc1a1849f068a21447cc926b15010d1617386b5093e21442898f990a2e12fc5408a6508021c8453b886d075634846cb9042868735e402d4273a5221b2c28681070e8609cc22081610a1a4a440c4805b093e35e435a82e710a2144c28b84bf07ea1c844368d9702ce02741a1926b07fa234c4688a7b0a1240cc1d591af068a0d1c1f68fb906ba44421a1c05b093e214428b8d79220629a42008a6324e228da19ed01b101909ce08381610a1a4a440c4805b093e35e435a82e720ca2a3c139872510da40ac28b926b0802249c9448a7c84e7181430586d514f9041e0b0850d2522062402d8273093e4a5441d8f99089e207c83785ed09ae13441d5842b07a6127c28984bf1f3232546bc86b505ce232453b8fa321061e6c083886d14ca365c19e8167013a08e41a1838b23c20dec332924d0921207e6bc8a84889f058428692910312113c24f92950a2e20ec0b0850d2522062402d842b1af21ad440f809d0206305449383fd21e629f2493cd7914d92146836880c9063163431a477787ae0f4c1d58438867f17b421183ce80b74a4424f805b02f64a5419f46b78332441219fc83b1f32278c7f089da815301b47dd405b84e645f4948849f0a1a05840c486b700b64a547cc851724d624bc4988b6907ea10045be903307560d5c8d780a9015b0cfc010405b893e040c60a92951076145c9358b7107ea10044948927223e016c0568b668dab02cc20983ef87560fba35bc1610a1a4a440c486b7252a3e6441a8a568d6f49dc24f92951076145c1fa86b70daa24d45c99275223e0eac8d7805a8dab113c41a8a5e8d6f040c60a8b6d16e2113e83784df223d0d862fb871a853b127c14e82e30222411418486b706c2144c25f8f9d0f1620243dd86d5037e09d21b0c80d10221ee4404877684e746ec418817b2522127c519827301c6056c0818af70b6a2bfc40788111f6a414457e8a51149217dc67684e707ea441c2274273946620c40bd827310a20d846748c2d15fd0d8624f8c1516920d84616883b24d62d3a616c80d1f9216d48564b498d5a4322428c83102f64a444284aff9f3235e45244afd821230b257bca4316823e644089051214928ce418817b04e64a4424f8aff15fa28cc7cc926b15ee440c57c4a33906205ec5a4880d1f920b7c6028a3295ff1164519922715fd370e275883b1b861c32676c5f70a0644fc67a84dd21e120c60b0850d2522062407b8831136633a6139850325221b2c28685f7207213843a1871899cf111c222824c96934a4422c4831a522271c2da89d286c316d45b04273a3760d841398b4902f641bc26e84df0bda140c88f871b02be19f40718d79106229225a4c273252214340b081891fc22cf654a89ca86c346ec948836102f6214641a8a4286c34a444e34273a5220d84139817b225e16d424f883b101a3f248928a4284e71ad40b0850d2522062407b8503093e2cf44f189d3053a0b8c42882730cfa090487f8269138a17c481c81a1033e137c94983d508460d3a59ec1610a1a4a440c485b5093e20ec4068fc9224a127c41d880f1fa620342758503167a2d0421e8ced0d0a3514195902f0e0d2cf624f883b1022202407b90ff182a19f459e85930d9d0d86948850d02c2049c1b08188963317c48f443618d6a49f458c812716920d8408486cb19ce3e645ab90ad05be4104921878a99cf049c4068fc921592d265a4900b17112c6693e850302063054674815f024e0d84084849f09be339c2f890ad0f163f244049051101a1b54098851706da2c62674c49f16922dc4892878b1f922024828880d19d2337c1b68516a4fb127c41d9299101a3f2494d922724fa301294dc1030a06057c0a484df20aa339c2f882e708b1458e1d59162a533127c41d881110121a1415586d2a5130eac20692888e0b127c2c6926b081220443828fcea52f3d0c3818f7ea52306040be9291106a42ec274898ea36f02dc8db50bf85561ad485f5291893e4a4441d9295901a0bb480d529182fa060441a929123762622948c83502fa06044cd90bb09ce4a444c952938a064a4a864c5030bee432481c52918d5a4a42949c4df07ad4a46281810308c20ab413585032522138481c52918e3617dc7e8513f8bee40e428180e3227e3352852c49f05564292947c84d052545f6079917ca41b0ab4906528d8a0617d40fb856b07ad1e063c0815ea5170eac2069138a4e30eac28285f70e32147c1ea840d09c21374938815ea513140c19d83d0889b140c22684510656038c942d23d07a141ae081906b09c2483a93ac40924e94a0e93c8866a5030d74248527f8b1618d293ec2e9168149e63e182d2a4ef325449b527587fa2e02939c5630fbd49c61eb8c1b8082306a937d021060d49ae2048516a4d3406c424526582320bda931c3ab20dd498689d87d4a1831ad48604cbb8a0217dc65d525da0361f3a92dc19f03dd495e54a8a64903702cc40d525184f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d1c3168f4a8bd33c2473681b51d2505162f491788273051409c8490939704fc01c80c30a7126f63f8900319da3f1a4c9c4a120c9215608c828e8e4b101c28a405b8e4a276c02d818514111cde2598737057613dc65086a12336486202dc05b0e4a05f44ed405b8e4a276c02d8a0f09d6215202dc9930e4a276c02d919f13ea26a640690e890ab42ec7f747258e4a49f44e589bc8e4b1c9440682e110a922762f7872719392156658927d1396241444e89a88e4b32c493e89cb14121454289849f09421274506899313d21b0c15b811910aa282c3928407185a27d2658d27d139628242748cb0a1fb127c87e483f88ca44ea345c83f0d1545be15880f7023212e413181470522067c8b7527d9396283c50484eb24fa42ec4d4527d941e272c50484eb02de264c93bc4a10a26498640c87d7054a0b5c17083049397498450781751352143485b89cb00b627d404f92431419498616b817513520b7c48287cf060a05fc1528992a1f3106c87c4cb180b627d24ffc4eb09424984658489f87ce203244eca091166283402d89bd13ea227450584070a2a27fc406489d913e227493ac2b10e2522ce24f88b294671f3c519900324e3119439049bd9412016c4fa84e9139626f44c984a1249b303c28949bd939605bc85b89a880b7016c4de5243896648d6394902693ff400c4ff8722a1e70bd487952198e2e1bc43798579219946be08582a3025d467e4828fef82e626a2683c29b1fdd314e6ad90bc868f1ad41548ff080b70d1c6298a0d1a0e282402d89a902de264c0b986b513b60b849348fcf0cfa467a629c72723f90d1e5059219141a0d1c504817f02ea46bc4c943479416486450685f70a0a016c24f83471352145c0b9816f1022314c4c9434787ea10041a35219a4321a841b05219a3fa1ca4504872b13b617dc28284dd07aa0fd41708b7d135205bc4c984a10a2e203480190bd0e46272c4ffc60b05ea43cc4ff4b7d946a2df28fec5f71939314e4ed8c531416202415486b5203246bc0ba8a091f4e47a63199042a35f1ad486f89a898a720244ed82a9094e1ad4369867d18a6467e4ed84a714121414664904310da0fd44de902b0bde144c38d84e909ba0f544fa519d85524222629c17f132605d44d48109030a276c39682df1f9626f43c78c5310de1a848418a0ca3371a942ac86f090070c7c40145c78886111426b84d90b8d1a3e2a9868ea31316dc90c4fff877e0da419a468f88961d747ff868ea303112c3ae8fff0d15458e23e828100b945762be805ca2a317c41e9405d80be06c402e8490a27f0e34883513583d6118a897c6252489447e31192448d931b24338867704d102fe29c804f02de02fa888c0870fc6028c3b987a6a21f002c0ef81a299630a6c658510b85364622883c55d0b5544161708722a1e7048405e90f182a205b285cc0d901d142b60db81c91d1142966d9836b1e754236314862f1f1d1d6e1fd875aa11747dc422506fa0de3bac3138ee4a0df18ac3148f7aa0db140c1d58411109541160a0807486e7119c2378372889f142c0a8844ea0870d0c81a504188e2218a81ac49f0a2d0f9e3f8900307cd40be17387230fee43527f9c685246d3f3e25382a90da53ef67728f25038e39e27ddc4b90de53e762ec8fbd105934b604180949a43014c03d4d0d9ca6399c0df8e4884eb1af413a4cff846a2fd433143e787ce33b6236871e99d300942a283c7198b0dac19a4cb185ba422a0b3c14f05be059a531c2e714c52ffe08c86c317fd30b67d7928b043a087c14943618a060d825ffc2b718952df60a790b90a2d298e8018fc914c52156393900c8d471a8c256885496e340d46024b6d879647f25b3c4971a192d8e3208cfe969f06545ff4375894a0dd259ec4a31f9d2c162758cc495ff13c46584af78b361bba080c669079a198a07ac33b020230542558cd901c603d43c2919d025902b67d7840d017602dc05683d094fb11e48874a7b856a454253bc2e70c1628da392c5151f321c92534c5f107ad298e7d88168949317c421183d4948f186c1f94a37a0061c8a519c2e70f9e41148018fb093fb203428a493586ba4362497c83316c5249e815883a91a3128414d8b04908f1dfc8288fc91022211a464c3ab23a921468158d97108f3fcc25f90d49067128408482ef0d7a460240fd00d096a211a3f5c4ad20751eb689a886c8f37128441d45e181fe057a230c79b00b611840bd8fe108e62a544fa446180b61fac28686cb25221e6c40f846110662a5442844618a0a41ac0819103211a1ab4877874308f211ec88e846104d20c940cc824704f2490438d92350bc218ec32687ac903f1fac3cd805b103e05ec7f0829d1679207e24f829d103e13a4459c3430a2521466bc8a6e903f35e452347eba5221e6c02d87eb1fc211cc54a8b748fd74a4424f805b10a213a494a85128b3f167c40f479b8fd622cc0bd805b0f3611cc53a479b9af21e6a459c5b50f37127c948805b0f35214641a8a528fd74a4402d87eb0b6a11cc4fe481f8b32150a3f5c49f0f374a5441d851309d22dea382c2a90e091c9620089fe8c2b0ebc047444f88864572139c109055240b2083c4eb0e19016e139810700b64a4430a86cb0a1a1d0c28180f7089e19f48cf461580b609cc08385ed0a0603dc227867d09a3466c38d444f85ce1ad424f872110d2202415386d2868f) (ReplayFast.packedGroup 6 0xc9418e91e302de21cc46582e1092a139c2839157231645dc40688bf0d761ae48018fed16021c8c25a88d30c1a230c39382f51eb20cb419788c5100a17b441385d51ec9141e44d840111a611ae44d83fd07ea319c627894c88b70c944b691e313010d461a8891b08b60a9417082d721460c147f888f30faa1194493445b88860d443808507113613e463d81491236116c1d184f112c20b8483f846b0ea1116e22183510e02141c27c8c7b0966246c19288ef125a23c40ad845a91df23bc476892d854a428a477c4ef030623bc490c4b30e66416a477c88111de22aa48dc53d0a760d4438086ff089e13fc27c850305ae0c94170891b12d6256468389211fda12d44a3832d05ea3ca248dc2e10a7a14ec38086ff089e13fc27c891b123b0b5c41d88190fae25021a8c89b0a7614f449682e106a2240437f8151089e139427c84ff0a06246c4bc897112be3e641fc83a3101a462c8bb87f1124a11b417a86b187c6048488b435185c224b444d832523c60d44478849b12c223cc7cc880d1022400c8288b011f6223ec35888e900ce45021a8c32523c60b8444d817512360d444378819217a2c0448e89671242251c25a8fec92cf0c948f18f9912d2145a48ec32523c605d448d889b19060ff428b4351913605d419291e305c20d44641896712863e644069003217a2c0448e894905ea1c9c63381711eba315421a496791360b841fe8967064a478c0ba891b07fa145c4069003217a32728a0c2a5026132760b8888692cf05d4093800f002a0bd40b8807700ce259a641c17502e2229a4b3cdbb1b6e1c9c21c47bf8216450485e43518f7e0d443eb832523c605d448d82e1096a3fb44b3892102160a6c1848131037a09d24b3c32523c60b8444d86b112ce21b48158f990a2e10044b64967a17a2c044e746b1896a0c94193872718ce168c28b839b101a018c80187211f621ac40988297201924b644d82df00fe1e3c4378b0100fe3f24406845d125a246c4b38f990a2e25c44b4cc6712d9259e4bc8975113a2452496c4b30a0e01fc3c7886f02c2049c4b3927d246a24b24b1c32512c5259e35882e10e41258e4bc91e312d525860c18880925b060c45b45af854a16ba463c67d10b9226e46381831135247e1968dbe91df0b5c482886b029e216481786250e19231e48f88c7253224b44b184a111de25a44a7d261107525061528304921b0aa435a917091df258c486896109ce42ec47781711135243694c892d05c2247c463896309420c948f1896705521ad445992690da613a433e890d129e040c864491f923e05fc4b1491f923e259c0b7846111dd247e4a08969253224b4641891f04a3094461f4c83864a31944b08495253224b417291ac928325040b788ee92830c946328961128228d48ab4965893e32724a0cc6712ca101c204894f1282320c44d52998302226a7f6c6c30a1604847f651858bd646123bac5b30ee9151e2a3836b0eb949c60f38b96a38316dc8f5515ba10640148e05129a4e220ea744c1c71d1126f630589bc8fe7100430587f29663456c4364aa582ea2cc45528183216e26ca6bcd12902612a9655289c49677061422c4aa582fe2a940c18986954b35e45528183166e042459d4d79966e060c084872916773e7c4e14b3782ea2cc60c1899c954b12cc8134a41836a3b0a34cc6991af127164e29299166d271694d8aa5138a290408490bb1f3e139c5988b3a938b05ec4e2514f8222453c13a529b82e2271294cc1831389425e17290770536425a867c905219d3f8e2568fe2a52b0b5c844515fa10a1c8a1fbc4b320e610b42d1900d09e6457a1d8c48b0d7e0ec21b7c497065a0fdc1a9836ea52326e420189b6a513361c6bb81b31ad533160158cc4a4fb005400f81251fd948ee74681cb1cfd468e07b86b6a18f10941ea50c380ce431a598c45d1661392e0e58e4a9827053c8124b1380c6304a3cfc79f07fa430a3cfcb1307f22c323b9c7730f3d1f362de863f0bf91dd6311857307be028c30787cd0ee91d7601a875ca33f00f48a2512b89161bba885c0250782331284ec3c113c93e8e84e8f3082b344ac0ac4a3785ce28da790cf21069511ae23584691f4541fe43387891f623f2a7d3c2a91f4d2f060829056913f1cbc8d1486b85ce241416b90ce8fe7227c8ab44bd87fa12f45e087f310d6420a25ec49f0d6a12f48bb4fdd89ce22ca3dec2d70f7a0c1a481c4990d0a1ad44814cdd998e1c0c66e4d798df6443264ec6851fb92d8635387ea96bf13d420783d096b33e8464e4b5589720af40a34b458c0a1c8a557c6a720e929368c885a8939f29345578171139d29368cf8b5924fa2d545b08a4d20fe2d146bc923b16bd2d868858fe116c149f68cf8a9516b148ee8cf8b5908ba2a545aa519f8306273a8bcc1031fc544ee4049170a253414491d510b939e41fc5a2817b02e2060c5268aaf16b243ee0a782df20a9119e233883aa1d3053c82a507f8302273a7f7c5010bee44a2758c199032a0a2a662c5491989360e758836b1b053f1e230809e9f3715642fc4f4789de1a1483f4f41805e3a0e2db80851caf0264676cb2503b932c609984589863268404f89d6985b30c44944a0f9cae3a0a506c11710ad282e1e391ec8a5314a487d4a09832a065c11249f5894a442a4f4c5792322333c1a784ad0b59276e4ed8f9b1e7a188479f49db9e82)) (q (ReplayFast.packedGroup 6 0x1c0c4e24319863232f2205c3350fba102a64ec3c71a6132667cc8ae8992b0f0c69a4c8b892e41ea644ca631019320e28190b298df31bc7068f6b07863dc263ec369213931ee26b83ea98df31bc7bf83c11c2d31be1df83c71c2131b61848d5b0e45319e6fb8df9077e37d23bac04d01061dd262dc7430e821b8438d47a18d8a1e820b1c68502c531561b5833698a3192c8d24a3385ce28ca347c0350d1d313e247916296fb0b7c5be4b49893e430259ec4a7235d0dbe276836e87ef1ccc1fb4b258a9e3ffa589c0cd20892c2e88190ee88b713a422d401980360062216c17f08591ac627486b08ebb154c3ae4a69807634821dacc8b04a1023604683b48d4713ec351481fa2b2207a504ca0922a529060858b0a835f3ac40d74a3788122cf24fec44318f5006600c90ec93db040c5a4496f893a49aa4b4c1031fc9259e0a784eb05ae49ba4b1c1ab0525258628184ff0fbd252e73381c51c9125260de81bb2511250e4a189491cb606fc7394949837206cc76e49439d3a3a140e58e4c927f154c8c04927924e24fc7d481d503a635ea49fc9271aee39fc0eb8e8c924f249c49f81bd037e368249fc9271b0e071476149278376070c0e08d909247249c4918d0d0376070c72e4927924e48ec0e381cf1d0d249e7248e4703aa393a491c1b30372290248dc76d0ec124665618abb0d0a2b0246bcf7b1efe18847c048d58d0a016a19fc33f1285232e1f389fc917f07540e78d689137414c51b880c904712d41cd480589d2208a38fc50d0311128e30586bd0e3d11ae2c890aa865f400c7fc431d8896390a128c32f04a20c740c088b0865f0c740c2831d08d6118419743e392da1a144c0433f8d0a2532197c32f063a0604440432f82e60c76251833f07c60c74402825111360c94193809f065e12c46448897084205fc1cb8b1310f50cbe453832f12b1226e64188f319122202441c175114d128e25183e3100a226c19f9043080222aa251c3e3100a0c7444d832f117d0cfe44d8805063a0f8c44188cb064a0cfc45b82d720fa19f434284a300b50cfe19283290a0a0cfc45f48cb992a22fe24f82e10d6a410c459906507f2139c4af910312ad220e1f1831d110610b446788bf0d6a437c46b48bf91060c7421688a691070c740bf8c51114d10b60c1842c894712ac8de442d864a003c1938015096210b446543e384a2128c4bb889b07c610041fc88b112f632544ae43e384a22014251897711360c7444188d5117e25bc7cc880d1f9201fc47e90030fe2139c24a82e122ee17b47fc846d12f6248c09082f521e202741f18919074618344ae4883917e25bc441897b18a222c2441c91b12ed128e128818311610d0e170860b22bd0c76402825111360c74251893f068625dc4a5849d110649aa1a1c805063a128c1a18251063a48842518c6d124d2506479809f12b10d0e44d8251127e127c20083430a2d24fe4a4897b12ea0ff482149278a7614d44ba889b0c3a1d0c3058f8a923710048ab8883901a400c2f644a382ea0c744028251094623ec4bd8cc910da365c89188d3030e22aa251c80504a2226c25188fd0bda21b46cb912311aa061c45844a38a760c7429a861d04a2488444d84a311d20ffc2c6860b1a363de447684291101128e4028883094616340c189070552485a441ccc910da365c89188c3030e224a18ec31d030613e419283291106109c1e8490782fe21ea441c25102ea22c444b850d013e220218ec80504a2226c18e894b128e127c664886d2056477c49f860d120d0c7618e8883113613a44028251124e246c85d817111f9249e18e888311362014128891b1161249609090f0923712741a191de9107226c18e880504a2246c44b889b04a2201418e891b0c1a220a48dc3fd192a410c4ae48e1820646d218ec8e1063924062159150863b0c744ac48ef89f631f2470c251114e25dc04f88d782e223ca465c075072d22fe2558cb490e71a144984805911a094449c817111ce11840c189328f5b12a465a460d8a060c941948a688a1717dc650445b892a3eda197c3250652140c637425184a21834446832f02e2239a197c50b04a21834460832f08b624ca306c60d03021bfe0b988808d6313c427689628c1b1834197845b08d70604453445b85da053c250905521aa3f243c7880d10de226c5808f990a2e11ac22d460d8a16060443d450b82fa05ec128888c8a0f1eb485e4351880227b2197c251030a060c446425184a20d44197818310f50cbe0bf8250812b02545928d40863b32544534251863a0d444678507065e094464c4507863a0d440b78175119d113e14c822d06050cbe18e88f306a205fc45e431d91360c74197844f064a141c48091e311e23e6440690030a1623ec2f6c2e11601142e007801f0036005439390bd189a2382283c2df11360c74197844f16fa42ec200846b09ce116a227c4eb089e0b7c0a79016889f003c00f801b002a113c4069003217a0944470444f89d6477428a88e907ea316c440432f863a0d4445e814f160a0d4418e88bd05be141c5be431d86a2226c29d853d063a1c0427586ff02de0b840a8844f09fe140c46588c5092a0fe41d191df231645dc40688bf08da0bd43f886b0863b142c1a8853b0a7a0c7446b86ff187e249485e886d20560cbc272844e865f226c8ee894d0a2a0fd4200846b18b6286218ec3511136) (ReplayFast.packedGroup 6 0x3de65378b51030e2f144ab895302f22f2c93a8461179129be0c38bc510662556537895182f6016a0c3c18300b505e6170817914de016c4a8818717892546275895121762b524a8c2e102f229bc0bb805a82f3016c4aa895105ae0d1c5e2817915aa3b0e1528d648d17053c8174347868e13ac2508fdf10764194406880f0d721aec8018fd30e461c342a685b30d153a767fc829b21a135de0dc8d769d1b0bb4580446b894a019c2354e898806414a743cdb31cda399e0e88f489caf0f0c633447b88f211ec2c44cbd865232f2727c4cb099e023a6fbc57d243d37066fb8dc124aa37e47628e4783663a3a6fcc1b51d1137de7348e6303a606ec6b992551ca137d66e08e691cc6074c6b94dc19b8236a40e38d949b8307348a64d7b864e0ca41f58250883f0c9c1948251083e44826a1c2ed1a730bac5564c8b88f244aa594c2bb22291b9e37385aa963713b46454b0f8cce15dc33544fd89fa1bec34b87168f3f1e7c5948b1b08062c3a65ec327197a09425fac61904a22fd269ac6a122e934c60e48eea9a1b14fc3628d0d0041348612582949a1b092c33d4cbd883e0fb265cc49f0a2132de1768a9c99671b0c1494caf92fe46444914cad8b2e3702655c48309020a3a653c52721c1328e27084cf234d02a608b80a88a0317dc2808776993f327c0e681d31cb9327e76181c91ccd32762758aff080e44da22fc34d08bd0c1e18387cf0faa2cf6801902b2251293e8288a4101c62cf214cc2a7054a0a645274c9b829e0b7c8108304992f048417a912c992b12e415e90d286e312943f4905122360dc263cc621248931c62a780310669317e0f68fd098af17dc2634c458a020f52611c4ad069d3066256849084fb09f42484be18abe169a1c7cbe1071e125424d8a8888cf119c0b24bfd9e622ff477c4223832a065c1114bfd85963ab25fbc625208d2d4e03383d8964f053c90e4b0d801a01e2466c22d143120fe17083051fe220fc3ea46558caa327469c47dd965a182c59347d38c4a16cc1e385d88f6f1edc0e581c918311ede5fb81d718e11e463818d428d9b135c22084c9224e1d541c283d48d671da43db4655878232522e5c555033914a690892290f4d110e02680a0879f1c0c605426f8d9a484211fc5b91cad066e3f2876b013503a60748c5f09b613248ff84db0992057c0748c5f0326066c11f8c9f088607cc1e7831501d2317c11f803b0336064c07b831904de08921e7cc9f03360f3c64b44438336325c0748c5f08c60f3e0ea8cae847f2ff40cd8c97047e074c64f426f89b6135c221844704dd0c66060853884df014c01080750182023a0cdc23f01d2317c13781ed193e066c5fe81930382076463c8caf0afa157c10285c684df066c68d80e918be00fc5fe825b0346327c2af81d9195d066e68d819b009e030c67e419b81d2317c26c84c91a36098465c819b172e1594651871b0fba32ca0cdc0e918be346c1308cb9047e00ec0c984db09b2135c2218441088e13240f6808f19461c6c65980210e06014c0cd8c791966308c64f80e918be135c2408483099232ac1eb83c704aa0a4464d826f16a508fe0748c5f04b6346a0cdd1270eaa0e1c1ea40e981d20f3c65786550d6608fc0668319193e050403e8313079e11fc23a85cb007a0e5426d8483040205b4294818881d303a40cd81ef079e32bc10186b3837231e232ac3cf195e072c64b44c7807a49ca1e7c3cf098e315a1e7c3cf047e11048f08cab0aae00dc18c8c9f027e01f41b28391033a32b43cb87b1066a0f0461145d7828201f2263c0e31a350f3e0cd80e9047e03340f7423f89ae11fc264847517fa19542638cad0d6608fc2ac855d19660f3c6558397077e0da44f2423f8caa2ff40db8c790afa06542eb8c9701d21e44118823e8f23194432285c68d6703a42eb8233192d131e2eb8c970632327c18986550bae325c32e823f8632327c32a823f098e32f232accaf03a22ff22ebc1c917f908fe11f8bfd0392325a28dc5590c9e16a211fcbfd0a3608fa294c5191979146e28d81d1195d146e26484750cb6197428d423f997a146411f43158aee32da11fcbfd0632327c23f847503a206dc6578c790dd616b42be85d681d30c6464f847f08ea329c18a8cbd01d214a45fe81d1036e32bc63c86eb0cb616b42be823f085e175e91783968a5332f418a8ca70632327c066823f0caa196c32f8caf037205042948c79007a172a074c0e90aaa329c2eb8caf037231e41018c4521c6308a2ebccbd062a329c18c8c9f0dd6196c3a145cb8886111c0ca80530042136c26b80750186023a294ccab196632bc26b847f099211d46568395079e0d9c1df8b0c862b329c18c8313193d03a60748ca71a1a32e418c8c9f01d2110465e86e30e2214a2074ccb31972329c18c8c9f197a0c5422c825f1946315c019818b0f221e542eb877b01d20b5c55240e98456327c65e831508b232e412f82531936315c06c8ca30dc611040748127229603b416083090fa61f54404902b1f322cd42e588cd0d66090a68dc4db0992057a653cc97194e072c6574ca7994e06cc63c4ca799460c6464f81c917fa495413d8ca705fa0ab422c43198632071c64b4cb7888a110c2ac914686330c6465181b518f2080465382fb09b6120c101816d08fe135c10283f3196e0bb455c81cf0c1632bc65e865b157d343632a8cbc8fbb))) (q (q (ReplayFast.packedGroup 6 0x8dc11c8ecf06231b0c1588f09201a074c0dd81c71ac90c3612b8290856b0a140bd830d056a3b0c3b3430d850a05ec8a3428583120c344d5823705da2c2479885a322363b3c15b8f090d8606ec74989bf050a433a186d12b157a2bb41539088856b2ddc04f8b8c846f3a746ad8abc83f703b40fd82b5046e060453d818522990ad60c2823702fa28ac15a8f0906360bc414f8aac856b0ad469c830c83f706140fd814f02fa4504176904b1a1107ee576817d14560aac784831105d60ab455640ed81da409c4a981fb0aea18249218d5b85ee0bb479846098c12490c74e4609a4861dca2bac0ed204e254c0fd85750c12060c537cec304011e360a7878c8c13182408481831f3e27822baca6f030626bc1708cc91ab615d2537c18313411dce17b8aa705d63cc2304ca53013e2972100d059133107ee0c4850514de453c1768f3105ee09b41008ec305da3cc45c5814f180a07ec3c4878f1d9e1f0c43786a105a63a34391851f0e2e076c5bf860509ba02cc91983f3044a161c88a4201a29e0bb479882f704da2964543912d03f708240fd820704023d447568e311d261824305804d010e1dcc051514f957a2bac1708f3105ee09b4896820903f6081c1008f511d5a38c474986090c1601340438773014929be8a39141171a29bc5f5514794562af48ce8aec8ecf1d9c5384953830a409c0769147229e0bc44a9514f830247348a6d0b71399452e1028e92a28f06044d59141216e0bb468451419f8e20d4538502782fe05f407691410972451c1768f31204e0bda8a3c17b135545060bd9137935644ae50991219f8e27da684cf3105e22d6a076c0ed02fe05ec6848a108bff2bfc8b5807e8aeb0c144d782a9130903b607681830bfe15d25e3c2ed134115d62ba9121135a27e45e38a18a24315d48958ecf224208b44d05121a24244b61168ecea243275c482885913c643de278870ca1b301f46d990d9131515d62ba9121223932c633e90f68aeb44ac7678f310aea26b42e78ecf13be32c40a7907f0f860b4c0ed81f28aeb0bdc13686251ea2087c10d82151c623a4c756804d23121e943ce81a7045a15d44d090df131544ae88d8f3122530bb417089a0a23b0bb488e512185da26942e989b0a23b0b8455f511b85ee07ec1048207040209b47568f511c623a4c92f87e2a22b18ac3148f430a363d226b2cdb31cda29a474945ff830a03b607685ff0302173c6b28d09942a26ac68489f69acb2f345758bed178f13c44828bc68bff03b47a781810bfd2c7e0a791f095cb08142f445ff942a27dc2e98a1081db06240768b1f0bfe08cc57285ff04663b3c6938d2902b605747ed85590aca30267a481cb1cd92b9670385ff1c8a00b413781ef0b8617e42b085631ea63cec225826b17062b9453f82971ac909be8eb85651d5a4794042826f1ea12c7e27f8e07020639148f3802d0bf216c42e18ead010a33b404840ed9e9e302458f91151e9e302458f8189046607dc081911d0d4e03b488bca7114561d9e04f8a8881db391488e82571df203640c48e07005a112412e80ed1e121dec09487671b661d640608e30a22b44540c44b1f9666174c58f51158466381c7a781f303ee076c8938f3b078e2ddc56b90ef85ce41fc0a7927898132a2c5778bed171e0bb403f90470f1e189460450eda17a2aca684cd0921c3241442c50d3837a39424b1c6c712c50c46188830d861a434a188cf0906223bfa86cc06713a9434e18b8f308e6b08ec39a831a8f0f06cc736475b8cc6273a1f3c60b07cd0d161e38f4e82cb08b415387870689047e173811f0eb621b42378d9702c9259e16f8966a1a30bbc8a7493f806a24fa660cd7b198134d63938d3498f3151463c4c558a923152628c0cb18a1313e2418c4e921348244844ff1864e3fc2638c3c718e10fde49083f6964b00ac592401980220062867c17b22dd02fe06180be93d3149c4f443b18d820ec283fc2ed20fd1e163c2839c979308d42f88bc8a16301fc3fbc7f71d1940be28486c725013fc6296853d1fe129be576822d208d1fae193832914dd1e3616f878c88bf1fac22f4bf797ee40ba855c49d0a252d7685b8b5c9d3b0bdc1708f30936b0b9474e47738ee6069a1fcc7d70b5d0f961fc89b507c9429e36182b10de926d64da8514a13b0fb41284c1785620562425cc170b5113d627a884aa0f709448aa5055899e1384900504785ce433a822c0fb033e098a810c403214d405e82691f49fff1b0435f91849fe32fd4194916504a1215636188549fcb07cc0fb820d24f5056617a828f052609140d481589f77067c1354fb7881e43627d4c4f503ea0f5c1ea84210ea9314e0fe8eac889f314c2274f79981e3e62679c5f524050bfe79882ff1e112f2e27a840f0ff511ae1ff846a9097109c4254bc98cca14643314bc790b21c325e2c1d721612ef6362828e9733458421b4b758996137438b47318e6231aa1a3c2e105ae0d1a5a8c2b70d863eea58ec2310e5629ea56ac55f0ad21bd2537c3f304a10f9e20083e692ab179c0f081f292a70ab439586a1213e25520bcc95316ea05e456a895782e2016a4aac2ad0e561b0c8138cf30d4232843788293096a466c83149538302016a0bcc95502f22f2c7bc8bc714de2d440c38bc505ce255c4a9883510a22f2443687230c0a182c5de8b7d163a0fd4204917d05621a845cc8fc32389) (ReplayFast.packedGroup 6 0x203c40987ed1f6a20e40a4863502be038c228867d0e2e43341cf841911550ec61b2837d1e9e15940c9803106563d0c1cc83c101361d943b08fd71fea0cd428e85531ea647ac75685c323ae07ac300859912161aaa1bec031078e066e0cd8c70862336cc703813d01da1434188837d03da15943e683b10cae47cc2fe85050b7e17040698717086e09748b082031e12070474943b183da1d8c19583651e860e641d886510aa647cc41586a11ea50df67038031027a0d947a783c718e21f943b58759013238c40428c52862336cc703813d06ca39b42ab83111e9e1d8c1d88f431cce349c69481b7039a3a4c784882f0afa313c36f837c87630f048f643119cda36cc0188c710fca06dc3b58e930eb208de1018e30827b04f4767823706223cec3be91d918110c4611b8e0706220ec4325803b08663d0c31e8f5111a21d847fa87d30aca1f8c49ecead121307ac0d148d1807600c43ac87d39c621e7e02780c500f110ce0188e8d08661d943b08fd71fea1e7c7a4854906ce0cd23cfc639226a3d443b3cead010a4842325c3b10622381c0188237027a3b3c73684350f2e1da42198f430c9e175e0e58f48886b39b42ab803103390ec61888e07046e04f4076850d0762475c75684351e86033c21d4435810a00c4219867f0ec23d247fa83e924223d421d8cecf076239b2219ce8d01350ec60e581b314de3d22188ce07046e04f41888f43076210cc0678f4f0a9e3b3c01880ed0a1a10d42eb8e310eb21dac3ab87d30c323d422ebc03b009e01e2219c3111e86381c09e823703ee033c7a783c713710ec61888f431c0e3d3c1e3854f027a3b3c018823701da143421d80c5013638c43b287610ed61e4c7fa875723121f4c7568f5107620fa47a481bf04223a4a1f4c57721b50ec60ce8e6c8623381c7a783c70a9e04f47678031046e03b42868d271a5218c4199809b1ea21d943b08fd70eda31c41fe83671e9215dc1f483b1086600ec0bd807b008e013c1888e30886707dc30c879e87630fd44849291112e27cc0fb803b0abe01f42d5807909720ec450643e99642436c0fb4237827a3b3c6d985d7046e3d0c6d9813d1d9e381c3258f4f0ece381c09e8ecf1b6608dc3258f4f1e860094076850d08660f6c40191d71d5a021404887611fea1db49088f5107d238c4412c0490145200e6d985d58baa3b3a325cf43004a03b4286854f078e026c3b287610ed63f5c3b68757198a1f4c7a48f510c8610cc1ed83e91c620124188c083014508de11b8e071b6604f476780ed07ea03540c0817102f6192c2eb8ecf06d20f045b28ac514c211844688b9f06222d2a325c0b3174908de09e8ecf1b6603b428682370c963d0c21d87678c9e19860eb8f488c973b3c7038c7d0bad08e674e8407220108de7038db3027a3b3c0768f4f046e3d0c11c85d79e761df42eac1c91cd908e60768db31f3e009419583c70a9e279404d90a50ed63d243ab86430fa63d4211bce071e9e0f0c94889e503ee0da43b3413d846e04f48cf8f3b046e381c11c813d0cae3d0c74686511e921d8c01883670a923f6209ec239046e381c076850d0baa3d0c068865d0c9610d47a4813d0bae39b209ec03b00fa01e402a804f07e6132c26f813d02bd175e0e785d71e1117567a783f51d1a200c0618e31010617547a48661040a3a4c33f8f3b0efa06e4736467f86ce19fa401ce8d1e9e200c7a489e506ce3cec01e8f2100f9200e74685d58c8a47647a88f3b0062153c199c09b1fd2447a11cc2371c0e03b428683331e863a3411c433381a210ea11cc0cd1d3908de703823706663d3c11c85d48cff0f042eec54923d917566d986571e8619447a4836d13ca0f042ee43338c3e36cc1998f430cba192c7a88f491b6603b42ea85dd9e761df474345d58b6615bc2a28025078e0dac674893d0f62200c41688250baa165435a84eb03b219fc400433387860ccc11c89e486670f0c30f802506da0da47a48f3b0c8a1df47a88e6d0b6615447ce423781da143411b8f4301a610ea11bce07164a1d8c1998f491b66177401280930eca3f5c8858f3b0efa08da3b1c08501063592199cdb3004a03b428685591866418c7568e93010a012c1998f43087610cc06583db1c62028c3b1876e86670ccc2eec3c10bb90cce6d9855920c63a4c0258c331d5a02140c7802501261d943b08fd70ebe0ccc2eecf3b0efa29ea199cdb3063e0da419985dd066a01a4072855314f639141308f52964b36cc70380ed1e9e3e7c59280d31e852c967a783c3164a3d24316836d17392c967a783c3004a026c3b28fd7164a3cec3be855d1cda418c0fd4f9f8a1a10ec7a183c31d3b27e420489e49d1b0f0c1e08f4f233e3cea6b2cc531c61356e1e183c71e8634e61c38f3a9a13080c7494a7b9b6639b474381b714df15648318e9292a7085c71840ef825203ba3b9c57d21b5062e0c58e448ecf1df479d46099f7e057a2baca11045a277211bc1d11cd903b6076817501da05c40768173046e0bd479882e113b908de0768575046e05cc4ee457582de03b21a2d0a51e910ad679d83451c0d0a1620289f6846f265468389cc83f706dc74940ed81da07ec11b817f050a0ad42ba86090622411a304c237056a15d40c1817f14dd15d627c9073030605fc86c42b589f241cc0c1817f00fa36cc4c2806713450a1674e8d5b0ee508de142817b056a)) (q (ReplayFast.packedGroup 6 0x3cea165ce6d1d9e175c7368ecf01da06740528715059502967a880ed076e160c052819d0aca1ec428d45839d5a16e470391eb010a10de2db87a6814b3b3c73685d71cda3b3c1658ecf1cda10dc28d9255014a089c0e3827b1e1102967a88ecf1c6210d47a183df0c5603b41db820d1e62381c04180970ec21da43b687af014a0b9c11744379d9e0b2c7a880ed076e083c7568e07005e08fa21ac19d086a146c0768e07079a3cec76783b7086e3d4431e85bd059a3d242a4864b1d5a02148f683650cc200ec029858300f2104c30e464b8a3610d43d9819c886f067421a85650a3600ec0768e07079a3cec01883b7127a08fe042823e886b06740768e6d1c0e0f3479d80311d9e0edc21a87970ed21d6404c8e31010a3ab410782cb83663a4a0cececf01da0edc7a784371e9218bc2a2819d1e86381c3258f5105961982325c54518f20ccc41680030b6f1da404b42cb85963d3a0cecf4f086e3d24767819d0a3603b470385b70c963d44330803b00a62fe45348079161210ac58a821103e5192e7a780ed0a36067421b8e070b6e3d241db8c79105a1da43254661837e3a4a325c03b01da0edc3cf8e310106025a2dbc51b0cfe34e221bc19d0326146c076855f08c607cc21b8577059a17241e9832523c244fc2a1869316c212b4826825b0de510de0ce851b0abe00ec0768d271a523d4421b866707a647841c685a90b5a27a48e98b60886f3d3c7678e070a3606742af803b01da0edc1c884371d261e7c7188083012e06ec3b58f090eae0974897854d1ea510de1c880530afa01e421585a8859b0e4416642cb843a08447188ead0b6e3f348c4419d9e9e3b3c7368e0705963a4c0ce85d6859706cc767419d8a3639b40178ecf0aa203b41db9255038e3c2413d82791e623be40ce87970f321da43ab82cb0eb244bc21b451b9b663b3c33080ed1006192c7678db30a36381c01283b701361d847fa86df0d021c5631c85770b7a08743a58faf0c391b7e7038db31d9e3d440de8e930ece3d447a181eb041e38c406a83ef07be26ea28dc0ed076e0f3479d8e070056026c3b287611fae3fd46628f490d02193c70383cd1e76064c1db857d0a3621141b2840d066a094428e855323d63d4c75685c3203d192e4018db31d9e03b41db8f4f1c0e009404d87610ed63fd43ab91c11d5a192c38a8e07004a03b41db809b0ec23fd48e086df1d591c567a18f4f1d9e3d4488f854d1ea609740e98f088c970edc3258f510dbf0844340c1bd1d25192e89781bd18f2153c2a68e931e923cec7a9857d00860e1488386a7226116fe38090db17c2068c7e883650d961a8401f8f3b1ea61a3c722426f80fa01e40298e93038609ba2cac54f14150ec61c2877c859b190c1f4426f82823c220cdc75f00d104f6141849081df45f401040ed81da3cec0778563027a131c8ec8f490336192c76781d504dd066e73680ed1e7604f48ec8f49007a066c0e58ece8337073c0dc8f091d26014c589413d81da3cec09e91271b66066c76781d304df25a4784419b81da3cec09e804301de158c0f681a2827b36cc0768f3b01de39b41378db30ac6381c3b18e6d004a02443b08ff503a23d2409e8e31040607ea09ec65118663ab473687e3036e066a077c0ed1e760c9409e8e071e9e03bc1c3803d23b2356c7a18f490c5a151416681930ad6449c4b085950cd627e403583b08b2b15ac9388ead02060eee04285b71c8a17640168fea859b3d247a78f430c5a381c73682cd03ee19ac59042cd805e151419981b90337452c7a840ef9e9e03b479d8e07027a066c2b5804312c2449c0c98db3064a0b347a183851e9203bc71881c51d2601641d8c1031fcd03be0768f3b224e381c01280ef0eb10b360768f3b1c0e04f40cd91271b6600941e1809b01df1d943bc844912d2040c78480ef1c89066e6d98e6d033609be0e48ece8337066c7a183851d0d066e73685511b6600946938d2907860ccc7a88e87036e2b942ae8645200215dc7498c4f0dbe333a076c13d04de0d940cd85bf1c0e3b3c33f8f4f0e2e0e447a4854907ea00c418f80ed0a1a1ecc756818f010a47b427482cd1c6203141d88f510c5216e42b792110f4a1c547eb881d0b2a0cdc35c81d50d022002166c549010a47b41dd84e9006234943ac87650ec23f5c7fa81bf066e484474991571ea2203410d87ed059a3cc23d9c5650f6300ec48447179c0e3d0c355c3c100620dfc04d851d0a921d847a48ff5226a47ac756467f86ca0df22dfc19b04de16fc7a786578aca192e0f68b968b7f09bc09e83651c0e356c2df8f4307223d2463887b1105a153c076850d23da31e40418f5118a238c22fec0830cfd16fe63887b1105a153c8f6911f010a020c21bcf5112a63ab20cdc26f1c0e04f41b28e6d0aae066c767837f1e860e442eb43b18c7a46921bfc03106230f048a4809a8337381c09e826f03363d3c3b18e6d0aae0d94076850d23da0f047a180d10cae0dfc1c884371e920c4475683b10b7e17560dc8d088b7f3d442ab8e07006210ce3d98e30876308141cfc1b91d250c460f481ff0fea07920cdc03106ca356c0cd426f86223b3c6d986611c0e04f418883651b6617541d883f506fa3d3c2b28193006203b46938d251a52162c32791d704de3ab4282808501221d943b08fd71fea47ac908851d0b763d4419a83370aee13a424a9157101a) (ReplayFast.packedGroup 6 0x25f24dcc0131619118e62686a1192a1afc8e886c1213e23441338b55049a118c00f8b5892a719f4381927f0de91cee39d8c6a929300ec01c826a927b46dc3fb491b8d3217dc4aa918703ee07cc0d081df0a8621344b145d18d0e1742485c91b01452426375880a91a306640c9826491931b6c86e48578c423b8242ac2bf04cd21161238bbc905f2f1466f482d87f626f2372c2a50dc9176e22385da905700943ac47e584561f92413c72b1651207e15b88549007122462748018a823fc21fbc3f7103d056662581588fef1fac504444f85c2113a1f2c4e907c91fd629e8d0c8dcf156c37347e5834a2522038c4b700e10b460848c3482cf42dc5ad410d85be053c27584951f323e5c6e2880d101e1a0c7e487c11fa63f2c0b382d305a21c34086925923111f6e42c8b3d10bd1f4e22e902b193102f605e8a068f9b3e6402d47b38556426a3d8c4ef2341119e8158d9708cd1eae03384090b220dd2377c4ad0ddd1d4621e84ef0ea11e066f787811ddd03ee76d83c11bdd01c6157811901f601c40a3429f853e48b23cfc7ef07911e6669b8d49078e30f21b7c58b0cfa0dba3c6cdbf1aba0f1c6e84781878e3b6a3bec6c302320adc14846b785c21ada3bac2e122bd1d9e85e89ce8c9713bc32547639896482c0cd467f8cfe2a423aecec11e2218bc787474b83be35423a4c7ab044d1c5e52d873314b91c560a78bf720fd1b960938817053e2d1a36fcc3113c11ade17686b68db31fdc89146b785d62a9a355c68502f11a066898a2884fb09fc13e467f94ea027c518465185c21942337c1090f190ebe1d784f48cc31af48898ff88ca34214664464b89e205e2322c4ef247d080610089848b570d942d545d583d63f421a6c34d0ba918fe2f08c82827b0a0409e45df8a6206c22eec02b18a9176e282815309c5175e35b901e8bab3cf46d6836b1e651716866867b1f4116fe28192848b6f0c9c194909c8b07140c3c0456f8a0a15460af81510311146e1c890d6813302647658ebf03b23622267cbd724662ec2266c5db0a3a177a243c05110ad10e636c86e521ba03b221bc4cd0e9110d626691188867133c89944178872232421d43bb84c21bc21a6c34d1e6a0db46d5439f810a47b21a6c36706d236ba187c2b10de10b2e2208c1884df1bec8b385c48287050c09b8490846f093c33d41fb8abe40020c5c56b0315079622e912682db046c0b641a99fae1d720d1c2470521067601d848683372134148409b9f6e11e466d4097822e28345aa4003812e000c04d418b808611741a740ef92d2449a076c07900fa12e450640d1882e09442cf40bf9a4634442258c58814b06a40774099813236bc0e98f048133075c0ea8d98812b0d941a64029814a00a404a863f0b7a026432b81ed0aca36cc2fd80bf1e9207148a540bf8aee16fa04cc029014a025407683b71cda02646d982051d2606e47a4874b06ca0e3479d819b006e155c19a8ead0fca1dac0c540999cda06dc8a540958052029407683b71e9e02547a485451c0e067404c8db3040a3a4c0e18f09017e3d0c1e9862d0ad649c412d83bb1d5902fe01480a5013236cc0ce803b01da3d3c04a8f491c0e0edc068820b03fe38c475680831a821e9c3b48fd5006234e41374099812a3d2404c839e812b3d3c01480a501da19142bb8e07033a436c05f80a5005207fc756808501da0edc0128094833b03b47038f4f076e39b40cd8f411d59066e05281ff005102fe6d982cd071a0f4a04cc029040a0292014c0bf1e92029401480990cae07b407683b71fa2381c79d90a50ec6177205fc0a50052026432b8db30aca07b47a880ed076e068c7e8803f1e76391418f80bf1d5a063c2dc819b1d2615cc0e08f0904ba093c7a98ef90aa607ea0cdc099005202940f68565034600fc72280090cae36cc70380250ec6194407683b7040620bc831926d1c620ac41b280491e12024c094819b0ec902fe04c8029014a07b42b281a30016079204cce6d1ea2029407683b7013202fa0c5c19d1c0d026605280291cda3d4407683b703fa38c40fc8e93009a381c3b1802f01321d943b0876d03163cec1e68f4307be028a0c5c793202102fe7038ead0ec616e4676819c80533d447a785b3014a03b41db80291e9215bc3108c79104e20a47fa88071fae062c1658db3007608dc749830f1d5a1f8c908860f1c6202041ed80be861f49c42b4856b1ea63cec0e1830f1e12096c722423783f23ab43f1823685973d4407683b718f220b43b482cb073f071474942cb814a03b41db81f91d5a381c04280250131062e7a880ed076e31e44138ff5014a39b40c58ead0fc61754718419d805e3f520c5ce6d033a0e7a014cf4f1ea2029407683b70052157c703818b1b6649c47568085086e48420c5c0a51c0e3d4407683b7004a062c2af85b303f2079c74981a31fa206342b9803f03823cec7228f09063e153c12e824f1ea63be40fdc30f0cde1f6a014cf4f01da0edc7368e07005e00a40c5ce831d5900a673680ed014a3d447a780291b66381c01783b703f23a4c0fe8e3101061dd404c8f430eca03441c8879300fa17a409f818a805339b47a880a505963ab40fd80290aa2080c21942cb83f606760fc80a59d9e10d47a482cb014a067428d87b3037e07547498f0900a62fe410d827917f910d616580a5086a3d0c0ce851b0e96381c1b2838d0d56))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea651d84a1120a203428b83f521760c4c2728461165e244448786a105622c1c6348b750c7d0b5611582d505e10c6e8378ef11f1618cc7c0431783560a42179c2f31dba3b9c3118ee885e70bcc31686271dd90bce42b8ede85e331d431586311f090b5631486331ef90b1655b846116f10a8e351884a853f129414f42a189d61f6c383428587f620b430588370c690966059907a800b06040024231864a40cc12841af8832321a07ac23913d60a1450840d1994640e2002c00501a203d43958231163a0c6c179850b054211740d78243914e221c440825900b506be00280f50d421cac58e82a10f8e1bec65080d10a0a090c8d891cf03d617cc5ba88d1104e22742858231063606bc583857b0876463c7e28c48854332842f980d10d422344413889d0e5613dc39b853504a21ff42d44259862609620b9c9cd216e26aa0b3c4d909a6464486640f5800a03440b3873102e603d20d7d0cd236503d60d78a13035e26bc068800502ce0bc4758817d211e266408484a1142e42ec482831709ce1dfc406805b12de145c4f783f501e906be0be81af02fa1184068816705e208c4002908f07721bfc4d682a116160c4c85f42a19d62246a0d7c995106a26aa0b3c173035e059c4cf4243a0c247420d7c167035e05cc4d741af835e034452741af82fa0ee40b3c17d035e42dc0c281610546059a0d7c46113a205f423088331331022625387b2800b06140b980051362022400281af054205cc06882f10e6a26ba044c00502e626ac15082d5000a05cc068823105e2022437f917d1d621b0c12180ad03be07cc0f781a123ca24f44d68805134902b6758860c81130ea416a80050462255425084eb054203442898813107220443f4880f1fa63ed4178812702e61bfc4d680ad134611ac4d383ab251a0222056c45d00b645f42818eb109d612d422682c5134e0eac05642c59d6213ac36187f30c16027416285cf0e1a254c383444d87ea100422689a70cfa3ebc7e191b6875300140b986e685ab06bc0b989af000b20840028a148487067c7e181ef03ee1a940f085f881133ac4361807d0486401c30d901f0a86022437a4243a2fa3ac449e80ff033e461c7e18045203e0f3449a408988fa2112002c821035e0a840688a131146229c4978109029e0bb417887351422241489186d91b8e21643c78a0108d221bc3918605000a27dc27885d3098a1c1c1d0867d22c23f0c8be91b6800b208449781af1426034415082f10e6a284417691230f1e21bc39186070f121f0c0848dc70d721aec36c890510b2053c45288a104da0edc22e805b09de1d442e88525103a1ed41d480050112090c16a492f904205f44ca4821835e48ac50d873ba176139c322c45d00b51836052928e858b461c0f987f703be084494741af835e28540d7817308c226c20d7c173035e1c840d782a1093e20ec40888090c1a0b14906867d093e0aac84042c58c8a127c41d880f00b60b1487e4645835e11840b989a48c1b05f423083b982e62612162cfd307720b14322423b81c6040c4b2805a835f0a84068873b047617c4306920903ee07cc178895503be45f48c381a1014a06bc42686c505251cee36582a101a21cea150c18502e60a844e982a1139a0a8427590bb133d0a860b9882105421af486f89aa904305cc4f982a182e6208415089b090430a840b986e7094213ac92646e782fa2612150c833054205840be86e685430a8422e82ed00b612548d642a182e60a840b3817d054224bc2758821094226ea410d22b145d0bbe5559038854305cc410817d05de208415080d113f2350c8418869020629024fcc82113e705f485b8a2a90432084230899e90430a8441080d102060bac8418a4110d120860be846113090a864108a1302e620840be82a105df2ab4151c83514950a86410817d01a20a841518aef05de2932151c82102fa0a8415189ab05de240c02d42a194560bbc1508a0a904305cc41089d100b6402c4d7482182e6208423089f315661ad415589f893e727cc4d8482182fa20842308a1e904305f450384eb1041281e5038a30955717c4219416782ce2bb2497c92f15e91b9e3738a50949f0bac3974a4d949e3fda44fcb1f1809037613580dd04c91cbe8418a4f10d11b9e85b8a3085772d7457742b991922932068c18102e60342156cebd058e3a9a068c2b905760ab4282889f0e5e17bc28f86fb0dfa08ec0a2825d232a065c5fa86670cc6034428d86e70afa29ba189c4e909ce05e215dc2bb06252a262f28fa1209a2bda189c18515120c4c14b89ab135e26b44d286b5238d2a260c28313226e118418bc47313f50c4e15685f7062e0c4c5444721a24226aa156c17303020aec15642b388c22852156c2ad14360ab44d882ad0d6a0bb40a7872110da365c85b89d3056643544cd42ad830a2aac0c2817d055a11845584aab935e48ac50942ad852e0ab45554ab1906a2652555c99f130a45fc1758c01120619f42c9805b22f212ac4d14a7b9d5e3bea537ca7b14de42b48694a898a3e09740fb4a7b94de35cc0d98d7c94df36548568e62941b0f340fb4a0b95122a2c4818a7e94132bbc5e8809f17dd281e8dd8a9093f3353c230881122762aaa4f9d05f00b50a3635a8685051a45c2497c92f15211ace69686b30485201640289a6937b16f430e49bb8a262034482924d156125f60fb81f30342) (ReplayFast.packedGroup 6 0x23b2119c1690a2e1a9429e852d0d5e1cfc1928f75078e386a00fc01b047e02c42fd81690a2e1a9429e852d0d5e0c9429d85f90e8a007c4bd896d07c6256c24f85b51eea3e441df851111f620440b78809121a234a00fc1690d4a145c3a2852d047e14ec2fc801b0a7a1abc1288329003e08cc7798f910c5e174c7c688971a564882119c1690d4a145c3a2852d047e14ec2fc801b0822174c119441182d21aac4ae423385ae3d3a00fc133003608fc29685170a7617e429e81690d5e08cc91188b1112e016c2c785d30d0a3e1a00dc0b10a2e05a43528971047e257c00d852d0a7617e43a28981045a22dc192854104661e0200dc517047e257c0b48983001e007c00d801510023f1c47f433f8d0a23c211fc4111926173c1db8251064a003c19490330a061c5485983f5047e08c429e81690a5a145c35785350b4a1a943a28f8d016217ec24f8511101e3f4c19f893713021f644b6433f8b1a224a11fc3f50a5a14d40b485a50d4a145c3a280b10bf60c941f18231093e16dc19f8f491ede384c01885110a1e204c41c88310c0a08fc3f58eb904263d8c17e8873127517ee28b84e709d625c2118c169116102c628b896b12f2229c0b4897704a20ca411883b512b202c481e8cbd128e043c4ba45b78a2e163419f43e38a2e05a41f1897a8a83260429d852d0bf609441928231122e257c7b88407065a3dfc20c894c87fb094420d83fc8a2f145c2db86a502d2150449c86b521be05fc46045418a2e16dc2a08169116245ec4368d9700fe241a28bc5410a2e22022dbc6a50a2e05a42db88fd11ce23c47ee88f28b6f16dc28b846b076916de38981328a831a94118851702d2060c0bd83b5071e0c4c289880d200605a448288fd1992239a28bc17102c205a4458805b0a2e420c436902b1f32220a28bc2e10dfe22321dac169128225da121c233026505a6352824302d209440078329003e1504193817102f634ac12c83f30b6e18141fa83b50d62145c49990bb11cd145e12183b50d62145c46788bd1136230a28bc2430a2e1a2c47945179f2620348019104876b1a940b48231048624ac4ac88c50a2e23b2121c3b502d3090c0b482510e62229a121c16904861a9444685171002220239ac89d0265145e25082e710a221b439186051af61fac1fa809d1912145a121c24310f51cc627c90f882d3090c0b4887a8e2717dc64941698e2605d4352888d0e2622040b490b72486221a0b4c2510e2622ac173810902d2103c44b85ff116d05a62db8d7b013a181460681688e570d9c6dc47138e26229c32286a5111a3e644068fc900fe22047f68f79110d1c5612883250652140c8c64713895a12d445588a700b6224c4b788110fd2414438988970f56116a389c4b5112622ac3528243114e25bc40890510fd21024256805b0a06154407187ab19e91bee10b81f28dcf43cc0c446a5800a04ca121c16f02fe04cc12180f7057a0c941288509187e003c194801f0a6a14b400a850320da31dc1e888e3081a07b40d880790b52249a0f9c1f302651a8e128832506522d7a22cc2bd01ee1a84133424384a214241928c65187e090a226c3130a291046128841107fb18646bd41f583ea04ca1dcc6a515aa09aa0c3c2d7005104ce1fe8133030e0ee422e844d08c2270a226c44d133a0ff6226813307721a8c46e88d90302116437383fd068e27121fec44d0d4604cc0c3845d1546060422c83b90a1a41ac8818743152e22cc82184e907fa2a649318a9a8dcf1134351817b14391a8e1dc86a324562712351c6a30266061c1dc850d20ae060423090bb09d21ab48358b230e86490484946a38266040c0c3444d826611340c3466f893e31ca099c13302de05ec1dc84e7217626722e8c40310290f66152849509ce144c40c87d7101a1ee4172810b04ea0c240de83d8826704cc1dc849509ce144c4069003217642f45498171136504ce1dc84e7026642ec50e83b90ba2116427390bb092a144c406900319922a8c46d88df05c220643eb82a5107e0c2416b822d138a49d4550413382e204cc1dc849509ce144c40690030ba2116466489c2826705c42e883b9092a139c28988190fae0ac409086c318962034801845905ea43cc878829304a2080c33781330e26261c93b89c48cdf09441708ec706120b5c15289c5147249d45808a3e8c1b0a945a945d188920be45fd43b98ba22cec1dc860d0ba2060c4e1460d8ba2060c337860d0ba119be33785d10d462a944e086e708ba061c27782d70e291b9e2e8866f10d62a92351c4f902fe1ccc0c190730d4601f44c390c5054a0ac46d446a3930e26cc27c906920ee05243bf815f01c627d44db466f966e17421dcc66f0ba22a941dc8ff3166d19be2e881830c1b05fc4c345d18c1a17444df463f921229ba306c17b137d17463068a9f0ba2060422c460d82e226fa2e8c16105f217444e282e7147a244c48a8835120a42dc59a87cf15f649d42628b328ba32a7c22c892d1479142e16b866e89cb406c3bf8afc89a70bb49419082898b08b4152830888d70c4c85d446989d60b5c64d444d82a2484a1dcc175030e05fc0c18185133a261c22c83a99a1e19f491b41878752061c59543a98752255c54e43a987522be4419895114750ea64a88161196e11845978a3b217643a4428890506262714436880d0e4618141d48727165a1f744b7928b1621)) (q (ReplayFast.packedGroup 6 0xbc2165c41f059520060df8ec08fef157c33247eb8b1206ba3eec1df011d11660e08e8082fb1f743858a2d216e24144e7880d02fa11647cc924304b11f763858a2d0d4a296c547814f160a17ba3a5c0ff0add1c2e0b889968b8b21a43dd85c48d7f13cc5e54459951a11842f7417d8bde11640be8a810d7e05bc57346bfa4562f9a0bec4ff0d7e05f487f867d155e05bc36084eb223a1f6c87e870b05ae2e42360cbf108c22bca35fc45d151a265c0b884611459116604b8a8108b214344cb8181057111664278258857341ac22e8742812f05f404b80d18a1a17ba04bc0d10e86025c0cc8458812f03443a184b90a0a0f7422c80f70d420af4135873903420ae467385a9012e08ca2d4c6bf0d82118e19281f10e350ae635080f70972141408c9049214e0ae426d815e81a305fc231825901a216a45e984e9217605bc57845a982de11842d440d181ee0342231c0f7216a0af423143418e520d02099c74b0265034606881328fb3292409942ef85de04ca3dcd18702651ed650681328f672c6409943af875e04ca28bc51702651eb682a81328f57411409947a1979204ca3b1cfa9026513de27b8132889b113409947519fca04ca39ccfbb02651cde8fe813289eb13d4099471da35204ca38ac95502651c4e92d81328e0b32ec09945018a0204ca37fcc5702650ff61fe81328df7240409946b19fde04ca19fc33f02651aae92781328d4727b4099469fa19204ca308c7f7026517de5a781328beb466409945f39f8604ca0f8c1f10265179e2f381328bcb179409941ed83da04ca0cfc19f026507ae0f5813283cf079c09941e983d204ca0f0c1e10265077e0ef813283c7078c09945e38bc604ca11ec23d026508d611a81328be317c409941f783ee04ca2f5c5f5026515062f9813289fb17ac09941a1834204ca0f7c1ef02650d861b0813289e717dc09943418c2213cc25490570d3e478c27e86a32046147c02086fd079a45142a083408d472ce43548c8e8c03019c6da45ef8d4a09642f781830c011a2e0cc819301ee0af413146198212126c14d907721a226d43bf85fa8c0318040bf89968c03277c3008a19125a05d44d6460182ea26b485b9243139d17be2f78a1704b205d40bf89ad106a265a2f7c18304b114f629e81328baf3fcc1d4805a899f466c35083250f8d09663528b8b0bae2a1c2f78aeb04b224b45f642598bae2a1c5c585ef15d601fc3c7886f0ece2e2c2eb8a87054a2e2c2f78aeb05ce175c543807f0f1e21bc6648beb05621c8c30286a102663f0c8be845d17be126c3c590510f12053c0848973205a409409880e321922f342ba924b00ce096426745fb837a04c22f7c1711421175e0bd8a108b8b0b948d545b78d4a2afa2d4c17b1359169620f86f48b3f15f45f0458d97ca2a5457845838a0a1c6a269c14f09a5150e2e481ae82cf1b0c1938292800b00140b340ad800a02b22a0c005151114f6002897c8a7700148db4535800a305a296c0050ec5145e00285c484df00141374511800a175a287c0050b05029600280a4833700140cd416d800a05b227dc005202d13de0028ffe889b00146794159800a0562216c0051959107e002904c8837001464b4411800a1e821fec0052309046e002811a87c700145e043b5800a49d219fc00519fd0ca6002859e864f00144264325800a4332128c0050e3908fe002901e820b00140824233800a3f9a118c0051f7107c60028fa0835f00142a14021800a00820b4c48500b9058e1b285a8821f25fc14840b189721bd203bc5ef0265007e9048132803707c40994015800a065c8b4400f800a147c8cd84f709664862002c01b001e20043528005064a319400a87ad0311005620f800f81621a9400f816904a214ec29a852d0bf2003c00a85a5021e24a449d892b126e10142c685d31eee01dc7c4410f801e0054058801f000a0c9463284ff0f5a05c41da8461117a23a438288fa80ef10743a24015800a05a40d78250801f00141928c65000a1eb405886a5000a05a43a28cb5000a05a4192800f0a6a14b400a84ab00ee03d42d2843b1ef63dac0878dc88163001427d832504a240cc35288ef0f5a06240a8850913f9007e0b4801b130600141928cb50f5a124c4bb84eb11c219f435289391076203c7e9901c8037001419286ad11c10016002801b0306145c05888b6800b094400d8005030605fc007801509f21ff403b852d0a6a007c0b485a50a7a145c35783251f1a374c7ba810f86d6224a002c00505f2145c0b4801f0e7902c60b488d51161001628b80050d4a24ea002c6a5000a05a44398938803f0ff400d4005800a007c352892a803f1a8c00d4005876e001405886a5003d02c629685170a7617e400d8251065210547d58d7b04161bea00fc169127224c4494810f126d001600d816904a2106c6bd8605003e001439c8939126224a48848f9502c5001600f82510036106c1db853d02d214b428b86af064a14ec7ba8f83077e3e4430080051859007e216801b8a2e05a412883290d4a02c411f801b127624e4498892b0d0a116c4948d470a2e1a9400d893b02d224e44988685047e24ac29e852d0d5e14ec2fc8745209e24da00dc0b10036007c4008233046216d419f423184a20c9c40d8230846702c411f801b003e20041f182510c3235ec1fa844d101e3f4c2fd82330e0d0f8e0b4895d0b6a) (ReplayFast.packedGroup 6 0x1114264865503aa074c0dd8791109615f40d783cf0e5a07842e343cf879e3072396d255043632aa32ac3650846346c12d8315018a14a435283650caa0c04688837d185d19562e78b7b03aa074c3968c371a6630441c886548e5b0efc1e38c3918760e445f9452999ee0df461543159a360954130825b09b2132438d81eb01d21e8426c8d1b04aa0984264871b032611140f8825b062a120424182910d4a14a42cd87188a531a9424084750dea1c6218ac4d91a360984264871b03d6064c22281f1007e11fc23a857d0f59031668d825504b6120424180c519560a4418a820d01d10c5668d825b04aa0e7c40087a11a36095412d80c5007e0c540ed848109060a4465584db09ae111c10c808f0a5a220a18ac03f058e076c2408483052232ac26d84d7088e0864047852d110d031618a80c501d10c561cf81a11a36096c01f81eb19ae340418a81bb19190c5622284470bed03161cf8d1b04aa098412d803f032611fc240848308ea076c0f9872d102e30ac67b80850062031418a8df71a0a14a43f340c588fe11d41cd8395018a014c67e48178326346c01f825b04c209541cf872d03b611fc23a88170f5a495444182c7110f074c601488383a6302a40bcd1b04aa0e7c400ccc7058e32fa3d6c39b072a031407b819c8e5b1a9424084750e5a1bd438c87a199e20b1c672472d83b607cc18a871703b60894392c0f706311c5e38b8cc7190a06f46054717858e32fc60181bd18fd0e7e68d825506ca079c0f680e9073e34741638cee873f1c5c688839f185d1c5e38b82c719d51c6607b82988e2f0e7c1638c288dfb193c8eb454f8b12171a1cfc54f078e0e7a062c4db09ae111c03580c5011e0082211c6fd0842108c212819309b6135c222847f0902120c26484750d4a0f5c279844d207203dc12d826104aa1c641cd86f5033a1c5a38cc481090615f42cd871785221d1414c8d0a8dfb135c26483d08de729fc514846115051b9613c92528d3b040c2a8469183b222fa340cf111ebe070c74b435f86be02ec1f6465d9e0e070c74843af890611fc22383ae88f311e423e8060885b197432781f6867f141439380770a3e1c6434e86910dfa10b419f4661854a430a2ebc29b20f1169627487248a87127481042b9909e0ae20b3ceb102cd145e46885a4801f1ca4007445f895a117a14fc10b053d0a36277828c806f00dc8084133832e150a05bc0b7026513d60cc8675035d133e11884e289831a84393851f1a6a234426744a58a82145a100c6a50f5902960ca80a482b304840ac4145894a060c0ba817f01e614340a2899b040221dc27a414587521294260817f09f241cc0c1807d02ea03cc4d889a51346019c0a2906b0692247c02d44f589660942260c3a9030613e483984a5212a01fc15281090f16414486189ef0e6a27c2252c68109f2175c1d4818320e613d4259873102ea05fc2608985134e12941a9866106de267a330c661087a1912260c68109f2175c1d4818320e613d4259873102fe24b44c8835306de262483484c108ba450c24b805a86df1b0c22e82b100b61bcc1b786f68d03060c0ba817f01e62694496898e8baf175c0c1817502fe03cc286892d0401175e0c1867f0e02060c0ba817f01e6143410085d70dca269233fc175135d0ea60ba81830d0203cc399872d075205fc170867f120a41fc0a788590f861c5c16b886b21ee0b4c3c2c22b0b9e076c0f947178e5a1ccc50d468181e61ccc39683a902fe0b844d7867f8a1a027c35a86e50cfe13c416b8d170d023eca372c50d013e0aa494a89b08a9b0ff411a853c875305fc0ba80f3075205e439687330a9a2b6456d8a2505520b84481454d81e60ea40bc872d0e6614342a686e5106a19fa372c2e705ae3d1a2a6c0f30e66060c4fd43a98e6603cc0c189fb02fe05d4396873301e614342a68adb075219fa2a6c17f02ea03cc2a68a250d570aa494a454d82fe060c0ba873301e614341d4820089eb05d40bf89a3125a263214cc81705321b9452e40f382fe03ca213c53f0d5e09a21d7c06100410cce37d87550d5503ce21380f3096212a44408755034b17c41e940f38666069421382ef0be20f4c440810304b609540ba905b030a248430f823503e603cc8f087a1042a0a2c38b86b70653200478740f3884e17c41e9888105de040c3aa80f304b609840c9804109ea0eb426e83af02ea416c0c28921076e187c1944333884e17c41e9888105de040c3aa8193075e03fc079825b04c2095402084f5075a13740ba905b030a24841db861f046a07cc44183298f0a1904194910d0e2e0bdc35b8df31b363c4c8388f111e2a00942a683329107416c490861f23c2014c3d0821505161c5c35b8e8a910317c411a81f690f7085433247178532205c38b484b991a32443818c848f23136426b884b0f22346238bc6e50e2d21ce7d689b9198103fe07f80f30041215e8be82be89f70af427d401581e603fc00a408b8116065c00a83271a411fde2b287f6909b13cc1e9484b9a7e34f427145438aee150a058c6c3016120e641c862b0c623e3a41ccf7f0c4a3e02418c1bf1c9501ee1b2807a88170d9c01885490782102a413cedb06ce3b92410c1c71b21206e1b3854906fd20561af8230900b327c40281d11ca5204e0648188900b075c64f42f393ba10044ec42f189422dc2070c0e100410b5617982d50c5e))) (q (q (ReplayFast.packedGroup 6 0x1ad405a843f21be2682227d24d138d10fe0ba89dd016a126c27389dd111249344e3917d0e960d52213c16f02fe268423089dc8847277485d816f134110862108175134242dc92189c6884306240a8842113be0fde4ee84e7031202d424d924d138e0fdc581442193ba139c05a849b111249341da89c687ef02743f986e713b10f3e1e783f713b90f3e11d89df079e275c28185508477278c11d89dc87ef05bc23089a0879f278c27885d30d960f3c0ba815113ba16944078fd30e0e1a14909805a87c30ac465943d588c22b0a1e7c9a11f8e27821cfc53b19810d560a8841a864705d4079850d028a1b7a162c2c516ed0c867098ddf0372378218bc04104d106660cc8426862b07f40fa42f9897213ea0ecc1c303b2359a167c1ff03e909ce15280b484cf394c84c8e7e829b362422c8ebe829702d40ba850d029626c416f8145120a17bc3e784c48297052c28681450bde0b8416b80b51f460b8479882a5045a3bfc3ba86eb0c4e3cb20a5c175029626c416b82f905c2051439e8f30829702d40a2814b05ae286c50c822d04e5052e0a5885b1435052e03f8fc90f9e489c2d78a16816b02d4352898a816b02d44cd8107132a05140be814b131205344c2822d10d5052e05a899b05ae041c4ca8145089e05f205cc103207102d643b86a513160b3c4c482e102960544133814d160643cc0be809d016a02e44c8833f1332456c25e84e909ce263407f898f182a016a0a5c6a50e3e0b3c4c489950296490c4cc414b8d4a262c4ca814502fa052c4c242cf862a099c1674315862a2664352898b05ca456c27484e7062e263a18ac315132a42f4436902b08ba1f3218ac175059f42dc4c2414d829a099e0ba899483c70ae402d414d820e266c0a8887721e62c0c05c8991013a02d420087f307ce016c40683e3206a2662083c107029a078c27590bb133e0b948d690fd092a19144d741e384ce117402d82b705c21f6c0f188c70be5078e13380f705c2117402d8f99101a400c391860502322d5425c82b70d860ee48be82f907ba2ffc3ed83150482091c0f182cf2072136c2438230859f3e6440690030e4618143e0849520ca11b419082d70f7a0b3c115918286431fc404e853b14c6269c1aa89a483c713ac02982310042057c92084c9099625fc0d781e30b9a173c16b870c862b03dc08c8b5522fa0adc361881f0efa14b4106821902aa393c0af426785c243f427590bb135d0536083850d05f20622083c10702de262417291ad21fa12543228998820f041c0a6816f1331053627588b2820f1b0c27580e902de21d416b82e1107e11741588fdf0fb60c1c02d86830d0e041c24a8f9920ca2034408846d0d76400c3f487230b66189440e870b10520fdc0ea898d0a861762074c0e9029a099c39d88ae84cf053423080e8829b05341338878829b1a94445814d116a0b8407484a112390536352888b029a22640748871087e0c84133887909420c8c45782e10f7e221418a83b511510c56200831486471a9444580e9116613a42738895062f1a8c02d426782de21fa0a6c87f029a05bc43c414d81d2128421f832121e61efc44240e9914a03a413388a5029a22bc25986a5111613e4438831f02c20c5c45a8729068205fc43c832311321ff466d88912436490c17082f700fa1802191c8a50d4a222c0bf887904ce42c445443178d4a2294445817f10f20b9c0a688af087e0c8c44f84ef0c890c5619083230c1643ac1f04267914a1a940a2888a829b22940a6817f10f10536452883501d305d443f40c5862e03140218441224e064c240848308ea1a940a685d501d2099c1c6831504c2095437a839f0f420a4438c439f89b6111c02980210e4a1852133c0c5029a17540748441224e064c222844d079a0e7c26d847f08ea0e742be903904aa1c5a0a6c0c50d4a099c3808441224e15ac26b8481099211d436683d50fb2108418a82610dea1d140a683cf00510c56062844106290e7e06280430882449c2b5819309b6111c62f839f03ce1b341c38423040a080c2e386151a05108e26d8423041618541d7442388fe12042a7414d888a1104357814c879f1c0c6a4426784ce031422082610629099e18b8266873f110489384d70992317c1ea4317818a110489384db04b640e2133c0c504ce110412a8315a24e136c81c4267873e07ac07487a1073e0c541158317079e1a9424084750dea0a6407b8266879f07ac0748441018a449c0c98445089a47842be8716862f11040629127073e064c222844d0902120c18b439f879e1104062912709b20d843528441018a449c26b8481099211d436683d50fb21bd4210839e879f1104062912709b20d84352831509ae120426484750d9a431c1ea87d90dea10843a280290602278a18ac0c5062a108c6638cbf19ae07ac1e7442398be079c68e8cef079f0b1c07443158882031489384d909ae120426484750b9e1c6c18a8cc30d4a079c36687d90ec61bd41cfc7451a150c5626484db02be1a9426485cf018a010c220912709ae120423a831503ce1b3486387630dea03dc38c815903110c5635284d909921c6c22080c5224e135c240847519c21b341ea87d90dea10843a240c586ca108c68d825b04c21a941cf8315018a14a41e78ccd19ba19541e38c248cab2dec15280f714e90f3e1b28d1b04b6098412a80c50a52173c0d0819309b6) (ReplayFast.packedGroup 6 0xd9468e8d1f24221e947eb81410cba3d141c68f3700620f0419a85531e9a04dc8c88439079d063670180070076013c03c8ecd03e6083c74881bf1e8a0e3479b83d30bb106067018007012600ec027807907223d140c08ecd03e606fc2ab41818126079c75580850406024c00381e71d56013c01d8079070e3cdc1c88f4506ca1974908825d13961e947a681a91c85046e0a08f06814715cc051409381260c540fb40a384063a42049ce6b03ee07d404980a3030236c2051c1f7014607d4735839103f23a440c681b51e0d028e0fa81f71cd63d140dc811a8127065c7178e030c0a3cfc1ef81811b62024c7a289db08163cdc01e800710e608d45014093830236c47178e031e7e0f7c017808303f23a4402681b501463c1c3b78603036e3cdc1e08092836f0e340c6c3531e9d06060db811b83f23a42063c1e71d55001e1218006806b093c77b400783ee031c7178ecd006a046c748818d009a06f40dd81bf1b623c1c7a2803b04ba096c2af8e030106001c79b838d23c2117c2d6411b82363d2c7668035030218ac2278f3f1e9e167c3b986eb07223c1c0e98db083033b3401a81810ee63d140eb81d51b623c1c0a08a68830307cc1068f2f02363b340638035246606047a780cf1b62075c0e98f4503f73c1c375859e8303046c7a580c71c5e00d479f83df03022e040b882df15c1046e08d85cd1d21046e766811b019e06f46d8411b847a15dc11d80c7006a347468f80d503ee07cc01d83e90abe17241b2807300d60e041c9838d03f604cc365841f047e19b4248852903be046c1939196848b156c27a40d781ae07ca063c0c703e603046d880d78b663b3201ac52d0456108c06b82450069108e06b8db10b8e3d3c7a2865f03ae3b32122c42303e5035e11a80cf0baa00d40ca854f1e7e19942be91d924aa3cdc1368e0303ee07cc1e0803100761fdc106820f03c206bc30882451c5e19b406b86b31ded175601a85cd842207ca01ac54f1d2217346d880351e6e476411a823c806b3a442e68db1006a033411ecf45037e3b3201ac5d50b8e3a442a7823d1d9a17647014007863e093c12d831d1dee390c06c8035000d176679f832b078206ec783825d063a23840bc431d84ba096c18e8f4c8b9b06f40e28ecd0b9a3d122eacf4f0cb607da2e6c65b1e9d171e32c8f4e8a9f1bec3d985c70a9e3d1405c91e08a9f08f476681f30856162c33281bf0a9d171e11e8ecd03e636c48b685b3837a155e1078e908a9f084474844819fc2016a0ecc48103b10aee399872705761c9c2a790ed0fa621b22a7c727152a117485b8b568a77045c24381468a5b08d476645299c863d3449f8f368a2b2e0c5a08b8914ae2c9c55d44fb83921f9472441cf839e13ea206c805081913ee8e184fb1aee35aa27dc1d1129513666d18d9d078e3552264c08517b912f625e8f8b1f12189477544c59c8e39a225ed08d1dde18843178ef089670c941b044a3856208fc1238264890735e4820830888b33dc43178f6e836706cc737445788ae36dc7aa836b1eb5115e22b8db506da3d5a22bc3690e55114e34b86a9035d113e7668f450c523d2a225ce2b1c4a112c70e44279f3228521eac3d5171d108e10780d483673a540d98ed28843319c1e08e571e35076623f84450fd5073e8e181cf03b1103e2658503173110366d08cf91ad50dbe1b784cc87ef0c4c8ad40b1856e02c21ebc3d70c5a189c73e43d79cea188473b43cf846a210a1b7cfe900050d5688b8a7308c2289208ac55d0e9d00ae08a9264804f009c0158dda86a7196c37585ac8683140c1eb427784ee0bda142c5d305090c8e41c8eef1de2188c77242f3864e0a52151c5550aae3db211dc193032e006a0f1c1e300b611744f084270475078e07989dd092a139c22780f303c608ec1aa818883c703cc4ee84e7084503ce44483f703c61cc4079834113c503ce22982a300b60fdc0f1873113be03cc4eb85d309e205d44d0817f064619f48708706854711741fb41e393b2191425980f313ae13e421e81e305e605d4399817f134241cc05a89d509360d4c8a1836f138d078e0bf842081e7222407982a313b20bcc1a081e2854703cc207817f016a08ec6658175079e268422c89c7225243543c48fd30c8a278c27782a30e0e19f419143cf82ea053c4d042f3881a277c30583db13c6277417984eb0a2a232c406809d2006128c58089c705b60f3c49289a0881b277c0ba817f081a2682229c1750905103636c80b4879f278c91589dc8547173c28183ab17961fec1eb89dd07ea103428a89d5101a127492689c7054624144d042a3879e2784361874102a204841aa903900b6114c22b8441205e0a8c3774483938e116685b89a087ef05fc11d4355911245f41aa83f7056222242f9869502420bd44b1854c87ef05444ef817502de0fda191c32313c613bc21e823b056202d444489a1178e42ec4ee84750e6645f44ef9123113e1b643c783a113b221bc39185f30c0a02dc21fc53b23aa0082191c23b087e191211dc23b090608ec0f1832308b108ee11d80b513c220d44d0423b93c202d40ba815113ba0f3c11d873f097a483c02d44bd93c62784253883b102220244069003221218144078fd309d61ad434287070d9e173c2c582350cc5078e4f08427087e078a1a0c34102fe120e21f805a88eb12cc82e44598a0a1a7221fc42113c2)) (q (ReplayFast.packedGroup 6 0x5c405a42eb830605d44d14159830605fc05a413785d604dc18380350d8614140a882b10bc20562183c13702ea0b440b78035060e291422e90bd16622992183c31d026e05c44da89c885d70c7409b817505a205c417582e1060e27c2175c2eb026d0bee17a8963108a1532175c31d02e20b5c4f84137806a117409b82fb05d50cde0838333952a2eba17dc17b00b605fc54a82d085d704dc104c17b134504de09b8a23063a0b8401a845d15920a9418487d520563e641044137826e0c7443582e7006a24143e78309052e0bac168818313e2003e35088d1001d0bae3528035063a143454a8b7d2176062427482eb0802078c22e8baf0e0a0c4a175cbb917561a8c5ce4137806a0c740a282d1026e0a5c54a896708ba13045d74035863a00d40ba817105f627ba0fcc2f51e6100d618e81f9006a0bac0a28acd106a2eda175c31d05a20bec56782e121d22a5485d8bbb175a13a43518b9e806b0c74199803505a20bec535814f152a2c145d68fe1177500d60a2803483f307e4175818302fe2632175c31d05f60bac5354333863a288c567817f05f507e618e8333159e07e417d4333906a0ccc0c189ee86671a9418e82e70c3e0b4417d90e9152a2eec15c8bac863b1a9418e817113a90c763528ab506661174352831d05a22a545b443338d4a0c74168846116dd0cbe89182ed18190c76352818313a90c562798c4485f70bec0bd82d1062a11844d1431582de0bee664886d20560b446a788b31f3213a417d8a6d14ca1a8c53042fb85a222cc2748cc910da40ac7cc8d4f1b2e21a440486b50d9601fc7e7867d062a05c45688ac905f62b1218ac6cb199221b416886b510d220247e7867d116613a48158f991a9e27c402d89e505f7080405c42eb82f627ba174cff90536042c2e242d193d60b440b88aca85a31a945b58d2f14ce053c170807f106a41a483f878f17662d3443782b10e4627ac302845d1752049c174814f128a0b445cd924b0dae078c1d090f504b217fc5da80b30a0a1a841f9815f0e722052174ca6701c604241738dc708ca0a9460942d18d4a140c533855100fe1e3c4378cc917660b9c391860508ba0ccc12c86d90daa078a167cf431c0e0f0479d427185ce139211ec35113d508260fc8aca840f0cbc40642058d0a43f424f84eb20fa0bec6c741fda2fa05442f0841a83f70ea439e41f98306268a0f1c9e703c6060c5d141e393ce05c45638461174e2a5422e8ba082230444250829b08ed062e326864f031507066d583c71aad06de01d81f6835309a43718262834f19e43398268833b08fc37841918be207da0c6c1df03dd062e79d8db306d23d0a0c2c6a504ee49420b6c15102d9038611880e083032a1403f8ae8821b0b5c0864169888a14cc0b4880a826f0b9c519830882373b4c6c5836b1da1044e3528a5f171e2b0c0a782d081e73c6479183c718cd03a62498c41071d0366089802081af055430a40c7a52640e2050c6a50141024e192873e808f1e1c76740078d4a1cf2000c007018e011c0c2809300023d2c104821503e5031e0ba804681471a940f140a1828a03ca023c6a5008d01f605a8107009b05bc4d8404780023d2c0518161008e3b34104820b040a07fc7978e2f1d223aac026808701421dc43b7879d0f461f8429082eb034d011e051816f1e9e031c02380011e96035c7a28b6300fa36c40de81c903a63a440fd8e6a80fb3d34003851b00fa476479f83651e6e154c1bf8e0281af001c0e581d7037e035a063c0011e96001c32486411d9a3d140eb81bf0396031c06bcdb11d22067473540a39e9e00047a580070312028c32486411d9a031c7a240a3800e06247a780011e96078c3a08097045a3b341048093a2523cba023c3b71c06000c3b0876d0eca1e7402380011e96001c0518189018e3b341048093041608147978e2f1d2201342b882e9034d031e0eb81d5023636c2051ce03000e05840b780931d9a07dc0eb81bf1b620674748409380023d2c0ff820b040a3aac7178e91010a110a023c0011e963d3c7a286410aee011c5b1850301261bac2d088d10e820c9462d409396c619043a290010aba1ac2023cf4f00023d2c0038503008e1ddc03a82cf03ed01d63aa818b0d461d12023c6490c8e07dc0d2843301721d5201ac17f02f9000601a8e2f008e024c70181e71d56000479f823500e900063f187a70ed2020c1ef80910002444203ac007008e028c01a8e2f0126079c75587e30f4a3f5c701803b0326181403a8053018e01f428d8365070e3d1479b865d0062152418e8336818f05fc036841680eb01d4118817f19fa103c0af40a3808e024c06380351c5e36c4701804b8fc61e9c3b4882a808f3b340498193000e07cc0258db1008e3c1c0ea81bb1e8a3a440ce92550afa083408c88450a79011e049804b1b6200ec01a8e2f1c06001c12d824f1c863bdc06c8191005a03a404187590eca1de43a690b9008e049c03a404b806a38bc7668e0303e6024c02481d3037a00947838e91041a096c72180351c5e380c04180930d4a093c797800701d23bdc0c880d906721dbc0508161225100d609b8db101ae04dc6d882031d22070478380931b62080c748804b0146380c0fe82071d563cbc2dc808503ba1e943ce81a704e200d209bc093030206341018e03012606040c6800703ce3aac0428f3f007614e40278079096e) (ReplayFast.packedGroup 6 0x28a044c4390051011e04489d3008e15c405e805b040e285405081751362233484b4207808e02244e983d90ae102f605e845d0135022605e809b0562022205ec0470d6a02f450a817521be26c2026c4ff009902f62b880bd1fba016a05ec50d09fe011c093804d82061542023c0890ae202d40bf804d013605bc02382af13a5013605a817f142a022415b804d13a5022604480b502fe0c12044c20706ae28640448151013615c41548175142a0fac17289d3160602741f380bc87d70224103835702ea285450c809b0ae249745a491e906110d5e0448207013615c4050823508860c141548ec51e120bf478b82f50e5e274a182ca150112058403e8570811326c4103809b106a022405a4207840e0c144d88905101a0fac05a835702fe109c02d43eb8ae226c448287cf05c20a944668308860b15c41708207060a274c85e886d2056117402d8f9902ea2852182c1510d8604840ba82f516060a4c466843904063b52103c20713a61b0c03a80a1142a117402d8a951361013605a8357060a016c24a900900990d5e05a86a721fd0c1625f90690099081e2b880a1142a117402d82071f310a7683c90e482cb0d5c007408982fe05bc14e403380660594044867d031243fc02d80a30c2a0a9c18290150f9e24144d542b38cfa062487f805b0d0a0a7615989b0811305fc05a80a10a1a028c2f786b501120fe442942538a0a07f20b2c16f04a500ce365803302ca05fc1f54165853a00cc051841502ca273a20ad17f01690a76051829d0a1a00cc0b285ee87d7108c014429d84a600cc365842301460abc1538f088067028c050803304a60abc14e85050d3201c400782a70b260cf6368833d10910a7636582a707d5094e051919d016900ce05182a700661c0411a80a10c3e1b2c03b800103ee067c0d0825f1be2094c1b783b7060e1f7a12fc50504ba096c2684253800237c4654836e80670284365803308863d4a023c9b1053a2852019c0a3054e08d405086cb082a0afc12e825f04a6049c2218ecf1cda391477c803321721dec3ca8747008e07247a48e9324aa36ca20ac0a10d960fae2218f0883f305fc05a86ab013507c6258800e813707e433f85b305ce07e40bf80b50212028406884f9115a01fc0a790b720fe241436c878f13a23ed47e9877f140a21bc8be87230c0a026c4fd8aff1436213c34c805b0dae0e840f884150cc2003a0f8c39f22720fac2f0800f06ba138458d81f10cfa160a240c3f5080a0bea04dc6bf000e026a0fcc4e7016a07e44d78a130b66041c54a84811435139e0fc8127031107e650988ad02a2192425081f914361414273924d0c8907e62d982d703f219260b780b483f307e450d8505115a16cc683864583fa2742273ca1309ce13a402d80b913f507e632289d10e0216cc22182e103f1191650985b31a0e041a038c0f700e2057a1f3c40107ce2034872420b842e082c0f744218be213cc003432186420f0476d8f6f037e3a6a079c42101e51456352851481271a9404942778d4a09da1eac6a507a900ae352802a8c2b1a9489442c58d4a0b1214cc6a505311826352885685731a9415c46038d4a204a2a8c6a50aa1180635288548bf31a9435b45d98d4a44722bac6a50ae9175e352891889ab1a9426a45d58d4a23920c4c6a5031117363528b728b8f1a9455b45c58d4a2de22dcc6a516ed16ce35289e08ae71a944e345718d4a278a2b7c6a514a9156e3528ab88aaf1a9459f45538d4a2dfa2a7c6a5170514e63528b868a5f1a943a2452d8d4a2e4a294c6a5171d14863528b888a371a945ca45018d4a2dea272c6a514a511de3528a5c88bf1a9452c444f8d4a290a221c6a50e7d10e6352874088471a943a1441b8d4a2b0220bc6a51579103e3528aa688171a9455d43f38d4a2b0a1f4c6a514410afe35282be85ef1a9417b43df8d4a2e421eec6a517190f3e3528b84876b1a945a143a99eb20da47ae40bb817603fa1c8d2971f05068e19381a286a70c9c4224351896a308a19cc441018a1d5219bc6a507b901ce039800e866708fc853430d84ba0c3218ec399001d06662978193033101c607b91a3015208c403892150f550c1e27f91030d5a2384100860883f71a940fd42fba272003a175c3450ca60d32168c1f303de09462b285f8847b175c87241e38ba600020a2c22d12cd04de16f82f0806b10042f6900521c9003e01a800f0e6a04dc0f1831d001e051416884a1129d08e67cc880d1f9201fa09bc13702e20c740078145006a1174168833315a104de0f1831d001e051416884a1006a1174447805b05c2139c92689c9076a24744f840758242312c17d400f8d4a0c7403a818305d605d417081e3006a1b2c22e813713e2490c00787290d421cdc17b82972436053c86f8f591ece119435c893f204904de0f1892d063901d609b831d05a201d40b8822d006a2b3454a845d175501d6352831d00ea1d040c389f080eb1a9418e81e305a2128417081270ade038c03a823921ca2034408900320a208267d882a5025d01d635281e3024e15bc09b822b0a0213cc60d851f00ea07da0f1c31d04a20824183817f02f60b440a78b7d160a0fd411e80f513e2078c1d58314860f00d410480b50306117492b82d084a300d418e814505a21174104925704120c740a2803508ba0b440bd84b90d16094419b4209860e05bc10443079446)))) (q (q (q (ReplayFast.packedGroup 6 0xd3a1a5c36506950d661b285ac801f0e740074357872a003a1a6c397001d0d1e1c2800e86870e1c007433b8676003a185c425001d0c1620c800e85ff0e24007406f80de003a17ec37b001d0bae1bc800e85d30ddc00742e58b46003a15bc599001d0ace2cd800e855f0e0400742a78726003a13ac5a1001d09ce1c6800e84b30e0c00742418716003a035c06b001d01b6036800e847312ac007420586b6003a0d0c359001d061e25a800e81171b14045417d85da227a068c23b0a79025e09085348067034412c803302fa061c04b81a111ea23e41a341a1812e00cc12c90fb02f9061e12c8187040a00cc12c8449030e06842da858c834300cc0c381a104b105f60bd817c840b16dc23083de834308145784033830e00cc3608258830f00cc21c8097034200cc0c38af2834305ec0be845d04b200cc2ec81a121d22f9a0d0c25902f605f411c809784b200cc29684eb217616da019c033012e17bc15c8a95079d04be1ae8a46812f00cc04b817d025e17bc286842305721a8409b846b07ea09041b0412f8bde00cc097809702fa17648d880e3054a1e0a097c5ef057200cc23086a10b1900ce04b817d05722b9c2db85ef1f3220348018767101a400c0199243025d00ce40690030bb200cc097ccc915e100ce152825909421a644089051101a400c28288f705621a847d88131025e018c071826b0d3e06840f2806708c6003c1ac80328487090c002426d801e10bc002417b82f60012133c20f01ab0354002425381de094c00280cd03ed094e2639103233d090638784368457360c1b3836d1b01081e75a8eb306d23612077d12701de2c2a08ec1e103dd005e17682fd0b8d004e362803b0026005c125819b04ba096c3fa84e10239080e11a81eb10f507f6211831a83f30b5c54541cd9636153a0e3c4b7001d06d61ea851a836706cc4188a0e83470bdc10682b10345062e1d48dba831337346988e7a830710343488c9f104235ba0bac57b0aee0fc20b9c4fb04cd031623f80c5194905be22b831c82b310d406382610b0610e20a8c80d102220647e490510fae0a7c0be90a9224a0fa20a5c19f01490466084902c821f1b1c087410781fe08ca030c61d0b020182082c19f0326140c08180b911c2310400c8233018e054c34d84791a06113207bc4ad00ae041207ace931d9e06fc7a440ed8736003a075c505099d02f60c18004816b07dc2b080be815702ac00240b18ca610e2054c6e104d5028e76480eb03a63c0a050c47d064e457204dc09b014236240e68e548143074c0e38d6c8137366473281c91d7d01e60c582ea80e30e641a6800e80b710c4007404d9e720f0470240479d3e3c940da8e788067166c411400580e2001402d816f008e0132002c005013612640388047014600cc282816f016a0b848418fa710d221b4404905120563e64451882f03fa2732038c615000a026c35a8047014600cc282908310d221b4404902b00e2016c24c82a70da6430433e858f0b2603b400780771f32160c39084dd0fb101c602381891fc200ca002c047000a01c422e805b00f242dc7bc89aa80f3011c4cf8a95139901c6019816f016a001402380a300e227344da87350ae901c600280a3006605bc139845d00b60b847cc88190fae0c2439a8f79045a273a002c0bd0d86011c05180330a0a0cdc15886990982234405080f5023212e405880f707720014824826b0d3e01c42f9871b00f2195c05440f5808e0622076c04704b22a544d640a1817a0ac446880a0817b1a8401940a184a600ca03ac4f303ed011e0bf80b5008e0424051850d014217bc139822d2059011e0bf80b50a1a02842f780a302ea011c4cf822d1369011e01980472486026a023c17502fe02d428680a10bde028c25382a90c2a40c2019c075006602f44cf80ed024e028c023807f1f9220343cd89cd05ee052a05ec0ed014600cc02382e50d7a26d44c980bd1356028411685ee817b03b40518ff910d2202417482410c3202f2076c0b502fe01d401981730146041c02340a98a7602a421d80f519a234541808cfa817f07dc8fc81ee80fb0b5c6e14075814600cc023807500fa056416b8615017e01fc285814f0f1208ac3e18fd305a6076c22e805b0f6207ca05fc0bf00ea0ac403e80a101a200cc30a8047014617cc23a851922fa0b5c43e8159054a08b463683430c0a0e7c4d340bf80ea01f4019861508ba016c02384ef0cfa028c05080d1045a1f4203ec0330312049c0518047020e011c03a845d00b600cc0c480f7014626ac16b807d0cfa438442e407d82322d5419b82b709721b0c0588b511292478405f88c901d901d60518047013600cc03a80b502fe0acc03e89ab2052219c7e982d70ca2134c3c2870880fb026c03a80a308c201f203ac033024e062405181f9008d00ce051864900663fe417489b510d209044048075017b016c093826d08ba040c04d903f0c0101d614d810b05ca3fe443487bb04ea414424d85fa806705d40198573008e273403a845d00b605bc05a84ef24ed01d6019807502ea05bc05a8047013627346a788190fae15cc154830b04562044404880d2006127c22186b51b86442480c85cf0c5e18142c5875a80eb00cc2b982d7008d00ce02380a300ea026c16b803280eb028c0a88b0302ea0bd409080470d860ac41f08203017a081c03a8438840f0bfc76740bd85ae) (ReplayFast.packedGroup 6 0xaac5ec41178ad6010c0c9824303e607741b28005019e0324019834f01721a8c22e82310a5e0d6425e821108f2045c49341dd83e615ac0218961066e0ce40c9843708663f0405c8107069e02ac03580d4832f1bd4175849082df097411b4147883e110a08bc25d04b640ea040c0430ad6071c08b907501fa09740a340598156041a01bc34f00d6041a013c06b00a6164464040238b620772001c0231afe00dc0138da303d6060c6aa80231afe009c6d181eb1ad600dc6c380030066081c6d2862b1b3e36a402c8da70aaa438c0648d6080b3156438886e1017e0d842974027806e361c0018027006500de01b80d31b3d00de0118d7f03d2368c00180330c4618b46d2821f1b41009e312862f1b4a081c6d04003846a0204493861f00b2008c6bf803703d6368c6aa80030ed21ebc6cc836f0e06369c6d48701046a361c3708027045d02060118d7f1b5208d4040865904cd02066aa805900061dac3ab80231afe00dc0f58da31b5208d46c38da10a8a44bc6d2864704cd01660118d7f006e07ac6d18d55076e0f0c26c8d9f0ad6010c04a805a806f08d46aa80231afe065c6b581f7005e17c410d816f04c6099401b86f90f2e36743b4928701223584040805901fd086e11a928882df008c6bf823503ee170c6aa8d6b005e361c0b787970ed21d641078d6082df355401781cb0b9636846d3857d048900de6b58265006e1be46ce40cb841a366a011c0230196086c6cc40cb8486008c1038926804736940118d9f019608d401986230c4e368c6d081ed0585032e0118d9f1b4a076c6c3862b006635540f980850be248443d387690122148c0188d631b3a040c8b940239b4a032c6c381db1aaa07bc0f980850aca48443d387690122000c0118031076e36741d880951b42016c1fc40cb9b4a076c11a80cb006635840b78d55010e1e9c3b48091000600bc01883b71ad636740f683b11b4618846d042c38486076c6c3801b0c5600cc3268da8843f07fc103cd871aaa087c6d181f303ee0b0c1038d9e8587157c2bb8643042e358404182c3076236740b185948587058c002421f8586087c6b042c3881a18e42de82c305c64282161cd550586000c3b08ff50eca3f5c3c98083081a18e42ac8577059235fc0f783b103ba367428e803102c60cd2164c5590c720b248f242c3881a18e401985590b9e355430283b723ca087c6b084130eca1e4c16182c98dfa35ac01785cb1b4e1c446d442c39aaa0edc20987611fea020c1fa8d990b16301c6bf81ef076207741648d9d0b760f141cc421f842e07bc10f82c288274a1c3ac8d9d0046419a206c40d01a90b0e6cd8d9903d60b0c6bf440d8b7a18e405990a0840f18c4103803284370b0c10d8d9a840f19046d4416f9ac235fc3f18da480e30c741038071058605ba103c22b040d023e0ca82310aca06c4052808f1c9e13742e0815f035e09848864401841e0354108840103d60af2200c03b0abe495488780a4858f3a8c76482c71d750fb61f68bfc839f234437081ce87db0fb453d43f98c5200ca1f6c2c305823aa21f5c70309990f9e2c88f2684e310241ff817115be154c5ec827114f10f8610b80d487bf07c4254834e838f071c257834e87b342f42ab43d58a4e14ac2a643cf888e135c26d87dd00410ee6327857d02c50db608b836c8753373c3168dca873f12f43318032873b11f42468356873715dc0b14315862a137438e43999ff618d21a9c66b00650bbe243807a85ab15f401d9255032a44d410681df06a6034215ec2d50cca00ca14fc2b1057a04ac5128a1f181e3a22095c29f1f32204482882a500ce04aa14fc2a501c60bbc14f82b11f3220443f4849700ce0dcc3068d99006611bc39a82d70ba22b6a14fcf99102241443f4849700ce183414f846f0ba22aa2177c2ef06e600ca177c36505dd0e5e0b2830506990e561728032847b0acc11e4393899648f2007c35704a6003a1c6d0af217e00cc2a68bf50d8e068415b90e6871717c4333437380ce25bc204859110221fa482883730cc10e2601e834a870f02cc1c2c165060a0fc21c1c2b1015a077c05380d68703187c044437b80b60c721bcc05b00650dde30f84090b22058c76e436d840a124216ec23500650a6e241830908ca218a11ec1a106ad04460b283f08217128416e80330536042c088822d1af10446088803300c620cc0b8836d06ee439440682b9200617b411e43778a0a05c4121801f07ea100420380d515a6029c05584f301fe1ee4119436d8486018c05980d507ea303c872423d9ef22b72088c033047a08b4088423d806605c4116823c867702cc06a423d93fe0b7414d8127047a0c241fa84090802101c3e787d515c62b6c7e4902b0756140c1e88f990676028a1b4c44101ed00ce0b88032861705941f6400586160012182c305000901be037800480b7016c002406b80d60012039c07300090d96215800486c310a400242e3882600120c0c41d00090326064800481a7034c00240cb81960012066c0cd0009033e0678004816702cc00240af815e00120bbc1770009029e05380048183030400240c3818600120b8c1710009031626b80c481470604290409b8146026a0fcc1f908bd04461718110855b14fc25141fb855a3b3a04bc6c3012d009e0fd8442804b009401342a38a960a8a1aec23503dd0d6e1b284ba86930d941a4434f86ca)) (q (ReplayFast.packedGroup 6 0x121c02b80d480b3061c11e4037800e006c0088563003e140c105818d01aa01040818036803b0d9411a81a50be2006e00881f68017154c0b682df15bd001e1218003801200440018007007a03e44054007866e0024001800b0022047402e8007003e0762003c00900220474003801b00b2002c1a8848700390166005801f083d007600e80090036002c003835100b612440d0817b00f50076008800300ba248c00d80090016001c1a8811d091a123c028858900da007402c827d03de022c114401d8276014409a8125003a037c11f826880db02bc0b5822880bb002400d800b000e00440498533035607bc1a8805d00a648940ca806c81270024005800706a2006c008811d032a107c0498053035e06c42228491031a0c9a049c48d08fe161c02d401b8012000c00880bf1015001e00480030016004408e80070a66006c2c385850356017419b8093030604e415f40938022000c003811d00360cdc0d680090016024c12081c700f5024e00480030016001c2998011023a006c0d5805d0b0a06b42c38537092207bc036c5f701b6043a02ec011088e17dc0f7401b80120044405892300360af4036853700161b1c02e817f057d01b6279825280bb051c021404f8cd200ca00dc009057a002c2c481a100da0252003c00900060af40058011023a001c91c880b1246006c02782bf038e04fc09d805b0882076437f819880b7124417e8363012a02cc1f7404f8022000c003880b0012002c08e8059088a07bc02d8229009e022a02dc0110006248c405923900120af4005806d0fbe025411c82fd04f9016600f81ae8037002c00d827f0d8a088c0d7401b857e04fc36440078012002c008811d032a06bc00386c5243e494c06a400780220024001801b066e00cc005811d032a06bc22282bd00b20f7c02e831b000e1084192871104a619ec13c818280b307f4019401b8012000c15e85f100161f7c04a8239002204740ca805b035d000e004800b0022047405e80a900b203dc8ec87df012a11040788003032a06bc04980d90912200c0508df503be1f2400d40d988820cdc4204093882219dc338826904ca115483a82be80070bac17f8011023a4924537868d0476006c0d7809303be000c24881470ce235d438d4003a492123c193800306da0362001c299057e05cc00140f18152002400580f7012a476407840f780b2004407b819106b103de00880590012002c07b81910b4d03de13980f18022016405e857d056e108c5374059815200240058011023a007c0788441088a0d3c02c40f18022002400580a9022a03c409e8a6f0dc2492408e801f083e07bc0ef8153069e3f8c07b80d482a7002400580a9022a007c008813d017a03c453786e105660b942598438827b002400580a9022a03c4008811d003e107c0f781df06a209cc8f08441027a06bc2cb815305de121c06c89e882a700cc62e84d5004d04f6299888102c503c6008811d003e07bc0ef8351001215f410781af01aa014c13991e1004201ec078869320750456054800900160d44008811d23b21f7c04a844105660b9409e8195083e06bc349815300661bac40180270229054e0ca80110ada065c0c680a0827b02a4004800b0fbe4764008924914de18fc36d86e1039e3f8c0c6836901a902a605e8009002200f402080f903ee29bc32684230c7e02a2097c229044a077c19382f682470adc01940438cd2010a08bc0bd0885043e4b082328203002400881ef0426035207cc03d017f099c0f7406d884201b2005c5630aba0af2004c00904da002a040c2d703c5016e34d91788017004406981f70012016c002808100161c44387830503de0d1c1a1825903be108c00f81f70ac607bc046880b090a176c05f85330356340c1268316817f179420f8517035e129413c816880170044004825906860ba41a380d302e2002c2fc8183090a202c09e87b719c1002e008800906860d1c06981ef020208344054009848602f400887b503ee07bc00f85630b8602541a48009001600f402084ff02be032426f80f9017e48c41f1812f08a6080207cc0c909fe057c00f817b002207dc0f785c30ac605c4216863d0ca6043c537811704c61a6c22e80f907f9045e27a867503564852087c26b04d209dc0c285f9020339c47b181d11b7503f626f8153087d03e60d582be8103034c0fb8563017d01b60808043863600ca013cd3b19c618ac6a64011804e449c008856b008602540368027224e004407e856b0086064c4b08081046501b60c9806d046203e2008c02703ca0042077c64d211500461218027224e040c05e856b008625840c98233012a08e48bc869b04ae25a407783370672110c08b8123021e06bc00881e103f50046013912712d215ac0218095047245e412b89610206064c119806b06720cdc10281230922077400881bb03a6052c6be41dd80063bd47848ec5037a0b0474782891e2d045e2b58043012a01ac14c80ab00063b1406a81d707623c9a05cc0ab01a9016615981ae804f02f408b8193008605ec2b5896103d6009c05c83cd03da016205cc31900d6035c0834059832603540538058804f045c2f883cd079613cc0f581ed02e205ec021856b03260d3c05c845d04620d64297803301560d7c06a805301ea009c14b824f189210241ff81f915be154c8518bda804f0d64297803307ce009c20483ff03f2) (ReplayFast.packedGroup 6 0x15e00182d720260b3c5e74017836a430415083dc8017000c16e803b03de01bc01e808f0026015403b801f0182033c06b85ab0d8a091c02b8229052a022c09080f500b6002c160801706423bf202bc2dd00ad023e0158141066e004c02a807705ba007c06080cf00a606ac14086e50506023c052807b007605b2052c27b00de02f4052844303be0fb2047c5ab00de0a9c0b5402b8026015405682dd003e030401580890822023c113822903be06ac06b85ab00de1844193824b051d023e0018013015a0b7400f805500561044044807701de023c14381ab01ae16ac22282a7055e0cdc248408f8026030416e822503d60b7404784c51d89023e6fc8e6303763942015c01300ee030406782dd0226023c01581ef00af08540b4402b80aa0b7400f803b03d60044112833701e211143628247240e0a4402b802b00f60e72047c0130182014c10681ab023600ec047411380260b7400f80c1022606ac06b817303d6089c123808b07d905ce00982dd00ee033c0b6c1ef042205a608b804e8227004c02a82dd003e0304114828b048e03c2009c2dd003e07dc0f981b7022601c410a82110026077c193816905261b14087416985ba007c127810f0d8a0bca009c15705ba03040898071002607cc1088215026601cc0ac415782f60a62099c141057d01ce0b885f88027000c0f98211042a06dc0fb801f23b2157c09985ab03be01cc035802102ae004c2fc82bf05323c44785837d1be5044e16e81f7019e0184089816882d701ac15783cf092105a60f981f7019e0af40f081b7003e03040b880bd0802110c114812f04be0bdc208830d0ea249042c1416382d2031c0b14169817a05820b3c4cb0766041a0b1c00308e614020b0c00302c211cc162415f842208540ef816682b30ca474540058022001429385691f4a057a002c011000a145c7d286f50a62122c0ac40058d4200440b1831d01da122c0d08a7d0dea14440f0800503e5058e0088163019e01620b1c03b00a6058c34a82570022064c929823f021e1b0c06881e10dee00fc13681532122086404741638a2e3e942ef415f80be056692980ec82a707c41ab41518c3e26f20a6c61f0735051e30f8162827f187c918410b8c3e042a019c3d5006504f61bd8032816b187c05a413b8c3e0b4209cc2030065031630f80c480f301e401941358c3e0942092c2bb0065047630f859e82370d740194119867e00ca08ac2f90065044e3fb8032821f153401941058c3e0ae207cc5f5006503de27b803280ef01dc01940f197ea00ca06fcb0f0065036e30f861c81b3187c7ed40d787fa00ca069c61f1f35031e39a8032817f187c84540b98c3e47da057c61f16d902b62f1803281531ccc01940a18cb200ca049c6410065022e31d8032811318e401940758c2600ca038c617006501b62cb803280c3199c019405589fa00ca028c59d0065011e3278032808b1934019403f8c3e10e201bc61f0845009e0cf8044803309d420f40058a3202c2001c00301a6001401b8074800b009c001800901a6033c00c8365000a00fc0f780330b22202c106811b1b720724737403f800600240288341075a0e84063803f0a0644f406981f3004e05ec0b880c9019e00641b2803306c20b8c00283f50872022425e82150c3a15fc082825b023602b402383010eb9014600181710a06034c00f80c9019e0b8c1b285e703d6035c3a48713020e0bdc052832700c2089201bc00300121ac42798261018d009e00180d300320d940028361004e01d406981f7019e00cc2c880b10311009e16d80030012034c06480cf0032009c11081eb018e096c4934027804e000c00480d300320d941b081eb042205641cf40278006034c38a82db01920d941718748803300dc2af8171004e090c38a801f000600241b28361000a0fd41ac816300da0e6c0bd80cf019215f4112822903be07ac16d80c70682095401f825b074211740cd8047006608b40a6801905ae414c1b9815114a1011e28a843d022613bc02391b9082e227c22f4047901a05446a2840e806f009c121800306c200140fb85590772033c0588a6e804f000c0048365000a1ac43508358803b37fc7968f2b10363ca2001c2430005006616b81f915de0a9408c400b904e3baa001c00b0b7e000c00c803f0072082c06a40198a06002c1e883ab0b7e0064001801d004e16f401b90a1003e0c7403580fe806f140c00583d1075616fc001801d004e17ac27985bd003e05c401b841f008e014410b90a100aa016c1c185f880b738cc7b18e091eba17f47ac4055803a02f401384f3087101460bd8051214201c2028c0c10442014c03d40478006007405e802709e617ac00585bf0a060f441d58037042a07bc12d839b08720eea01bc0e3017a14bc2de803302f6428413885911ef5002e00c80bd0006007401385eb0b7a00cc00f83cb002207bc01b91fb042a085c10880d50a1e00f41af805500d601441a782cb06b2250c1ff8409001606ca00cccd9006e0062013c01b07a5000e02d80030716009c01b8cd8804f016c0198323004e07ac04592670171009e05e805b00660c8c2f5802700860c54281800707a2135c1d5808b01560354035805100a60d640b191910dda011c1ff840917b6154c16b85e88117007c07f800280db107c2bc85a68007000c2df405da4ce03fa02dc0bd000e21340d2843880af))) (q (q (ReplayFast.packedGroup 6 0x7c0058033002a001c00985b908be105c278809f07ba1174006854f0692019c21e832d1b1a08bc3d4832f21be05f440386bb074a0e8c30740138006001c00a82dd003e00cc00580bd02f605c416b801308ba00341a4807903e600ac0ed90ee8027000c00a82d7000e02f40bd8171222e3b0c001800702f605c405e9117002a1aac5764007802a1c0416e800b017a05ec0b8800705ae005c00e84a100fa173c0fb8011002604f42218344803b13ac00e800306aa053c16f810d08d2119c379829710be040c27f8cb110c9005e00182d705ba007c019817108ba00341a4849d00f220ec03e81f3101a076c7e487c1002e00840a782df05a50086001807905ba28945148403056a0a7c04d80a10131005e0018021004e05e2003c003002a13ac16e801f0066002c0bd8171000e11740068349093a20ec406880f10223f247da87e920a2005c89185c70816100c033832d163636341ba81d506e1005e85d83e8800f05ec0b8800707d2118423b4007817a05840018015017a05c416284eb00160b7420d90af06f2035404e80b30ab60f943028007002604f200ac00300160b7400f80bd02f605c400b801502c60fa42e383f309d2046407c841b0022004c857813c802b000c00b82dd003e00cc00580bd02f605c401e811901f20054183801109d20e3c0098513027a2034408900320a242ec00e866105c23ec201ec003002e002c0bd8171007a01140238adb15ea13a44594047800601fc2308fc913522f52022ca3108c22a4201ec00302e21174189800d093a144c4068fc9014600842358a30804301fc095400d85ba0de4010800d01a9005e001800b05ba007c05e817b02e2005c01e8aef151628240a782df021201fc22e878b17c64144152849b0cc2421c0988021072a075c0e48011020239ba01ec00300160b7400f80bd02f605c403b811901f2097c0f9911700220b84009813d124e0a9403380ca802f000c2dc84170a52027c08c80168073027c1ee402b800601e40008ad71456009e03381c080430e5409e401d916628ba00ac003018e0c1c189846b11662b62009c00b05ba004c1bc8123003e035408780a7015603fc01380210492038423e848d0699004e00582dd02e2007c0098045008e035405380ab01fe009c010917d00e60bdc0c5401385ba007c019817b02e2002c3dc81f303ee077c2d580710af615f42bc801301920ebc1148337025e0bdc248830d11c20d6a009c2dd03e6007c06f80d501560054118924708850036008820b000d002e067800b001a004c16e82b10056022c00e402b8182002c16e801f019e0034009802b05620cdc36182bd0072149c29881ab08f6162411281d9091a07ac657403985ba0304005801f019e0034009802b057a00e408d9267007647bc05683328073002c16e801f001a07ac2e182ad01ad00ae36182dd003e0114049806d0dd607dc0f981b705aa077c04b810f034608a2009c2dd003e004c036839500a200ac03080ad05620b7408a823f035e2524156807b03d6499a015c2b105ba022400ec1f3036e057a009c2dd009e0c3c03a8071047d003616e801f019e002c060800d0066007408d81f301ee02b4009807101e2022401c819c803b000c005800d05ba007c06780c103c201cc0b8845d05ee3cc47ae8e331c1200748ec806d24aa3d6411f8229250e0f047b380890ed63d943ab83ea803b000c1a984c700b50036005801d0dd61b740a082dd019e0304015800d03ee0af403880d10073096c920816e801b022c0f5800705ba023c02992530a66016403d800d007209340d4402b85ba07cc0458012803b002c06080cf0056022c00980cf0182002c01580ad0116011416e85cf03d6077c047820d00060b7400f808f00ae01cc00380a9007a19f411f86a700b2192c383885910be400c81587ff00be00741f882d707b247740e685b8811f08a402ac17105ed00f606e89490042014c491402b8182002c01582dd036e015c01e809300da0e5437486db24aa0cdc0688229088a015417b403d85ba007c067800b03e601cc0f081f700220af409c80710422007411f86810e0600f202bc171024900f67b081c31d3100ae16e801f019e002c060802b03e606dc0ef8073007a024c03683950dd21b6c92a833701a208a422281a300ab05dc177403d85ba07cc0fb82bd027208440ac402b819e0114045800702e201cc17b8f0d1be63c2c40d8f0e8027001c16e801f01ee046c11292670076494c02f83cf23de0cdc02c814305dd002e06080cf002601dc0058157026600f408b8f251bfa00ac78f403d80060b74008800723b207bc108892280570b7440d8f27011249546e091350449002e05e80030056050414b801300aa01dc2e782dd003e05c400582c5036a13c400b8fc7051a105c1f4840b071a040c4b481a72395005e20d816107b9002e00181710056050414b801300ee033c00584c7071e0b840018443002e015c5048af5152a2fa200bc003252a0fdc504400b800600ac0a0860902e2004c03b844300160a5c02a82dd003e0304067810312d213fc920818d020e472c03580f1012a184402788e101d20b6c2c5867d0149002e047802b02820a5c00980770b9e030406782dd007600f40378039001601c411482db05ea09dc134867d194e308422180e9009e162c00b80a5867a000c02b8a0917aa2a4457a840305e1) (ReplayFast.packedGroup 6 0xe401b8021006a0b9c428886d0e46181404d808b01660e140228136806b008408081168043008401c805500f63e644089051101a400c25082e10411008601c80370042015403d810b00fa3e64406900301f201cc071924705c200d48ad81550e46013c03b860505621a8439c80fc80ab00dc0808020807300dc02a807b02f6040401c40558892045c02d40378102015416b817b006e05c405e80750f3620643eb80e0806f02040b88036810305ec02a82d71d86015408c80bd011d016e0bd803680ab02f403884eb017a01c40b890bb00f1010e38084430086016c02a82d71e110156040805b00aa05c4576817b01de03da040c05b00aa0aa404f817102f628aa02dc08100ab40dc0b884f100a6015465c880f1fa6010c04a8701018e1c1c33e85d709fe040c065405582e2037c20d40438e02015402d84f1012e010c224868507ba05c485d85d680871c0402d844300aa010c04c809702e23f1c2eb409989e20a5c8bc84ff020608e402f808119720294408404387ba14e402988e10012090c021409789e20254383885910be40ac04b80532326455c65c849322f214e204bcfc9012e0ed40b89125082d025e158808182e2005202ac03305ae0204063885910c2400c3eb809705c20154798409780660a5c15880bf1e920b8439180a106050106020812c8127056c0ae80d8811b0c1417d405b84ba090c05a40598ac2024a00cc1f303ee00443c08c6f0032043c7068f71012e3dcc10b82cd00b238dc3c683db00af020c02b882a803307dc0088c6f0f0207cc00c8e170132025c7098e190abe016409d830480b315dc2e480da803307dc008879918de1e040f9801f078e033c3c6801903ae3e2200ccd4b0abe06f4750857d021a443c09981e1030e00640a5915c808700bc06a8e111b923b940218059039239e202ccdc903d63adc04284c90ec23fd40de92111d3e08747c04043805e03540f98217026900be0678043019a00bc0fb825d00220e4428f8c6f007d010e06680cf1c2200bc0608e3b00863dec0558f6b00624a1c3b2879300b207ac8088e7880b307bc1278c488087162c003804303de16f412d825d23620452017cee51c2200bc0fb81351efe004404c8f6b1ef60df42af813a805f007c01780c11c7500be7928fbd1c22020c772801103d615947b58eb7250e1d847fa92111f0231240ea80a704ae3dec13787c6800f001c0e5801a800f006c05081eb000e00bc73b8211037e3932017c0cf005d015e024890a805f006c0f581e9005e084458b402f8142075c6b8401b83d607a4003801b1cb6002472c802f1ad20dac182808d0192002472c8d6906d609b4731800f1cc237746308c631c3e20ac3b28fd70a8e38fc02b815d2391015e731870f016100be0f4801b03d6001c0678e5a8037006c0f480071bce07440678d528037006c017808303d607a42c581d11016083c6af402f83d2001c00d80830372033c713820f1d09006e2a58c1e801f1c4405a400780b6001c00781e90b8607ac00d813d1bca39642a590e30182389200dc00f03d607a402d805707ea006c72f81d11b25006e0f483e0801f016c0038059001e006c76c400f83ce07fc02b805907ea162c70a81130a96438c71e80c303a2048a003c58b06560fd41b3831d019a001c02c805b0a920d9c1bf8dea800f0d9c2a4805b00ae07a41bf8ded00b607ac0f4854906ce00bc19583f50b16003c003402f9bde398c0178310800f07a41b3832b07ea162c10b8141027e02e4003414180b637bc2fe8e2c827f05940a98032801f04fc0078153030e00aa09fc1a102ca001a09ec1210ac6024a057c563015e029c17d400782a2001a09dc14d000d04e646b80068103020400341358646001a099c147000d000e0038003027d04c61bb8006825f0dcc003410b8216001a096c003069504ae0018388824b000c1a441238752001a007c003001d04860018252816b001c00180b4823f1204003411d800604ec003411b8702001a062c003018a001a01ac035000d04660a28006822f000c2354115800e000c09a411387ae001a087c459000d043608e8006820f0a1400341058b4a001a080c105000d03e6001831281ef000c88b40f58db2001a078c82d000d03be2ff800681d3047c00340e18b5e001a06dc0db000d037e64e800681b3001c00180d881bb17b400340d38006034c003408d8006023205fc007000602fa06bca77000d02e60038003017103460018b0a815f02bc00340cb80062192063caff000d02b68ed80068157000c8ec40a98986001a053c00700064812052ca37000d028e3038006814318a4003409d845a001a04dc60b000d02663178006812f189400340958ba6001a049c0030ea6001a047c00314e1022e0018bc28113000c2e6407d80062aa203dc00302f101e600185c680ef000c56c407580062b5a039c00311d501c600185b880db18c400340638c56001a030c3fb000d017e202800680b718cc00340598c5a001a02bc627000d014e203800680a3000c5df404f80062b4a023c591000d01162048006807f000c280403d8006139201cc00314e900de0018a24806700fc003402b806e001a013c637000d00860018ada803b000c27285c7106a171200ac015082d005e15190e2802b000c01c85b8802705ec22f400d817a105a005c0e3025a018c06a400780060b740b8817b017a)) (q (ReplayFast.packedGroup 6 0x18a001c03d007e013a000c01f000a05c40bd8001144e004c05e8a2a800300041fa800502e205ec0018a2f001628ac020866e800702f40018171000a05ec515802f0026289c000800923c628a48ab88110fd22034801849500821b2c00f91770e4611b435c86bb0c0a028c00680e3248e137c046804700bd00360179157101e3ed424a8041000a05ec0b888bb1172335422880450a4a3ff401c4005803a000c05e817b048600f40a7890500aa0034002883714f20a5c000830501a20fd4004804714fe009c0218051006e3792006c14f00ae017443684711b2e0132005c1810001001601d89050f9e003a001c0bd001a0014001800a801b002c0b88005001a0424891878b20a20182005c00b02f60082005c17b02e200ac0208005146a42aa002c0bd048600f40b8800b0b9e001c00c80050b16009c41b883d20560054006805300590016005801100120324067801703de04742de80c50aca006c0028c271baa37946a98de30126021c18f80250092063c0118dd90f4a3f5c3af874d0bba0394034400580220324067800b0012005c08e85bd003607bc0628565005238b46238e251abe388c2218093006207140428187012238843b280051fae1b8c22585dc8053002c00880090192033c00b811d010600a43b08ff5004600cc7534029810620ac04880311b19006e7528e291bd236440258ee8802f170c0f5801b01a601647148de9002e3972008c00b000e006477284430022170c00d80d31db900463658cd319a207bc00885651dae024c1638e4104ae00a4771400b8066002a00cc02f006a00b2005c0190015000e097800280cb0a6c0014063853a000a030c6610005017e2a1800a80bb002c074800280b731b4001405781ba000a02ad07f000500a6014868e80a7035c00140518dae002a027d02d000501367e58002808b0cc40054043865a002a020c4e9001500fe1528002807b0274001403b85be000a01cc0290d1100de1de800a806b0184005402f80a6002a016c02917b500ae0148a30804300a4545401f85c2000a007c309000500360148aee800f0c14000c2430002003400381f703de170c069802a800f0004006800f0166002c0fb854100be07bc00380d5024200847398e0f002e38e2007c00b0006017c0fb800f013a3b92006c01f01660354185806b00de059a000c01100020e4c01a80bd00020e4c1af92411a36007c284800d01d600ec19d400d8016000c02f802d065a0274005802900be3b946f38443001a310c2b280b902622f8a016c0331ed500ae005800300be02740238edc804305d409940018006002c05e8021005a057400f825b005e01b40318001060203cc01b83c100563c7201bc02b1bf50006005815d017a0004015804c805f002c05e8021005a017c0ae801f006e37941e1802f1db100de00580bd004200b402f815d003e0efc1e08deb005f00ac08f8111076602ea016c00300160b3c12d802d060203ea016cf0100150086005800300423b94167830104b63c92010c02103d602f40ae815b003e142401680330e1e00bc27183b30166017406a402f88fe31ea016c15d017a008400f802b8aca029c388802b0b52095430d84a4804300b4001800b00420c0412d80f280430084000402d801a379a014c0bd00521c0408d402985ae000a010c00b1c020f1c7994015820a002a006c00b201e3b7a001c17b017a002c001800d08be13a400990bb0a0e15bc1f490f3089d004e00584e9074602b2006c00b00a6004a001c00b0006014c05e80610aa605c420b805f05da448c3c7886f0e4618141c34003801605c400180150baa003425091bf101a03c42ad8243016602dc18280d5061601ac07f8392802b0054080800b003a000c05e854f087a13b417680f502fa448c2a983a10f1e0c1417d886f16890076239800a802b002c00a84e92176005405e8033005e05c4016800307e6007401b40158016000c05e8171005a061c019802f0a5202540108553060a0e5c0578f7e8007002c05e81710006005405e817100521174016c00b008606d2014c0030202002c0b880bd002b102c239854e8007002c05e8449065a000c06780c1005e04ac71a80331e66382c0418701007a00b43e54003817a000c08d8029007a00ac0719247002a1a84865401580160cb42248541024a019c6d5400380160cb40b880bd024e00e4301800900060f6c00a80331c6e36fc02b8e0c802b002c0b880bd007a038c923803f0b9e432c33e845b0d42005201fc00b0e0200f416c87c50eda05c409380bd01c6491c0a480e70072000c1ed80090c060cb4276843d007e0e9c3e58dd7104a356201fc00b0fda1e7a01cc00b065a112405e80391b7a3dac7058065006600ac380803d01c604a49208f190f961bac37180851ed2160c003822a807b002c1968171017a2d9c66a87f9120a105a01cc011024a01042ae85630ace49040fa81f70b0607fc0198138806f00842ad403581660c2a010c00b09e202540c383a3020e03c42c587ef10b20f24383832b0cfa322c076401d8016061c1828397015e02a2005c037004200fc0b88079017a01c40bd803d0212128412182ed003a42ec07a82f1108e03e404483f520ae02cc005402182e200d401080bd00e900d60108035017a05ec047403582120084173807f120a03d43c7877f10de1c8c30280bd00a202cc33083848043) (ReplayFast.packedGroup 1 0xbd02e200140008109000500160008005003e00f401f800915be001c03380648013000401f803d003e026c02d4005803e0004017803d007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29912 : (runProg 6 (evenMask 217) (s29912,get4 s29912 0) p29912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1179 87),(R Z4884 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2057,Z5984,Z2057,Z2057⟩,⟨Z2785,(R (R Z7003 u70 70) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z194,(R Z3984 u8 8),Z194,Z194⟩,⟨Z1394,Z5043,Z1394,Z1394⟩,⟨(R u107 Z2233 107),Z6360,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2949,(R Z7503 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z503 78),Z4248,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1636,(R Z5464 u22 22),Z1636,Z1636⟩,⟨(R u109 Z2363 109),Z6554,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z7734 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4716,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1873,Z5770,Z1873,Z1873⟩,⟨(R u113 Z2613 113),Z6811,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3434,(R Z7841 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1195 87),Z4927,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2086,(R Z6044 u70 70),Z2086,Z2086⟩,⟨Z2841,Z7083,Z2841,Z2841⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4029 u8 8),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u20 Z1422 20),(R Z5218 u22 22),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u43 Z2249 43),Z6412,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2985 90),(R Z7563 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4496,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5484 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6592 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7754,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4774 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1890,Z5796,Z1890,Z1890⟩,⟨Z2668,Z6843,Z2668,Z2668⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,(R Z4964 u22 22),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6112,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,Z7232,Z2871,Z2871⟩⟩,⟨⟨(R u80 Z384 80),Z4084,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1467 29),Z5274,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2308 45),Z6452,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),Z7644,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 Z608 80),Z4596,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1771,Z5666,Z1771,Z1771⟩,⟨(R u113 Z2520 113),Z6680,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3314 u127 127),(R Z7784 u94 94),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4809 u8 8) u22 22),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1956,Z5819,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R u90 Z1353 90),Z5021,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,Z6302,Z2206,Z2206⟩,⟨Z2887,Z7432,Z2887,Z2887⟩⟩,⟨⟨Z455,Z4206,Z455,Z455⟩,⟨(R u63 (R u29 Z1576 29) 63),Z5294,(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u109 Z2327 109),(R Z6490 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3089,Z7675,Z3089,Z3089⟩⟩,⟨⟨Z724,Z4652,Z724,Z724⟩,⟨(R u107 Z1830 107),Z5703,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z6738,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,Z7810,Z3372,Z3372⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4865 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2017 u47 47),Z5854,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2762,(R (R Z6958 u64 64) u70 70),Z2762,Z2762⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1183 87),(R Z4889 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2066,Z5992,Z2066,Z2066⟩,⟨(R u63 Z2792 63),(R (R Z7015 u64 64) u70 70),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4010 u8 8),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1404,Z5048,Z1404,Z1404⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u26 26),(R Z7511 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4338 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5470 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6564,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7740 u64 64) u94 94),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z828 80),(R Z4739 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1877,Z5777,Z1877,Z1877⟩,⟨Z2626,(R Z6820 u94 94),Z2626,Z2626⟩,⟨Z3462,(R Z7845 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1199 87),Z4931,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2090,(R Z6058 u70 70),Z2090,Z2090⟩,⟨Z2847,Z7113,Z2847,Z2847⟩⟩,⟨⟨Z330,(R Z4035 u8 8),Z330,Z330⟩,⟨Z1432,Z5250,Z1432,Z1432⟩,⟨(R u107 Z2269 107),Z6420,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R Z7587 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z579,Z4556,Z579,Z579⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5489 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3302,(R Z7769 u94 94),Z3302,Z3302⟩⟩,⟨⟨(R u87 Z979 87),(R Z4778 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1913,Z5802,Z1913,Z1913⟩,⟨(R Z2677 u84 84),(R Z6847 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1290 90),Z4996,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2155,Z6130,Z2155,Z2155⟩,⟨Z2875,Z7401,Z2875,Z2875⟩⟩,⟨⟨(R u80 Z388 80),Z4098,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1474 29),Z5279,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6460 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u127 127),(R Z7654 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z618,Z4608,Z618,Z618⟩,⟨Z1778,Z5670,Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R Z6698 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R (R Z7790 u64 64) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4840 u8 8),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1964,Z5825,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z6873 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3602⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3883,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5025,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2217 43),(R Z6316 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2891,(R Z7452 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4220,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u29 Z1584 29),Z5301,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2331 45),Z6504,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3095,Z7679,Z3095,Z3095⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4668,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1850,Z5755,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6781,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3378,Z7818,Z3378,Z3378⟩⟩,⟨⟨Z1125,(R Z4870 u8 8),Z1125,Z1125⟩,⟨Z2032,Z5860,Z2032,Z2032⟩,⟨Z2771,(R Z6977 u70 70),Z2771,Z2771⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1187 87),(R Z4894 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,Z6002,Z2078,Z2078⟩,⟨Z2816,(R (R Z7026 u64 64) u70 70),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4015 u8 8),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1410,Z5054,Z1410,Z1410⟩,⟨(R u107 Z2241 107),Z6394,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R Z7535 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u43 Z531 43),(R Z4348 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u80 Z1661 80),(R Z5475 u22 22),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6574 u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3195,Z7744,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4744 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1882,Z5783,Z1882,Z1882⟩,⟨(R u20 Z2647 20),Z6824,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3488,(R Z7851 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1229 87),Z4935,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2094,(R (R Z6068 u70 70) u94 94),Z2094,Z2094⟩,⟨Z2856,(R (R Z7144 u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z335,(R Z4040 u8 8),Z335,Z335⟩,⟨(R u90 Z1443 90),Z5255,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2273 107),Z6432,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,Z7612,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4568,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1748,(R Z5497 u22 22),Z1748,Z1748⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3306,(R (R Z7775 u64 64) u94 94),Z3306,Z3306⟩⟩,⟨⟨(R Z986 u84 84),(R Z4782 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 Z1930 109),Z5807,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z6852 u94 94),Z2681,Z2681⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1336 90),Z5000,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2178,Z6152,Z2178,Z2178⟩,⟨Z2879,(R Z7410 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z398,Z4106,Z398,Z398⟩,⟨(R (R u29 Z1489 29) u61 61),Z5283,(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u109 Z2319 109),Z6470,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3074 u64 64),Z7660,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4625,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1782,Z5681,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z6712 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,(R (R Z7795 u64 64) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4846 u8 8),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1991 u70 70),Z5830,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2745,(R Z6880 u64 64),Z2745,Z2745⟩,Z3615⟩⟩,⟨⟨⟨Z182,(R Z3895 u8 8),Z182,Z182⟩,⟨Z1371,Z5031,Z1371,Z1371⟩,⟨(R u43 Z2224 43),Z6330,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),(R Z7467 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨(R u87 Z1603 87),Z5307,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2337 45),(R Z6534 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3100,(R Z7686 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4688,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1859,Z5759,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6790,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R Z7829 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z1143 u94 94),(R Z4874 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2047,Z5869,Z2047,Z2047⟩,⟨Z2776,(R (R Z6992 u70 70) u94 94),Z2776,Z2776⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1191 87),(R Z4899 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,Z6010,Z2082,Z2082⟩,⟨(R u87 Z2823 87),(R (R Z7035 u64 64) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4023 u8 8),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u20 Z1418 20),(R Z5214 u22 22),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u43 Z2245 43),Z6404,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2979 90),Z7544,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4360 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u80 Z1671 80),(R Z5479 u22 22),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u80 Z2481 80),(R Z6582 u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3208 u94 94),Z7748,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4748 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z5790,Z1886,Z1886⟩,⟨Z2660,(R Z6839 u94 94),Z2660,Z2660⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1237 87),(R Z4959 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2100,(R Z6078 u70 70),Z2100,Z2100⟩,⟨Z2867,Z7158,Z2867,Z2867⟩⟩,⟨⟨(R u87 Z343 87),Z4053,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1451 90),Z5270,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2278 107),Z6442,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7626 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u80 Z597 80),Z4580,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1756,(R Z5503 u22 22),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3310,(R Z7779 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4805 u8 8) u22 22),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1949,Z5812,Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z6858,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1343 90),Z5016,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,(R Z6198 u94 94),Z2202,Z2202⟩,⟨Z2883,Z7427,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),(R Z4193 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5289,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2323 109),Z6480,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,Z7669,Z3080,Z3080⟩⟩,⟨⟨(R u109 Z659 109),Z4632,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1818 107),Z5698,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z6724 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3331,(R Z7802 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4861 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1995 u70 70),Z5844,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2757 u22 22),(R Z6905 u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3975 u8 8),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1388,Z5037,Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z6350,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R Z7478 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4239,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1625,(R Z5448 u22 22),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6544,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3104,(R (R Z7704 u64 64) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u80 Z812 80),Z4704,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1866,Z5765,Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩,⟨⟨(R u87 Z1175 87),(R Z4879 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2051,Z5972,Z2051,Z2051⟩,⟨Z2781,(R Z6997 u70 70),Z2781,Z2781⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1180 87),(R Z4885 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2060,Z5986,Z2060,Z2060⟩,⟨Z2786,(R (R Z7005 u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3992 u8 8) u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,Z5044,Z1395,Z1395⟩,⟨(R u107 Z2234 107),Z6364,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2952,Z7504,Z2952,Z2952⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4330 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1647 u64 64),(R Z5467 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6556,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R Z7735 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4724,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1874,Z5774,Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3437,(R Z7842 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R u87 Z1196 87),Z4928,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2087,(R Z6050 u70 70),Z2087,Z2087⟩,⟨Z2843,Z7095,Z2843,Z2843⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4030 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1423,(R Z5219 u22 22),Z1423,Z1423⟩,⟨(R u43 Z2250 43),(R Z6414 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,Z7572,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z558 107),Z4504,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5485 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6594 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7755,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4775 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 Z1892 45),Z5797,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z6844,Z2671,Z2671⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1278 u26 26),Z4992,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6116,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7261 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z385,Z4088,Z385,Z385⟩,⟨(R u29 Z1468 29),Z5275,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2310 45),Z6454,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3035 107),Z7647,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 Z609 80),Z4600,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1772,Z5667,Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z6682,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u127 127),(R (R Z7786 u64 64) u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4810 u8 8) u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1959,Z5821,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z6870,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R (R u90 Z1354 90) u94 94),Z5022,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2212 43),Z6304,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2888,(R Z7433 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z459,Z4208,Z459,Z459⟩,⟨Z1578,Z5296,Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R Z6492 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3091,Z7676,Z3091,Z3091⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4656,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1833,Z5705,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6754,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,(R Z7811 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1078,(R Z4866 u8 8),Z1078,Z1078⟩,⟨(R Z2018 u47 47),Z5855,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2764,(R Z6959 u70 70),Z2764,Z2764⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1184 87),(R Z4890 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2072 u8 8),(R Z5994 u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u63 Z2795 63),(R Z7016 u70 70),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4011 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,Z5049,Z1407,Z1407⟩,⟨(R u107 Z2238 107),Z6384,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u26 26),Z7523,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4340 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5471 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7741,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4741 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,Z5779,Z1878,Z1878⟩,⟨Z2628,Z6821,Z2628,Z2628⟩,⟨Z3463,(R Z7847 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨Z2091,(R Z6062 u70 70),Z2091,Z2091⟩,⟨Z2850,Z7116,Z2850,Z2850⟩⟩,⟨⟨(R u87 Z332 87),(R Z4036 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u20 Z1433 20),Z5252,(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u107 Z2270 107),Z6422,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2990 90),(R Z7601 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z586 u16 16),Z4560,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1731,(R Z5494 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3303,(R Z7770 u94 94),Z3303,Z3303⟩⟩,⟨⟨(R u87 Z980 87),(R Z4779 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1918 109),Z5803,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u84 84),(R Z6849 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1296,Z4997,Z1296,Z1296⟩,⟨Z2175,Z6132,Z2175,Z2175⟩,⟨Z2876,Z7403,Z2876,Z2876⟩⟩,⟨⟨Z389,Z4100,Z389,Z389⟩,⟨(R u29 Z1477 29),Z5280,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6464,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,(R Z7655 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z631 45),Z4612,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1779,Z5672,Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z6700 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3319,(R Z7791 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4843 u8 8),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1975,Z5826,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6875,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3603⟩⟩,⟨⟨⟨Z174,Z3884,Z174,Z174⟩,⟨(R (R u90 Z1359 90) u94 94),Z5026,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2218 43),Z6320,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2892,(R Z7457 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R Z483 u26 26),Z4222,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u29 Z1585 29) 63),Z5303,(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R u45 Z2332 45),Z6506,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3096,(R Z7681 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u80 Z756 80),Z4676,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1853,Z5756,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6783,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3380,(R Z7822 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1128,(R Z4871 u8 8),Z1128,Z1128⟩,⟨Z2043,Z5863,Z2043,Z2043⟩,⟨Z2773,(R Z6978 u70 70),Z2773,Z2773⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1188 87),(R Z4895 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,Z6005,Z2079,Z2079⟩,⟨(R u87 Z2817 87),(R (R Z7030 u64 64) u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4016 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1411,(R Z5210 u22 22),Z1411,Z1411⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨Z2975,(R (R Z7538 u64 64) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z542 107),(R Z4350 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u80 Z1668 80),(R Z5476 u22 22),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6576 u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3205,Z7745,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,Z5784,Z1883,Z1883⟩,⟨(R u20 Z2648 20),Z6826,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1230 87),(R Z4954 u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2096,(R Z6070 u70 70),Z2096,Z2096⟩,⟨Z2859,(R Z7151 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z336 87),(R Z4042 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1445,Z5256,Z1445,Z1445⟩,⟨(R u107 Z2274 107),Z6434,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3002 43),Z7613,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4572,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1753,(R Z5499 u22 22),Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6634,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3307,(R Z7776 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4801 u8 8) u22 22),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 Z1931 109),Z5808,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1337 90),Z5013,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2196,Z6176,Z2196,Z2196⟩,⟨Z2880,Z7424,Z2880,Z2880⟩⟩,⟨⟨(R u80 Z399 80),Z4108,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R u29 Z1490 29) u61 61),Z5285,(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6472,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),Z7662,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4626,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u43 Z1789 43),Z5685,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R Z6719 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3324,(R (R Z7796 u64 64) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4847 u8 8),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1992 u70 70),Z5832,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2748,(R Z6883 u64 64),Z2748,Z2748⟩,Z3616⟩⟩,⟨⟨⟨Z185,Z3898,Z185,Z185⟩,⟨Z1383,Z5033,Z1383,Z1383⟩,⟨(R (R u43 Z2225 43) u47 47),Z6332,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4236,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1606 87),Z5308,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),(R Z6536 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3101,(R Z7687 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4694,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1862,Z5761,Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z6792 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,(R Z7831 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z4876 u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2048,(R Z5954 u70 70),Z2048,Z2048⟩,⟨Z2778,(R Z6993 u70 70),Z2778,Z2778⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1192 87),(R Z4901 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R u87 Z2832 87),(R (R Z7036 u64 64) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z4024 u8 8),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1419,(R Z5215 u22 22),Z1419,Z1419⟩,⟨(R u43 Z2246 43),Z6406,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2982 90),(R Z7551 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4364 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1673 u94 94),(R Z5481 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2482,(R Z6584 u94 94),Z2482,Z2482⟩,⟨(R Z3209 u94 94),Z7750,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z883,(R Z4749 u8 8),Z883,Z883⟩,⟨Z1887,Z5791,Z1887,Z1887⟩,⟨Z2662,Z6840,Z2662,Z2662⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,(R Z4960 u22 22),Z1242,Z1242⟩,⟨Z2101,(R Z6082 u70 70),Z2101,Z2101⟩,⟨Z2868,(R Z7162 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z345 87),Z4055,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1452 90),Z5271,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2294,Z6444,Z2294,Z2294⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7637,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨Z1768,(R Z5506 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z6672 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3311 u127 127),(R (R Z7781 u64 64) u94 94),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4806 u8 8) u22 22),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1950,Z5814,Z1950,Z1950⟩,⟨(R u49 Z2700 49),(R Z6862 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1347 90),Z5017,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,Z6216,Z2203,Z2203⟩,⟨Z2884,Z7428,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z434 65),(R Z4194 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,Z5290,Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6484,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3083,(R Z7672 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4636,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u107 Z1819 107),Z5699,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6725 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,Z7803,Z3337,Z3337⟩⟩,⟨⟨Z1042,(R Z4862 u8 8),Z1042,Z1042⟩,⟨Z1996,Z5845,Z1996,Z1996⟩,⟨(R Z2758 u22 22),(R Z6910 u70 70),(R Z2758 u22 22),(R Z2758 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z3976 u8 8),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1391,Z5038,Z1391,Z1391⟩,⟨(R u107 Z2229 107),Z6352,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z7482 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z499 90),Z4240,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1626,(R Z5449 u22 22),Z1626,Z1626⟩,⟨(R u109 Z2360 109),Z6546,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3137 109),(R Z7711 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4712,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1867,Z5766,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3417,(R Z7836 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u87 Z1176 87),(R Z4880 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2052,Z5976,Z2052,Z2052⟩,⟨Z2782,(R Z6998 u70 70),Z2782,Z2782⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1181 87),(R Z4886 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2061,Z5988,Z2061,Z2061⟩,⟨Z2787,(R (R Z7006 u70 70) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z200 1),(R Z4003 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1397,Z5045,Z1397,Z1397⟩,⟨(R u107 Z2235 107),(R Z6366 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,Z7506,Z2958,Z2958⟩⟩,⟨⟨(R u90 Z505 90),(R Z4332 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5468 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6558,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3177,(R Z7736 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4734 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1875,Z5775,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3439,Z7843,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1197 87),Z4929,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2088,(R Z6054 u70 70),Z2088,Z2088⟩,⟨Z2844,Z7111,Z2844,Z2844⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4031 u8 8),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u20 Z1430 20),(R Z5220 u22 22),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2251 43),(R Z6416 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2987 90),Z7573,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z559,Z4508,Z559,Z559⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5486 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7758 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z936,(R Z4776 u8 8),Z936,Z936⟩,⟨(R u45 Z1898 45),Z5798,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,Z6845,Z2675,Z2675⟩,Z3521⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3848,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1283 90),Z4993,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6118,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R (R Z7264 u64 64) u94 94),Z2873,Z2873⟩⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,⟨(R u29 Z1469 29),Z5277,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6456,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u107 Z3041 107),(R Z7651 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z610 80),Z4602,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1774,Z5668,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z6684,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3316,(R Z7787 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4811 u8 8) u22 22),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1961,Z5823,Z1961,Z1961⟩,⟨(R u113 Z2718 113),Z6871,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3598⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,⟨(R (R u90 Z1355 90) u94 94),Z5023,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2213 43),Z6308,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2889,(R Z7444 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z463,Z4214,Z463,Z463⟩,⟨(R u63 Z1579 63),Z5298,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2329,Z6494,Z2329,Z2329⟩,⟨Z3092,(R Z7677 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4660,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1837,Z5753,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R Z7814 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z1093 u93 93),(R Z4868 u8 8),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z2020 u47 47),Z5857,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2769,(R Z6975 u70 70),Z2769,Z2769⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1185 87),(R Z4891 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2076,(R Z5996 u94 94),Z2076,Z2076⟩,⟨(R u63 Z2801 63),(R (R Z7021 u64 64) u70 70),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4012 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1408,Z5051,Z1408,Z1408⟩,⟨(R u107 Z2239 107),Z6386,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),Z7526,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4344 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u80 Z1657 80),(R Z5473 u22 22),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2435,(R Z6568 u64 64),Z2435,Z2435⟩,⟨(R (R Z3182 u61 61) u64 64),Z7742,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4742 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨Z2645,Z6822,Z2645,Z2645⟩,⟨Z3465,(R Z7848 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1219 20),Z4933,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2092,(R Z6064 u70 70),Z2092,Z2092⟩,⟨Z2852,(R Z7117 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z333,(R Z4038 u8 8),Z333,Z333⟩,⟨(R u90 Z1440 90),Z5253,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2271 107),Z6426,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2991 90),(R (R Z7604 u64 64) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z587 u16 16),Z4564,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1742,(R Z5495 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6624,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3304,(R Z7771 u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u87 Z981 87),(R Z4780 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1924 109),Z5804,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2679 u84 84),(R Z6850 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1306 u93 93),Z4998,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2176,(R Z6136 u94 94),Z2176,Z2176⟩,⟨Z2877,Z7405,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z396 80),Z4102,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u29 Z1480 29),Z5281,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2316 109),Z6466,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,(R Z7656 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z633 45),Z4616,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1780,Z5675,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R Z6708 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3321,(R Z7792 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4844 u8 8),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1981,Z5828,Z1981,Z1981⟩,⟨Z2731,(R Z6877 u64 64),Z2731,Z2731⟩,Z3613⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1360,Z5027,Z1360,Z1360⟩,⟨(R u43 Z2222 43),Z6324,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R (R Z7460 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4224,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u63 (R u29 Z1588 29) 63),Z5304,(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u45 Z2334 45),Z6516,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3098,Z7682,Z3098,Z3098⟩⟩,⟨⟨Z776,Z4680,Z776,Z776⟩,⟨Z1856,Z5757,Z1856,Z1856⟩,⟨Z2575,(R Z6784 u94 94),Z2575,Z2575⟩,⟨Z3382,Z7825,Z3382,Z3382⟩⟩,⟨⟨Z1134,(R Z4872 u8 8),Z1134,Z1134⟩,⟨Z2044,Z5864,Z2044,Z2044⟩,⟨Z2774,(R Z6979 u70 70),Z2774,Z2774⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1189 87),(R Z4896 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,Z6006,Z2080,Z2080⟩,⟨Z2819,(R Z7031 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4019 u8 8),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1412,(R Z5212 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2243 43),(R Z6400 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2976 90),Z7541,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4352 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1669,(R Z5477 u22 22),Z1669,Z1669⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6578 u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R Z3206 u94 94),Z7746,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z5786,Z1884,Z1884⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1231 87),(R Z4956 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2097,(R Z6072 u70 70),Z2097,Z2097⟩,⟨(R Z2861 u64 64),Z7152,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4043 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1446,Z5268,Z1446,Z1446⟩,⟨(R u107 Z2276 107),Z6436,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7618,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z593,Z4574,Z593,Z593⟩,⟨Z1754,(R Z5500 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3308,(R Z7777 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4803 u8 8) u22 22),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1939,Z5809,Z1939,Z1939⟩,⟨(R u49 Z2687 49),Z6856,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1341 90),Z5014,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2199,Z6180,Z2199,Z2199⟩,⟨Z2881,(R Z7425 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z402 u70 70),Z4112,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R u29 Z1492 29) u61 61),Z5286,(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6476,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),(R Z7666 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4627,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u43 Z1802 43),Z5694,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),(R Z6721 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,Z7797,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4859 u8 8),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1993 u70 70),Z5835,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2755,(R Z6889 u70 70),Z2755,Z2755⟩,Z3618⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3973 u8 8),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1385,Z5034,Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z6340,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7475,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4237,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1615 87),Z5310,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2357 109),Z6540,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3102,(R Z7696 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4696,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1863,Z5762,Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z6794,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3390,(R Z7832 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z4877 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2049,Z5960,Z2049,Z2049⟩,⟨Z2779,(R Z6994 u70 70),Z2779,Z2779⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1193 87),(R Z4922 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2084,Z6022,Z2084,Z2084⟩,⟨(R Z2834 u127 127),Z7041,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z300,(R Z4026 u8 8),Z300,Z300⟩,⟨Z1420,(R Z5216 u22 22),Z1420,Z1420⟩,⟨(R u43 Z2247 43),Z6408,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,Z7552,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z554 107),Z4480,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1678,(R Z5482 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2491 49),(R Z6586 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3210 u94 94),Z7751,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4769 u8 8) u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1888,Z5792,Z1888,Z1888⟩,⟨Z2665,Z6841,Z2665,Z2665⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1243,(R Z4961 u22 22),Z1243,Z1243⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6098 u64 64) u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,Z7167,Z2869,Z2869⟩⟩,⟨⟨(R u87 Z346 87),Z4056,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1455 90),Z5272,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2299 45),(R Z6446 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7642 u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u80 Z602 80),Z4589,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3312 u127 127),(R Z7782 u94 94),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4807 u8 8) u22 22),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1953,Z5817,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1348 90),Z5018,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,Z6296,Z2204,Z2204⟩,⟨Z2885,Z7429,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),(R Z4195 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1573 29),Z5292,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2325 109),Z6486,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3085,Z7673,Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4640,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u107 Z1827 107),Z5700,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R Z7807 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z4863 u8 8),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1997,Z5850,Z1997,Z1997⟩,⟨(R Z2759 u22 22),(R Z6934 u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3633⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z3982 u8 8),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1392,Z5040,Z1392,Z1392⟩,⟨(R u107 Z2230 107),Z6356,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z7483,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z501 90),Z4244,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1627,(R Z5450 u22 22),Z1627,Z1627⟩,⟨(R u109 Z2361 109),Z6548,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3139 109),(R Z7722 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4713,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1869,Z5768,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3418,Z7837,Z3418,Z3418⟩⟩,⟨⟨(R u87 Z1177 87),(R Z4881 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2054,Z5978,Z2054,Z2054⟩,⟨Z2783,(R (R Z7000 u64 64) u70 70),Z2783,Z2783⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1182 87),(R Z4887 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2063,Z5989,Z2063,Z2063⟩,⟨(R u63 Z2789 63),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4004 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1403,Z5047,Z1403,Z1403⟩,⟨(R u107 Z2236 107),(R Z6368 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2963,Z7507,Z2963,Z2963⟩⟩,⟨⟨Z512,(R Z4336 u22 22),Z512,Z512⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5469 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6560,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7737 u94 94),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z821 80),(R (R Z4736 u8 8) u22 22),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1876,Z5776,Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6819,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,Z7844,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1198 87),Z4930,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2089,(R Z6056 u70 70),Z2089,Z2089⟩,⟨Z2846,Z7112,Z2846,Z2846⟩⟩,⟨⟨(R u87 Z329 87),(R Z4032 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u20 Z1431 20),Z5248,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u43 Z2252 43),Z6418,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2988 90),(R Z7577 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z565,Z4554,Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5488 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3301,(R Z7762 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R Z962 u23 23),(R Z4777 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1899 45),Z5799,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2676 u84 84),Z6846,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u90 Z1284 90),Z4994,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6124,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,Z7399,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z387 80),Z4096,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1471 29),Z5278,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),(R Z6458 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3045 107),(R Z7652 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z615,Z4604,Z615,Z615⟩,⟨Z1775,Z5669,Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R Z6688 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7788 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4839 u8 8),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1962,Z5824,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6872,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3882,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5024,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2214 43),Z6312,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2890,Z7448,Z2890,Z2890⟩⟩,⟨⟨Z474,Z4216,Z474,Z474⟩,⟨(R u63 Z1582 63),Z5299,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2330 45),Z6496,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,Z7678,Z3093,Z3093⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4664,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1849,Z5754,Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6779,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3376,(R Z7817 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z1122,(R Z4869 u8 8),Z1122,Z1122⟩,⟨(R Z2021 u47 47),Z5858,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2770,(R Z6976 u70 70),Z2770,Z2770⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1186 87),(R Z4892 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,Z6000,Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R Z7022 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4014 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1409,Z5052,Z1409,Z1409⟩,⟨(R u107 Z2240 107),Z6388,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2972 u26 26),(R Z7530 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4346 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1658,(R Z5474 u22 22),Z1658,Z1658⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6572 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3186,Z7743,Z3186,Z3186⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4743 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,Z5781,Z1880,Z1880⟩,⟨(R u20 Z2646 20),Z6823,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3467,(R Z7850 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z4934,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2093,(R (R Z6066 u70 70) u94 94),Z2093,Z2093⟩,⟨Z2853,(R Z7141 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z334 87),(R Z4039 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1442 90),Z5254,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2272 107),Z6430,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2993,(R Z7611 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z588 u16 16),Z4566,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1745,(R Z5496 u22 22),Z1745,Z1745⟩,⟨(R u113 Z2510 113),(R Z6628 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3305,(R Z7772 u94 94),Z3305,Z3305⟩⟩,⟨⟨Z982,(R Z4781 u8 8),Z982,Z982⟩,⟨(R u109 Z1925 109),Z5805,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2680 u84 84),(R Z6851 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1335 90),Z4999,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2177,Z6140,Z2177,Z2177⟩,⟨Z2878,Z7406,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z397 80),Z4104,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R u29 Z1488 29) u61 61),Z5282,(R (R u29 Z1488 29) u61 61),(R (R u29 Z1488 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6468,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3073 u64 64),(R (R Z7659 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4624,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1781,Z5678,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z6710 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3322,(R (R Z7793 u64 64) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4845 u8 8),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1990,Z5829,Z1990,Z1990⟩,⟨Z2734,Z6878,Z2734,Z2734⟩,Z3614⟩⟩,⟨⟨⟨Z180,Z3886,Z180,Z180⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z6328,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),Z7463,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4228,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u63 Z1591 63),Z5305,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u45 Z2335 45),Z6518,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3099,(R Z7684 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4684,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1858,Z5758,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z6788,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3384,(R Z7826 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z4873 u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2046,Z5866,Z2046,Z2046⟩,⟨Z2775,(R (R Z6981 u64 64) u70 70),Z2775,Z2775⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1190 87),(R Z4898 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,Z6008,Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R (R Z7033 u64 64) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R Z4020 u8 8),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1413,(R Z5213 u22 22),Z1413,Z1413⟩,⟨(R u43 Z2244 43),Z6402,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,Z7542,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z547 107),(R Z4356 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u80 Z1670 80),(R Z5478 u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6580 u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3207 u94 94),(R Z7747 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4747 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,Z5789,Z1885,Z1885⟩,⟨Z2659,Z6833,Z2659,Z2659⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1236 87),(R Z4957 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2099,(R Z6074 u70 70),Z2099,Z2099⟩,⟨(R Z2866 u64 64),(R Z7157 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4044 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1449,Z5269,Z1449,Z1449⟩,⟨(R u107 Z2277 107),Z6438,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3009 43),(R Z7622 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 Z596 80),Z4576,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1755,(R Z5501 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z6650 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3309,(R Z7778 u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4804 u8 8) u22 22),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1943,Z5811,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6857,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1342 90),Z5015,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,Z6182,Z2201,Z2201⟩,⟨Z2882,Z7426,Z2882,Z2882⟩⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,⟨(R u29 Z1523 29),Z5287,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 Z2322 109),Z6478,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),Z7667,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4628,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1815 107),Z5696,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R (R Z6722 u70 70) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,Z7798,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4860 u8 8),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1994 u70 70),Z5843,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2756 u22 22),(R Z6894 u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3619⟩⟩,⟨⟨⟨Z189,(R Z3974 u8 8),Z189,Z189⟩,⟨Z1387,Z5036,Z1387,Z1387⟩,⟨(R u107 Z2227 107),(R Z6348 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z7476,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4238,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5445 u22 22),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u109 Z2358 109),Z6542,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3103,(R Z7701 u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u80 Z808 80),Z4700,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1864,Z5763,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6796,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3412,Z7833,Z3412,Z3412⟩⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R Z4878 u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2050,Z5970,Z2050,Z2050⟩,⟨Z2780,(R Z6995 u70 70),Z2780,Z2780⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1194 87),Z4925,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2085,(R Z6028 u64 64),Z2085,Z2085⟩,⟨Z2840,Z7070,Z2840,Z2840⟩⟩,⟨⟨Z318,(R Z4028 u8 8),Z318,Z318⟩,⟨(R u20 Z1421 20),(R Z5217 u22 22),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u43 Z2248 43),Z6410,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,(R Z7556 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u107 Z556 107),Z4488,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5483 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6588 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7753 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4772 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1889,Z5793,Z1889,Z1889⟩,⟨Z2666,Z6842,Z2666,Z2666⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1253 u84 84),(R Z4962 u22 22),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6100 u64 64) u70 70),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2870,Z7190,Z2870,Z2870⟩⟩,⟨⟨Z348,Z4076,Z348,Z348⟩,⟨(R Z1464 u84 84),Z5273,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2301 45),Z6450,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z7643 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z605,Z4592,Z605,Z605⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3313 u127 127),(R Z7783 u94 94),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4808 u8 8) u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1955,Z5818,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z6868 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1349 90),Z5019,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,Z6298,Z2205,Z2205⟩,⟨Z2886,Z7431,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),(R Z4196 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1575 29),Z5293,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2326 109),Z6488,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3087,Z7674,Z3087,Z3087⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4644,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u107 Z1828 107),Z5702,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,Z7808,Z3353,Z3353⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4864 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2006,Z5853,Z2006,Z2006⟩,⟨(R Z2760 u22 22),(R (R Z6945 u64 64) u70 70),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z3983 u8 8),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨(R u107 Z2232 107),Z6358,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,Z7502,Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4246,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1630,(R Z5452 u22 22),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6552,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3153 u93 93) u127 127),(R Z7733 u94 94),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4715,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1870,Z5769,Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z6808,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3432,(R Z7839 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u87 Z1178 87),(R Z4883 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2055,Z5980,Z2055,Z2055⟩,⟨Z2784,(R (R Z7001 u70 70) u94 94),Z2784,Z2784⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29912 ok29912)
