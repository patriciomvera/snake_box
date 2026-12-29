import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32068 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204071) (lf 25279625266) (lf 3589)) (node (lf 15277104901262) (lf 8952243033784336) (lf 15277104901262) (lf 15277104901262)) (node (lf 11056284680610842) (lf 15417615608878) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 24422989) (lf 14525085546532) (lf 24422989) (lf 24422989))) (node (node (lf 9804452357) (lf 218447) (lf 7331291494119466) (lf 9804452357)) (node (lf 87595) (lf 8950045084254232) (lf 87595) (lf 87595)) (node (lf 54365831) (lf 7894517940256822) (lf 54365831) (lf 54365831)) (node (lf 118471) (lf 16246165788732) (lf 118471) (lf 118471))) (node (node (lf 14041896524420) (lf 26222821404) (lf 14041896524420) (lf 14041896524420)) (node (lf 6319525391) (lf 14044563013660) (lf 6319525391) (lf 6319525391)) (node (lf 107089) (lf 27702369356) (lf 107089) (lf 107089)) (node (lf 55857) (lf 22316862476) (lf 55857) (lf 55857))) (node (node (lf 4973805503337735172) (lf 17484863044704) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15718443557) (lf 13766462823464) (lf 15718443557) (lf 15718443557)) (node (lf 6165082517612825622) (lf 16383592160268) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 62017) (lf 8316450161850382) (lf 62017) (lf 62017)))) (node (node (node (lf 83595) (lf 204081) (lf 32005741676) (lf 83595)) (node (lf 23264053893) (lf 10878093638680) (lf 23264053893) (lf 23264053893)) (node (lf 11122667827517468) (lf 17069842143278) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 12391577405141072) (lf 14526159816742) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 22722974341) (lf 217435) (lf 8317004481071152) (lf 22722974341)) (node (lf 8199099941) (lf 13215362726940) (lf 8199099941) (lf 8199099941)) (node (lf 104011) (lf 13769684058170) (lf 104011) (lf 104011)) (node (lf 33346392232) (lf 16799283079276) (lf 33346392232) (lf 33346392232))) (node (node (lf 14175577117830) (lf 24470383662) (lf 14175577117830) (lf 14175577117830)) (node (lf 12869137) (lf 17072526508060) (lf 12869137) (lf 12869137)) (node (lf 25469513) (lf 34156379256) (lf 25469513) (lf 25469513)) (node (lf 13096848487663668) (lf 7329638200133644) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 14430743) (lf 37763088) (lf 14430743) (lf 14430743)) (node (lf 12943601780884) (lf 13216704918568) (lf 12943601780884) (lf 12943601780884)) (node (lf 111193) (lf 14525079779342) (lf 111193) (lf 111193)) (node (lf 200969) (lf 6626089265810452) (lf 200969) (lf 200969)))) (node (node (node (lf 37032581) (lf 212283) (lf 12254093272100) (lf 37032581)) (node (lf 5299825683971458054) (lf 23125317656) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740172337) (lf 66649134) (lf 8740172337) (lf 8740172337)) (node (lf 120551) (lf 14525088692272) (lf 120551) (lf 120551))) (node (node (lf 37558923) (lf 209261) (lf 8317006091683900) (lf 37558923)) (node (lf 5408123594653062156) (lf 23100676124) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 5984586550283110412) (lf 66649146) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 121453) (lf 22852686856) (lf 121453) (lf 121453))) (node (node (lf 9575653213215756) (lf 47269428) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 25816291472) (lf 6415946446563358) (lf 25816291472) (lf 25816291472)) (node (lf 15421268400272) (lf 15348369744904) (lf 15421268400272) (lf 15421268400272)) (node (lf 126583) (lf 12938067865612) (lf 126583) (lf 126583))) (node (node (lf 9857679021583368) (lf 23123220496) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 64843443) (lf 33330098216) (lf 64843443) (lf 64843443)) (node (lf 65389273) (lf 14527765717012) (lf 65389273) (lf 65389273)) (node (lf 198933) (lf 22860026916) (lf 198933) (lf 198933)))) (node (node (node (lf 18619911) (lf 204101) (lf 12116922753062) (lf 18619911)) (node (lf 7663276581) (lf 8738251655375896) (lf 7663276581) (lf 7663276581)) (node (lf 28642218693) (lf 26890768436) (lf 28642218693) (lf 28642218693)) (node (lf 30722597) (lf 14317566861362) (lf 30722597) (lf 30722597))) (node (node (lf 4829408839209325572) (lf 213375) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 25412586125) (lf 14042952394780) (lf 25412586125) (lf 25412586125)) (node (lf 8318658068973708) (lf 34141699136) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 29138479) (lf 12937530994696) (lf 29138479) (lf 29138479))) (node (node (lf 14317311563912) (lf 50415168) (lf 14317311563912) (lf 14317311563912)) (node (lf 16654588003474) (lf 26885001246) (lf 16654588003474) (lf 16654588003474)) (node (lf 6128983214411523092) (lf 58529804) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484826840) (lf 31981100046) (lf 33484826840) (lf 33484826840))) (node (node (lf 3899402765) (lf 14038120559632) (lf 3899402765) (lf 3899402765)) (node (lf 16257413685) (lf 8950872402335788) (lf 16257413685) (lf 16257413685)) (node (lf 128733) (lf 58554428) (lf 128733) (lf 128733)) (node (lf 220445) (lf 23935345706) (lf 220445) (lf 220445))))) (node (node (node (node (lf 9739) (lf 199979) (lf 51415096) (lf 9739)) (node (lf 26147) (lf 11565283686424) (lf 26147) (lf 26147)) (node (lf 8740173365) (lf 28476208174) (lf 8740173365) (lf 8740173365)) (node (lf 59095757) (lf 16246159497252) (lf 59095757) (lf 59095757))) (node (node (lf 9808654857) (lf 214357) (lf 6626917657633840) (lf 9808654857)) (node (lf 5372023466279846922) (lf 8739763483875352) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 11546532115680324) (lf 26891292726) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 64868007) (lf 16795921606716) (lf 64868007) (lf 64868007))) (node (node (lf 10615529999) (lf 99868) (lf 10615529999) (lf 10615529999)) (node (lf 10628985224973326) (lf 17068231524380) (lf 10628985224973326) (lf 10628985224973326)) (node (lf 10892384785) (lf 34144844876) (lf 10892384785) (lf 10892384785)) (node (lf 124531) (lf 36728844) (lf 124531) (lf 124531))) (node (node (lf 28635900563) (lf 10464695169040) (lf 28635900563) (lf 28635900563)) (node (lf 15719492117) (lf 17065010289704) (lf 15719492117) (lf 15719492117)) (node (lf 126681) (lf 14519711049742) (lf 126681) (lf 126681)) (node (lf 199939) (lf 23661142036) (lf 199939) (lf 199939)))) (node (node (node (lf 6836920372497540) (lf 205107) (lf 7329778860313636) (lf 6836920372497540)) (node (lf 24338844293) (lf 8736602387921944) (lf 24338844293) (lf 24338844293)) (node (lf 49637548) (lf 17070110579758) (lf 49637548) (lf 49637548)) (node (lf 30257297616) (lf 16383598976038) (lf 30257297616) (lf 30257297616))) (node (node (lf 27022140041) (lf 215393) (lf 16379155083314) (lf 27022140041)) (node (lf 14645746219) (lf 22560657436) (lf 14645746219) (lf 14645746219)) (node (lf 53843595) (lf 50364474) (lf 53843595) (lf 53843595)) (node (lf 28628523) (lf 5779876012365832) (lf 28628523) (lf 28628523))) (node (node (lf 74257) (lf 26886311982) (lf 74257) (lf 74257)) (node (lf 12868113) (lf 11566090571806) (lf 12868113) (lf 12868113)) (node (lf 28105874121) (lf 14518904167432) (lf 28105874121) (lf 28105874121)) (node (lf 33484564181) (lf 6626088192068620) (lf 33484564181) (lf 33484564181))) (node (node (lf 40185479) (lf 7047751441333264) (lf 40185479) (lf 40185479)) (node (lf 16792832788628) (lf 7894516061208616) (lf 16792832788628) (lf 16792832788628)) (node (lf 23374361) (lf 16383592684558) (lf 23374361) (lf 23374361)) (node (lf 198925) (lf 6908251439390740) (lf 198925) (lf 198925)))) (node (node (node (lf 39131781) (lf 198973) (lf 12941289091108) (lf 39131781)) (node (lf 12529537205382) (lf 39869464) (lf 12529537205382) (lf 12529537205382)) (node (lf 50690737) (lf 8738255413472308) (lf 50690737) (lf 50690737)) (node (lf 124651) (lf 14527773057072) (lf 124651) (lf 124651))) (node (node (lf 40705675) (lf 202101) (lf 8390123615475772) (lf 40705675)) (node (lf 31856089771) (lf 14591636559900) (lf 31856089771) (lf 31856089771)) (node (lf 28105345677) (lf 26893914176) (lf 28105345677) (lf 28105345677)) (node (lf 31871310509) (lf 25268615176) (lf 31871310509) (lf 31871310509))) (node (node (lf 23794622093) (lf 17480967322678) (lf 23794622093) (lf 23794622093)) (node (lf 7933291059) (lf 24200636446) (lf 7933291059) (lf 7933291059)) (node (lf 43603) (lf 15349711927304) (lf 43603) (lf 43603)) (node (lf 66974455) (lf 8316449893414924) (lf 66974455) (lf 66974455))) (node (node (lf 14863981684872) (lf 13763241597968) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739122741) (lf 45112364) (lf 8739122741) (lf 8739122741)) (node (lf 65385113) (lf 16795911120916) (lf 65385113) (lf 65385113)) (node (lf 208149) (lf 25275955236) (lf 208149) (lf 208149)))) (node (node (node (lf 39657095) (lf 213321) (lf 6626916315456550) (lf 39657095)) (node (lf 10418428882209828) (lf 13764315345944) (lf 10418428882209828) (lf 10418428882209828)) (node (lf 30791801541) (lf 8741141631516724) (lf 30791801541) (lf 30791801541)) (node (lf 117445) (lf 28369254456) (lf 117445) (lf 117445))) (node (node (lf 23257750155) (lf 99875) (lf 23257750155) (lf 23257750155)) (node (lf 6626779844921484) (lf 17478939338780) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 6020121941324106766) (lf 27432884296) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34154075366) (lf 8316449356544008) (lf 34154075366) (lf 34154075366))) (node (node (lf 39660179) (lf 52528712) (lf 39660179) (lf 39660179)) (node (lf 7664330261) (lf 8739901728136222) (lf 7664330261) (lf 7664330261)) (node (lf 7755433910044820) (lf 15347297047564) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66975467) (lf 6625951021549582) (lf 66975467) (lf 66975467))) (node (node (lf 9998687764228108) (lf 7261194137665552) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739115545) (lf 30109909036) (lf 8739115545) (lf 8739115545)) (node (lf 128735) (lf 61980268) (lf 128735) (lf 128735)) (node (lf 217375) (lf 27961892906) (lf 217375) (lf 217375))))) (node (node (node (node (lf 75397) (lf 208171) (lf 26355992636) (lf 75397)) (node (lf 91811) (lf 20416313368) (lf 91811) (lf 91811)) (node (lf 8202775069) (lf 15418957791278) (lf 8202775069) (lf 8202775069)) (node (lf 48719) (lf 15347303863334) (lf 48719) (lf 48719))) (node (node (lf 4758337233296296964) (lf 210263) (lf 12942899703856) (lf 4758337233296296964)) (node (lf 16103487915146) (lf 28494047256) (lf 16103487915146) (lf 16103487915146)) (node (lf 54891207) (lf 8950873744513078) (lf 54891207) (lf 54891207)) (node (lf 60658345) (lf 16383606840388) (lf 60658345) (lf 60658345))) (node (node (lf 27821153931) (lf 51199006) (lf 27821153931) (lf 27821153931)) (node (lf 6589012521) (lf 17481623703580) (lf 6589012521) (lf 6589012521)) (node (lf 25469519) (lf 33340059726) (lf 25469519) (lf 25469519)) (node (lf 64349875) (lf 31980575756) (lf 64349875) (lf 64349875))) (node (node (lf 28635900549) (lf 20438855696) (lf 28635900549) (lf 28635900549)) (node (lf 32932981427) (lf 6767791512250408) (lf 32932981427) (lf 32932981427)) (node (lf 108183) (lf 15346492262414) (lf 108183) (lf 108183)) (node (lf 205711) (lf 27956125716) (lf 205711) (lf 205711)))) (node (node (node (lf 9703941) (lf 219445) (lf 6626366291203108) (lf 9703941)) (node (lf 8033879178167428) (lf 6766964731039768) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 66945695) (lf 17070915889198) (lf 66945695) (lf 66945695)) (node (lf 58983) (lf 29975146538) (lf 58983) (lf 58983))) (node (node (lf 7048438653193348) (lf 197987) (lf 8597929972496434) (lf 7048438653193348)) (node (lf 14642600485) (lf 13216704909340) (lf 14642600485) (lf 14642600485)) (node (lf 14651005509) (lf 53516346) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 19094576136) (lf 62248651) (lf 62248651))) (node (node (lf 6581132809) (lf 28496930862) (lf 6581132809) (lf 6581132809)) (node (lf 17064465) (lf 23126890526) (lf 17064465) (lf 17064465)) (node (lf 28105872017) (lf 58527752) (lf 28105872017) (lf 28105872017)) (node (lf 33484548789) (lf 11701116228620) (lf 33484548789) (lf 33484548789))) (node (node (lf 48053911) (lf 11564211523600) (lf 48053911) (lf 48053911)) (node (lf 7664848407) (lf 26887622696) (lf 7664848407) (lf 7664848407)) (node (lf 31765065) (lf 14521860114452) (lf 31765065) (lf 31765065)) (node (lf 208141) (lf 8315763772384276) (lf 208141) (lf 208141)))) (node (node (node (lf 51718789) (lf 211265) (lf 7331290688813092) (lf 51718789)) (node (lf 15829951136902) (lf 8738114216421400) (lf 15829951136902) (lf 15829951136902)) (node (lf 101059) (lf 13768073442356) (lf 101059) (lf 101059)) (node (lf 124579) (lf 16385212210224) (lf 124579) (lf 124579))) (node (node (lf 7118946179815563) (lf 203659) (lf 8390126299830352) (lf 7118946179815563)) (node (lf 25412589197) (lf 25786604572) (lf 25412589197) (lf 25412589197)) (node (lf 31867640517) (lf 7473268886903872) (lf 31867640517) (lf 31867640517)) (node (lf 16317982808236) (lf 5992631513925640) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 28097979023) (lf 14044996081728) (lf 28097979023) (lf 28097979023)) (node (lf 5516420955310679586) (lf 17063668118558) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 124627) (lf 16247762769928) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 8387368393934860) (lf 66973415) (lf 66973415))) (node (node (lf 29031213192) (lf 17474107497488) (lf 29031213192) (lf 29031213192)) (node (lf 8739122729) (lf 24472742956) (lf 8739122729) (lf 8739122729)) (node (lf 42571) (lf 55399466) (lf 42571) (lf 42571)) (node (lf 217369) (lf 32792176676) (lf 217369) (lf 217369)))) (node (node (node (lf 52252295) (lf 211277) (lf 16240104992806) (lf 52252295)) (node (lf 23800925833) (lf 39875608) (lf 23800925833) (lf 23800925833)) (node (lf 8036082504795268) (lf 8953897133076532) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245541) (lf 29985120312) (lf 62245541) (lf 62245541))) (node (node (lf 27552717445) (lf 42803216) (lf 27552717445) (lf 27552717445)) (node (lf 8316454338906252) (lf 14592978742300) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 32132931271) (lf 28506630216) (lf 32132931271) (lf 32132931271)) (node (lf 17486886587598) (lf 5780013988191244) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 47003283) (lf 54101582) (lf 47003283) (lf 47003283)) (node (lf 15719492147) (lf 30106239006) (lf 15719492147) (lf 15719492147)) (node (lf 45639) (lf 28356669452) (lf 45639) (lf 45639)) (node (lf 66975479) (lf 6626088460504078) (lf 66975479) (lf 66975479))) (node (node (lf 9998691925764108) (lf 26881331216) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 5622748059043647512) (lf 14042952394798) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 128715) (lf 14522132745252) (lf 128715) (lf 128715)) (node (lf 199973) (lf 23936918576) (lf 199973) (lf 199973))))) (node (node (node (node (lf 75399) (lf 220463) (lf 32798468156) (lf 75399)) (node (lf 5263725831013024772) (lf 17062862796824) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8201198109) (lf 15420031537198) (lf 8201198109) (lf 8201198109)) (node (lf 114383) (lf 28363485222) (lf 114383) (lf 114383))) (node (node (lf 27015844487) (lf 221527) (lf 7331292299425840) (lf 27015844487)) (node (lf 6588487205) (lf 34131213336) (lf 6588487205) (lf 6588487205)) (node (lf 56992457) (lf 30112530486) (lf 56992457) (lf 56992457)) (node (lf 65376937) (lf 16385220598864) (lf 65376937) (lf 65376937))) (node (node (lf 27824823947) (lf 51204136) (lf 27824823947) (lf 27824823947)) (node (lf 6589010449) (lf 17070110579740) (lf 6589010449) (lf 6589010449)) (node (lf 21273161) (lf 33341632596) (lf 21273161) (lf 21273161)) (node (lf 16271074901) (lf 6203738284902412) (lf 16271074901) (lf 16271074901))) (node (node (lf 14592727393412) (lf 19342571536) (lf 14592727393412) (lf 14592727393412)) (node (lf 25414683285) (lf 7190141419416616) (lf 25414683285) (lf 25414683285)) (node (lf 126663) (lf 15348102881294) (lf 126663) (lf 126663)) (node (lf 209815) (lf 6274108103346196) (lf 209815) (lf 209815)))) (node (node (node (lf 18094597) (lf 219447) (lf 6626778608066596) (lf 18094597)) (node (lf 13838868007) (lf 11840163174424) (lf 13838868007) (lf 13838868007)) (node (lf 66683038) (lf 58769454) (lf 66683038) (lf 66683038)) (node (lf 120549) (lf 14523746509872) (lf 120549) (lf 120549))) (node (node (lf 71179) (lf 209251) (lf 16243057784888) (lf 71179)) (node (lf 8199096845) (lf 17065010286620) (lf 8199096845) (lf 8199096845)) (node (lf 5984586550283113540) (lf 17072526508090) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 6906325683415048) (lf 62772907) (lf 62772907))) (node (node (lf 10876099081) (lf 33337176110) (lf 10876099081) (lf 10876099081)) (node (lf 25950509713) (lf 14039999601694) (lf 25950509713) (lf 25950509713)) (node (lf 30253882001) (lf 15347295998984) (lf 30253882001) (lf 30253882001)) (node (lf 17075377121460) (lf 6626775386841100) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 7656974857) (lf 22586347536) (lf 7656974857) (lf 7656974857)) (node (lf 10915271776429078) (lf 27692932136) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 56994505) (lf 14523739169812) (lf 56994505) (lf 56994505)) (node (lf 215313) (lf 6909076073117716) (lf 215313) (lf 215313)))) (node (node (node (lf 3936775) (lf 220481) (lf 8317827504185380) (lf 3936775)) (node (lf 5513169417) (lf 6767926803721240) (lf 5513169417) (lf 5513169417)) (node (lf 11428729413) (lf 7472305203609652) (lf 11428729413) (lf 11428729413)) (node (lf 30726757) (lf 29977243698) (lf 30726757) (lf 30726757))) (node (node (lf 6047408653) (lf 201607) (lf 6047408653) (lf 6047408653)) (node (lf 23801973389) (lf 33317477404) (lf 23801973389) (lf 23801973389)) (node (lf 7754883078391948) (lf 28504533056) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 122479) (lf 6626087655197704) (lf 122479) (lf 122479))) (node (node (lf 28097979017) (lf 15419385626688) (lf 28097979017) (lf 28097979017)) (node (lf 12531150963858) (lf 7261196016713758) (lf 12531150963858) (lf 12531150963858)) (node (lf 12504566293) (lf 15343538936844) (lf 12504566293) (lf 12504566293)) (node (lf 16271600185) (lf 22317386766) (lf 16271600185) (lf 16271600185))) (node (node (lf 15480339) (lf 24465402896) (lf 15480339) (lf 15480339)) (node (lf 16255315497) (lf 26888671276) (lf 16255315497) (lf 16255315497)) (node (lf 6237280849675981850) (lf 55403570) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 212253) (lf 43544614) (lf 212253) (lf 212253)))) (node (node (node (lf 9802355207) (lf 210255) (lf 6626779413372970) (lf 9802355207)) (node (lf 46486181) (lf 7472301445513240) (lf 46486181) (lf 46486181)) (node (lf 20746823) (lf 14043220833334) (lf 20746823) (lf 20746823)) (node (lf 118375) (lf 32002333752) (lf 118375) (lf 118375))) (node (node (lf 14038137640068) (lf 42807320) (lf 14038137640068) (lf 14038137640068)) (node (lf 14911036971) (lf 27400369180) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632262) (lf 8953899817431112) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 56913) (lf 6202638773266444) (lf 56913) (lf 56913))) (node (node (lf 7121154581) (lf 58769443) (lf 7121154581) (lf 7121154581)) (node (lf 8202250789) (lf 12392068045864) (lf 8202250789) (lf 8202250789)) (node (lf 42519) (lf 15350786721804) (lf 42519) (lf 42519)) (node (lf 33354337) (lf 6626775655276558) (lf 33354337) (lf 33354337))) (node (node (lf 19666394952718) (lf 8739899849088016) (lf 19666394952718) (lf 19666394952718)) (node (lf 16524801587) (lf 24442858542) (lf 16524801587) (lf 16524801587)) (node (lf 113245) (lf 15348108648484) (lf 113245) (lf 113245)) (node (lf 208165) (lf 31721576496) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 5637) (lf 208167) (lf 31722100786) (lf 5637)) (node (lf 18979) (lf 33323806736) (lf 18979) (lf 18979)) (node (lf 11056284680606746) (lf 47737902) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 24422941) (lf 15349719267364) (lf 24422941) (lf 24422941))) (node (node (lf 5509489161) (lf 221519) (lf 8316453919946794) (lf 5509489161)) (node (lf 7931189803) (lf 26883428376) (lf 7931189803) (lf 7931189803)) (node (lf 8106588688450694) (lf 8738942876680246) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 118439) (lf 16247776401468) (lf 118439) (lf 118439))) (node (node (lf 73231) (lf 27423184924) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 14182002491420) (lf 14910510631) (lf 14910510631)) (node (lf 10892384841) (lf 28507678796) (lf 10892384841) (lf 10892384841)) (node (lf 28615217) (lf 22853735436) (lf 28615217) (lf 28615217))) (node (node (lf 4974933052512019460) (lf 65111672) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15718443541) (lf 14178781256744) (lf 15718443541) (lf 15718443541)) (node (lf 111315) (lf 16385202773004) (lf 111315) (lf 111315)) (node (lf 49729) (lf 8386818906552334) (lf 49729) (lf 49729)))) (node (node (node (lf 99979) (lf 197939) (lf 32811051116) (lf 99979)) (node (lf 30781297317) (lf 6766277536267288) (lf 30781297317) (lf 30781297317)) (node (lf 25953659565) (lf 53516334) (lf 25953659565) (lf 25953659565)) (node (lf 15491736383696) (lf 14527770435622) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27017941637) (lf 207763) (lf 8601228238968880) (lf 27017941637)) (node (lf 6051088909) (lf 13765120637980) (lf 6051088909) (lf 6051088909)) (node (lf 20748875) (lf 14044563013690) (lf 20748875) (lf 20748875)) (node (lf 33345867944) (lf 16799286225004) (lf 33345867944) (lf 33345867944))) (node (node (lf 14177456430730) (lf 42759214) (lf 14177456430730) (lf 14177456430730)) (node (lf 12868137) (lf 58769436) (lf 12868137) (lf 12868137)) (node (lf 13040390673) (lf 28366126640) (lf 13040390673) (lf 13040390673)) (node (lf 6705586425683814452) (lf 8314800625960972) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 14433815) (lf 5921851526102032) (lf 14433815) (lf 14433815)) (node (lf 16792832795812) (lf 17065010295848) (lf 16792832795812) (lf 16792832795812)) (node (lf 25473621) (lf 15349713500174) (lf 25473621) (lf 25473621)) (node (lf 201993) (lf 6274932737073172) (lf 201993) (lf 201993)))) (node (node (node (lf 39129733) (lf 215355) (lf 6626916047021092) (lf 39129733)) (node (lf 5299825684776764422) (lf 20416322584) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17070649) (lf 12531119189044) (lf 17070649) (lf 17070649)) (node (lf 124647) (lf 15349722413104) (lf 124647) (lf 124647))) (node (node (lf 40704651) (lf 205711) (lf 8387374836385852) (lf 40704651)) (node (lf 23801976485) (lf 13766999693340) (lf 23801976485) (lf 23801976485)) (node (lf 31864494795) (lf 7191381591232576) (lf 31864494795) (lf 31864494795)) (node (lf 28625453) (lf 23657996296) (lf 28625453) (lf 28625453))) (node (node (lf 9575653213215752) (lf 51210292) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25816289424) (lf 7049265148880926) (lf 25816289424) (lf 25816289424)) (node (lf 15421268398224) (lf 28355620872) (lf 15421268398224) (lf 15421268398224)) (node (lf 31780407) (lf 16236615331852) (lf 31780407) (lf 31780407))) (node (node (lf 9857679021582344) (lf 12526286298128) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33199842983) (lf 34135407656) (lf 33199842983) (lf 33199842983)) (node (lf 59093657) (lf 16246155302932) (lf 59093657) (lf 59093657)) (node (lf 202005) (lf 23665336356) (lf 202005) (lf 202005)))) (node (node (node (lf 37556871) (lf 206149) (lf 6626778876502054) (lf 37556871)) (node (lf 6587435529) (lf 24467500056) (lf 6587435529) (lf 6587435529)) (node (lf 30789702341) (lf 27427641396) (lf 30789702341) (lf 30789702341)) (node (lf 26511909) (lf 16246163167282) (lf 26511909) (lf 26511909))) (node (node (lf 4830535838627795972) (lf 215423) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31859235493) (lf 14180391872540) (lf 31859235493) (lf 31859235493)) (node (lf 106063) (lf 7262026287585352) (lf 106063) (lf 106063)) (node (lf 17074789935) (lf 16236078460936) (lf 17074789935) (lf 17074789935))) (node (node (lf 75283) (lf 51216448) (lf 75283) (lf 75283)) (node (lf 92725) (lf 8739764289181726) (lf 92725) (lf 92725)) (node (lf 32941386389) (lf 15346491738124) (lf 32941386389) (lf 32941386389)) (node (lf 128635) (lf 5851894829828110) (lf 128635) (lf 128635))) (node (node (lf 8194897429) (lf 37778448) (lf 8194897429) (lf 8194897429)) (node (lf 7664325145) (lf 27693980716) (lf 7664325145) (lf 7664325145)) (node (lf 113307) (lf 55412804) (lf 113307) (lf 113307)) (node (lf 210207) (lf 44593194) (lf 210207) (lf 210207))))) (node (node (node (node (lf 4650039322884967428) (lf 203051) (lf 54566968) (lf 4650039322884967428)) (node (lf 84643) (lf 11840162641944) (lf 84643) (lf 84643)) (node (lf 8740173357) (lf 33317483566) (lf 8740173357) (lf 8740173357)) (node (lf 58043085) (lf 16247770109988) (lf 58043085) (lf 58043085))) (node (node (lf 4757210232804084740) (lf 217429) (lf 6908392636441648) (lf 4757210232804084740)) (node (lf 5372024290913567754) (lf 27420301336) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5911824443228325896) (lf 8950598866604086) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 60657319) (lf 14527778299972) (lf 60657319) (lf 60657319))) (node (node (lf 10615537167) (lf 34142485532) (lf 10615537167) (lf 10615537167)) (node (lf 10633245968061478) (lf 50364444) (lf 10633245968061478) (lf 10633245968061478)) (node (lf 13040393801) (lf 28508203086) (lf 13040393801) (lf 13040393801)) (node (lf 30729779) (lf 25269663756) (lf 30729779) (lf 30729779))) (node (node (lf 24333593221) (lf 10464699887632) (lf 24333593221) (lf 24333593221)) (node (lf 5552520258781471764) (lf 44063784) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 111255) (lf 55385102) (lf 111255) (lf 111255)) (node (lf 201987) (lf 23929578516) (lf 201987) (lf 201987)))) (node (node (node (lf 68101) (lf 207155) (lf 8314941286140964) (lf 68101)) (node (lf 30783396517) (lf 21246262296) (lf 30783396517) (lf 30783396517)) (node (lf 25819441324) (lf 54041646) (lf 25819441324) (lf 25819441324)) (node (lf 30257295568) (lf 16385209588774) (lf 30257295568) (lf 30257295568))) (node (node (lf 27022144137) (lf 217441) (lf 16791473516594) (lf 27022144137)) (node (lf 14641550861) (lf 12392068042780) (lf 14641550861) (lf 14641550861)) (node (lf 54367883) (lf 14045636759610) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 5990982246471688) (lf 29152811) (lf 29152811))) (node (node (lf 2285640201) (lf 26894700590) (lf 2285640201) (lf 2285640201)) (node (lf 8737018385) (lf 7259546749259806) (lf 8737018385) (lf 8737018385)) (node (lf 30253883085) (lf 15343537888264) (lf 30253883085) (lf 30253883085)) (node (lf 33484564149) (lf 6907563170876428) (lf 33484564149) (lf 33484564149))) (node (node (lf 48050839) (lf 7188488930737168) (lf 48050839) (lf 48050839)) (node (lf 93751) (lf 8738940997632040) (lf 93751) (lf 93751)) (node (lf 25473609) (lf 16385203297294) (lf 25473609) (lf 25473609)) (node (lf 199949) (lf 8315626333429780) (lf 199949) (lf 199949)))) (node (node (node (lf 43326085) (lf 205117) (lf 14315683868708) (lf 43326085)) (node (lf 15829951401634) (lf 6415945641256984) (lf 15829951401634) (lf 15829951401634)) (node (lf 50690224) (lf 24474840116) (lf 50690224) (lf 50690224)) (node (lf 120515) (lf 16246162642992) (lf 120515) (lf 120515))) (node (node (lf 44899979) (lf 205173) (lf 8601229849581628) (lf 44899979)) (node (lf 25412589221) (lf 45111324) (lf 25412589221) (lf 25412589221)) (node (lf 31867642573) (lf 7473131447949376) (lf 31867642573) (lf 31867642573)) (node (lf 31869737645) (lf 27952979976) (lf 31869737645) (lf 31869737645))) (node (node (lf 28089589389) (lf 83514) (lf 28089589389) (lf 28089589389)) (node (lf 7932765715) (lf 8738252460682270) (lf 7932765715) (lf 7932765715)) (node (lf 42515) (lf 14526151952392) (lf 42515) (lf 42515)) (node (lf 65400551) (lf 8386818638116876) (lf 65400551) (lf 65400551))) (node (node (lf 29031214228) (lf 15412515331088) (lf 29031214228) (lf 29031214228)) (node (lf 7664855593) (lf 17477865593900) (lf 7664855593) (lf 7664855593)) (node (lf 47691) (lf 55396388) (lf 47691) (lf 47691)) (node (lf 211225) (lf 26349701156) (lf 211225) (lf 211225)))) (node (node (node (lf 43851399) (lf 214345) (lf 7330603762476070) (lf 43851399)) (node (lf 23800925861) (lf 14039194301464) (lf 23800925861) (lf 23800925861)) (node (lf 28642216581) (lf 30112006196) (lf 28642216581) (lf 28642216581)) (node (lf 117413) (lf 29979867192) (lf 117413) (lf 117413))) (node (node (lf 27552717451) (lf 26210220048) (lf 27552717451) (lf 27552717451)) (node (lf 8316454742348964) (lf 24442858524) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 6020685853485732878) (lf 7473269960645704) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32139496654) (lf 8386818101245960) (lf 32139496654) (lf 32139496654))) (node (node (lf 40708755) (lf 17481641819208) (lf 40708755) (lf 40708755)) (node (lf 15718443571) (lf 27690310686) (lf 15718443571) (lf 15718443571)) (node (lf 8600134121530516) (lf 14523468636172) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34157225194) (lf 8314800894396430) (lf 34157225194) (lf 34157225194))) (node (node (lf 9998691925767188) (lf 7894512839983120) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16257413673) (lf 33331146796) (lf 16257413673) (lf 16257413673)) (node (lf 108235) (lf 62498414) (lf 108235) (lf 108235)) (node (lf 218399) (lf 31720003626) (lf 218399) (lf 218399))))) (node (node (node (node (lf 83589) (lf 211245) (lf 27966611516) (lf 83589)) (node (lf 84517) (lf 13214557419544) (lf 84517) (lf 84517)) (node (lf 8202770973) (lf 17068231524398) (lf 8202770973) (lf 8202770973)) (node (lf 65119) (lf 14523475451942) (lf 65119) (lf 65119))) (node (node (lf 4758337233298133510) (lf 213335) (lf 14317294481456) (lf 4758337233298133510)) (node (lf 16103487915146) (lf 30104666136) (lf 16103487915146) (lf 16103487915146)) (node (lf 52792969) (lf 27696602166) (lf 52792969) (lf 52792969)) (node (lf 65391305) (lf 16795923703876) (lf 65391305) (lf 65391305))) (node (node (lf 21378702983) (lf 22591331368) (lf 21378702983) (lf 21378702983)) (node (lf 6589012497) (lf 17069842143260) (lf 6589012497) (lf 6589012497)) (node (lf 13040393745) (lf 34145369166) (lf 13040393745) (lf 13040393745)) (node (lf 64874163) (lf 32785885196) (lf 64874163) (lf 64874163))) (node (node (lf 12389946041476) (lf 11839088900112) (lf 12389946041476) (lf 12389946041476)) (node (lf 24340417173) (lf 24203257896) (lf 24340417173) (lf 24340417173)) (node (lf 114375) (lf 15346760698894) (lf 114375) (lf 114375)) (node (lf 206083) (lf 31714236436) (lf 206083) (lf 206083)))) (node (node (node (lf 18092549) (lf 210231) (lf 8315216164049956) (lf 18092549)) (node (lf 8034428933981316) (lf 7470652178059288) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 66940575) (lf 55617582) (lf 66940575) (lf 66940575)) (node (lf 58987) (lf 15349720840234) (lf 58987) (lf 58987))) (node (node (lf 7048439726935172) (lf 200035) (lf 8317829383233586) (lf 7048439726935172)) (node (lf 8200149517) (lf 13766462820380) (lf 8200149517) (lf 8200149517)) (node (lf 10891856397) (lf 17482160576570) (lf 10891856397) (lf 10891856397)) (node (lf 62248619) (lf 5850382196022280) (lf 62248619) (lf 62248619))) (node (node (lf 10876100105) (lf 28505319470) (lf 10876100105) (lf 10876100105)) (node (lf 5478632320136138768) (lf 21221628958) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 30253883025) (lf 14521856968712) (lf 30253883025) (lf 30253883025)) (node (lf 32943483573) (lf 6626363069977612) (lf 32943483573) (lf 32943483573))) (node (node (lf 48049799) (lf 6766963657297936) (lf 48049799) (lf 48049799)) (node (lf 15986880039) (lf 7473128226723880) (lf 15986880039) (lf 15986880039)) (node (lf 23368217) (lf 14522128550932) (lf 23368217) (lf 23368217)) (node (lf 197903) (lf 12939141607444) (lf 197903) (lf 197903)))) (node (node (node (lf 51726981) (lf 213313) (lf 8316453114640420) (lf 51726981)) (node (lf 86569) (lf 24199063576) (lf 86569) (lf 86569)) (node (lf 102083) (lf 47215668) (lf 102083) (lf 102083)) (node (lf 100003) (lf 16795918460976) (lf 100003) (lf 100003))) (node (node (lf 72205) (lf 213369) (lf 72205) (lf 72205)) (node (lf 31859235499) (lf 26862443548) (lf 31859235499) (lf 31859235499)) (node (lf 29715958413) (lf 7895481355115584) (lf 29715958413) (lf 29715958413)) (node (lf 31871047852) (lf 6274106492733448) (lf 31871047852) (lf 31871047852))) (node (node (lf 23794621065) (lf 14594341644352) (lf 23794621065) (lf 23794621065)) (node (lf 5516420680164066322) (lf 41448478) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 108179) (lf 16383591111688) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 8317824282959884) (lf 66973367) (lf 66973367))) (node (node (lf 8141339) (lf 6767788291024912) (lf 8141339) (lf 8141339)) (node (lf 8739122713) (lf 45118508) (lf 8739122713) (lf 8739122713)) (node (lf 63051) (lf 58545194) (lf 63051) (lf 63051)) (node (lf 218393) (lf 22860551206) (lf 218393) (lf 218393)))) (node (node (node (lf 6977933276680327) (lf 212301) (lf 7331290957248550) (lf 6977933276680327)) (node (lf 46486183) (lf 7050088977301528) (lf 46486183) (lf 46486183)) (node (lf 8036632260609156) (lf 34138553396) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 31730751544) (lf 64342725) (lf 64342725))) (node (node (lf 27560059533) (lf 51191824) (lf 27560059533) (lf 27560059533)) (node (lf 8316454742345868) (lf 17066889341980) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 28105870991) (lf 8951425916250184) (lf 28105870991) (lf 28105870991)) (node (lf 56941) (lf 6624438924614668) (lf 56941) (lf 56941))) (node (node (lf 7400970914441363) (lf 55658068) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7126927893) (lf 33327476766) (lf 7126927893) (lf 7126927893)) (node (lf 61017) (lf 29967282188) (lf 61017) (lf 61017)) (node (lf 66975471) (lf 6626363338413070) (lf 66975471) (lf 66975471))) (node (node (lf 81439) (lf 8739762410133520) (lf 81439) (lf 81439)) (node (lf 5624718865320142888) (lf 14180391872558) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 104091) (lf 15346766466084) (lf 104091) (lf 104091)) (node (lf 202021) (lf 46166064) (lf 202021) (lf 202021))))) (node (node (node (node (lf 83591) (lf 198961) (lf 31726819396) (lf 83591)) (node (lf 5263726380768838660) (lf 39860248) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5694805928496355356) (lf 17069305270318) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 130783) (lf 29974097958) (lf 130783) (lf 130783))) (node (node (lf 22722974343) (lf 210267) (lf 8316454725253168) (lf 22722974343)) (node (lf 8200149547) (lf 11840967949340) (lf 8200149547) (lf 8200149547)) (node (lf 54891145) (lf 33333768246) (lf 54891145) (lf 54891145)) (node (lf 33346406600) (lf 16795926849616) (lf 33346406600) (lf 33346406600))) (node (node (lf 27824823943) (lf 45172268) (lf 27824823943) (lf 27824823943)) (node (lf 12869161) (lf 54041628) (lf 12869161) (lf 12869161)) (node (lf 10891858449) (lf 34146942036) (lf 10891858449) (lf 10891858449)) (node (lf 16271067733) (lf 6274107029604364) (lf 16271067733) (lf 16271067733))) (node (node (lf 14592728181380) (lf 13213483677712) (lf 14592728181380) (lf 14592728181380)) (node (lf 32932981413) (lf 7471616398224424) (lf 32932981413) (lf 32932981413)) (node (lf 102039) (lf 14523737596942) (lf 102039) (lf 102039)) (node (lf 220075) (lf 11289873106964) (lf 220075) (lf 220075)))) (node (node (node (lf 9710085) (lf 201017) (lf 7330466055086116) (lf 9710085)) (node (lf 5298136284355380230) (lf 6415395885439000) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34141727902) (lf 17484844941358) (lf 34141727902) (lf 34141727902)) (node (lf 124645) (lf 15348380230704) (lf 124645) (lf 124645))) (node (node (lf 3938827) (lf 199021) (lf 16380497262648) (lf 3938827)) (node (lf 14645746213) (lf 44060700) (lf 14645746213) (lf 14645746213)) (node (lf 5984022775292528652) (lf 58769466) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65918635) (lf 7328538151626760) (lf 65918635) (lf 65918635))) (node (node (lf 10884489741) (lf 83502) (lf 10884489741) (lf 10884489741)) (node (lf 25950507665) (lf 17063668112414) (lf 25950507665) (lf 25950507665)) (node (lf 30253879953) (lf 14523467587592) (lf 30253879953) (lf 30253879953)) (node (lf 8742593090398388) (lf 6908250365648908) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 9855475836790792) (lf 8948394743058448) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 10915271776422934) (lf 8740315387177000) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 65385173) (lf 28358766612) (lf 65385173) (lf 65385173)) (node (lf 216337) (lf 8316450967156756) (lf 216337) (lf 216337)))) (node (node (node (lf 10228231) (lf 222127) (lf 6204154091426854) (lf 10228231)) (node (lf 7663276583) (lf 7049401782529048) (lf 7663276583) (lf 7663276583)) (node (lf 5840188786643076100) (lf 8738942608244788) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625477) (lf 14525089216562) (lf 28625477) (lf 28625477))) (node (node (lf 10342375949) (lf 213919) (lf 10342375949) (lf 10342375949)) (node (lf 31856089765) (lf 23580) (lf 31856089765) (lf 31856089765)) (node (lf 8317833031813260) (lf 8741143242129472) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29152847) (lf 8314937528044552) (lf 29152847) (lf 29152847))) (node (node (lf 12114126772360) (lf 17068242825280) (lf 12114126772360) (lf 12114126772360)) (node (lf 16654588274338) (lf 7894514719031326) (lf 16654588274338) (lf 16654588274338)) (node (lf 15725791765) (lf 14519710525452) (lf 15725791765) (lf 15725791765)) (node (lf 31779385) (lf 22854259726) (lf 31779385) (lf 31779385))) (node (node (lf 41760403) (lf 8949356815739920) (lf 41760403) (lf 41760403)) (node (lf 16255315481) (lf 7473128763594796) (lf 16255315481) (lf 16255315481)) (node (lf 114397) (lf 108088) (lf 114397) (lf 114397)) (node (lf 215325) (lf 25276479526) (lf 215325) (lf 215325)))) (node (node (node (lf 5509485063) (lf 213327) (lf 8315629286219818) (lf 5509485063)) (node (lf 44386953) (lf 7894513913724952) (lf 44386953) (lf 44386953)) (node (lf 54366919) (lf 14592978744374) (lf 54366919) (lf 54366919)) (node (lf 29150759) (lf 32804497464) (lf 29150759) (lf 29150759))) (node (node (lf 7189451020506244) (lf 39880216) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6589009423) (lf 33317483548) (lf 6589009423) (lf 6589009423)) (node (lf 7825252091006094) (lf 34143796296) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 56881) (lf 6624851241478156) (lf 56881) (lf 56881))) (node (node (lf 11416121877) (lf 58803808) (lf 11416121877) (lf 11416121877)) (node (lf 8202250773) (lf 12529507523624) (lf 8202250773) (lf 8202250773)) (node (lf 60999) (lf 14527763619852) (lf 60999) (lf 60999)) (node (lf 65121) (lf 6626913094231054) (lf 65121) (lf 65121))) (node (node (lf 19666394950670) (lf 27686640656) (lf 19666394950670) (lf 19666394950670)) (node (lf 16524801579) (lf 13768341875758) (lf 16524801579) (lf 16524801579)) (node (lf 25475669) (lf 14523743364132) (lf 25475669) (lf 25475669)) (node (lf 197927) (lf 31990012976) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 5639) (lf 214313) (lf 32795846706) (lf 5639)) (node (lf 20003) (lf 34129116176) (lf 20003) (lf 20003)) (node (lf 11056284544029722) (lf 26862449710) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 24418845) (lf 14526159292452) (lf 24418845) (lf 24418845))) (node (node (lf 9804456457) (lf 211285) (lf 8386822664648746) (lf 9804456457)) (node (lf 5370334616419582986) (lf 8950594840072216) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 102985) (lf 25817546806) (lf 102985) (lf 102985)) (node (lf 62770887) (lf 16383604743228) (lf 62770887) (lf 62770887))) (node (node (lf 6316368399) (lf 30107549724) (lf 6316368399) (lf 6316368399)) (node (lf 14910510607) (lf 14594320924700) (lf 14910510607) (lf 14910510607)) (node (lf 13040393805) (lf 30118297676) (lf 13040393805) (lf 13040393805)) (node (lf 41521) (lf 23659044876) (lf 41521) (lf 41521))) (node (node (lf 24333593235) (lf 66668158) (lf 24333593235) (lf 24333593235)) (node (lf 8201194005) (lf 14591099690024) (lf 8201194005) (lf 8201194005)) (node (lf 114393) (lf 16795909023756) (lf 114393) (lf 114393)) (node (lf 197891) (lf 22050523156) (lf 197891) (lf 197891)))) (node (node (node (lf 83603) (lf 199987) (lf 5992772710976548) (lf 83603)) (node (lf 24337795717) (lf 7188490004479000) (lf 24337795717) (lf 24337795717)) (node (lf 50428596) (lf 14596199980078) (lf 50428596) (lf 50428596)) (node (lf 15491736383696) (lf 16246160021542) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 22722978441) (lf 211297) (lf 12943168139314) (lf 22722978441)) (node (lf 14641550885) (lf 14177439071260) (lf 14641550885) (lf 14641550885)) (node (lf 54368971) (lf 14594320924730) (lf 54368971) (lf 54368971)) (node (lf 120427) (lf 16799551514734) (lf 120427) (lf 120427))) (node (node (lf 14177456430726) (lf 51147822) (lf 14177456430726) (lf 14177456430726)) (node (lf 8737020433) (lf 65073180) (lf 8737020433) (lf 8737020433)) (node (lf 21271057) (lf 14518635730952) (lf 21271057) (lf 21271057)) (node (lf 13096641922902068) (lf 6203875723856908) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 40185491) (lf 6062589015505936) (lf 40185491) (lf 40185491)) (node (lf 16792832795796) (lf 44069928) (lf 16792832795796) (lf 16792832795796)) (node (lf 23374409) (lf 16246153730062) (lf 23374409) (lf 23374409)) (node (lf 206089) (lf 12114506833940) (lf 206089) (lf 206089)))) (node (node (node (lf 43324037) (lf 219451) (lf 6908391025828900) (lf 43324037)) (node (lf 24606232199) (lf 13214557428760) (lf 24606232199) (lf 24606232199)) (node (lf 17068593) (lf 6767930561817652) (lf 17068593) (lf 17068593)) (node (lf 118467) (lf 14526162438192) (lf 118467) (lf 118467))) (node (node (lf 44898955) (lf 215409) (lf 8317830725410876) (lf 44898955)) (node (lf 25413638827) (lf 14041878648860) (lf 25413638827) (lf 25413638827)) (node (lf 28105348749) (lf 7261750335934528) (lf 28105348749) (lf 28105348749)) (node (lf 28613165) (lf 23926432776) (lf 28613165) (lf 28613165))) (node (node (lf 9575653213214728) (lf 47793718) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 13217941246096) (lf 7190002638284830) (lf 13217941246096) (lf 13217941246096)) (node (lf 15421267873936) (lf 29966233608) (lf 15421267873936) (lf 15421267873936)) (node (lf 33353271) (lf 6909074999375884) (lf 33353271) (lf 33353271))) (node (node (lf 20574972553) (lf 19342580752) (lf 20574972553) (lf 20574972553)) (node (lf 48058007) (lf 12530044394540) (lf 48058007) (lf 48058007)) (node (lf 65385161) (lf 16247765915668) (lf 65385161) (lf 65385161)) (node (lf 205077) (lf 23933772836) (lf 205077) (lf 205077)))) (node (node (node (lf 43848327) (lf 209221) (lf 7330466323521574) (lf 43848327)) (node (lf 7661177353) (lf 8949357889481752) (lf 7661177353) (lf 7661177353)) (node (lf 27567426181) (lf 27696077876) (lf 27567426181) (lf 27567426181)) (node (lf 121573) (lf 16383602121778) (lf 121573) (lf 121573))) (node (node (lf 4830535840238408708) (lf 217471) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31855037069) (lf 14592710305820) (lf 31855037069) (lf 31855037069)) (node (lf 10892383759) (lf 7895344989902920) (lf 10892383759) (lf 10892383759)) (node (lf 34288293583) (lf 6909074462504968) (lf 34288293583) (lf 34288293583))) (node (node (lf 13380115) (lf 14045659568200) (lf 13380115) (lf 13380115)) (node (lf 8202250803) (lf 27421874206) (lf 8202250803) (lf 8202250803)) (node (lf 32939281045) (lf 14522126453772) (lf 32939281045) (lf 32939281045)) (node (lf 33355323) (lf 5992632319232014) (lf 33355323) (lf 33355323))) (node (node (lf 8194894349) (lf 7050087903559696) (lf 8194894349) (lf 8194894349)) (node (lf 16255314473) (lf 8740315924047916) (lf 16255314473) (lf 16255314473)) (node (lf 114387) (lf 55418960) (lf 114387) (lf 114387)) (node (lf 213279) (lf 25277528106) (lf 213279) (lf 213279))))) (node (node (node (node (lf 69253) (lf 204075) (lf 61921336) (lf 69253)) (node (lf 85667) (lf 20413167640) (lf 85667) (lf 85667)) (node (lf 8740173341) (lf 29742) (lf 8740173341) (lf 8740173341)) (node (lf 30122813644) (lf 16383598451748) (lf 30122813644) (lf 30122813644))) (node (node (lf 4758336132710927364) (lf 218453) (lf 7330605104653360) (lf 4758336132710927364)) (node (lf 23130358922) (lf 8950869717981208) (lf 23130358922) (lf 23130358922)) (node (lf 11546532115680264) (lf 8739767510407222) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 65392329) (lf 16246167885892) (lf 65392329) (lf 65392329))) (node (node (lf 4866635141830415366) (lf 15415081746462) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 10633245968059406) (lf 17069305270300) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 21274185) (lf 8951426721556558) (lf 21274185) (lf 21274185)) (node (lf 32302643) (lf 26343409676) (lf 32302643) (lf 32302643))) (node (node (lf 28628560517) (lf 6765864145661968) (lf 28628560517) (lf 28628560517)) (node (lf 25414690469) (lf 17477328722984) (lf 25414690469) (lf 25414690469)) (node (lf 108231) (lf 58530830) (lf 108231) (lf 108231)) (node (lf 203659) (lf 38826004) (lf 203659) (lf 203659)))) (node (node (node (lf 3412485) (lf 208179) (lf 6204153822991396) (lf 3412485)) (node (lf 6345029317903492) (lf 6415121007530008) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50687647) (lf 17482429013038) (lf 50687647) (lf 50687647)) (node (lf 54885) (lf 16795915839526) (lf 54885) (lf 54885))) (node (node (lf 5921439234722948) (lf 220075) (lf 7331292567861298) (lf 5921439234722948)) (node (lf 8200149541) (lf 12529507520540) (lf 8200149541) (lf 8200149541)) (node (lf 105037) (lf 52465722) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 6624300948789256) (lf 62773995) (lf 62773995))) (node (node (lf 6581132813) (lf 27691621422) (lf 6581132813) (lf 6581132813)) (node (lf 17064489) (lf 8737290388000798) (lf 17064489) (lf 17064489)) (node (lf 28105874065) (lf 14519709476872) (lf 28105874065) (lf 28105874065)) (node (lf 33484557013) (lf 6204150601765900) (lf 33484557013) (lf 33484557013))) (node (node (lf 41758355) (lf 8736601314180112) (lf 41758355) (lf 41758355)) (node (lf 7664854567) (lf 25813876776) (lf 7664854567) (lf 7664854567)) (node (lf 31769177) (lf 16795909548046) (lf 31769177) (lf 31769177)) (node (lf 203021) (lf 12251945788436) (lf 203021) (lf 203021)))) (node (node (node (lf 51714693) (lf 207165) (lf 16239836557348) (lf 51714693)) (node (lf 15828072088710) (lf 12389922138136) (lf 15828072088710) (lf 15828072088710)) (node (lf 99907) (lf 8949361647578164) (lf 99907) (lf 99907)) (node (lf 120483) (lf 16247773255728) (lf 120483) (lf 120483))) (node (node (lf 44906123) (lf 207221) (lf 8601367288536124) (lf 44906123)) (node (lf 23264578189) (lf 24172846108) (lf 23264578189) (lf 23264578189)) (node (lf 29717011085) (lf 8739768852584512) (lf 29717011085) (lf 29717011085)) (node (lf 31871060172) (lf 31711090696) (lf 31871060172) (lf 31871060172))) (node (node (lf 23794622089) (lf 99898) (lf 23794622089) (lf 23794622089)) (node (lf 7933290003) (lf 24469072926) (lf 7933290003) (lf 7933290003)) (node (lf 109267) (lf 15352396292104) (lf 109267) (lf 109267)) (node (lf 65400503) (lf 8597924872222732) (lf 65400503) (lf 65400503))) (node (node (lf 14863981684872) (lf 17061789064208) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664855577) (lf 24204306476) (lf 7664855577) (lf 7664855577)) (node (lf 63069) (lf 55397414) (lf 63069) (lf 63069)) (node (lf 213273) (lf 27960320036) (lf 213273) (lf 213273)))) (node (node (node (lf 52240007) (lf 216393) (lf 12941557526566) (lf 52240007)) (node (lf 22726658697) (lf 14588952212504) (lf 22726658697) (lf 22726658697)) (node (lf 8036632798268098) (lf 8952247865622580) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64346853) (lf 28371355704) (lf 64346853) (lf 64346853))) (node (node (lf 27560057483) (lf 13216054804496) (lf 27560057483) (lf 27560057483)) (node (lf 8315629705185420) (lf 13768341875740) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 6020685853485730830) (lf 7895482428857416) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34154075342) (lf 8390116636153864) (lf 34154075342) (lf 34154075342))) (node (node (lf 47000211) (lf 53560908) (lf 47000211) (lf 47000211)) (node (lf 8201201189) (lf 28495620126) (lf 8201201189) (lf 8201201189)) (node (lf 8599858840176788) (lf 15348102357004) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 130687) (lf 6203875992292366) (lf 130687) (lf 130687))) (node (node (lf 9998691925767180) (lf 8738937776406544) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 16257413657) (lf 34136456236) (lf 16257413657) (lf 16257413657)) (node (lf 128723) (lf 62504558) (lf 128723) (lf 128723)) (node (lf 220447) (lf 31988440106) (lf 220447) (lf 220447))))) (node (node (node (node (lf 99973) (lf 219437) (lf 31724722236) (lf 99973)) (node (lf 5262036981152760836) (lf 14039194286104) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740170269) (lf 50364462) (lf 8740170269) (lf 8740170269)) (node (lf 48671) (lf 15348109172774) (lf 48671) (lf 48671))) (node (node (lf 4758337233298133508) (lf 214359) (lf 16791205081136) (lf 4758337233298133508)) (node (lf 31451858058) (lf 33325903896) (lf 31451858058) (lf 31451858058)) (node (lf 54891205) (lf 28501911606) (lf 54891205) (lf 54891205)) (node (lf 65391273) (lf 16246171031632) (lf 65391273) (lf 65391273))) (node (node (lf 27821153927) (lf 13426111840296) (lf 27821153927) (lf 27821153927)) (node (lf 12869165) (lf 53516316) (lf 12869165) (lf 12869165)) (node (lf 21274129) (lf 30120394836) (lf 21274129) (lf 21274129)) (node (lf 8813030826419378) (lf 5851894561392652) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14588969297028) (lf 19339425808) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930883237) (lf 12529508576296) (lf 32930883237) (lf 32930883237)) (node (lf 126687) (lf 15347297571854) (lf 126687) (lf 126687)) (node (lf 207763) (lf 32787982356) (lf 207763) (lf 207763)))) (node (node (node (lf 5511685) (lf 213303) (lf 6274934884556836) (lf 5511685)) (node (lf 8034429470852228) (lf 8737289582694424) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 50424990) (lf 17483234322478) (lf 50424990) (lf 50424990)) (node (lf 6381115388755739682) (lf 16247771682858) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771718) (lf 202083) (lf 13494268229688) (lf 7048439728771718)) (node (lf 14645748269) (lf 14041341775900) (lf 14645748269) (lf 14645748269)) (node (lf 14651005453) (lf 54041658) (lf 14651005453) (lf 14651005453)) (node (lf 65920747) (lf 6624438387743752) (lf 65920747) (lf 65920747))) (node (node (lf 10884489743) (lf 30107549742) (lf 10884489743) (lf 10884489743)) (node (lf 25950509737) (lf 13215362735134) (lf 25950509737) (lf 25950509737)) (node (lf 30253882057) (lf 15346490689544) (lf 30253882057) (lf 30253882057)) (node (lf 17075377129684) (lf 8315212942824460) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 6414433838244998) (lf 7259544870211600) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10911011033336854) (lf 27424495656) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 31765017) (lf 14523470733332) (lf 31765017) (lf 31765017)) (node (lf 211217) (lf 16237689073684) (lf 211217) (lf 211217)))) (node (node (node (lf 6907426824589445) (lf 215361) (lf 8386821859342372) (lf 6907426824589445)) (node (lf 6587436581) (lf 8949220450527256) (lf 6587436581) (lf 6587436581)) (node (lf 104131) (lf 7050092735397940) (lf 104131) (lf 104131)) (node (lf 8530729332999330) (lf 16797529073712) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 3896777227) (lf 215971) (lf 3896777227) (lf 3896777227)) (node (lf 31855040141) (lf 27669322780) (lf 31855040141) (lf 31855040141)) (node (lf 31863442061) (lf 27699223616) (lf 31863442061) (lf 31863442061)) (node (lf 16317982808236) (lf 6625950216243208) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 28089588361) (lf 14594751899712) (lf 28089588361) (lf 28089588361)) (node (lf 5516420955041973266) (lf 17475986551838) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 109141) (lf 16385201724424) (lf 109141) (lf 109141)) (node (lf 8953906156129462) (lf 8390117173024780) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 15481371) (lf 7190000759236624) (lf 15481371) (lf 15481371)) (node (lf 16257413687) (lf 25814925356) (lf 16257413687) (lf 16257413687)) (node (lf 38427) (lf 55402544) (lf 38427) (lf 38427)) (node (lf 220441) (lf 23665860646) (lf 220441) (lf 220441)))) (node (node (node (lf 70153) (lf 216397) (lf 8316453383075878) (lf 70153)) (node (lf 44387977) (lf 7190826466705432) (lf 44387977) (lf 44387977)) (node (lf 8036632797480068) (lf 13218583966774) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 31733897272) (lf 64342693) (lf 64342693))) (node (node (lf 27560057477) (lf 11565290770456) (lf 27560057477) (lf 27560057477)) (node (lf 6589011495) (lf 47737884) (lf 6589011495) (lf 6589011495)) (node (lf 32132931215) (lf 30117249096) (lf 32132931215) (lf 32132931215)) (node (lf 29153873) (lf 8313288797461516) (lf 29153873) (lf 29153873))) (node (node (lf 76309) (lf 55674452) (lf 76309) (lf 76309)) (node (lf 15717393957) (lf 34132786206) (lf 15717393957) (lf 15717393957)) (node (lf 45591) (lf 14525079255052) (lf 45591) (lf 45591)) (node (lf 17557085609182) (lf 8315213211259918) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10069194215795726) (lf 27418204176) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8202774059) (lf 14592710305838) (lf 8202774059) (lf 8202774059)) (node (lf 128667) (lf 15347303339044) (lf 128667) (lf 128667)) (node (lf 204069) (lf 25279100976) (lf 204069) (lf 204069))))) (node (node (node (node (lf 99975) (lf 201009) (lf 31998401616) (lf 99975)) (node (lf 5263726381305709572) (lf 17475181230104) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11122667829094444) (lf 52465710) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 114335) (lf 14525086070822) (lf 114335) (lf 114335))) (node (node (lf 27017941639) (lf 212315) (lf 8386823469955120) (lf 27017941639)) (node (lf 6588487181) (lf 21218475036) (lf 6588487181) (lf 6588487181)) (node (lf 56988297) (lf 8953897401511990) (lf 56988297) (lf 56988297)) (node (lf 33346406568) (lf 16386966215788) (lf 33346406568) (lf 33346406568))) (node (node (lf 10877042234502) (lf 51206188) (lf 10877042234502) (lf 10877042234502)) (node (lf 8737021457) (lf 17482429013020) (lf 8737021457) (lf 8737021457)) (node (lf 25469517) (lf 33344778336) (lf 25469517) (lf 25469517)) (node (lf 16271059509) (lf 11288799365132) (lf 16271059509) (lf 16271059509))) (node (node (lf 77335) (lf 14038120544272) (lf 77335) (lf 77335)) (node (lf 32932981397) (lf 8738253802859560) (lf 32932981397) (lf 32932981397)) (node (lf 126615) (lf 28357193742) (lf 126615) (lf 126615)) (node (lf 222127) (lf 6625951826855956) (lf 222127) (lf 222127)))) (node (node (node (lf 18098693) (lf 205113) (lf 8315628480913444) (lf 18098693)) (node (lf 5299825684777029154) (lf 7189452077160472) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 66677918) (lf 65073198) (lf 66677918) (lf 66677918)) (node (lf 117443) (lf 28366106672) (lf 117443) (lf 117443))) (node (node (lf 11278859) (lf 203117) (lf 16792815695928) (lf 11278859)) (node (lf 14641547789) (lf 17477328719900) (lf 14641547789) (lf 14641547789)) (node (lf 5984585725245949964) (lf 65073210) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 61707947) (lf 22047377416) (lf 61707947) (lf 61707947))) (node (node (lf 10884489737) (lf 99886) (lf 10884489737) (lf 10884489737)) (node (lf 25816291496) (lf 41442334) (lf 25816291496) (lf 25816291496)) (node (lf 15421268400328) (lf 15348101308424) (lf 15421268400328) (lf 15421268400328)) (node (lf 16868812368052) (lf 8315625259687948) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 9857674860046344) (lf 6415394811697168) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 48064167) (lf 28498241576) (lf 48064167) (lf 48064167)) (node (lf 56994457) (lf 14525081352212) (lf 56994457) (lf 56994457)) (node (lf 220433) (lf 8386819711858708) (lf 220433) (lf 220433)))) (node (node (node (lf 6036999) (lf 198981) (lf 6626366559638566) (lf 6036999)) (node (lf 6587436553) (lf 7190139271932952) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336398889988) (lf 25817022516) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 28625445) (lf 14526162962482) (lf 28625445) (lf 28625445))) (node (node (lf 10346570253) (lf 210303) (lf 10346570253) (lf 10346570253)) (node (lf 25413638797) (lf 34124356636) (lf 25413638797) (lf 25413638797)) (node (lf 8318658068976780) (lf 30115151936) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 33349199) (lf 6626362533106696) (lf 33349199) (lf 33349199))) (node (node (lf 7330463521249416) (lf 17068653080640) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8527149196461202) (lf 8738939655454750) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 6128983214411523140) (lf 15344344246284) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13237654830231608) (lf 23659569166) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 41760395) (lf 13213483693072) (lf 41760395) (lf 41760395)) (node (lf 8739121705) (lf 8739766168229932) (lf 8739121705) (lf 8739121705)) (node (lf 113363) (lf 114232) (lf 113363) (lf 113363)) (node (lf 217373) (lf 31987391526) (lf 217373) (lf 217373)))) (node (node (node (lf 9804452359) (lf 215375) (lf 6626916852327466) (lf 9804452359)) (node (lf 46486153) (lf 8738938850148376) (lf 46486153) (lf 46486153)) (node (lf 52792967) (lf 47739958) (lf 52792967) (lf 52792967)) (node (lf 122599) (lf 14526165583932) (lf 122599) (lf 122599))) (node (node (lf 14041896524426) (lf 51195928) (lf 14041896524426) (lf 14041896524426)) (node (lf 14911036967) (lf 29724) (lf 14911036967) (lf 14911036967)) (node (lf 8389164252632206) (lf 7895482965728332) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29139505) (lf 8313701114325004) (lf 29139505) (lf 29139505))) (node (node (lf 11422413333) (lf 58769475) (lf 11422413333) (lf 11422413333)) (node (lf 15719494197) (lf 22563806248) (lf 15719494197) (lf 15719494197)) (node (lf 36375) (lf 16246153205772) (lf 36375) (lf 36375)) (node (lf 65089) (lf 12938336301070) (lf 65089) (lf 65089))) (node (node (lf 41760399) (lf 28491950096) (lf 41760399) (lf 41760399)) (node (lf 11052023936472090) (lf 14180660309038) (lf 11052023936472090) (lf 11052023936472090)) (node (lf 25475661) (lf 28362960932) (lf 25475661) (lf 25475661)) (node (lf 200999) (lf 32795322416) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 9735) (lf 197931) (lf 49313848) (lf 9735)) (node (lf 22051) (lf 10878086297624) (lf 22051) (lf 22051)) (node (lf 96829) (lf 27669328942) (lf 96829) (lf 96829)) (node (lf 59095765) (lf 15352403632164) (lf 59095765) (lf 59095765))) (node (node (lf 9808650761) (lf 212309) (lf 12255703884848) (lf 9808650761)) (node (lf 5372024291182269986) (lf 7473126079240216) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 10890807817) (lf 7191380249055286) (lf 10890807817) (lf 10890807817)) (node (lf 62770855) (lf 16385215355964) (lf 62770855) (lf 62770855))) (node (node (lf 10611335695) (lf 83484) (lf 10611335695) (lf 10611335695)) (node (lf 14910508559) (lf 15418957791260) (lf 14910508559) (lf 14910508559)) (node (lf 21274189) (lf 33339535436) (lf 21274189) (lf 21274189)) (node (lf 25303559741488) (lf 23927481356) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 28628560531) (lf 66684542) (lf 28628560531) (lf 28628560531)) (node (lf 15719492133) (lf 15415736556584) (lf 15719492133) (lf 15719492133)) (node (lf 111303) (lf 16797519636492) (lf 111303) (lf 111303)) (node (lf 199555) (lf 22855832596) (lf 199555) (lf 199555)))) (node (node (node (lf 99987) (lf 202035) (lf 6626091413294116) (lf 99987)) (node (lf 30783394469) (lf 7258858749180952) (lf 30783394469) (lf 30783394469)) (node (lf 50428588) (lf 15420836846638) (lf 50428588) (lf 50428588)) (node (lf 30257297624) (lf 16247770634278) (lf 30257297624) (lf 30257297624))) (node (node (lf 27017945737) (lf 213345) (lf 14317562916914) (lf 27017945737)) (node (lf 8199099917) (lf 41434140) (lf 8199099917) (lf 8199099917)) (node (lf 61709003) (lf 15418957791290) (lf 61709003) (lf 61709003)) (node (lf 29153899) (lf 18826139656) (lf 29153899) (lf 29153899))) (node (node (lf 14177456166022) (lf 25787400238) (lf 14177456166022) (lf 14177456166022)) (node (lf 17064493) (lf 66649116) (lf 17064493) (lf 17064493)) (node (lf 25469457) (lf 15343269451784) (lf 25469457) (lf 25469457)) (node (lf 13096848483985460) (lf 11426238319628) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 41759383) (lf 6766276462525456) (lf 41759383) (lf 41759383)) (node (lf 16791892478100) (lf 7190828614189096) (lf 16791892478100) (lf 16791892478100)) (node (lf 31765077) (lf 16247764342798) (lf 31765077) (lf 31765077)) (node (lf 208137) (lf 6626776460582932) (lf 208137) (lf 208137)))) (node (node (node (lf 51712645) (lf 220475) (lf 8597240898675748) (lf 51712645)) (node (lf 31052354215) (lf 17062862806040) (lf 31052354215) (lf 31052354215)) (node (lf 21998972465200) (lf 7471618008837172) (lf 21998972465200) (lf 21998972465200)) (node (lf 118435) (lf 15350796159024) (lf 118435) (lf 118435))) (node (node (lf 53287563) (lf 218023) (lf 8388199470112828) (lf 53287563)) (node (lf 23801976461) (lf 14179318126620) (lf 23801976461) (lf 23801976461)) (node (lf 31863445133) (lf 7895069038252096) (lf 31863445133) (lf 31863445133)) (node (lf 12814616116631596) (lf 35680264) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 19499129481) (lf 51211318) (lf 19499129481) (lf 19499129481)) (node (lf 91699) (lf 8738115021727774) (lf 91699) (lf 91699)) (node (lf 108115) (lf 14525078206472) (lf 108115) (lf 108115)) (node (lf 65400563) (lf 7331287467587596) (lf 65400563) (lf 65400563))) (node (node (lf 20574709896) (lf 13213483686928) (lf 20574709896) (lf 20574709896)) (node (lf 16929599868054) (lf 15416273427500) (lf 16929599868054) (lf 16929599868054)) (node (lf 56988313) (lf 16383594257428) (lf 56988313) (lf 56988313)) (node (lf 206101) (lf 43020324) (lf 206101) (lf 206101)))) (node (node (node (lf 52236935) (lf 211273) (lf 12254361707558) (lf 52236935)) (node (lf 7663276553) (lf 13214557434904) (lf 7663276553) (lf 7663276553)) (node (lf 28641168005) (lf 28501387316) (lf 28641168005) (lf 28641168005)) (node (lf 125669) (lf 16795918985266) (lf 125669) (lf 125669))) (node (node (lf 4830535840239196676) (lf 221567) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 31859235469) (lf 47212572) (lf 31859235469) (lf 31859235469)) (node (lf 6020685853485732934) (lf 8739769926326344) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288291535) (lf 7331286930716680) (lf 34288291535) (lf 34288291535))) (node (node (lf 4938833749578622995) (lf 14595423774792) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 7664330277) (lf 8950870523287582) (lf 7664330277) (lf 7664330277)) (node (lf 8600134121530564) (lf 15346760174604) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66975475) (lf 6274107298039822) (lf 66975475) (lf 66975475))) (node (node (lf 9996488740972556) (lf 7190825392963600) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16255314457) (lf 28499290156) (lf 16255314457) (lf 16255314457)) (node (lf 114379) (lf 61974124) (lf 114379) (lf 114379)) (node (lf 215327) (lf 26351274026) (lf 215327) (lf 215327))))) (node (node (node (node (lf 71301) (lf 207147) (lf 64022584) (lf 71301)) (node (lf 87715) (lf 12527360030744) (lf 87715) (lf 87715)) (node (lf 8202775085) (lf 14594320924718) (lf 8202775085) (lf 8202775085)) (node (lf 49759) (lf 16385209064484) (lf 49759) (lf 49759))) (node (node (lf 4758337232222555140) (lf 221525) (lf 8597242509288496) (lf 4758337232222555140)) (node (lf 31452124834) (lf 27688737816) (lf 31452124834) (lf 31452124834)) (node (lf 11546532115679240) (lf 27428165686) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 65392297) (lf 16247778498628) (lf 65392297) (lf 65392297))) (node (node (lf 21378702987) (lf 42810398) (lf 21378702987) (lf 21378702987)) (node (lf 90673) (lf 52465692) (lf 90673) (lf 90673)) (node (lf 10892382737) (lf 30118821966) (lf 10892382737) (lf 10892382737)) (node (lf 64875251) (lf 31712139276) (lf 64875251) (lf 64875251))) (node (node (lf 28635902613) (lf 8736188997316624) (lf 28635902613) (lf 28635902613)) (node (lf 25414690453) (lf 12392069621800) (lf 25414690453) (lf 25414690453)) (node (lf 126675) (lf 14521858541582) (lf 126675) (lf 126675)) (node (lf 204035) (lf 25271760916) (lf 204035) (lf 204035)))) (node (node (node (lf 5509637) (lf 211253) (lf 11704337454116) (lf 5509637)) (node (lf 8034429471640226) (lf 11565288411160) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 66945719) (lf 15421642156078) (lf 66945719) (lf 66945719)) (node (lf 54887) (lf 15348110221354) (lf 54887) (lf 54887))) (node (node (lf 7047339141565572) (lf 221537) (lf 8386823738390578) (lf 7047339141565572)) (node (lf 6588484109) (lf 22563803164) (lf 6588484109) (lf 6588484109)) (node (lf 14649955909) (lf 17069842143290) (lf 14649955909) (lf 14649955909)) (node (lf 65919723) (lf 8313150821636104) (lf 65919723) (lf 65919723))) (node (node (lf 10876100109) (lf 27700010030) (lf 10876100109) (lf 10876100109)) (node (lf 12866065) (lf 22590017566) (lf 12866065) (lf 12866065)) (node (lf 30253883081) (lf 55382024) (lf 30253883081) (lf 30253883081)) (node (lf 33484556981) (lf 6274519346467852) (lf 33484556981) (lf 33484556981))) (node (node (lf 48049811) (lf 21244165136) (lf 48049811) (lf 48049811)) (node (lf 15986880051) (lf 8739490753450024) (lf 15986880051) (lf 15986880051)) (node (lf 25473561) (lf 55388180) (lf 25473561) (lf 25473561)) (node (lf 206093) (lf 6626913899537428) (lf 206093) (lf 206093)))) (node (node (node (lf 43330181) (lf 209815) (lf 16789594468388) (lf 43330181)) (node (lf 8104935117636742) (lf 6767789364766744) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 35395) (lf 13218315531316) (lf 35395) (lf 35395)) (node (lf 124611) (lf 16383601597488) (lf 124611) (lf 124611))) (node (node (lf 53302923) (lf 209269) (lf 8317831799152708) (lf 53302923)) (node (lf 31855040165) (lf 15227932) (lf 31855040165) (lf 31855040165)) (node (lf 31864494733) (lf 27430787136) (lf 31864494733) (lf 31864494733)) (node (lf 31871060140) (lf 31979527176) (lf 31871060140) (lf 31871060140))) (node (node (lf 28089589385) (lf 13770118172736) (lf 28089589385) (lf 28089589385)) (node (lf 5514450355327091730) (lf 14589757518878) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 108227) (lf 16246152157192) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 8316999649232908) (lf 64874167) (lf 64874167))) (node (node (lf 29031214216) (lf 37772304) (lf 29031214216) (lf 29031214216)) (node (lf 16255315509) (lf 12530045447212) (lf 16255315509) (lf 16255315509)) (node (lf 47643) (lf 58543142) (lf 47643) (lf 47643)) (node (lf 214297) (lf 31718430756) (lf 214297) (lf 214297)))) (node (node (node (lf 43855495) (lf 221513) (lf 14315952304166) (lf 43855495)) (node (lf 44388005) (lf 17062862812184) (lf 44388005) (lf 44388005)) (node (lf 7473132551373956) (lf 33333243956) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245573) (lf 28374507576) (lf 62245573) (lf 62245573))) (node (node (lf 23257750149) (lf 13426105548816) (lf 23257750149) (lf 23257750149)) (node (lf 8316454742348940) (lf 14043220831260) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 32132931275) (lf 27701320776) (lf 32132931275) (lf 32132931275)) (node (lf 34154073294) (lf 19095624716) (lf 34154073294) (lf 34154073294))) (node (node (lf 47001235) (lf 53577292) (lf 47001235) (lf 47001235)) (node (lf 8201201173) (lf 8951420279105566) (lf 8201201173) (lf 8201201173)) (node (lf 8600133718083732) (lf 14523737072652) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 13449173917031518) (lf 11426506755086) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 5119330265992800268) (lf 25807585296) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16255308313) (lf 13768073439278) (lf 16255308313) (lf 16255308313)) (node (lf 108187) (lf 64071284) (lf 108187) (lf 108187)) (node (lf 198949) (lf 32793749546) (lf 198949) (lf 198949))))) (node (node (node (node (lf 71303) (lf 216367) (lf 31993158716) (lf 71303)) (node (lf 5263726381306497570) (lf 14588952197144) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8740166173) (lf 14595394670638) (lf 8740166173) (lf 8740166173)) (node (lf 115423) (lf 14523743888422) (lf 115423) (lf 115423))) (node (node (lf 20573393543) (lf 217431) (lf 6909079831214128) (lf 20573393543)) (node (lf 88621) (lf 8953893374980120) (lf 88621) (lf 88621)) (node (lf 52791945) (lf 8951423500331062) (lf 52791945) (lf 52791945)) (node (lf 60134057) (lf 16383609986128) (lf 60134057) (lf 60134057))) (node (node (lf 27824824975) (lf 44123688) (lf 27824824975) (lf 27824824975)) (node (lf 8737021481) (lf 17482160576540) (lf 8737021481) (lf 8737021481)) (node (lf 13040392777) (lf 8952252160589908) (lf 13040392777) (lf 13040392777)) (node (lf 125557) (lf 5992632050796556) (lf 125557) (lf 125557))) (node (node (lf 14592728181394) (lf 12526286288912) (lf 14592728181394) (lf 14592728181394)) (node (lf 32930883221) (lf 6767928951204904) (lf 32930883221) (lf 32930883221)) (node (lf 114327) (lf 14523469160462) (lf 114327) (lf 114327)) (node (lf 208131) (lf 6203739358644244) (lf 208131) (lf 208131)))) (node (node (node (lf 9705989) (lf 214327) (lf 12116654317604) (lf 9705989)) (node (lf 7394316839) (lf 22588444696) (lf 7394316839) (lf 7394316839)) (node (lf 66683062) (lf 17072526508078) (lf 66683062) (lf 66683062)) (node (lf 118501) (lf 16385210637354) (lf 118501) (lf 118501))) (node (node (lf 7048439728771716) (lf 207203) (lf 14318905096248) (lf 7048439728771716)) (node (lf 14642600461) (lf 14591099686940) (lf 14642600461) (lf 14642600461)) (node (lf 14649952781) (lf 55617594) (lf 14649952781) (lf 14649952781)) (node (lf 62772939) (lf 19899885576) (lf 62772939) (lf 62772939))) (node (node (lf 6581131785) (lf 30115938350) (lf 6581131785) (lf 6581131785)) (node (lf 23801975441) (lf 13765120646174) (lf 23801975441) (lf 23801975441)) (node (lf 28105347729) (lf 14522125405192) (lf 28105347729) (lf 28105347729)) (node (lf 17075377129652) (lf 12113433092108) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 78361) (lf 7892863572529168) (lf 78361) (lf 78361)) (node (lf 10915271776429094) (lf 8739903070313512) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 59093717) (lf 15348104454164) (lf 59093717) (lf 59093717)) (node (lf 213265) (lf 16787446984724) (lf 213265) (lf 213265)))) (node (node (node (lf 69127) (lf 219457) (lf 8597928093448228) (lf 69127)) (node (lf 7661178405) (lf 12527361092632) (lf 7661178405) (lf 7661178405)) (node (lf 100933) (lf 7190830224801844) (lf 100933) (lf 100933)) (node (lf 117349) (lf 28366630962) (lf 117349) (lf 117349))) (node (node (lf 3896777221) (lf 199555) (lf 3896777221) (lf 3896777221)) (node (lf 25413638821) (lf 28476202012) (lf 25413638821) (lf 25413638821)) (node (lf 8318658068976836) (lf 7895893671979072) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31869474988) (lf 8314800089090056) (lf 31869474988) (lf 31869474988))) (node (node (lf 28097979021) (lf 15418975371328) (lf 28097979021) (lf 28097979021)) (node (lf 32662973107) (lf 7050089782607902) (lf 32662973107) (lf 32662973107)) (node (lf 11967695381) (lf 16795907975176) (lf 11967695381) (lf 11967695381)) (node (lf 127609) (lf 8601223407130636) (lf 127609) (lf 127609))) (node (node (lf 15482395) (lf 24196966416) (lf 15482395) (lf 15482395)) (node (lf 7664849433) (lf 7191378906877996) (lf 7664849433) (lf 7664849433)) (node (lf 63003) (lf 58548272) (lf 63003) (lf 63003)) (node (lf 211229) (lf 23934297126) (lf 211229) (lf 211229)))) (node (node (node (lf 3359904263) (lf 218445) (lf 8386822127777830) (lf 3359904263)) (node (lf 23800924809) (lf 7261195211407384) (lf 23800924809) (lf 23800924809)) (node (lf 101959) (lf 13768341877814) (lf 101959) (lf 101959)) (node (lf 60132005) (lf 31999188024) (lf 60132005) (lf 60132005))) (node (node (lf 11839114384516) (lf 15415080173592) (lf 11839114384516) (lf 11839114384516)) (node (lf 6589011471) (lf 25786610716) (lf 6589011471) (lf 6589011471)) (node (lf 32132402831) (lf 33338486856) (lf 32132402831) (lf 32132402831)) (node (lf 29153841) (lf 19900934156) (lf 29153841) (lf 29153841))) (node (node (lf 11416119827) (lf 17483252431956) (lf 11416119827) (lf 11416119827)) (node (lf 15717393941) (lf 23129511976) (lf 15717393941) (lf 15717393941)) (node (lf 42567) (lf 14526153000972) (lf 42567) (lf 42567)) (node (lf 65145) (lf 6274931931766798) (lf 65145) (lf 65145))) (node (node (lf 19666394952726) (lf 8950868644239376) (lf 19666394952726) (lf 19666394952726)) (node (lf 8202774043) (lf 47212590) (lf 8202774043) (lf 8202774043)) (node (lf 8811378329097370) (lf 14523474927652) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 207141) (lf 26352846896) (lf 207141) (lf 207141))))) (node (node (node (node (lf 75403) (lf 203057) (lf 32803711056) (lf 75403)) (node (lf 24338846373) (lf 10878090492952) (lf 24338846373) (lf 24338846373)) (node (lf 11122461266434076) (lf 17481623703598) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 115297) (lf 15349719791654) (lf 115297) (lf 115297))) (node (node (lf 20573393541) (lf 215387) (lf 8597929704060976) (lf 20573393541)) (node (lf 14642600491) (lf 12528165338140) (lf 14642600491) (lf 14642600491)) (node (lf 7614145052117128) (lf 34139077686) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 30929948840) (lf 16386969361516) (lf 30929948840) (lf 30929948840))) (node (node (lf 7258857692533894) (lf 24201947182) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 17064495) (lf 55617564) (lf 17064495) (lf 17064495)) (node (lf 21273105) (lf 34150087776) (lf 21273105) (lf 21273105)) (node (lf 15729994293) (lf 6625950753114124) (lf 15729994293) (lf 15729994293))) (node (node (lf 8139287) (lf 17061789054992) (lf 8139287) (lf 8139287)) (node (lf 32930876053) (lf 24471694376) (lf 32930876053) (lf 32930876053)) (node (lf 8670640303869078) (lf 29967806478) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 198921) (lf 8314801699702804) (lf 198921) (lf 198921)))) (node (node (node (lf 18106885) (lf 210235) (lf 8597103459721252) (lf 18106885)) (node (lf 5299825134215644166) (lf 7470927055968280) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 98881) (lf 17488066179118) (lf 98881) (lf 98881)) (node (lf 117411) (lf 29976719408) (lf 117411) (lf 117411))) (node (node (lf 11279883) (lf 207213) (lf 7331843665856572) (lf 11279883)) (node (lf 14645746189) (lf 23097530396) (lf 14645746189) (lf 14645746189)) (node (lf 5984586550283113484) (lf 17488066179130) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8812479994762410) (lf 22315813896) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4902734445166467080) (lf 13426114986036) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 23801712784) (lf 17475986545694) (lf 23801712784) (lf 23801712784)) (node (lf 14390073069712) (lf 14523736024072) (lf 14390073069712) (lf 14390073069712)) (node (lf 17075373451444) (lf 8597100238495756) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 9857679021583380) (lf 7048713514014736) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 48064151) (lf 30108860456) (lf 48064151) (lf 48064151)) (node (lf 59093705) (lf 14526155098132) (lf 59093705) (lf 59093705)) (node (lf 214291) (lf 8387369467676692) (lf 214291) (lf 214291)))) (node (node (node (lf 10231303) (lf 202053) (lf 6274935152992294) (lf 10231303)) (node (lf 7661178377) (lf 7471614250740760) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336935760900) (lf 7191379980619828) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722629) (lf 14527773581362) (lf 30722629) (lf 30722629))) (node (node (lf 10346576397) (lf 211867) (lf 10346576397) (lf 10346576397)) (node (lf 31856089741) (lf 24174422044) (lf 31856089741) (lf 31856089741)) (node (lf 8318657665534092) (lf 33336389696) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 33349167) (lf 6626774849970184) (lf 33349167) (lf 33349167))) (node (node (lf 14317311564936) (lf 50364451) (lf 14317311564936) (lf 14317311564936)) (node (lf 16654319568018) (lf 25811255326) (lf 16654319568018) (lf 16654319568018)) (node (lf 6128138514200037396) (lf 55384076) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400565) (lf 25270188046) (lf 65400565) (lf 65400565))) (node (node (lf 21247108234) (lf 13763241604112) (lf 21247108234) (lf 21247108234)) (node (lf 8739121689) (lf 27425544236) (lf 8739121689) (lf 8739121689)) (node (lf 113355) (lf 55408700) (lf 113355) (lf 113355)) (node (lf 218397) (lf 23666909226) (lf 218397) (lf 218397)))) (node (node (node (lf 9808646663) (lf 216399) (lf 12942094397482) (lf 9808646663)) (node (lf 12117354301576) (lf 25809682456) (lf 12117354301576) (lf 12117354301576)) (node (lf 60661447) (lf 7190830493237302) (lf 60661447) (lf 60661447)) (node (lf 126695) (lf 14527776202812) (lf 126695) (lf 126695))) (node (node (lf 14041895736452) (lf 26216517660) (lf 14041895736452) (lf 14041895736452)) (node (lf 14911036943) (lf 13769684058140) (lf 14911036943) (lf 14911036943)) (node (lf 8389164117101710) (lf 8739907902151756) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 55889) (lf 22048425996) (lf 55889) (lf 55889))) (node (node (lf 11422415381) (lf 58820192) (lf 11422415381) (lf 11422415381)) (node (lf 7664323093) (lf 13216704912424) (lf 7664323093) (lf 7664323093)) (node (lf 60951) (lf 16247763818508) (lf 60951) (lf 60951)) (node (lf 62049) (lf 7331287736023054) (lf 62049) (lf 62049))) (node (node (lf 41758351) (lf 30102568976) (lf 41758351) (lf 41758351)) (node (lf 11056284680610858) (lf 14592978742318) (lf 11056284680610858) (lf 11056284680610858)) (node (lf 25475613) (lf 29973573668) (lf 25475613) (lf 25475613)) (node (lf 202023) (lf 46690354) (lf 202023) (lf 202023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5643730ba435915c9ea0916453053a1f1469e1ee469644f04f812e014644b1dca447200a44341aa43f46d908190eca9222c8ab9419d1be41964372e18c4d448d1be4488b0190cc6da7e350b342d90b190bd1ca43fd18e43f642b0428381909c2f60df642306d9e1d62dce861e798b5907c6920e8641b08ba1d5905cd0634f64133a68ec1903c10a0de640b335845d901cb562918c418b7ca9a8b74fdb42d8fd9900e00e80c87027e44c4b3048a72312506f46a906d8ffd1528fed1aa3e7519346891918eac3428fe63a730783ae310914a46f833e8e94fc78ea8fc58fecb5e30783ae8f283ed8fdced23b38ca98fcc03e07f63ef182a1392b5ca9a3058ad58faca9a2b54acf2308acd8f9ccca36763e32a68acd8f7c2da1ac63db0ea881a0f563d70f5a3d33ec8f998f3c3a60cfa34e0fb63cb872837d05bc33e8e3416b05a801a05b63c733ea3c33328d3d8efce563978ca98eec2f68dbca928db63b71a48fd60e8915a42263b32e483958ebc79a1dc63ab46f91498e9cfc60fb63a32e4a35d8e4cc2e8e4639f0ee821e100637b2d48a928de639b45690ad46ed1be46e639709583d18e4cb763038c4d8e3cc2a0eb83ed8e2c91e443d10e8e1d1b643463832e4a365444d1aa444637f46d91c18decac20dfa37744391b63e6637344391b63f2636f2b0a36b44491aa3ed83d58d9c34e0e5636333e8ee98d7c3560e5635b083828535aca9a3968d6a32a63574568fd53ecd1b63ec63530e9a1ba8d3c3d68d2cfc646f8fad36bcc2e36b63473a4a343398a33f2dd8ec18cecb5e310443301f8431889cc162308ad1345c18a8894d133458d122cf633735c8dd18cccc9a32080ca126632f02481fd3e9d15a3e9632b3328d39168ccce34e4527107818a1688525898c592898632714b8d9d8c8ccda367631f0a481ed8c0cd068c0631b0668bed8c5cd661474203062851907ec1fa00782018c4cc82367630f2e28b3d8c2cb920e663073898ec18c0c0d6128625731da2558bfccca34184e634e62fb108877a34184e6125472f108872d8bdcce639b62f335685e18bbcd56182817e14462eb34184e68a1509746190958b9ccfa374472f0b6872e88c62e305f860214462df3038ad58b6c19614862d74038fdd8b4c01a08e50c745190c55c8e27e3f755575c8971e20695558b3cd5236348fb23e80518b2c89e2ad88b98b1c406330870e10b62c305d825a07062bf3338d3d87dc0a22b28331467c0a287d4f333cc919d8aecd5a3674f5746c8f558adc85e37462b33248dd13c2cf0a00562af09686658aac40a1d686a13fdcff646b90361994f133c480158a9cce236743ff0ff823923ac8a226a88e98a8c89e32f8ab622f629f105809e1cc8469411c52e2278daa32f8ab62568f0e22f4fab46b90453cecf3a3ea519b2f889b93cacf2a466629b22888e98a5c0e22cf629333e8d3d8a2ccfa34e624b430919746191953c8c4168924f0f0b28e1610490ba4308f0e3c890463e291968a286a58a3c7b6391628b39187b60c1628703584998a0c492125802e3208529460cf32460627f46b8ff53ffc4160298cee1194f1b3c68ffd89ed02245ccc6a3cc9171036c8a603689ee342890589dcd521434d633578d622fb62733fe901346c9011270c4d6105a2721188c6e31c89c189cc01a007849a320852189bc2ca1a750533c8905189ac3ca05e854e20d850a899d00e42462633598d9d897d00e3d4625b22880a633b88e1895cc92367625322880a633b88e53e3cd661494f2b3ca8f8d403d1ae403624f3ad8e45412d1b2412624b3358461891c41200380ae1a98756127624313ca22d270c49a00b852126dc9c22ef89b588fd17e3634f5f4518f5d88ec88658562373d690bf46890bd88cce221af622f10580a633b846188acab651f4fe74688fe535eccba01d8439067cd7a067852545acf1a45a8c69889cd721484daf3038b6e3124da73698c7236b622310380be180847d887cf6a886d1be3f1424b3348d35091c24600b8249516c7d61ea87da51662171ec87de52c621313f8cd634d620f0658d6614a620b3568de1436d18e4364d4730b8b7e29d8c49350cd4631b8d41881cc2e2a68b6e2cf620330b8b8231361ff1028406103a04987ecd723755c8f7239c8a2cf61f72288aca33988e950fc20a50f4d6b35b8d6a2fb544f2e3839950fd43e084944d87ccb8e0e761ef46d910d87acc062af83d2879d112878d1aa3ed61df3ec91b6453510325189753cdcf3644061db2df8c2e297a1d22ef8c45875cc3223d894a29489f5874c8f630b8a5e27d5d8b30b8a6a3048c4575fdd8e75f875a7624ddf35c8529376cdde3208dd9873c382872cfc646f8f95871cb920e743a30ea8822200438f0e88b160e361c33338d3586fc66228f81b60a061bb30a83a686d58b71a48771624c6922048715530c89e2908a3a22d54a35289892641879a62d54a353e94c21e494a1624c7be1e9989186dc3460fb61b3061818e2fb61af0b686b986ac40610c61a702481f1) (ReplayFast.packedGroup 6 0x624c33e083837a8fe989196ae1ee2b065a723c820e9689891954e5522b065a34358919967cb7e313659b2f889bd965ceea36c83f6275a59343f8fd1963c99e07d64ab38ba4a98ddc08e02089b53a7c09207b4e2b8dd8375253c94e32a46af3a786ae38a658b333a1c23218e69961c91e443d10e2ae58933f390fa624658323d89f595fc95226c657b0d087b60e0657723c89d195cc08e237436706081fd0d7c3660d7656f0cf83a60fa49cf90b89cd95ad0ea44551a730088b2469a4f58e1c9128e18971959c2d610051c73df91c63b74e7f37089d939cce7e31d8e71958cb82315655f2ea89d1956cade89687511fcc7f243263a730282f690988b28e9513b3c99139955ccd223865538dd837994fc0a633b8469948c94627364cb1c984de1e364072ffa54d0c8e3e28fa832223863cf02888e18eec94a27d63a78dda4f58cec3a694363173048c458b8cdba273628333488d989dcf163d6626f3038c4d89ac7ae8ce6247021808e2b440cf0338b3d885c8d28f8435f0d7805187ac97227390f243850471b5904535ace5235a5893308a53d46fcb7a94851b7301a4c946ccc2a8f351af301a3b93c3c6d63c351ab106a245468c40e89a518f2a4a1e9461ce8a91d516f2d7a3a5459c7926245163307a40510cccc610c515b107a281080c58e0805147107a315450c40a8b8513f1f5a21544dc41289b50b7103a27535ec40635e43f330a83f111dc40a11d46a710486a51a8c4121a846ab10486a91a7c4121a7447f102847d121c40a121447b1028479144c40e144450b1038509145c40e145450f103850d22dc89e22d48bb22788b922fc89e22f442f101842d10ec40610e49d330889d12b0ca922b04abb2a48ab90facc2a0fa43f730a83f53b7cc263b749db30889d9273cc2227349d730889d510dc40610d442b1018429423d0b64234fbf4568fbd3c5d1a23c54f874688f853d1d1a23d1512f46c91353c4d1b23c44fe346c8fe143ad18e43a4f774638f753dfd1aa3df42cf46a82cd402d1aa402512b46d9129439d1b643950cb46f912d41fd1be41f509f42790c93d2d1463d2507b46190793e2d1863e24c6b46b8c693c2d1ae3c24f6746b8f6531ad16231a513b45b8c6944dd16631a4bb34508bb144cd13e2ec512f44d8bb144ad13a2ec4b0344b8b01449d1322c04f7f44a8b013cbd1262c042cf3df82cd005cf2e0054f1f3c780153c5cf16005448310284810fbcc2a0fb654f2d78c433078c412b3cb723058acd8d8cc368d84c4b30b8c498f7c4228f762a301ea2a18c0c41a8c062ef103a2ed8b6c41e8b66287106a285345c41e345620f107a20d88cc42288c654b343a1f9377c41e377446b1058469119c41611948db22888d9239c8a22394e2b2a88e290b9caa60b9445f105845d118c416118445b1058459127c41a12744a310684a1146c41e1464c5330b8c51313cc2e3134c4730b8c45126c41a12644971068495124c41a1244adf2a68add2b4ca9a2b44adb2a68ad9237c8a223748e322888e127dcc3227d4c5730b8c55241c8a6241452b1078529147c41e1474523107852127ecc3227e49f330c89f127fcc3227f4eeb30d8ee91afc4221af46c310886c11aec4221ae46b310886b11adc4221ad61af108a1ad951c356871440330e84018bac41a8ba419f107819d270c5862705d8b2df9d89950c34a0e4653f0fa8baa274633b0d08b5e30783828ffa33994ee39e0146537020815994cccce39aa52f3218d398d8cea28d8652b30c88f62cf652790f8fc9948c3960e7830e913639f30ea39d8dec7ae0d0a379947cab672950ef45690ed8e1e386439651b3358d3d945c3560e651a744389113aed1a63ae65133048a5626b650f30a833e0fb650b30182f68f6640b105a4098e6ca5a26b50d746a90d52afca920bda3da8798abd3f5cfd68e6888d920e4e62234fc342d8fc18dfc7a2920504f468904d420e37e42065073b2a41d940c8b224764ff43c90cd93ec1e201464f72a48abd93cc1b60f664ef0bc8c0638ea37993ac2f68de64e73ec90a5938d0d646a8f71937c8f2246502f463902e18664db43c8f69919cc0a919636f301a36d935cb923b064d31058745933cd022cf64cb0bfa36d931ce923b064c322c891192fc2fe0f564a71d1a4a61d264bb3f3906e1dd4f2700591463c964b73328ca992cc33e0df64af041838192aca920ba8ac1929c09e11864a3053838d86dcc2a86d649f3ec8f6d446d15a4464f7b42d8f7943cd1be43c649b02181593e3c08207b43871078f8d0ddc3862ba8375925cbae2e683d5924e3fa42a648f2ba8ae61dd648b2a48b4e0bf8e3a3018ac12b3ca9a2b3648706d8a120a062272a6a225920c62e223647f2c58b3a3b064272d4a42591ee0ea25a9e51087c34e30e84020e78396087830a913503342d903191dc46e1dd6473463902d91bc2f60f561e38f4837d3e7cc0a06d8f9e87883d10c4c3220c4805191ac3aa20882f20f5646706d83d1918c94a2fb645f0bf8c0638ea36d916cb7a)) (q (ReplayFast.packedGroup 6 0x5e166932d1a691594cc3230e96520839705a19cd0e3786863a189c5e16c9ad1a18c5861669ad9a17cdda6c1685b05fa85717ba6ef9bb8665a14cd0e8a14aff01b84291dbcc3230e8196035824d1dac76e2bf8769a13c06286a684b03880d627d684735985928b666ef9bb8511a10c11e4278f4d7d6c17a17a85117cddf367d6870a8205f371b786da7cd64431e6a441a0fcb863124b3b2e183951e2cb3a3ba8d0e1e284a1a0ece221ae6837020828e9e968331bf86d281a59c728e99c5a0bca0e28699c9671ca2229099c5a0acd5a366408f24b8cd202388e5a09cac2879a4658f2cb4a8f268232de813e0c68391a07de7281c857a84d681b147852a06285e58aace168aa68170238cd224b88e1a04cd66338859e36841ff166809607f62d38b481f1a03c7520b686c19f6e80e9f69e661529e3d9f6c5569f6680f7a4a0a6151a105a02e80a1538572819680b79a85427916807007803e0ca680300680320ca67ff2678a819fec08a9fdcce211865c72d1a5c59fccf7a45767ef96ea6e32d1a6e19fac82246d67e706d82899f8ca56311445f33a845d9f7de061509dfd9f6c57a818452735c85259f5cf9a3ec83cd877e1de0f665c33eca5c19f4cd7214767cf1529f259f2c7969f1c46e7ec67c313b845962dcbfe06aa60941ac3ae41a98b5878c3422d7a1e19efc03e0cc58033bf98019eecb4e9174ebb38e8eb99edcce211767b3024833141ad06a90f87f997dcc0a06f83dd0f8cd0e97d43cf0f38b9e0f867af02880519eac9d62e58c4108cc23608c80519e9c18207c67a399798c99e7c09e0298ad19e6cc7237567973f490fe3f38c2a08388f23df8ba32e889d196ce5b23f2678f3f2a78b06d8c0a96c61af2db8c0e9e28e2286ba78d9e4c652782678f39b8ce62b4678b8faa3e20b680a20c9678700681f19e0cd1212862272dca2259dfc5f67ee677b024809a2b449cf37188f225189ce3b7670b025a7099ddc18209063ff8ffa4259dcdfe27fa87ea7ef422b240822a27d676f94988019dac34662d83ae41ca3560fa401706b80151c5e48a0bf88221a48715878c2f22ffa1e291a676702081f19d8c94627554033bb94019ccd8b69cca5b98b8ca3225188f28b8673b304a7399d7c1b677b58930bd8b520e998919d6c69291198b59d5ca6631467530d1a72f23ca72d54fc3420cf953d9d3da1a37098699d2ceee502674720898f99d0d0d6244673f2df8a763154ebb2d38eba2b064eb301834293a673b29c8c5195ecb6a042a57962dc34662d673742391259cce35641c672f085a6b39ac83e9990c6927c563cb30088b299058930d1a3ca86d511b23c98911c5d11a1c5672b3f98f599c7e71e9cba72a83c8572796672f14c855e1569e659cac5421519e719c7e71e81c9e32153a0599c7e71e78b8566818672714c8562156a1059c8c542152a1359c7c53a14d9e3d9c6c09e9c5ccea11a56ab3bb96a99c4c33e8f2a50d471cdba23c91c5624c10a624670f3008ac1248c9322488b3d33fcd0233f8b3d9c1ca328e258db300897e95a8ac1634d8d29c18ef663858d36368eee634670b33885ca11a67073bf8eee636670330e8c3621e437f0d0837d9bfc8b293d66fb38e93ad0e1c5aa0e166f719a85e5446d11a41866f338e9521910c3421a48e8a941a4421dc66ef40490399baddde758826e7ae66a70bca6a59b9cfbe42266e33f1a691965c946085a5950cdc7de04183750cbc336008832d9b7cd0612866db007815d9b5cb8290463970cf83a62d482f6301a5522b0910a447a21a3f0a3960fa66d30fba3722b066cf3ec83d506ae6863eb401706d81aa22d909e00566cb02581ed9b1c19601466c319082859afc86259862a7359a2a59aee67a5f466b75f68ef65f466b396489d99abcbbe31166ab3f3a3fa0de66a71e6837d92bc7de92b66a306285219a7d0663e56537032a5359a6c8aa2fb669733a8e699a4cbf6310668f2c389f19a2c64208282859a1e21a96e668333e8cce32a667f08283f599ecefe5f566770eb83f199cc09611a4d2f3488d2e32a666f3368d5a32a65b7083a5b6275666b08383e9999d0be22d6663041a269997cdce3728ca9996c8b20bf918d995c2fe469663b3ba8db298e89d9994c052993c3ba08c8401992c3a60fb66472418b3d990caba95a898198fcc02440a56a2ae663b4418fda0fc66373eba21a43ca5bf96f83e998ce48637b897d98be21a0fc61c3333a1c23218e6d98acce6236662725489bd988c352058661f06081ed986cd0287066170d5839d984c8f627c660f2e9897d982c3a60f5660725190c9980cb3a0e565ff33988e5948c8f294865fb2398cde26e65f703584a197ccfc631065ef8d88d3d97ac14a0e365e73a48ee9978c14a0e765df2c38b360e665db34a8ca9975ccee8a665d32ce839d455d0fe45565cf0d3839d971e5c62b065cb93da5c787ba5c34538c4196fcafa27465bb0eba1b596dcbaa0fa626f2dba26d96ccfb20f465af304a2018ffe3fe901638b22c8c028e2a4f5) (ReplayFast.packedGroup 6 0x335846200684996a2c51a147801e6a25adb08496d56b1cc3230e9ac5080c41e0805ad330c8c36376800a4519af26f64387062838535fcd7e32a5aab0a9a5356a8cc821485a9b025a7f56a2cc721185a83062851969eccd669ac0961184aff8b58afd613cd0612556533d190154e8ccd613d936b0228461426c4ea21d509730d8c2e363c7f266e4d4f24da2912f4c93605848731eb9891210cd52144400b30d8c3a002884621c400b2108bce18d80092f3cc3630b8b2f6208ef661c4843210a7fd2c2cd0e125484300286c630c8c3630b96522109b4672186723769d0e2c29c6618293a12c2cc3230d8dda7439cd614b8586164858e7018d4e12b9c3d210cbce2f49ca2002903a5949b322cb887e129852e1b18d06125849a0329a7a363a86205d805a0958b0a2104de33b08d39210c8420708b2b3d790992c2cbce2f49ca271f800a40e8c322ca8c362c283ca6db873e72a8ec23ad9a4261e8dc66884d8f8bb901a425883a1fa877a71d4bd32f396526cc8b2e00284a630c8c3aa198d0e71784961de9c761fa996a60682165a94bcf2cb965200286c630c8c363768d8e378984e707800a1298d06126803a30c8c36376841a2f48bce11585b634e8d7e8ef936a6b6584f5949b1a1b1800a2cb8672363984e695c60a6e9538b36e9855378c6c60028d8e1098de20028c3230d8dda3fc86721298d0612680ca69584ca718860a4e287ea8be9cb1695c67269c860a4e287ea8be9a813fcc4a63fc9cf1363cc3230d8dda19c84a614b8586164858e3639cf27078ff3132876e6aa4d8f3538de67054d4f30c8c2e6959cea6b98d4e32e806e10e8ff24608d8e256896a2a09ce1695c4a6132876e30c8c2e6939aa201b8d4e32e843a3fc9182363895a25a8a826a64de31299b3e6c884ca1db9a552cbd6522cb800a30c8c363768de219c9bda6c6984f30c8c2e4e8d3a236e8ef66134de337896566d59c561809c6d595d65618386066ca56576c9860a7084de3161859237896563799c4d595c60e6cf84ae6c84de37159cf212b9c1d2cbd6526cc9c2a2cb860e1809ca23789c5d2cbcc3230d8b2e3769ca12cbd6526cc9c2a02f800a40e852e33d96568bba8622cb9b6e0f295b52cbdc2a71f8b2a2cb872671d878e1d69805595d0163c684861d5a701594cc3230e824619c9bad4ddc0d6124536b2f48c3630e86ae21e5363341a2854d1c086058503f01a83ca6b4503b4d1903e71f84ae13290394d1c4a66fc9bfe12d84ce6f9876e69a503f12984aa13084c670d876e6a2503b1299c2a1db9a792c9c0ca126487703284911dbc0ca086cd06126400b002a7fe2c98895002c00a9ff8c3230e8672091821a6c69656594421b30c8c363768c3a09193764d893464da821a0859b55086cdbe36e9705002e7fe2c9800a069852e1b1843e9bd866a174a20a1db821a6d58df66cc421b0868afe3fb8f4a3d7806e30c8c2e05d88766eb825a17d85fe0719c562568e0a74c84ea29e9aaa2428f6702c811d21dc21a2bf8fe240e887e8ab9bad086dbf27079b2217f82191dbc76e065887613f421b7079bf221f8c3230b81768ab825a40f903640e8f1a3d18f663d5919e6f984ea69a805a02c811e071821a242895a2818a7a703565730c8c3a084820a5955b0f5e19aff3bd977d5c8d7224675af33799bd11fccef667047ef1fb87f16b6c49a00e8ca96b4cf5e0705acf02da8796aec0ca34384996accc3230e829a091400b0028b27211a7fd120cf063be9a3d10bc0b6120400b002842d21dcc3230e80c6093442f59f9bd901dcd56144400b37d800a1b1807610b8fde89f8b26164858e6bf88766b3a8663799b0521dc58e30c8c3621d9ab2a17919f02f860ea1e48771638c3230d8c3a0658246093867202b887637687566c18cf61204b2701d86c6002842e3f7900e30c8c3630ea7fe19c82462c98dda6f64b2714b8b268bb9ab216f8de66d34b276b485be3799c6901dc00aa1a852e1b18c3230e9ada7218b261759c5e01d8fde89f900e59f9ca28bb9b32060824e03580ae70a8606a1e4b276b685aa2c94cc303280512c9c18a7268dde3799ca101dc4062c98b2a2cb8b0a10c842a8b19c8e01d9caa26a919e6db442f101852e10c842a10b806201d8cc232e9b8a16f9af26939abaa1c9b0d6e2daa26e29d46747a8732b2808d6b1c292091400ba1a9ac6a1c8009882ccfa30c8c36882400b30d8c3a00288719ffcc3630e8871002dbea30c8c3630e887e211800a19c866a0918dda6c89c1e18296524d8400b6fa852e30c8c2e30e9bf2175967e7078d5617c800a0919b2205fa6ee09aa7fe703400b17c8d5614b8c3230e8252074a6ee199800a05f903e6c88f1a09380d66f9a87b33d847d59fcc3230d8dd94e8cc3230d8c3a59f985a08393a1599cd569bb538b30c8c3a599980e0839389a1dcd9232a6873a1a9ac61639bf216aa872705686730c8c3635ca865a1ce872378cc3230d8d7233e8de1a1ccdee707686f0658ddda1ac43ea1a8ef630b977da1acc36))) (q (q (ReplayFast.packedGroup 6 0x3cd90ada3aca0e58d65ab0baa5a9525c7aa1f087da52568e71f587c25c968e33de911da2fc946a2f68df7379c7a09a9b39a36ccde23668d711b9871930ca3293068d33629e1da27cb7ea27688ba228ab9a33e17e25b9e8da32c8f28e168c71909489a30c0eaa2b68bf28489d1a2ecb1e3ba68b73629381a2ccc6e37562df2dba2dda2bcb7e23d8a5e24f48fb22988f9622c7ce1ed9889a2acf6a0a04f570828f767154f433d58f41a29c8b265b68a3887828194de65e3ba4aef30a89460838a1294d83ea2bb912a3f2422b2998229a27ca5e311689b3328d35a25c94604a570f18f865a5c368932838216971688f28382160faa592971688b43f9115a21cc7e3288e6da20c2c227a82b5a1fc52a176687b025a6d17cddf36824a14a1b99f65127cd12127670731ba705a1ccc8a3278eaa8ca4ed73278c9622a8ed58c0e30213f5bdb32288a632588aa6f6686b060a8670318239975c0a697554db359852944cc8b25364f7f3df9131a18c7ce1ed9895a17cc723208d39a0bc09e11947774198775a03c936350670f87ba70d9fde80e1d167e306082399f2c2da1af67c312484960378d11260c41610785d125ec97a2e589819d6e1221b7a10d9bfe6fe1f787b65cd655724aa5559c8c20a19082819c6cd6636667073208d999bfd4661ec94bd9bdc20e2745d9b4e89d9999add9a8065f6b33a85b269a5d9b7c983727665f631de86c17cfc33e99a47837da9f3e1b39f611dfc7821df8b3d9bcc5be36966e331d8c9236666d333a84659b0c90227f66a7122805199fe6f252966430fa820627f495723d8955983c9fa27f88f62a2655b8fa8b72956660b1058741980c20a0fc65db1418805972c65a1989371193c63e1939471971cdc29d86543006801e08e6537251820e0faa59227465132e6a60d93cc18a01464af81e9c9a83d638b62e8e3a66c5eeb7c09ed61509ee98d4c52231c84698cac8a62a78b3d077c1d2077805179fcb7a0c3a54177cde7e2ad9df18becb1298062ef108841a1e362d72c78aa21af878d84fe12e84f8ab67d3510f24f8cd28a649130318082058412b2a48c0244a41274438911000c12600081298b1c356978620b1d4874238886c187ad21e488805185ac35204e83917d6ca663118b0e2c589f62f98401751cc029bf506b1a4906974fc3ae9d65d33302a4f1747c3429a95cf32daa4ad73acb4a9c15ce32d2a389368cd663685cd714e9f5972cca22a0b5cab1b5a2a9728cbf69715c9b14ca72170fc34699f4a972ffa6090b3ca960b34ce730d9c3d1ffcce61ff5aab1389aa9721ccfa8ca5c7f304a7e11e2c0de1e241ff06281fd71dc08a9f044332e0a4c5101c40610c5c6f164914571acb462fda5c92ebcb6e2eb5c671cfa719718c3562ce5c5f251a1e9715c10a9b05c4f0d3839e8e7a44d70fca9e2298b923a48b3d70de1727a0896e85a5c2b48e8d8a4b75c233228c7a34e5c1f22888aa9445c172db8c0e8f85c0f22888a63228c7a2df8a7624f815234e5bff19c9bf321188956facc123135be736ea6b13b5ced62fb5bdb37489fd6f4c4ee1185bc319c88956eec4269f68576a025baf3f083dd6e7e81a1755b233019b216d3cc362a788a66cacea66ca5ad32fda1de9a451b732a9ac66b48f063bd9b4e46d5b8b13ca4a56dbc4f269e5b4f4c192c64c38e928d092ea6d38b922e291fa4b48a426db88624885b6f2fd916e4a65b4f4ba929a30d8e922a7804e229803a2cfa4c638b88624889b4e2fd8b466cf928e96e8fca886a1ee4528ac231082ea2908a4e0e392d205391e56d5ca4e9fb5b4f21783696d1c3aa46b51b76b48f0632a9ac646d92c56cfcb922a788a63a69b2b0d58b3d46dcef600a8a9e01388a64c192864c392123a48c362ff86be4a688220ea91b62dd8b3e6ca82ea0c983d60d5834e3eb928e9a192216cacc362a78e92229804e1af929a48491b62dd8b3e4a188a200e8ada2b48bc22189b461e282f221791fa4a39b2a49ea5ea9f2923146dd2120ea9286208802a01383324ba8b460bf9f166cf91b56d1c85e990928d6cfc6d67c65b3320883aa0f55b2b228922247992124a68e7a4a383a62ff88222b4a5ba3058fca4b78fb293c5b279b883ed6c8c2fe0e9a6d16c1c82a6c14da31648da16c6c2f646c5b070bf8c068d45af32e4a4c56b4d2fe32a5ac73bf92fd4a8d2a222c92a9255c22225589f56b0e82a3668d5e3ba5ab323c8b660bd91a52ebcc0e2b447ff2b288e51fec7fe2eb87f969ccd1e97651af2d491ad698c196695cd72148579708583f123ac09a33788e95e3cef66604ff303a82892f3dad26e98bce9ff8ff26b19b193fccff26b0854e6f04ff30028c3230e9b1a6ee9ab20919a6219d96ee12fa2ea6e74bcf3fc9ad20028bce59f9a5671b9d0e180854e15085527159b067079d3e1359a99595ceee61b4ff36b4800a30d8c2e3fc97963bd978d3fcc20659f8ff218296567188d061399ae612696ee6fa80ca1329a713fcdc6e1809c566b984e67078ff25bb5ae734184d6) (ReplayFast.packedGroup 6 0x96fc3b6100657f7c6a3de7ff5f5b083a7aaa2a4e2b38a9d45708d0f288683a6a5e48fb2999f59089c352089840102ac14e2e38c16230a22629b80aa24f830e23e81d695f5baf0e5a6220e358031709a793cac2ca2ad8e160c18f2a39243030b283013afc04600a81f539bccce3af8e6d00cc03200f82411acdbae44742df1aca3de0b78391566c672053a1f20d298020d4a94270881de96f838e566a952007aa39a50c14e0e3a1f20d5834a5668b8ea50a9021108331a8edbfe0cc66373bf978179fc41610684fd566d59a600c14e19c84161068c8e31f84fe34e559b98d959a3258c9e3228c7a46d559b0539e7e56681de0d4a451571cc0a68255c30658529566c14e19c82c22988a7628082b6081a8ee87c838e96f833a0d582ea0c78896203aa3aa909802a8f95fa0eba76a56695c2a2395c5a8fc3a69709872687a88e68265c32d68bfe9708a95600d80264995eaa8f991da90d87a688964a683aa3f0e9a88da8ed6e63bf96e1a8dc3aea2367f39fc828110be27e3ea842e31886a5399c4163998465a8cc08aa8bccd61196a2b3bf98d5a89c7ea18469330658519a0bcaa62a6833185ece221ad61630d3a39e10082be0eda44d855c3aea4c60af1cfa82d827e48a0bf911e3f083cd78fc01e090455b1569e3d823caea2be89191b6c6da823a1621bca1551b6c6da82b86ce85e46db1b286da8276a231a487968336a1f1e5846e1a4a0cda86ca4e7286a0311b8619240c9f227e890208e63531c68596a8086be00fa351070c06a0f281c1a07c176071416703284da059455ba86a81e156855e7a4681fa869e7a15ca81da86c57615e856279c5e3fa869e3e78c857ea075e3f15a9e3da86e07a79185668296647344a645525c87e52594a135dcd761476a170bc91b196fc34e87c648743ca21a96f49d72518a1208489d6936a485a84c2d60c96a0f2a68aa239e5c572929c55a82ce861eca475a81cea614a8d763ba5f5b08b9f5a2ef8bc627d8b36100642f90b8edd98cc946284820e30281b60e983eaa4e8fca3f490e63dda631a80c02200785961488c921af69ff1ac86b600c8c8612869fb094a996292998d9fac3aa9fa421f08783b671369f70bda7119a5e6961d269f303284e212669ef07ea421990c33a2cda641a7ac3563a6a2eda79c7922234d273498d1a8fd67ab43ca21a96d4ae33f4a7aa43f8ae227669e300d804208e6217396a2153d5cf563f462172dda215971ca0e9715d472d29d45244c28e244616b2e3a169411c0724115be70d19be5a09cc06a0951a728691a59e5ca1e9e549cf28189cd995cb4a99565872d2a5858e9cb528e9665b2d2a659954cb529545ab32839ab12bdcaf63b769df1caa9db3888e79a75c20e0829851a4ec20ea4e89d540bc20a18c846e40b8fd1a74c4e61a169cf3c199b1a72cf0666a4b9f0858b9da71cef667d69c31ef879a64269bf88999ed78fc56e78f48d39c588d211a69bb2a98aa21ae69b73bd98e5461c7ae46169b33bd953154bcef654b69af3bd9a25a6acef669066c3252a6c1a69ca220858dc29ea83f5662ca4266243830418381a68ca4e9984ad72dd8ad589ac11289a43831eb8381957d0f2886820e0fd83f22bea55d622c33e0fd54b3622949e1e794b1255ca62255699f18c82859a6ca9e9a6699b88995059a5e6961d069972908a4e4f2699326f89b62528a85982c422982698f1f694ada62d92a38e9895918c0ea0e64ad330ca461235c8d62b4698708593f596dc20e96d8afa27669830829c55a5fc3ae98051572528a529844b9f3ba8db29ea83f22e78baa3109156275697b251a5bf083a5bd9eacfd288690fe452a7a9662ca2266269771ce838d974cb12974697320997a9a5bc2f62b064ef0cfa4eda53c1a6a5364ef1f3a4eda5ac826a28629b2908a3a6614cdf337a299a59c54a7f269630188cba10d695f02783311ffc0a21ff695b2808dada55c57a7fc54d722c95dd239ccee239513344c94d5a54c2b60b08a6209340ab2e3831a02a694f0ad82c20818a02274694b12e9acda51e21a8e368ef29ba8eda50c43ea40491723c8a0624568cb251a8c991dc34691d64bb0d1a1b611ba4b9a4fc0920ca693b4418fda0fa692b28688f2085a929a4dc43e19b85e58eeca5a8ee59d72908a2267569330d183e9a4bcc9a367692b370a6b139fc8f239f69270cfa1ce0fa692329b88c226c691f0318051a46c9fa64969170cf8346531691306d88b2463690f58f961e22c9629a29d95aa299961a42d3fa4f888b24fa65fb97e89b1a41c63e198939da40c14a19b839e13f83529b74b972e583d9a3fc1420c5838da3edd8a67d68a330281be0f6679f615820e4e7677ba2883f1399cc7a0144adf39988d32348add891c94a29689b9505c65a55b5413505843e50448cf06c83d902ac8ce891a77a9e780a9948ca069485317198863e4c568f72308b7223e813224f68f308589d5a3bc1e60b0663729d8dad98bc82a57e63eb98b90a18bdcad28bda3e942bc20e251a6360f64f37)) (q (ReplayFast.packedGroup 6 0x3fb81fa07b843600f89521c0833226b8ac67f7471f02482ae07e81ee256899a00f83320c98aaa2de88be0e7a3e243183563fba83a10d86ce7f042d3109ab921328d82045ab9601880ea152857a78185627ef8cbaa59852e1b1a9623f78fea3fb907a46590c6a9a9fd20ab8aca22d88be2428aaa87c9f0e024873a1c781ee8119fc200f82d20caa5d289384e67e9875a1f8887e1a0624f9358d4187cc6c68a89fde33387227f082ca10b9fa67adc4e69054acb14b895a07e42d709482920ab9eb67f480b2a10aa69045cd82152abaa04582d69f383727f142d714b8d82a598562152857a781abaa045809a01880ea7ef8cba109a1f210d8fde3fa9196ae482d27f7873a2b242d33ea836e8a3871e7f0a24e2aa832a00f82c60b582d207baa3eaaf87562248869893ce16893628f0db832e0c98aaa0b182da7f08e168a3aa3d045c54a15e9e06026806203a85627ef8cba360852eae99f0eae8a1f210d8fee3d2ab9e04561f31b18aca81187027f14acb0268aca1ff83320cb834a87c6ba7152857a78185627ef8cbaae986c6ae66ba7026806214baba610d6bab1329fc5ae9cfee3d2ab9e045aba3094809a07ea61e2649eb60999fd1ae7c0b27ada31f060a31dae6c426ae483721bf82ea03a838e5296b9780d9f95ae4df8e1529fc5ae0eb827859e061549e1dae3df827e785527e460477f7854a8116b8b6e8854a6f3603780d854a7f367cf9f39f0da59eb8a15da965ae2dfd6150a0296f4c08a6f46b87ae19f8215c9fc9ae1c54e1519f91543c96e2ad950d215c8922156b7fadf81b206e9625ae0eb827f5854e80a6b8315f85567f26b7f4f981be4cf6b7bade9e0614c9dfdadec55e14e9f81addc52e3696b7314b81f99c5c7369c56b6fadb856e1559fbdadbdfd614e9ff1a3fde0a787853e7816487052a1c5192c20e0e981b219282822e5cf6a3dba4863ec8b95994c34ea3fab1a0e7839629f81360c2a651924e49222366af2df8a5e9aba611ad1eb467514f7330182f620691b10fdca4a9a2820a3da8f7288690d682383f5adace9a2e4a2bf8af8ec1a53c8f2251a94e4406b6719d814a0ad6b6323c8a1e2766b5f2f6a5e5ad6d0324416b573b298a5ad4dc7a71c875a7096b4f0bda4f5ad2cb769316b4744290f29486b43301a96d636cbaa63668270bd8b52a096b3f3988ad5acec082057ab3700b81f1acccc060bd83d1acbcb8a9316b2b886a649ac9cb920876b2324d838d8bee2fa9356a13333a62333f8d3d913c34e8e7a622913692303aa30942bc3a606d8a1242b68f77088fad232c2fa9c443132e28e929318e5e3958d2694d41e30788be62f18a6e889a92202a82d6a8481d6a3d8311078cbe62f18a6e23281e226c6b1f252a1d623d89b20a3893d888c9ea37660af33aa0ad249cb3e249839d450e27e403a2223179141366ccca36669db3a68b923b08ccea766b1b055a1f1ac5c632a806b1318d8dc21866b0f0d2830a8ec6b0b3bf99bd8bee2fa974ab070ba80ea7386b030958379abfeaea5a46afb350aaf713e838dabcd3da1909825abbc64260a6aeb5b98e3a5b66ae778282567616ae388d81c96cacc366ca40cf0d480cdab6eada7e16adf155a0598c4cc6e8c46adb7ef854678266fb501a6fa4fe638b8e299bdab5c3560d38869ab4ce9a8d06acf2d982f60de8fa2436a4ddab2cfc24496ac72e1a2c5ab0cd769f48ee98c3cd3e34e8e9a8c36abf0a48401726eabe9c99c9a83c6abf81ca0a614fa061aaecb520cf83a60bfaa169c486fa6c865670d3839e713829a95961cf0418b52873816d0eec3ba1006ab700886c1aacc4be7646aaf21686c1813c4ca12fa04daaaccfa35691b5aa9e0e612ba0a1aa8c70e8206a9f1b886d9aa6ea9a1b587028216a9b82486ea8526a9713ca409aa4c4f234f6a8f28da58722ca5859acc8f2287820e9ac6a8b3339af1a51caeaa518fad92fcc0692f6a872e48e920d38c3a90d8bba2f08bc62cfa5e6036840171dc5ae71d6a838e8a546021833191dc79691d652705ba5269765c632e483563a68c2e9b59c6290da24a951872e2ee89223338cfe1e384ea34f65db0ea88269766a7f17787321766a7b0388499a9dc35204ea1f1a9ccf264074fd71e48fd686d6a6f2c88b060e641eb0be879a38a41db07681ea0146973206a97135fca9e2a88bd62f68d7d1c1ea6e7c7a0321c1a00da9bea6e7c686fa7ca6a6f1bd87128074e4f32f8e4da9ac96224388b5a99c92a23650b740390b5892cb863154e4f2ada2ca8928e4da98cd52145677f3cc8e455c8d72210d5ec3a989ff69df9ec1a98ea6217f860e7ea6a637ae85fa7ac6a5f77b8f2a7836a5b1959769a95c1ee0618401a94c02e0078161a93c59e4e86a4b7fa84aa7ed552f3bf952d500d4023bc9409a91c02e0078159a02c81a5e967db9f6a80a15f855278b6a430b28305a8fce161a96a3b00b849910bc75a10b697b12b84350dfc7a60df642b2d9a429a54d12a4708edd0f7e6e60f76943031a775a2ac34e0e79c4e988c29e) (ReplayFast.packedGroup 6 0x19da5ea32488961ce8e794d2c3a60829fed4c9e50a38b899a2e0a5623138bc22fc8c125f68862217a5e633e8cce5e49482266a26e4d29536560958a54f95920eba88e5638a5e29995864c9810a3cd534b266a26e5f3899a2d4a96e442a21a95f934a9cf8d3e19d8896203a556598534b4d2a1ba4de657f8e59661955c3a646b650b26684325f6608382084aa84364db0e98a96912e34a0fb644724d8a898face8a3b2a506420d0823b761278f7a10d837c72e1e360cb13a876d825ea7214460771cd845d814e052849a0de12aa095814e0ca81d84b681460cb12b84c2832499b266a6b58b2e3d20de51870d09185878c79a8785b8b6e287458a3dd8e21d9fb1893dffe90ca00d7f3c1828695c578879c551c5ce3a1e787157f0c14e914aa760e3834a9eb57d31a482fa1e6a57d266d7d22669fce9afa24e99e97a648d923a2888a425f197b22e2831234c9792931979a5bb885e7f097a1893d7a69a4914a886a5ba21797a1266c99a5ea885e26697aa9af97ce893979a5e895965e98852208a7321a497d68008e928cf8e521ad624f5f3a3469ae61f31e69ffd833cbfe0e9a5f286d60bf1e9a04582de74243e60470d0a037942a3d29095ffba238a0e2bea6397fbc64206da7790c9ce620c9436b00e804e0daa3297f7c10a23c8212287828693689d97f4e49290a5fcf26697a97f1e04e76c5fc385e9f9b1d5846e7e5c7961a49ba68335f830fa914a2ba8c417c3c6921e5a14d781ca6e26e5d835e8979a5e9959659888120ea8fd575ee0c67bc860283c5ba730d8b0aad7a7c16c6e0b683187ea82f5aab02888dd38ac2fa38a58030e98b52a7d51972d783830d0838142be4461da507341ca3568554feb011804e0efa6993aece863ae4fbf94183aa208908a3efa4bd3aec2fe3ae4f37300aa8d3aecc063ae4f2b8fa888d32cc3aea494bfb3019b192b2cf025f54ac730290ad269c10aab341eb04281e9266cf065f449530e9a711240cdc6ad148e72b9a449234d79a52097aa5e8863e56582f220a888e42890a641f8fb2925a41e5e948573cd888d1f8cbfa310471f37189d50c1c6623f542d31b5aa3d07dcd5a8c840cb2408245029c0ca0b485560299dfe07d9f9614f9f8614b871e1f840a707d82d2155853e14b80a67fb9b6e78640a721582d214f852e33b80a688ba29e11a84a61b1871a2349fe67c49fe20b284f61379d867ea8372017842e02d8f3e3e081220c1890a2aa88e524ec99295548d314ba241215c1f60b4853e154852e808a2427fa471f0ab899207e41f703281f60b4871e14b853e7e18892213411b0db811907dc1f6019871e32d82d2155853e360852e335a29e215a8fe7849deeaa583721b187361c6aa5e789485714b8cd68a7806632d809669ea6729c584f21b1871a7f99f127fe9fe20dc8f2907dc2d2155853e14b81f60459d866db9d4d07dc0ca75e80ca14b82d214f9f861559dfe07d89361f8cdfe7e641f713e81f51c7c2d214f85520328d82ae39fea13c8d82032871eae342d714b9a790b4c7e27f38cb60b4890a0329f8214b82d6234885690248d336080ca7e082d61c7c52e69eab810b5c0ca7e082d61f89fce32d82d224280ca7e0852e215aa960329f821f89fce32d82d22428856360852eadb871ea3f48bf01ea2c9215c8561cc807a7c347e30329f8214b87e24e89d811f8dfc60329f8214ba22e1f880ca7e080a614b8cee11a86c688b84a60b4890a02d88be7c3805e0dc81223cf842e7f0871a0b5442f0b2842d22fc0ca7e0852e88b8cee8a782d77f2856a13c9fbd0b4c0ca7e082d613c82d1215c7321cd9f0e7f788568b242d30b582d276080ca7e08d8214ba22e7f38cb60198cd6aa59a7a118ab82781809e1cd896e7c39fde8a888571cd9fde2ad871a7f08f0e7f142d70329f82360ab6e7efa8fe15a9fca600852e0329f827ef856a7f282d6335a29d0b5c4a614b80ca7e08d82adba8fe0259fbe15a9fca0b49d827c3805e0b59fce89688e62698aaa23486c61c69fc27f182ca0dc83063e0842e1f8c4de7e9471f335a6710b5c05e14b80ca7e08d82adba8fe0259fbe15a9fca9c59fde32c8cd611a9fc61b1871a0dc8f2a7f042d30329f82045c52e4e840cb158854a7ef857a781811676082a60208d8214b80ca01fa03607b84fa24baa51032c2d21b18426ae485621529fbe15e9e060459d820a980826e98cba360ab8a14b80ca7c381ee00b84faa94aa4624e82d60e28cfe4318feea5e849a7e940cb0ba80c910dc7561b041f70a98082a9481ed032ccba15285627ef857a78181167608426ae482d21b180ca3fb90c60a9808236084fa07d82d66eb8b92abe42d715281167608cba1098d82242892e24dab967f4896222d41f7020852e05aaa46242892e07dab9625688b5032c2a60208436a5e84a67e9909a0329aaa0d5816224e83950b4c5621529fbe360a96614b8855045c54a15e9e061589fbe32e8d82109852e03a8062045ab96ae484ca0b4ab9a7c380921c79fd2a9a890e43182d6)))) (q (q (q (ReplayFast.packedGroup 6 0x81d445b0278732116524b33aa9dd491c5866f452433549cd5489c862489988148fc82290782fe92552273bd98720c3c8620c38eee620430f0c392263049d8a8809835489d22648fa26e618523f8e49865489c862606830e620885a2a498063a2987a3b28c26880a56256d8bf260e984629783aa6158dba251a95146fd0ca48e50eb38ba2f90c3c8620c39881433ca56314430f60690ce0c38eee4e7987a292a2022e095b6304984639994920d3a3b2ac1839d433e26e6194fbf0969d4d3cbc1829e1a7753bcc3320069e3d3aad0ea25d4e670ea8b6622c81b60bd918d245c31e91643b730889150c3c86262083b60c39871245ca0623c8a9230088b23cb91222c090e643390fe245430f309830e21688fa89ba73e9ce9806615986660e98460d08e8a2a48b5230088f222c8f2e87bab4e56d430f0c394912f9e4d2929430f0c383b73bd8862620430f21883b661d83b60c396550edd2760c3834e216886230e8b86a1c8be50c3d2760c3927aac9430f0c38aaa0d3885a218927639997a22e4a3b291483b60e7a3de04f88763bc8fbea2a97b2959822e46f8eaa5bd51bf46f8eaa5bc51bf2a486927c3a0d6730a14e5c09706554971a1d987622d288f29cda5053efc04e0cc4ef30d3839e21d813e49296faa2aa5663aaea2e8144e67606885a60192762188e6661f8ef649c8be661b4e675fb830e1c595b50c3ceaa218830e61a8e662e48ef26184e670c39262499981221697fe0ed834e9788396087a8aa5c2a3de7c397e90c3c3b60d3a39e2168c3a2a6a8222dea5e20e5839e9f0831e0c3a3de04b8e6649e91be4909246489923e7c3aa221a487960aca0813aaceaa3efa26e9cf982d3efceaa0d3a45260c4eab0d3a39e3aa926a49b91be6174eab2428c3a218885a0d38b863ef88fa0e7812e2f98c8e3289262241a2068e48ea93efd2668e4a8712f9c34e2e1839e913a249285c40a33d91710edd7ce0d3a39e91483b64958be646f88625f1925e216925a28597fa603984a56a8fbe49497e5496cbe6495885a5fd980a60b95a63ef97de494eb263bc97bd2f9d25228592590edca020d3886208b84022f983b627d89fa2c388a623f9c4e3268dd15f3d8725f1ca02892525f60f985a2859875495d256285925d5efd83628598515ece8aa959a1615e9e6de13f57a30d3a4855e4d0fe9484f573d59c3d598c8f299555970d086928eb558f0c78ad94e0c31eacf537b055a1c548ed0e225f52372e1937a93151bb024a3f20ca4acb07e9e19273c10a2d8833e969491724580eaa5346831a08eee2b297d91a0d58e1a097d5271d1ba3b7499b3a289cd1a0c682884899a2e08c4e2f1885a304a56228095961a097be48d923a5e88e8a271a8aa0d39382100839e5e981b608180ea3b297921908dbe520c27e3b791ba3da49c72668b82313a26e5f38c125efa562280959652089c65f18a6629793825ec9792190953d271c99a2e08c4e30497be89b95961a08aca2718dba8048a764e081fa06d8dda788558f5f5958e598579b38ba63d563d58e266979a5658c0a4e0a2028e98c0e958a73e299899a9588a021a097ce5ec97c622c8b4a8bea2e238ba8898e9d596266a202303a5629cf8a66804d4825f397b26ac97c55e6d596804833e0e9979a3f2a6495e6c1b62568fb274ca466acc880e0ba82f226697ce5e68c0e398a559804e0128e994822668a5e280ab220ba95965f183a6a3da4658e9e56226662133be97a9804d7b2094895a07e959606d9482256899a89ba62278688b25f355372d9a40d2b2ceda1a095362b297a954dceda1a097d6884938226695365e4a01276297be56581fa06d9e11804c862598a2124e0820a54d97b22d8a012520810aa4983a656560135ec899a54da43689b8c125f397be22ca011884ceda1a0899a9cfa3a65208b8690d8bc2350a36219d814a978878a88466236aaa5720e363a7266a73e5eca26e5f3a73a5ef886259895368e99595804e28280463a70cfa3a5715c33e0829c560fa65ab0e3a5aa3f2657f2c48ee954dd5363b686825f555375e4a57e2668862598885e5e887b65208b86892959671f8a02299953595fc99a5e4886259897c621797a65e883ae0d187b6a2394825efa50b304a435777c1b67776023299a24979bcc0691b5d832e19c7d564d8022218bf91a0d5961a0958f266a5ae5ef53278a5a645234c46e1e8a0c1049cb4a22c8a0623c81251a0d3261a097da5ea88d218f9791234c99a10c8c0a4e088d28d197ce25697aa266884ea02a73e5eca62a22ca021234c99a5ea84322e08e92333979aa83958e219a73e5e497a2aa188d1563d79a20a899a30b9662a859d825208356ab1a24a248a621234c79223446834c9895a09481b65ea866207e958e221868279b558f5ea895a09481fa19881b61a0884e79c553f0bd810a751a8e29f95327942932654f97d9561c252a7b553f266a562280a43630488625e4937a565966254dd7be4d293814dee56290d8bc2979a362aa2a26e9cf8a6634f8dd6) (ReplayFast.packedGroup 6 0x853878e71284b61d69735853c4f6335a415835ccbe2a697668a8999642e8f0e4039c7a739862e21060972a88aa61af60831d698f981dc75a5e76037256a5d5804c5ca4e85fa710f8681504c3725044ff77e985fa12e8ff57f6c4b61d6972d7eeca9a2a9a95d3c8c09e3c845db0ac82aa1765fa717ea9497d9ccfa7d95f832ad896e5ed5f672a88a9e356a4b57cfcd5a3755f0f02c82620475e47176868178fc092a0b48df2f58a9a2ee88dd24ec5e21a048df97e88dd026c09a24e5e2f0208a9e2a98182a475e236de83726a35e1b69b83726d95df36da837269d5ddf14d9e91753dd4e7779e5a1549e71777c57e155a0f1753de7a83d854e84d4563158855e15b853a81945631589e4614c9e69158c53e1589e2d745c55e15b9c11730d8664d296d9713c96e7455c3f31b8c723745c1f25a9d1908ec03a0118239703cb4a90e5bdb3be9a413f1cfc6a5f4cb30428cb16eed87a4d2ca3e4d2489b66488b266c46db226aa9a1b65b6f6378f0262e489baa788996d3cdd28cda2f1143c6061435acf304a8296a6cd561819a996b1cd56181817a6a6dace89c8511623c05a09c811d138c4e26ae587f7a5a0aa15ea19161dc77aa7f5397198863e4e5586f77c9e75618eb7aab6585f9e7820aa61585b22c9e9d25dc65225d4e4f01e8e4d614cc06aae51a723c91a5569c53656941273008125446cb66446583f2d4ab4d5facaa65fa57bf14f97bd60dc59e8a95833356a3e560bc28ea1a4e6f2d4ab4122fccbe22f41670228165387ce1e39b55c72ff95c5604dbda03c580f16c9b6d602c5ca6a657ff305a2155fedc1e03c57f78b1a901005c89e00551a72d291a55facb228b557e77aea9327ef57df8d29d31233e70212880de8a5464b2ff864920bc82e23355d3020a61d52ad4aa0bd95d15f6c55a179c5e61a057d735497cf431a23d5f1c86e48988795efc5ee05f88415ecc56215b9dfd235cc16235579329f9bea2a1571b32ea84d051cb8e05183910dac6e60da570b5c29fba17c9fa55c2c5fa17a9fd95c0c43e34f56f331da52d569c5f235587ea143530357894be623832e0bc882a7d940fb07180fa89d52ef2e4a5cd239c8221a483ae0d1879aa8589522e688e54b8d8727e6977d446ca1e446497706c82810f0ce860d0912104ae52243d90e6302894630888b2ad1812a0f089754b5cb523018fca87b8baea5b52d30e983f103cc0f24a652cf0baa461485c2f60df4a272ff83a6289820e2b8a7aa7e04bb70d19b2503cc0f22ed9305474cbfe91b4bb747480f24b89ac62ed921289b802a013832a3278c7a47e8e6a4ba82f67ca8eb67c64bb73228c7a2e1a4363048bb63bb92124b792224c39b4e4a3834698c91e67038d352edcbb6218885a48552930cfa1cd49ac34e91451d303c91d24b152170d3a871474cf024c151cf0eba9293f6c10a34c929d3b5c212a674db70ea8bfe90181b2209a1dd339ce622b341af0838eca28a81ad2bdc3ae7cf4aef1a089db6eea7d9226c6da226aaa2aa6489b1b686faaa6464b97ca6490dac6fe7ff4363052814e34f423f08f92fd03cc0f2499423f2ff921103cc0f24b1836290d8c124b78b820d8a24a90d8bc60da8c2e6cf92e23088946192823e48d95a648483aa04a8fca339a5ba4a3423f4b883622e0a24a90d8bc60da8c1200a804e011803a07c823e87a9212479820e777464b89b92e90dac04600e834e97384020a782410d8c3264ba836a00a804e011803a87a92e203c92c60d892122e08862569926a2518c220ea812a470930e4a38dba3a28edd0dac0f24b883624b191fa2268c2e19283e60da464b011804e0f983be0eb8a9e5698ed62fc864a479489b0c983e69cf836a56991fa22689d90dacb8230b8369276d2164bb9ab24b5489b25183ae308816e3f28fd204a90fe8b892cd192c33e2bb436b3a4885e0da436396b92dd06bcfda4738fd243f8dba2bd89d903cc36247e80f24998c2e6cf928d03cd2e20d89302339926647e92920d18b8230b83ae22691d248492de206a1baa0f8c12762a3163f28fd24798fea4b48a0290f8f7608386621928ec69ac8806200a77a0a18dc236d869a05e81ae03ca0954a4d6f290da24a29d92924848bc24b4a1ba9798fd236c97915bcc346484a63247955a73b2930d4c0c36247e87e24a4cefa4c34ce700e804600a804e87a47e30d38ce50d8cc9e3298c7a3258c8a1f8836246d4a0b1a49f5d0d8c36e0c983624ba8b8249a97010d8cc3e0ce83425698e923be83611f8c36e48887e20c992123dc92e91f8c16e886914a0cf92e24bf8b5e1f892de484881a3dc8bfe93692eaa8582eaacf92851f8ca0a1f843634c092920d896f15c1cbae46b57034a392121e9a0352ebce2e10c4327228802a0138bae0c99c155bdc3a68f5a4b15bcce9a56956572dd8e622b6558f3988b7a56355a730b8b828ca527313daa3149be966ae3526b3a68c3a0d8a329499cc9e3298c7a3258c8a46d52630e9a78e992525f9fc8c41496c82623352572118681494c5ae)) (q (ReplayFast.packedGroup 6 0x45acb062c8839a2a69c7a6da9df288a4e431059f6632f889e05e86c6335840e17185b67209c9e355942e1c99c721fa8e161459016464916a33c8e4234e542f71e9c822a68b222c1839a6da9df22ad83ca50b550f03d847e6e895e254398f66a7550f11f80f657881a62ee88ae2f589be6e88a9a2c88b065cc839a59998ee71e9c9677c950d63bcab616b98f62a69d0273983ca0dc942d5ccc47e03d95e26e8817a1b18cd610587321c997327409ce673187ea63b8d0633e9c4a74e84be6a658ef3859ba22a88a9e32a8d7e3528516405904e1a89caa1d58b0a712573363d9ba1599d8f66e155e33358b222c184625bb809e0e6850e42e9b766da91ab12f9ae66d950bb0698bba22b8bd626f8a9a2ad947e5ed837225b9ce5143c1a62ee88ae2f589be2a69a9e7e09a5903dc47e22b81a63359ba22f58a9a2ee861e14e80f626f850e42e9a9e25b91aa11897b60278ab669651ab6a7896e0698bba22b8bd626f80726e8817a177aa7e1c6884669691aa69f50bb0698bba22b8bd626f9ba214e861e2a68b222c1826e42e85dea9f871a211839a57884ce5999b862ad8372519566714e807205e896e071974e3d4900e18f8841578c1a62ee88ae2f589be01c817a7399b7672b896e46acab683550bb0698bba22b8bd626f8a9a11896ee02784ce6dd9f82739450f6e8843e046c53a1a040f76e8853a11f8cbe227817a1058a9a2c88b067d980f612984de10f811a14382ea2ad839a51f8372697450f13784a66e8853a05e850e1cc9b8e6969a9a6d9450f13784a66e8853a05e90ba3558076408850e6969a6e1c98a163859a7d143c53a05e826e14350bb10f84de6e88b1e2c89b8e7429c52932872673287ea81d450f6a696662209c39046da8673b9a9a70c40f71059f666e8853a11f8cbe01c889e05e86c6335840e2a68aa603d850e42e9a866dd9cd273b826e0278726355807672b90161fa8e164138f4645a86aa33c800e34f890a046832942ec47e6e8853a1059f6603d850e05e90ba578826e46a87266de9b8e220966546ac47e1059f666e880f614e850e42e95e209b8cbe01c889e05e86c65cc88827429cb601d9a9a385901670e904e3d18d0646aa3c2242811d5ccccd61058aa22a78b1e2c896667429cca1fa8e165cc8d4a32a8d061e39c521d697295ccd66610385169bba85640585ea6d4916a7148cf28a1566717c9665578dba26a99a5a6a385f21c99a7e1fa96f942ec4167d9853a32f817a1b18cd613384b66a99a5a69b80761c98d064059a7e34e91923858e433ab8e41143c7321719b7669684ce5bb40f714e8e2e01c889e05e8a9a2c88b060ba8ab60e6850e1c685c651f96ee03d84ce69740f71039a8672b9cee03d82caa9c8075143cb062c882ea0e6853a05e8a9a1d2850e0f2956e50b90ba6a19cee09b807689781c142eca9a13384b61eb9a6e1de95e1143cb062c8839a2a69cd26a39e22133946511fdba205e84164e884f614b973263b85b67d9847e14390ba256896656b9baa73f55af2ad9ba205e8a9a0f295ae0708f52403999556bd56e18c95ad665c0766f550bb01c817a8a890ba427900e3d8807607283ca742450f38b807272083ca143aae28a8450f2c78b062599996724447f10598ee7d993a216d973214b84f632f889e6e8817a103850e256896611f9c9e7209b6a7248d561c9893671ca3c21fa8e1633ca27a145447f4e8852e13d8e2e6e8817a1039b163558076405847e6de9cfe1c9893672da3c23858cf245a447f4e8852e13d808a11f87266e09bab24da7068f0447f6e8817a1db80764058f1a4088d5617c840e6ea8c623859cae70b9cbe22084b624da6ee11f825202b81616ead16a2858cf271189368f05b171059f6613d8b1e2c19d2e665cec2a03450f10598ee7d993a216d973214b84f60228cbe01c88ae6e8817a06986c62f58bba665a1ce1c9a16226c89368f08d066c58f5a3d4904e403850e01d9cee7329c521faa2a901dc5f201d450f7279c727098d561fa850d6c5c1c609481620319baa0969b15873c07205e9b8e6da85f23558512405901e42f8f5e22d81c6242825209681620319b11858dba21c99962853c7ea6ec59971059f6616d852e32f889e335840e6de9c82742872617c8d5672d8512385901642f916a22d8cf22428d3d63bd7324e884f66e8999663b98f725b852e32f8e2e01c8b1e2c197d622d890a3b08d4163bc1a62ee88ae2f589be6e88a9a2c78b227409b8673987268539cc61e39c4a1fa875a63d98f222c896663b893674a59972ee81a622b8bd626f8a9a2ad999674083ca58f59972ad8a9a5d9c96e681573313d93a222b81a62f58a9a2ee85ae1cc871a171884626fa14e5cc9cae7319b7270b9c7225b8ab612d97655cccb1e2c8a14e1e381a62ee88ae2f589be13d99962ad9b766da9b8625b9b6612d875a5cc614f13d876d665c1a62ee88ae2f589be4e8852e13d80726e8817a2a6a14e5d99996835865a6da614f13d8a9a2c78b22259896e7259d2a7398936) (ReplayFast.packedGroup 6 0x2599c1d003c0021089f6600340030009bb102bc0267d9400f000800e02b871a6ec40af00080ae37d9cc902bc00e02b853a05e85022a6872a046843e11480f66dd9cee73d806a0f280764078f5e072895a56ba5d673640f702b800e114811a10f80f66e39c520f285ea12d955103dc0ae00384521ca853a05e85022a680764078f5e10d9b66716806a0f280f645c81c910dc53a17c817a01d90163c68aa22a98cf612d8435114c72a14e817a1408a9a70e9d0a7449cd212d9a9a6a380f60239cf9112dcf62ad9cd9003c0ae00086c6003853a05e9cca70b9bf601d84aa2bf400f14e817a1b18aa22a9800e7069bfa6f885f201d84b633d90163c68435003c53a01b844a3f78de20038429112c53a05e8aa22a9a27e403807673b9c5213085ea7358c5e10dc43611e40af00080ae03f853a05e85021b19cca72d80764058fe672b8de26fd8736733841a34184de33580f635f9cba171a22d02bcd0600080ae2a88aa611285f27d89cc9112c3ca203853a05e850218781a603f9cca01d901e3d781c209b9a7e55f844e17440ff2a88aa67d840af0008aa22a99f626dc400300087ea03f80ae0f8cdf66e340af00081a620385021a3a60a1d2853a1878cfa02b82d3177868103fc80e14e817a140861e06986c60f29582174843e55780fe18c862e0708b2a20d40ff14e817a14291a2407865640f400f12a9c31000dbb600084261a3874e1b1853a3788fde89f900e05e800e1068076140861e0699bd63439e4602bcaa22a7a66d003c47605e853a1448c5e1149b99000c6c66ed800e6d882ca0009be217a875a40090521a98c663189cd689c8451000c00e6d8806a6ed868e1d3853a05e86c62a680ae7068076405901e3d18f863d7a0ca699826e133837200081c6a90890a25688b298a9c0902bc41a14e850218781a67d99e45003dbb61a3853a140861e0698aa22a78b222c1841603f800e11280ae1d29d0a33a8d0e32a844e356839a78885de51c40af6ed80fe003844a1b18b222c187360b483e2343844e0e680ad113c4da2c940af1b1844a1cd83e23908756343853a11380ae12283726d7448b096853a05e9aae6968e1601a82ca1a990564168faa4148f5e3cc9036406a2c219985120bd87da3168e4502bc73605e840e1b184a613387d21269aae696801a02b8e1601a82ca33584621a98846415924e3c9444f51c884622294890f8c25a14e817a2a69b8e752806a38583e2144901640791923d781c6256a5d67488cbe2ad8e490f8cd523369d390b4dbb603f800e1128f0a1cd868e14e817a1039b126d49b5a01a82ca34383e21d582d2414901a3c78842144848a352844d112c41614e817a140840e0698bde2f58a9e2a985ee0f8875633c87363c281a26c49b526d6806a0b28d0e0b490523c7844a9a94f1f6c48b222c1849a2c980ae0e69a523c784ce0dc91e93c2dbd614e9fa6a144cf3742913a6d043e333c83e26f54cf36d49fa62c2400f003847717a9b99115cf860c0400f6ed868e2c78b221e380fe1b1845612d875a33c8f0a4009052a8f800e0b284766e18ffa4049241400d00240684523179cd53c2ccf21d6853a140861e06986c63c2873617797893c2c75a6e49d420b29242405904e3c686a6318845133cc75a105868e14e86c62a88a9e3388f0a46a8d5a32a8cf21148ffa41290127358c661a982ca6de87366e451ab74287367524f0b1058e2e1d285c67d993a26e3aa6e6a9837251d445714e847e70e8f0a1408a9a3819c4603d9c4224aa25103fdbb614e817a17c80764058f1a03f845670e8cda37b9c4945ce036710445712d875a33d8479114c4b61d6847903fc17a14e80764078db213780fe1158452341841605e85021038aa22a78a9a32a8d7e36485c63379b7a73e806a0b2889e3c980ae12640ff137853a14096ee88b84ce4e89a8e6a5873603f9aad45acdee739513b137a8513e4cbdaa2e4f0f11586813c2dc4a336c5c61a0444f2a88a9e1068d0e1268caa113874e3369c11390c4de2c24de301b84c210a447f70e9c5a1cd9be103fccd66e88b1e2c8847e03d80fe13c84de10f8de28a7a4ca1c99c8271cab5215387ea5e74de371e8a9a2c78b222c1839a50b9b6a77c871a2adab521e394bd03fc0f611f8e2e6e8817a335840e2c78b06390852e118809e03f8f9233e8de103fcb062c8839a32f807222786c62a69a7671e942e6da83721c68ab65199c720b28f0ea9088be3e080fe3c24f9314b854e32f8072227817a1b1916a2ad8f921c69bbd3e4cb062c88cd6118809e0e68a9a2c79ae61e3913a70c9e1a70ba6fea908e169df8f9144ec40e45c9a8673b9cae02d8d5633d8e160b2913945cc40e46a84be6a99a7e3558cf638582ca1d6917241682d146aca9a51997360dc875a69f516b33584620279a5a6dd9b8e6de8d561c69b723859ae66d980b61d684be28586064018475390c0f611f8e2e6e88cd65438e4211896ee027916a51f8ab669691aa6dd547f6ed8b062c8839a2a6947e2c787de3b097c9))) (q (q (ReplayFast.packedGroup 6 0x21799312c9c8625b84aff3bf9979210c3569144837293a6911eed8a657383aa4a092860f898ba2f0885e21897ee5a487ba20388424eba97e886914a2bf98c296788352bfc7c2635a43671594a5210d8962f088426308a9e635a26e90d98ce2fe94a52a7c346241cb562908649210d2824a18bc2351883734987e51f6cefe63747bb2178ed21ee93ae1f688951f9ea2a63747db62997ee3b188625a4a97e3f2a43e9768682886914a3f3906e21798964a092862f0866a5c9aa0a637a20234998d663087c32ff91611eed7ee62598a6225867619c97261a0851e11b8826141984e82e43e30f8887e6db83e23c198d61decbc2880471b34488cd1a9ccce10c466730da9ea6cf8425179c7be803450b3428905123cb7a8bd44478eda1b90f8c3e2111927a49d8ece3b48f0269c9879111cee6111444b487922269c96e5111c87e21281c2112a00e22283e23b48446570848e80b9fca1819fb61359876142448f84ea0f2181a0c661da1121b384de81c444721a884a3b38ed2179a13a7bc860a183a0f2831841ea81851e1de848e011a11232a86ce111a071179c86a2128ed280b9ebe182860e7f29fb614785861de850b7e486ce80043e311283e2070887e212850a179965d142c87e3b18bda30d83a6199850a5c587ba3b8886a1a9888e42890a6886907e3ec816e8e383a292f94920ce868e619878e2de8d12a9e9b291a9c3a6142865a5c5450b18f86663f586a61ee87be142923248b973e109946d1a9cec63ca888e3b990a285d907e1828805199d74a179c7ba80345d3180860a83b45a717485979c78681143c5d67268681142c7baa399781130dd1e2b9959511fcf0664c444b070887e212886611298fa1e4a00d112cf060f883aa3b388661ad81c221f884a2f0a0021a4993288099361f0993690da26e5319302a6291ad10ac60e1819ef6570a0f90f8cbc23c0964a88083e1109cece3b48bda30d83562e48d2669c8cfeada43e33c19645070c81298b41732e4a411046c69285240f703d9c4e74a40ff03f8dee3819d2d03fdd3a37e9d29000c426112861e069847e179847e03f83e21b180026e880fe046844a10982d2130842a3598fee3d7a20e14a8172142825a0708df6742450b03f8df66d4447f11280026e8847e38080fe37d9d39136ccd2a9944c310980fe37d9c19112c4260009ba214b9146745443715b9d0110bdb867508ab6746442704680fe0009ba206986c62f58aa22c88bba2c1842611e89be10d85968d487364e8839a10b856e5bb84de1128dee6e3444b2c78b221e3844a6a59cba73684c2710444b2a6896e5ed947a2ad844a0dc9aad10bcb062c8839a069847a2a69b866a79d1a7319d42739806a2ad8372a9094663e084de10b9c4910dc1a6109847a04680fe1368566142843603d83ca1699d1a19984f614346676a7aa6e5049ce5169c96e37b9d21142c0fe046842613685660698bba2f5847a26f8509143ca9a55b896e22c9d2a24d9565142c50a0f29b8e37b9b85142d56a10f9589136dd02131cdee74244c30dc875a51d4427000841360d9ba1046c0026e884121098452046447f1698681046c11a12a84b66fe442704684b603f916a73b441304684b615b9ce614b811a12e84aa12d84a66fea7fa6a1411b04684a60009ba22a89b661048426130852e159856e88b9c3a11f9c4a710a3523598ce270b904670c44c304684c271280fe37b9c51130c4120009ba2114c59e1a044130469be21309c31046c4a603f80026e886c62a6845201a84124d88d060469d1613684c21319a860239ce635e8dee3fb9b527488f5e05d825a25b81c5136cd060469c1a37b9c11046c41e2a88a9e046448b70084c27344413341844e10480026e88d0611d84a612284da6a39a9e6ab859615ba22e1439a95136c41212280026e88d0611d84521298b222c184ce734859688b9cf60e69ce6736856e42e448b1cd9a8e1339cd1104c0026e88d0611484a603f84120f2841ea8e848a6a9a28656d85fe694448b2a78aa60228cc1104c47612984ce12283ca159806a069872a72b84120b2936211e9b3a736817602ca2c2227a275122cbba0698bd62a6847a26f9cda739844a5d9447b2f58a9a2eea5d6894892a26e44771078aa22a78d663388ca9114cd061b180026e884521139a5a1339b75114c4a61078aa22a78a9a0b49b6215784c66969362341808e6c49b7e05d825a331843a3fb8f5e0718436046cd6692d40ff03f84520009ba2107856618781a62039f6617940ff03f80026e8811a73485a63809ce503fc0fe114c0026e88d721078aa22a78cfa3358ca903fc0fe12984b613384c26f89aba69940ff0009ba2046852e114874e2a88aa61b08756a1b86c603f888a11d87e63ad9bdd11dd07641e8fe24108de26c79be217da2ad03fc45203f874d114c0026e88d72107800d10ddb8625b9b7d046c0029f49ba1003caa22a7a681000c00214e850218781a6046871a0039e450b4c06e01a9b61046c53a140861e069800e0b440f7) (ReplayFast.packedGroup 6 0x90c2421b7c6de1b8a0023f986f21be9f8a82ba0091b8c6ce1b586ca1b4a0327e4a0ae7c746df8039ffe89386de1b89f1a82ba01d400e4327ff4fe77ffa0021bd9f153f8cdbe8fa470b321a2b11c1c7068039f921bf9f1d1c1c7067e3870a7c647071bc86f67c2446790084661c386fa7e3446780786f27e84243119870688c80220904467027a7ca31d84653f1ceee5e04f9f2eea7c13b1cec65c94f875df946e4dc973e55d8b5e3d6ca4e8334f5398d977d04fc13e0e34f472f88ee627f4f430e8a3613ccd7de86e4ec755d974a597977e5cfa5ba208a1e20d184463f4946e2e98ec63b2a4da43f97860bf977a48c922e6bc8cce394a5e65c5a65e36c97723bcca22a3c4adb305a625238c8e22b64e271ada17a389a4d500cc0323bc4cdfab1814a2e1a5e219da5ea0d4834a5e98cbb027a26e0cc87322254caf0bd8f9e909493b252a399237cb8271f4547158a07a83d854679e48db084820a5b547d74c9878d1c0ccb65f382211bac3a69ee458b55687d6579443b10e858a84786ce81f458b1c086d681a443b84aa06e1baa10d109dc168f3a2dd0a4e1e675142431caa6d1088ccb601c88b502bc19609040a302894625169469028c0a25cb87b65d540a31e9945a5ce40572cf8f860888b3e0a6805602b80a20e78a9a3cc40af0a882922f58bba26e80ae0b4c5b689040af8ba829a69782d22ee82920a88bd626ea8466e8817a256825210980ae237890a6e680b60a882526f29b9610e84b2144c1c63d0988d109c95a10e9b9a0b4817a0718f5240385126f540570888b3e0a882920a68a9a975893a00980561099a5e6f29b9625a9bcea119ba28ba9f6605e9b9a6f584b26a644272a6a5d610e40572cf82222a6a5d6109805610edb96151857a6e8a8466f340570a482a20a6893a0288056094843aa1188da3d681ce6f29bce6d783ca37a9bbe6f5858a69848db0a482a20a6893a01582523f98f466978a9a975a2ea6e688da6e5493b2a6910e237443b094829a2a6a5d66e8829224e8cde10e48db02d84b2047a1aa2428cae236443b05e9a5e6e59bce0168cba0718f5a3f9843a1b1884924edba22a6a5d624e8cdf05e8a9a9758cdea368026015890a8ba9f660718f5a3d48f464039b9a1449aa670680b612c811d144cd561818511109ca9a9758672109a8466e888921a085461539c01109c4262a6a5d66f3857a6e542230a88b3e6f28b3e3e182920a88bd62ee89b20a6893e31182226979bc624389666618f0667242232cf8f860a482a22f58bba26c829a24f8c4619c9a5e6f1890e25992ca5eb99ca671822227c9a560299f666f34f870a49abd3cccaa60ca4ad33058ad10ffccd6aa440d32cf80d20ff4f2b33584f234e4f272e2893d3c7d8723c2cf0660a4ee33438b0a12680e28c34e4b523934a4c74de33808de67fd4cf38c88d9e33886d9334ccfa332983219a8d3d316e61e006a775307c7961a4846e42b4b5b3f187c12cac1e626e4af30eaa34ea5f4a9f0bf82f253c4227089a539272eb0a66d411b1e68119202ca4289a47bb0be9609112cefe591442b1f382fa38e9f6d0f8c21256d43a30e88ec61ee95fa10a94363b98ece0f8961621786b657a95b6218954e0eb86921e6a50e3f28fce90f906e202876a181a15110ac3a2483921257e83e258587ba3b38ed2218954e21786b657a95b69cc964a2e49a727e69575109c6721a043a310988621ee83e265488222128b2a109834e3b98ece3b48ec62f68c3621986b664286928578ee20e8982a10a9086834906e1c6876a2e4879e66f442710983e21ee8b2a11299ba2f0a435112cece3b48ec62f0885e90d86b6316993265d92fe4bd8b9269c92e1109cb2a1ee83e23b384265af885e1ad969a5a9967a3b38ed23bf96e61128b927e6965d123ccd2333a3e1109cb2a3b987ba1098ece3b48be23b18bda2f08c3621789ca1238b92aa28a9e4a2928e33c8caa6448cfe2d58a420ce86492a7cec6111929a4a58d262a799592baca42833448f12388222bf448f0e98a9692f82ea1239a3265b9d3e64a49cb0e98bfe3eb8fb2886914e4b4a64a86d82062ba98063108216280a919109c3a62ff8c1e2ca8ee61ee83e23b38be23b18bc265492c24b18822111990a10999be2d6a45e66c848e0ba8a96970a4da3eb8a022bca21a43292d2272820627e99a92cac7ba0f88de23928b2a2ff8f0a65496be3c6c822a854f0b2ca8e4a37887ba2d78bfe0bc885e3c2895246c879a9d14f0b5a98b4387896992cace4a1ee8de20bc8f0a2d08b2a65d4b432178e4a37887ba2f0a20289b8c4e0cb8e722d08f1a1f3879a64d4f1b0bc8952aba9f6d3c2c7ba37882f20f8884a65499ba2089f1e89b832d392cde21ee83e2218884a654882221999523b386b6642a9c20464e472188e432199909378c7ba0f894fe37888625154de35388ec621784465314d7b3bf9529342ca423104cf34a2928e3494cdb3bf9935316d9765b89a3a3169931318cefe68c4c5f3bf96e5316c82274f4b2b5b888e6)) (q (ReplayFast.packedGroup 6 0x8929c62299992e55fa75268647071b8942e3349a0623da24a2178a665b6986664a870668548f71b8942e3349a062179a2a5b68a3a31892ea4b9986664a8b9283383462d5a88e6789a1605388f6298895649e46e31b8963d560c01aacd523b06d8c0a2519c2248e4f6f9e28f6d55fe74e36e8dbe612556f2978c55559c68236981fa4e2cd8a908531f06fa8d11b8d31e55b952265b88624e29a363349a06216992a91098ce55f93fa06d95666fc86e219a839611b986555fc85a64a886268d88fa9cf9a16678899a619556f4c7952265b96da3349a0655f95825b6833e9cfa5626788a6655b9a1555fd6da0cf8cd2681957e560d3fa4d2986555fda323349a069cf99e228c957e6858a66962a03e3ada01555fd6da55bd1ce619556736981faa348681556ce923329ac150bc3a60ea969d2a0e60e2a0531f58f996e5489a2a4c788624b2531f68a931e3349a0650ba21a452955328ea40552fc642489547b9b9a5d9461c3829a7918551dc3aaa5a4cd32568cd251da50a68a5477548947696b947a52f550f084947152fd6da218947d51ed4769ce93fa3048c52295a5ae762947a678548f76299e151fda323bb9a3551eda162739a3151dc95a3349a2951cca4a23cab6296890f951ac2f254d54671eca4b94c0e49e0a252e335da5e5334d63e24ec93aa734a9730ea9ea6cfab25055c1560e3493b4b8996e6818c624b29af2218aa8a2178cd25b6942e3f2a21a3ec914a24e93fa21896da50ba21a45287c26788d323f4a47264a92e64ba98665de846e0c4820aac49a1524ecbfe6ff86822098a960baa4a297a813e6788d3e97f8b56320a3623108d9e2f0893a6754cd34b2885eaa288626bc8e922e48c3e0e8930239eaa0e979a36232488ce3758cd24fe942e886914a1f099e28758d32294a5423b1aa2e519a052224a025519ca4e4fe4cd32e48a5a0d8839e0e38b360d2a1f69ec89b63c98cd20b0545b41fa41d50bd92a96e96d9496c3aa49654130d09cf14b8e9ce4c792e14e2ceca68d531f21792c94c0c82263352e365ba9ce318992a61992ca548a1e263383422ff92e221896d94b8d2ea4b98b5e45ba9a62909a160c499e139fc21639f4ae32888ae14b4c9fe03c52cb3bd9a35075c1d693e527b7f0893d273ca1e273527706c9ded493ca4a082a982887a56d109cc0e2dba1c21238425490d2426898dc2620524336f93890e4cb860d3839148cd296483881a4b0522f2a798b947ac096a8b4a9f573881a62947bb2a787ba50951ab0aa9075468e10a17f9ee514cdf927f285327fa49f322988aa27c80f1464c68245cdc9a45c919214d856a819519381e85528165173726a72615da4ad421d0861a0516b1a4a1f144ecc02703513344c94d1443cfca3ecab31432ce6e8dca33942ecc22a254a2f28b864942bd0ba42b9f4942ee75a42bd0ae1bd86d284450af7d386ca7d15087753908642b853a77750af421a1061599e69421c56a15b853e799507b17da0b941dc5461a048e70bc88e5378e0ca1e345277fc80a61498de11acc2fe30186b2922505b029a01925eca3222c8979415c0a641690567fc505b0299fd5415c5327e7455f41597b27e7855e78750577e1a956782456302095d2a9545471588545412c51aa4c90470668401410cd5a8b94547151904215eaadd410de321529e5940fceca0eba76e05b503738ba4111b9d03640f9f4a1b9a10d40fc6fe1b39f4540de06ea0c9f2d00fc03e00881ed404c01e9ef4fc733aa6713e1c8b228b9c6934eccd634e4f5729384652c5d492601967a619887256d4abb95fa7c11cbcb4a043a5010e5c1061eba28d0b8c2e2217886219c866a1b883963e144670cf8b5e19243971b8872e11982e2217886219a83965df95763bf8aba8d1977a2d190352aed7465c4965a2d6975d0e5c2e2218866a55d965e19a872e1b88b8e2ae977e0e5833a0e380ea9928fd23dd9716293a6892aec6e219a977e119831e0ba872e0b8885e218866a2938efe2ae8e2e6bc965a55c973a5dd8b468334abb2939ca25de470b0e5834a88246e31b8866a0b88862597957619a97161cb82e221788624d2a26e51b973e5de976a62487b630487091b8c72e0b8886219aa43630486e10b8d0460b8885a19a965e19a978619a974a19a872e0eb97163bb820a98081ae2ae8fc69588a025da9fee55d4abb3048c528808a565db42e3410904640f867219a861e4dc8eee0b8870a3049576597934a5da470b90da59e314a202280965a51a975e3d597390b8ceee36f8aba90d8c4e9678c52880816a2c5946a5d7973a0429d9e1c28b0a8889d7e10082e2aab4abb36fa26e2fc8c1255d90123f1973e5da977a5d2a5623a28a3e3b28a5e3b797624708b4a22c8e6687b8aba43a946d411d04219a9afd410c66a5e1503f19a971540dd5765cf8f5a5974f873e1965d407dc3e8a250135da95765dc8fe737089d51cbc66a19c93711c1c346a2346e359795765da934a5c546df0bf9261119c89219a9726090c6de09084661cb8705) (ReplayFast.packedGroup 6 0x5bb57076ee9a0d5bbc37e64d923a56b8b860df96ee5c1940665e96e619883aa86e83463f28fd28868fb290f90fe4289d322239a0e762a31671f99ee2809a222d288f29e5a6f61d78ba6200570748e837e0d3a4362f18c12100820665e940668383aa74ca49e86f56ef56b923a0dfa83e808a436892a73e2f18a025b796e66839a2267ba1ba2d288b223ca7423f356df2e1834e100829e973569f2d2a911578c81a65e55d3365a87556bc37e55fcf0668e547318f86624e64a1b08588f2286a63948ec37e54a837e51c88660df923a54a4e7f2868e7d48ec37e48e54735b98f7265e523b64d87a664da04665e51937bca3ee83c5047a9f86813b8ca1248e4c87377a86e41148db084ab1520ac5d6a1e85dd1d9c5d6464474f4538fb26cc404b108802601284160ca874d199cdfe84c437f0df87663a4887e19983a23ba8aaa3fc8b9230d882a212886aab58172a7686a63218e7aa83878e2369c7e372a6e2a748ee21378f43a06850d321c43239e8f425704afb0bf91a5236c4323d0a0225708e7920bcc8657046673fc8b9230d887e30184321a98e5655f8afa198866633e88da0e994720d5a9ea6cf8caa9978d72356985e0fc8fca3f48fb23dd882e86f8682562a77a0a181a603aa30a578873e178558b2808a2a8c59a0151ccff2275c87e21a48db21f8ff22be866636c866210c8e5638b86a659e921e5a992220ea881a997aad65b588da51c89d65b09d8a5b24667979866621a4afb21f8ff255f84323958e922e486a64d783a621a959247891e63b9958a9978afa4fd985e98e8a02283a3164fa5593199a5e5562cdb247991e24e7a65e4fda88e4fa9d8a8c593e2280a72d55fc6a690d8bc28d8836295188693fcce9230d834eaa1a24a90d8bba2484b038e88869234e3f697947673c187651dec2ea0f28ff28c247672c0837e2e48e9230d887e2aa88d24e587660d5aa82951a3a22a982da520878e344884aa7c9fe91d9c77a21994824ff997663599321988765234cb020df8c06234957e8e8861a0ba98724ff99762bc96e155fc87e21a88d3219847e1f8834e2e48e9230d88d29798ec24bd8bda3b4a4ce8ef48d34ff939618687e20d38b923a4887e36c8ec261c99764bd8e2e3978e560eaa65e687821251c99ea34c88d151ccb4a8db94720baa921234c6862c288d25df536f198865a4db4b033c18b0120ac87e20a922d4c9cb9234c84e6137932671e9c721b39bed4c5cbde10052cb5e8926a97b527b2f184012c0c37e2c0887e520884a65d98d60bf927a21a96e243bc17238b90ed49ed8d665d98722e497a22199ba65df847e1a4846e834a3de7d0477b1de96e12c0c37e2e48e9230d887e2c08ec238b8e5e18696e265daad643b82ea0e683628d88bda33f50ef0e98c060f5a9468db50b318f987140cc2b226d4b032e497a21f8821e49a8c7e3238d3d1ded9326c198d51d9c3aa564461b20699750dfd27a4b2837e18687638808c1251594924c8934a545461b0df8866524957e53194e243b861a0bf94a5186c37e219931652494c64c8957e3a484323978e56186877a3ba461b47e91f22a48db2997951e3088212275951676295062d2ab6223c910643f90b240c888e18687621d98b0143bcc068f68fb63ec9112429a37e51b843238b8d322b08b4a541437f43b8866a41837e206888663e8bae93a437f0df98fa0ea97050dfc2f62d487a6924837d4b2d2ca562559392fa4e6a7952cb3c195ae56496e149ed2ca5748b8223ea73e3128c568808a022f0a5e636c927a5479506545966794888f22d288b282d45db17684fd49ee2022f0a5e636c82f649e965b65a995aad19961578c73a10c55d34b28f0656b9525570cc9237555af3c1886665da0be64c547f08ba3b94b2d2ca51f8b8231296ca2e08c4a564951551fd47e565cf065b8547f51f958b3c1952551fcf0651f557f20694e1520c82a635547f3dc99754b2d0ee51590ee3c195264b283a651f94e2206887e2aa832e21294a60bf9f1d51fd1f247e8b823a484321a98e2e395947e9798bc23498c465418a66049951d51fd1f247e8ee6997951e50bc2167fe52cb52490ef43b8f065b896a649ec3aa206970543bcf068ce8f724b5997540aca0227e4ba3993823601443c33088b6a95e8a1e23c8f9643c8ba20f05027084ab613f9c81a65b4edb1908fe5318c6e23184cd3283a761318d9b23c09a3123dcb6a042a4dd1b8c6e258f4707362868104fc31604f46e365b8cd26818c624fe8a3e06d86e21c1834e23d8eda3b28ef651f9a2a8809c624bb8bc664a80ea0c384023a28dbe19082065204c633188eda1b887063bd947e4ba92e668a8b82a2aa561318c70623dc86268d47073349a061c19cc24fe470765b87063b286e23349a0623da73e318a5627188a6668599e264a8dba8b88e8a90b4c633b6947d23dcef668a458306f8826362850618a8582409902a41f90ee944a5d91c1ccd21c193fa7309a051c1c6e250b8cd268187065b7986a4b29a2e9cf99e628c947e))))) (q (q (ReplayFast.packedGroup 5 0x64a8866130cefa68d415737188d9036c93a1208f06036886664c40db1868e922dd8a9a30e887e130834e2cf88562128f6e65d987263586921e4a9e642890a6419907e3ec876a90787fa11ba49618186025df82ea055a1760369ef9130cfa6186871a4e5997654983aa1e9834222390a242990aa4198fb28fe9d32130a42a68298d633999e93e9c71a4ff493b0b68fa5215d3820c7958ea05a3091c6cefa1c6a26e0b6893a1c69a3623e88669cfa26eaa19a0664a95221e98e928808bc23ba8db289b8fe66789a16619a52218f88551c6c48224e82da1c6481b611991e11b97691c6ce925718fa62a68b768d188663c1847e21f884a5628c3a65d881a549834e5e8871a40d9fb5206c7a661c98d618f82f2206505f3c19a093e9c87ea739a29282c9f603c493b0b6a5ae120a5ae24e97fe8d183a24b28f0621f886611f884a562952665d8fa62b5a17a28282f26354a0b28298d53e9c2eaad28e2e635916641790624198fa6130558b3c1861924ee5ae2568939358cd62367493b24e9a294b3cc064b3437f06da6590b6cefa0b6837e690553f28d953d52ac2fe51ecdbaad15303052a5cd48ecc2298147431d08745485c3a60ea96a10a4c1b60a450ef0959e81344c57a7854ba30d38c3a9938ba2344805140de8d65df42930a483cd206c81a9209b313dcce2e8f2498b26281f93dbd3965e8970d269d47a49643f34c092590d4cf6e9f9412f0d4812e0e742db0fc82da0df89a63be887e21ba436892a3a29518c1228089360ba80ea6849ce267d49a70df8f723be881a0ea8b8254c940a26991ae40d993d3dcc37e3be9981344d316033494f0ee8051231d5d226d89ba231894d2afca3e2d2810e22ca7e6938891d1d0e4aa1d04a972cf8d12a9e49a74858f9a3ec83420bd8b820f381b66849c7e7629a2656289a667d47d70bf94a90b6c37e2aa8abe0fca83e57883568e8a5460b6a4520ba80ea56b87d620690ed1f5d96273a99590b6cc2e23e834e2e48e9a2a5a3a2aa0926a2a982da1f54abf3be83f22e0837e301998254c8f722d496ea2af88fa6898c4a68488b228399f6376924248e55e321f886d56bd6ca73a96c14b3e36a75152172d4921548eca7680e43f3120837f48e95e256b88663a983560df8c0614296ee51c997a5b997060ea8b868c59c7e280a9d60fc8fca3f48fb23dda3da4b382855bbd23a57883563a995ae5bb850b2e18c36914a436808839e2ee8bc204b8b3e1428ee95bbc37e50155e30df95e2) (ReplayFast.packedGroup 4 0xa2448f1238d35236cfca43da5b5235cdc640947fb458a9bd186c94618647bf7f285ea7ed471b22988aa4b4450b85da0fe1829ef90c1c0da55f42df1798b921ada17a0b7a3de31d814e2b588e1036c0da89b8305130cc0e90d40db0c18b8203682da1fe8e9a1c683565b683a6130850a4fe9866730a6026818fd27629c7e43f99e239f9a151c6cfe65b683a63a68b8254892e6130871a65b816e46ca21a1ef90a210c86a639592ea619863e22387d25de8d3234799e28fd8a1a3baa65e68547fb03689d51efd5220bc98cd1c6cbf2313439b3329acd0c1cf060e683061c6948221f884a4e59fea1a1a00e13ea54654987be63543073c1871a52080da0e695960e9847e4ff8306635461b281a575179ce62186439b3c183990c6c31a235439b179871a24e80da52084825658e920e883a63ba84823a48c362dd8a9a63592fe4bd90b23f5847e0d59b2a05c8d023948e5a0d8a65e0e6a7ca1e393262a545e71c68f0621f9482212952617998d51c6c93a8d18481186e47e21540db03682da186a26e3fc84c1186c0da8e4861918ed07e94143231238321186c2da1c680da4fe9522619863a186996e0ea8fe61e9834222390a642a8fb28fe9d3290a948e681461b)) (q (ReplayFast.packedGroup 2 0x1208d8d088c96e0884e5b301983d371c6e2582431b2de831934dd3029944ce725695852e3cb8e24948cb2d488c9275cccaaaa412b281812924eca62ac7461b9baaae60988fbd0c1e2261ce8acd0b6d0fe18640db3c083060b680da318430789b8305238e9d659d82125b4428b0428a1e) (ReplayFast.packedGroup 0 0xd8f49ea4350b6c2da3f44a9f51caaf1070c1c22a74483))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14524141822477),(2,58550957),(3,16868411287202),(5,472901975265379155712518),(12,7473267293364367),(15,23124058253),(18,16796054013592),(21,2272956330990003364495),(29,10492577332614666),(35,55675529),(38,54889101),(40,4474338759325807144),(41,44620333),(42,7508385767961233),(43,14179201261190),(50,4294759097229713034),(51,4439367835569164935),(52,2272956331817454083722),(54,33309),(60,105667),(61,8318039591262733),(62,48261252217846910037893564600836),(63,16386966265905),(69,43323949),(70,3392973869116320281),(73,7982888557129),(74,2201632750865519133),(75,29031211655),(79,24333591173),(81,13833189533829),(85,5444822201351819793),(89,13766353039497),(90,13766483845257),(91,38401752601),(92,33484271257),(103,53303467),(106,38267547167),(107,10106652781723153),(112,47219261),(117,3699788614818142854),(118,3699789372880132742),(119,3500891359399975558),(120,3844293517493483153),(122,1533938093874491921),(125,32946117292),(126,27425579149),(127,27425327757),(128,46487181),(134,44125830),(135,3897948306243662481),(136,22279759104525),(137,917636153664972205400708),(138,15489718362759),(140,3735817413582200452),(142,26213949583),(143,58820189),(144,25280204853),(145,27690344591),(146,33346392261),(162,4902700982944932364),(164,1533938094539286545),(179,14816060118673427),(180,31861334693),(181,22591904301),(182,19733113246222),(183,4493092031125856900),(184,25950509608),(185,12252775786643),(192,4973807084423358980),(193,14664815966901),(195,30249664046),(196,4602446780528421538),(198,28642194053),(200,4403268670222078133),(201,17141404632728),(203,28501422229),(205,9859944751048721),(212,739258562479832179208),(215,6838365632402564),(216,15836121473673),(217,14041896262276),(218,23904668181),(221,19248976242696),(223,1533938093599765521),(224,9857678891561489),(225,62215821),(227,40183944),(228,15483263068296),(229,3284535288320766481),(230,32140280541),(232,66975412),(237,832476018731502141739542),(238,21380013195),(240,2182526808952676878),(243,19524392069132),(247,5677776619786741772),(248,10610549263),(250,19657937923086),(251,38394410006),(252,435196650728413934655496),(253,5022838170120),(255,30922597029),(256,21381065870),(257,20075359784997),(260,31864998442),(265,8741214802251956),(266,8595173534886425),(267,4403831274281687125),(268,34290919649),(269,4258834878076049933),(270,8597242521872944),(273,4296555239849501),(274,58782236),(275,30913940105),(276,31854512684),(277,7153549304070679044),(278,13011110677141),(279,16860476166309),(280,15691170269828),(281,6676534802969),(282,15692245060228),(285,16317441463973),(286,16246168177292),(287,30112514614),(288,66699456),(289,10351222040579590),(290,7436843799831081),(291,8741559342312136),(292,24471752326),(293,30917873831),(294,30914203270),(295,2051487103507484191878),(296,30917873286),(304,59091609),(305,8388405628270641),(310,28509051077),(312,32124522121),(322,4294053208595132463),(323,8316454741559356),(324,100457240323633501922480360452),(325,10492234943190538),(326,45176458),(327,61429931),(328,31452124810),(329,8316523453374509),(330,61429386),(332,6626779440642093),(337,8315629300946989),(342,8316454739974189),(343,16241461893165),(344,6062658566560393),(352,2820049098005021),(354,4473985939682913308),(357,6626779710703756),(360,33350339752),(361,12942928595084),(372,4294052922707957263),(374,1116409351345677996214417),(377,33476143769),(390,12113723592721),(398,14539880979524125),(402,3418942152129046),(403,11840168157720),(409,7331292307028016),(416,88108),(423,10770410850248210),(424,10774259678341171),(425,34290911969),(426,10774259677816338),(427,17212682104501),(428,2182737021564630028),(429,32528492723),(430,16654588274322),(431,32527967890),(432,32528492178),(438,16792832002101),(439,1533936716257438737),(440,55673428),(441,6274934910249520),(442,4263158245244445),(448,1967304213336971277),(449,45144653),(450,3897737271282053780),(453,4263158111562269),(454,62490254),(455,2290613473953724945),(459,5911718890649702929),(464,3139339580075857195093),(467,12426413471971860),(472,4493512590697183768),(473,16243075667108),(474,21310568424486),(475,44125833),(477,14539262101572630),(478,658832929005493176006617617),(479,7825802248416947),(480,4257672156356307476),(482,34291142295),(494,7472301440264725),(495,6626366559642159),(496,24202294082065),(501,4582000870678608405),(502,33333232180),(504,17556937981593),(505,33344809012),(507,3810949247288091113011),(508,34141684288),(510,1664564242525120511653905),(511,32935873173),(514,3419216096809497),(518,14043244959783),(522,2263984174132784092328),(523,63823566),(525,47270111761),(528,27025814161),(533,17139785609878),(540,2994456709839385),(541,24471752329),(550,7472856568203840),(557,11406618723912196),(558,11406619797654020),(559,22280832846357),(561,586208273880610171956577420),(562,2994527039927321),(563,8671190059674791),(564,4602448914733434018),(565,11760318273576465),(566,14644268689538577),(567,33479302861),(568,8739901728104975),(569,2079664646142489),(570,31865277069),(573,5912985528313328145),(574,30253334161),(576,2290824721524350484),(577,6675595278870),(580,13766481484425),(581,28635902614),(584,8670639498302102),(585,4439367835581756054),(590,3970781748956334225),(595,1792258112351079304324),(596,3100077202878996),(597,27835835019),(605,9575652813709838),(606,11688644665709068),(608,12942929381004),(610,14389661999245),(614,2292126543291641391),(617,2200997641158146577),(621,16245767637132),(624,23801450149),(625,28398221585518),(626,17072545394752),(627,4262747667444241),(628,11757088458443790),(629,16662253650082),(630,8316453934667821),(636,62496963),(637,14321487285390),(638,16383207117966),(639,16383071587470),(642,14320815146638),(645,7335878853892539431),(646,2356472129819521072666),(649,3876957330356753),(651,1750498181369313814),(672,4295322534408691854),(677,4439367835573112470),(679,17068237844529),(686,2356471858189852823719),(687,1533938092931824145),(688,11970670340647444),(689,2784864855931409),(690,7191104046794764),(691,32805067465),(692,8810758510844570),(693,17143954774676),(694,8318176627595403),(695,8072368135432852),(696,19737279241742),(698,3418941218897437),(699,8316454204688524),(700,849633170413145303057),(701,10068167183053329),(702,2996110820141597),(703,65061434),(704,17136961008276),(706,32125833383),(709,7471615073868841),(713,17553581981726),(714,4259152931316128401),(715,66699310),(718,30239173780),(720,1681503402617730513433),(726,1749969175347739153),(739,8670639496180374),(741,1289945344837040302727692),(743,1206513731101948720733727),(744,595813447149213152348541572),(747,34290909813),(748,7642403933415576602),(749,3418735999991322),(755,29979929265),(756,7365098001992836),(761,4403548216751642792),(766,5849216727577),(775,1126334332071501910554),(784,24202299093072),(785,30256771280),(786,30255717009),(787,59095256),(788,59095248),(789,59093200),(790,14179335478925),(791,33327464990),(792,65120340),(794,7011619336587609122),(801,32122945174),(811,785375704139084082193),(812,812973870064823706126),(814,7929770244647570),(816,3500680253165605508),(820,22967089928718),(822,33333756470),(823,15487830667921),(825,8315346078677521),(828,8354801822292021),(831,15904052192406),(834,24202299093065),(836,6624297324927525),(837,32123213453),(841,8989296944317602),(843,8530725431759522),(845,1021962526831071084494489),(846,33346375845),(848,65114280),(849,30256763537),(851,16454611456137),(856,4277449768890357914),(858,603204246493442935081223322),(861,65886379),(862,33325892120),(863,4295746193206367394),(867,15483263069326),(870,62248140),(872,16317171196587),(873,62232748),(875,59091664),(877,1750215465683399185),(881,28476211228),(886,66707150),(887,62740106),(888,16929599859849),(903,64875188),(905,17135624611481),(906,1533938094008709640),(912,17549278085174),(913,34267234358),(914,2290139528519686568472),(915,4230174511228949),(918,23376048437785),(921,1533938094405071377),(923,23380213643801),(924,33350330548),(927,22962927590943),(935,11839786261130),(938,7659361836674353164),(942,4263157708909085),(943,14044990873741),(945,4493479059356990504),(949,4902736579503858184),(950,5439185762833),(951,26267917806702),(952,3805351367162385),(954,34291182830),(956,6020686059508620831),(962,50381358),(963,30783392300),(964,7081983121665035268),(965,7154040715702963204),(966,3241023802980889),(967,58818606),(968,23129574037),(969,8775229331048584),(970,33346380453),(971,14183630446221),(972,1389223531295028241),(973,4087238671737352),(974,221977),(976,8319617449674812),(977,17557209582734),(978,207625),(980,33344802856),(981,6669957607953),(982,3418938796685841),(983,207629),(985,4758337232224129540),(988,4417333398921843212),(989,217873),(990,221969),(991,295536007888346133676176406),(993,6677217972756),(994,204565),(995,11839114384521),(996,66968787),(999,7826146646904999),(1002,199475),(1004,213789),(1008,221981),(1009,16860476164749),(1014,2300139211907817284105),(1016,4472477100301853),(1018,17209723291294),(1021,2001853407536357385),(1023,26488164517),(1024,12254094585909),(1026,215849),(1027,199467),(1028,28501420683),(1031,34156437160),(1034,16383071558737),(1035,5174006439041318417),(1036,4258624337328019593),(1038,29976774697),(1039,4472546355854873),(1040,66707181),(1041,4257778537069877292),(1042,23130357398),(1043,203571),(1044,204595),(1045,16241463478317),(1046,31719977005),(1047,30118287425),(1049,211767),(1050,2181857343817667615),(1051,215863),(1052,21379690544654),(1053,8315629570967692),(1054,1737062235410834150415),(1055,211771),(1056,21663712865390),(1057,8316454742086796),(1059,222011),(1061,58556480),(1062,47795849),(1063,208709),(1067,6626917680704048),(1069,13694218962229291),(1070,14680278366460442),(1071,203589),(1073,207685),(1074,7982875949593),(1075,30256766669),(1077,215881),(1078,217929),(1081,213837),(1082,4490976489398901321),(1083,3391636862564310537),(1084,211791),(1087,217935),(1088,5984022775561750540),(1091,10103759844160012),(1092,215893),(1094,2784586084132881),(1096,7444104811786046486),(1097,7786378383466204182),(1098,7516303143849202714),(1099,7083676930625537058),(1100,3826243860230861848),(1101,10770410850248213),(1102,23380213668425),(1103,6767926818665001),(1104,13689750181400079),(1105,62216363),(1109,31998188233),(1110,24472539303),(1112,24202299085329),(1114,12240000150041),(1115,3419217037377049),(1116,8316454741559341),(1120,208749),(1121,2290928621338243601),(1123,1588262417285523468),(1124,2198555455842092605487),(1125,9858297366852113),(1126,8847524773337740),(1127,20218434833935),(1128,2198555242800705986090),(1129,5851778945556),(1130,2180487014278306538121),(1131,4087236378506265),(1133,8530729333014690),(1134,7473128781458061),(1135,295488784223306193956254732),(1137,600867923725354660565526),(1139,2784589848002070),(1140,5119507910001701913),(1146,24203315853),(1157,17063668103707),(1161,50675246),(1163,25817020980),(1164,50415165),(1165,8989156282020497),(1166,7444245411029359130),(1167,5666519342739384861),(1168,66690159),(1169,15691842144905),(1170,32939009701),(1171,2571693146255889),(1172,16861685436581),(1173,25953659436),(1174,9998691795745297),(1175,896327513966534466572),(1176,2711330852710417),(1177,114883),(1178,27019522705),(1179,16243074091053),(1180,47270537),(1181,5216913843300369),(1188,1533303605060973073),(1192,3826243522003241536),(1203,1533938094539289620),(1204,16382399448718),(1205,5179121528474974745),(1208,17556949260459),(1211,33461973640),(1221,28361698446),(1223,16236607199773),(1233,7048439326118534),(1234,5297716083217),(1240,44125839),(1242,15691170269833),(1243,7892863572542001),(1245,24471752335),(1246,17138171851414),(1248,17139791915673),(1250,8313142886283793),(1256,45173385),(1280,17484849672720),(1284,9859946634293777),(1285,7470643046277660),(1291,2356472129820057943578),(1295,3716535675418321423),(1299,13833189533832),(1302,14539537382140445),(1305,2183897761444019738),(1306,5046603687848586257),(1309,19526681647645),(1310,4474267034227220),(1311,14252498304657),(1317,8738255421866553),(1320,4474338760936452153),(1322,2290824721524353565),(1324,3465180459479367737),(1327,25945727505),(1328,11406621544843780),(1333,3681346702626024476),(1334,62215818),(1347,1984685499435721224),(1355,17488072983064),(1357,9856644067895313),(1359,1533938092928676369),(1364,24202295130649),(1365,6767791511463976),(1366,34290916044),(1369,7189451003673105),(1371,30255718089),(1376,27418237575),(1380,17556949266073),(1382,8739562842305169),(1385,10492578945065515),(1392,32677678286),(1393,30118296093),(1396,4367838968524921506),(1428,153353),(1429,17139789556372),(1430,3718157463541019668),(1432,1534044062265666077),(1433,3876132843461193),(1439,122591),(1447,1533938090377750545),(1450,17475985241118),(1463,7930867471692433),(1468,65136296),(1469,850137609374258180628),(1472,8108100512209573),(1473,8739759165553169),(1474,16378096017967),(1478,10281332988987913),(1480,1025597568283200200196),(1507,66634298),(1508,14871512584336),(1509,19664385883674),(1510,2261314412278063597580),(1512,17133874262673),(1513,6415673073930374),(1519,20493046666767),(1521,66677806),(1524,3284959564790524441),(1525,11442424793552939),(1526,16243075664012),(1529,12117725959182),(1530,28368005286),(1533,7611735566529169),(1534,31734471363),(1535,33480354509),(1536,5848679856665),(1538,31853726349),(1539,46484109),(1540,66684558),(1547,21243959945),(1548,62773932),(1549,62215845),(1555,47796391),(1556,5848277203481),(1558,2180251556050810212876),(1559,27686616591),(1560,12117487982637),(1563,2254039801739206746124),(1567,2199420568770440624173),(1570,38394409486),(1581,1749511779584326164),(1588,17488091899956),(1590,548792224456107522533388),(1634,7261750340919872),(1649,14183645102673),(1685,32123213450),(1688,32123213455),(1690,15691170269837),(1692,8777570221380258),(1694,23129574029),(1696,45176461),(1698,23130362021),(1702,2001149307240846345),(1704,31049471626),(1706,14595962014357),(1708,2996110820129305),(1712,17556546373836),(1713,2001149307240847881),(1716,1750392832666121228),(1718,7258844643729935),(1724,34290919577),(1731,34150109224),(1734,1737206710017479958566),(1736,2092772300120930838),(1737,3418735993697302),(1740,9998691797842452),(1743,17140997254809),(1745,4087236386372121),(1747,4584082117095671948),(1749,3418733181419025),(1762,2254616686976842422434),(1767,8319617449679524),(1769,8989155071185063),(1771,3898158517912150148),(1774,8733980958145041),(1776,25953393297),(1780,15691842407049),(1782,34156376129),(1785,1172812184944463590414),(1786,59093197),(1788,25951559853),(1791,25951558289),(1797,32808217284),(1802,27431622765),(1805,4258307123239483448),(1807,66707173),(1813,2571693145469457),(1815,1016519721563463126084),(1816,33479290521),(1817,32928516757),(1819,62218923),(1821,13012186778249),(1823,30255718093),(1825,33348770472),(1827,2272847611142675662896),(1832,7984500744212),(1836,15420595675727),(1848,2996179539601416),(1863,9857678894709273),(1868,9997661133616145),(1873,23376050819604),(1886,1737170469836129591343),(1888,30253357721),(1890,59087561),(1894,4257461118843253273),(1916,3807240723739467801),(1921,4259152724754768524),(1928,3807662936205324825),(1931,14521590422153),(1935,28367202957),(1947,9998210889430041),(1951,23666706056),(1965,30654161575),(1968,16378901371951),(1978,2180108500249846241806),(1987,4758337853920645636),(1997,6626916070092853),(1999,32140283086),(2006,1984404021099373068),(2009,32140273314),(2010,16860072462989),(2021,316277776788966543950259442214),(2025,24337795628),(2030,28367211157),(2033,1736990112672211292710),(2035,14038809517709),(2036,674479209510580005905),(2038,1774171966985063916071),(2039,1984368424414622225),(2052,31852927625),(2056,30253331089),(2067,3392558803611570697),(2080,12514744362535),(2083,22550744935944),(2085,55404723),(2087,4263158245243404),(2091,32927468181),(2098,85641),(2099,3418942158421533),(2103,8672216411090069),(2121,3284965830342763568),(2127,2254040225876890908720),(2131,14523716367915),(2133,19661703626254),(2138,27017947271),(2142,32931145907),(2153,14038809516682),(2155,4475501975794968216),(2156,8811378329066123),(2157,38400704026),(2158,38400704029),(2161,33460399240),(2162,147225),(2164,15489718391438),(2165,27836912270),(2166,30253355662),(2168,3416945937627673),(2169,174877),(2170,5569182390880286),(2171,213845),(2174,32138435755),(2175,22860613667),(2176,65389276),(2178,6627193233942674),(2179,62215823),(2182,211743),(2183,147217),(2185,28642218644),(2187,26486067365),(2189,166669),(2190,25785823772),(2193,8318657934729868),(2194,59089049),(2196,28506688165),(2197,63822508),(2198,27432946341),(2200,31869461163),(2201,162603),(2203,115413),(2208,28507738309),(2209,30914203279),(2210,33348765864),(2212,32137908392),(2213,4439367835572841607),(2214,7191381596742208),(2216,22280833894933),(2221,16455422280375),(2222,32140282028),(2223,8777844568199336),(2225,14868013200017),(2226,10033596720490504),(2227,12814615305017387),(2228,7188488948357770),(2230,31452124815),(2232,22969371630153),(2234,46485135),(2235,33065617046),(2238,4494180741160147529),(2239,33348215463),(2240,6415673073933960),(2241,17143962644659),(2242,17131724417160),(2243,2125490676725077332118),(2244,62246572),(2245,30255718605),(2246,4511425704497862283),(2247,12186470390404),(2249,31871060013),(2251,14041897835146),(2252,31585291913),(2253,34154073259),(2254,38394411545),(2255,33484826837),(2256,33484810933),(2257,34290903733),(2259,10104245042033684),(2261,219935),(2262,4902736579635454472),(2263,29039080084),(2264,66974951),(2265,29032788628),(2269,16245767606917),(2270,2092913037880341012),(2272,33461973652),(2273,510865718464432274967620),(2274,8740318624148032),(2277,4087232486191633),(2280,33468265108),(2282,1749476389053805076),(2284,33460399252),(2287,4494221511301360290),(2289,32140267688),(2290,2093475991198667276),(2292,146201),(2293,9893138809500692),(2295,24474904213),(2297,62248108),(2298,4475982331013661),(2301,8989294401258658),(2302,215833),(2303,1750392832129249814),(2305,24202295917081),(2306,24204365989),(2308,33484288183),(2309,30654156967),(2310,14252499091089),(2313,9857472864203286),(2317,59095193),(2319,213819),(2320,4472477100292633),(2321,15421267845257),(2322,38260192278),(2324,27017948305),(2325,16452047937679),(2330,9998691797842457),(2332,217903),(2333,5588619080542999071),(2334,2180108357854895044646),(2335,65398935),(2337,17133872688273),(2338,23380884744733),(2339,21314997874214),(2342,5921439907648134),(2344,27017947281),(2348,9857679023157780),(2350,2127673134846066202),(2351,9998210895723034),(2352,11546532787819078),(2353,34290919640),(2355,8671259586045078),(2357,33484826777),(2358,3417011429583892),(2359,11546532117254664),(2363,4263157299952153),(2364,3500820990654745732),(2365,11969020535539732),(2367,171849),(2369,11056628142729757),(2370,59087513),(2373,14868009003144),(2374,30922592421),(2375,4402949244878872597),(2376,22967089928777),(2377,2199835731973388825),(2378,8670227180917398),(2380,33350330536),(2381,2356472141041641555106),(2383,26488166565),(2385,33468265096),(2386,32132126375),(2387,24202299088921),(2388,2092913033848825864),(2389,4087236379032089),(2391,28391902035473),(2392,65389264),(2394,174925),(2395,19657938711054),(2396,14595962014345),(2398,9859949053882897),(2400,14321487286926),(2401,2092913041245245960),(2403,4276777819628180612),(2404,171807),(2405,1206513730503195508882966),(2406,8847524772546700),(2407,59095241),(2410,5175524942593175637),(2411,65389261),(2412,10104240880494604),(2414,38401764895),(2415,21380015758),(2417,22962928639502),(2418,22586360369),(2419,29032788616),(2420,64828040),(2421,28507736741),(2422,11056284543244829),(2423,26749511816),(2425,34291184366),(2426,22722979985),(2429,5118802502559740948),(2431,16864778488452),(2434,25280464532),(2436,16383207118025),(2437,29039080072),(2438,33350324423),(2440,14595962014361),(2444,2784860963089425),(2448,5160506106352254490),(2450,38394411542),(2453,1534043924289055261),(2454,1533938093599765516),(2455,4602202692574348450),(2456,1750639122602799633),(2457,13975077886396932),(2458,16237696440345),(2460,15692245060237),(2461,38401752590),(2463,7471476821518872),(2465,55447416351),(2467,16384415342282),(2468,47270111824),(2469,4476100042206569620),(2472,31452124813),(2474,10103965464668168),(2475,32002907849),(2480,16383072345223),(2481,3500820990655270020),(2482,11841933744778),(2483,14678213413581844),(2484,16860475116164),(2485,33484292791),(2486,7047339142091398),(2492,31863169677),(2494,8740317004098064),(2497,62246604),(2498,31856872077),(2499,14679866453826068),(2502,31869474987),(2504,9575653082669580),(2506,150285),(2508,8322989976095),(2510,59087505),(2511,59085457),(2514,34129113616),(2517,30256766609),(2519,5216918138267665),(2520,11759150178277902),(2521,14038137640073),(2522,4261370867760654),(2524,6626917686474288),(2528,4006810749037784198),(2532,12113430192652),(2534,32138447566),(2536,1206439822641314767871028),(2537,14038138165892),(2540,14592727393421),(2541,16310720352421),(2544,7825802244214951),(2545,11414963772969),(2546,32527967893),(2548,62740651),(2549,19318233638924),(2551,5992632055781900),(2552,10877042236038),(2553,4902736442195976712),(2554,4087445900257821),(2555,3418736001052191),(2557,8601642183781028),(2559,114368),(2560,28494080647),(2561,28494080651),(2563,33340870793),(2564,31863166629),(2565,53578377),(2566,8319617449678500),(2567,4830535838628321796),(2568,14657823253125),(2569,2092666194026312209),(2570,32140282060),(2571,28367202948),(2573,27417975433),(2575,30252806801),(2576,5857215541300956164),(2577,31856088719),(2578,14321487269511),(2580,32122162831),(2582,978832084474884268047),(2583,65132200),(2584,12531135705625),(2585,10877042234505),(2587,62740111),(2591,4259643309197170826),(2592,8423313521318024),(2593,33350314147),(2595,2784863111099414),(2596,22962928639519),(2598,33348242632),(2599,30256766665),(2600,9997661137811994),(2601,14595961948730),(2602,3898476965178192529),(2603,15489718126728),(2604,32139496142),(2605,11839105964560),(2607,11757019469455886),(2608,15489718126601),(2609,6765853404311569),(2610,997784606376113508932),(2611,1921998830070982023740),(2612,16236607199756),(2615,7438219821477905),(2618,27670125084),(2619,7226632560779912),(2622,17484999883848),(2625,37782065),(2626,7473132537416208),(2627,14595961948700),(2629,24467488279),(2635,31869458595),(2636,45176463),(2637,4258025171679781516),(2638,1016014860589587770385),(2639,14588969297037),(2640,14175577119369),(2646,59091537),(2647,14592731589266),(2648,10281334062729737),(2652,13217241003549),(2653,16861686477448),(2655,19661701529105),(2659,3283976877079294518),(2660,2180758780640098328716),(2661,7050087910122048),(2662,7508379187580952),(2664,3419213677212177),(2665,3418942022106646),(2666,34156376161),(2667,34145354318),(2668,34131198488),(2669,34138538548),(2670,28367743155),(2673,34143781448),(2674,27699233358),(2675,28504539732),(2678,8775501788309145),(2680,21918982287),(2686,7895069034315793),(2688,5444222416819343886),(2689,17555458446986),(2690,10915477798539807),(2691,32943220404),(2692,4421353437072019606),(2693,3241092522457625),(2694,7984500713489),(2695,3212407602299559465),(2697,2786559312828322040846),(2699,24203315844),(2701,2784864725909014),(2705,11565311006345),(2706,6626778876498469),(2707,31854512777),(2708,13766481745545),(2710,7189166995825169),(2712,10492441101620746),(2715,28360124552),(2717,52769415),(2721,8989156283858585),(2722,34290911897),(2725,24205678757),(2729,1921853942472090087977),(2732,6624015869563431),(2733,32528492165),(2736,34290096299),(2737,15486488490641),(2738,5138261802572352534),(2740,33476144821),(2744,5857356555278881796),(2747,25786606097),(2749,23800918676),(2751,8740317007768094),(2752,2584130318511991168525),(2754,33336377920),(2755,33467740819),(2757,5444222416683541006),(2758,27022144150),(2760,28104274580),(2761,4492423457056567953),(2762,55440062998),(2763,34290919625),(2764,9998206727893516),(2766,7191376240384649),(2769,3876132708717076),(2772,7436158243466800),(2773,24192546356),(2774,171823),(2777,6802217978109068),(2778,8776741021372569),(2780,27418237485),(2781,62232621),(2783,8739762410117645),(2784,16243074078765),(2785,12942121654797)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32068,get4 s32068 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32068 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c39b0629482b26ce85e224b89366e78b922a1894a24c9346174894a02b89fd4d1da564d189fd294daba5c38de65f29b622948dd96c1c2aa5bb97795f2e0ee85d84be775577b5239b0d5c3e0ea77484be85c548f7edaab280352e783a8dfe8394d4f7649e1609ca025174ccfa6d342a37e49fb612ba00d020c08235386864b9a22e1618f1e0aa8a6e0a89b62174519b2f091994b9c6863539afe120808200389b635b8a6e6d8a5e535bcbc29664d4f1209afe020800e35386860ac82a25c3999641780da35b868233585863c785d28a48b8a931a0ae0e3977a53f4d6f03692e65234d4f6bf9b8e020800e417896a3ffa5d6ab48f1e11f846e91ea0e5244c7ba52742ab8098dfe80a40831a19b8e6e58dd100dc29a6ae400f080800e00d86725f2403700382a65f285b26ae9b8d003c67e16c86866c1800e244a836a508a5237482e1003db0619f86863538c3602085b20b89b823748e9224d82aa05a97662a180366ea9af2372800d353cd4e1748b2d353dc3e3538d6d6c1c67e1a185b26c15bb3037a30d2a0dbaa24a89222ee8bd626f8a816eaca869b08a896e7c936a94447f11f99096e6ced23b391b56e5c2b26ae5b8f5d68f065df5b83374a80e6ae5b6f343849a00b8ddd6d8ccd68a4492f6ae816a24d892d6d4e9b25495b3b6cea9aa68e5b3b3bb8efe68f58d37418de67434abb7889cd124ccb32340a2bd1e1c85e2ae45a3341821a613893216880de2a587861b687466345b2b35b9b1f2178b09374cdd237fa0a683a84ae85c4dd3aa9a16d35bccfa3768dd270f8d6e960a2916c5d4063bf93fd6c4d87a3bf98716c1daba0b85aff60f9a3a3c099b96b9d2c23c192f56b3e7f61ad5abb6ae9fc68365abb6ae84b2813a0916aeddaa12b9dc16aadaaa8638de68625aab37c8dfe8645aa7252a84967eddba67e9dd5152e0aa152a1096a8ddce756825e75a5a6776a9dd21529db9696da5282186d27ce5a531b386fe7d74d17345a1892bbde967948606799496b25aa18a2bb9e9115edf02779857a7b45a37124849600b9aa168bcd763ba5a2b6179679686ded21529ee5685ddba775860a75a59fb1819db140dd0367ed4aef259a181178c5e22bb496ba33896a2589e89174c5d283ba0ba1829ee1174d9fa17486067c159fb842860e7b94d17840854a828450f345850d679d64a678ceee59359db35c99d733e8dd5672cefa53f592f55d992e56d599759199873c196155dbd76e7fa592f11b95e964acdca46d505f417999d640c96e5b458f70999ef163bc416107850d255cd7287e895614a589369e9bfe47a588f380a17161dccd68a48cfa1058d7287e852a00780460c4aa2d61ace528cf586789b8e795dbc896380a172222961509ec27a5db584b5c98f433d0850d4dbcf026f653674db8f0a3c18636190936517ae10217aa0e53d0cd723d0478b30d84fe5e9878a8a5451f14b851d60fcf06ac257df3808e0a86257cf335a2895ded77a70d57cb52d86815edc02e148507b41e9ee617a9ee141ec5ee41e427b09e826e7a357375cd9dce09a9d69468d1a27af57b30d7878d5ebd53a56a93295e7de061ff52d308e92d15e2c0026ba577b5e283725de578b7dd9df625b9f715e0d60257f96060498dc55dedd5a774896e772576f756827676550875db9d5a0969d69177c5de421577709b81cd500d402501576f098826e7795767058816a2e480cd5d7c4b67705753133a0d95d1dd1273e8ab66de51a30989d9117cd1a217c85ee7c1573b12da0914b4c8a64b4573709e82627bf57330dc83015c9d72684d972f379a1395c9ce0237da19124bc92e26d41cb05e8556072571335c91554d1c2a219f5157163a6a102bc4fa0a680c6065a86602b91564d1816205aa3768e0a80d5a8c0c65a8568324d9681345cd726e78d155c3c92a89656ef24d96690aac0820aa8bd15b7cce216d9bd15b4c072ab888b5073c07215b896e088a23607356a30a781615a0ccfa13da51959ac2b22a2534f4d3864259a5677640982211b97510edcb4a0ed55a327aa1f94dbd36e198865e5d4536f4db93d51a2c52e1a2463f18f95a2198932918fc64218f933555bcb7e55b4d8f0d38d8d58edcb26768a3267e55ab082820e56a55bb56e8dc258e560b58b88b258855e32e2a41156bd6c222c96d9565c6823629629563c706682558b06c81be4fa55870368c0a66750f7650810a29290f555fcb868d954b7029a029344e02a3449f91523c1be7a4548314b885151cd03a2a55397341ab694c9c46e792530336295154bacac666852e7362999d4b3cda63628ce54b2e34e95b527b0d58e9a985a9da37851b34f782926644cd336e8cd1459c7b65a04ad70ba82f62b586e143de08e54d50b30bd8291429d40a23ea73e6899ab267d50a38fe9d1d418c636a80503780b86067f2502776fa132243a12d08bc0f208b9811175c72a175476b11b8769401d4b622c94b93fccc063029a053f9e5726aa83913f5c2f64b34fbf1eaa98d3e9ca164014f6f90da24a2f196dd) (ReplayFast.packedGroup 6 0x30da5e62f08bea35885ca14b84fe02b85325c599fa2bb826e4dc498f12a889601f84f25de467b5028ef64ff4533831a0f284e9dbe6b19e7114ac5ca060a58d143e12e259a13113fc5b63388c363e4a5e62f08bea35842c75e29c810a3c8966bf427b77d9e8a2ad9e9902bc0ae14a427309e9dbe79c827284c40cb03285a501fc07e0b18895032c1e6032407f01f82c6169867a26d828e13f40cb14c868101fc2c6169867a129800e14380ca21884fe60b89de26789aa01f40cb14380ca9798ece0038d5e0b185a619e9ae6556899e27c9a71032c50e0b185a60039afe298898e2679b12022818221880c9298c2c61439afe1699b120228182218a2d1143c2c61438b2d277e816911807f01f8df2382a139143d70a14342c719e800e0b184aa19a89de294d0366c449df9798cca3578d9d0b1d0362cb407f87fa0e6828a1028639efe85fa16e33d8d5646780be05f889e01f8cc63fe972244b8f121b186ce38482c61afa159262c99e556467b0a890365c54607ae19e1517cea4a7e4450f831a0f2181a13912ad0363c7448b0369995018ccd619e984d003c00e018848a17c850e5c984aa1378cd68a48a62624a54a17749331669a8117cc062003850e1379b8e3c786367fa450f0189849122c062003848a177850e5f6454b2179159143d7261379b6d122c00e15284de122806214345a317c9191152c00e12285a22c2885e003848a343849a560a85215245a301893667fa448b01897250aad4721229c81099d7362629dbd018c00e1398061071c93276441770999aa1018c00e0189b6e00380620719d0274182aa168867268d817619ecd0608680e26ec45a30038062163c21a613802ea8184810aac1c67409d060038062270867e1a1858e341a2ea086984e03880de217a30e6aa8cce2a09baa1688b1290441c700380626db81c60038062086984e00baa060aa867212042ab0038062613821a00baa06037a2ea071858e2708de66349aaa7428a826ea8e9a16841c70038062086802e146417731b8c725ed8499018c1767409d06003806217884d63418f2a0ff8b8a0aa8b0a0868e9a0378a9505dc00e01885e213589de343a8522c2849a03880de19e852e2a1967e0ff8a52242847a6d09aea73e822205d8256016896e0714a87003806217884d62778d0e12680de0388b0a1389a926a38a53335a30d19ec00e01885e213589de343849a006846219e9b1e70f4a2f43b9ef9277c062178800e0aac41a3418cd635f84d6086984e00680e2037aa2e2f3a30d018e02a00380620aa84e68ba8b0a0869b2a0ab9582217854b70f8dda875a2910aac06200384e68ba82aa1a08672086984e037885e6ce8de66349aaa3a69d0a2489ba90aad80e3798549018c00e13986860ab82a9003c00e01888951bfc18a166a6c9047cb5628b400f018800e1bf97da13d86fe6bf8062177976e03698ee003972612a8d7233e8d2a04795a246d8aa2327986a1209096676a3f6277819a3068a5a03693de25ad0867fa419b2fb819a37746ff018800e1bf972613d8f411bfc0621bf972612a829625a8a520798a5a1a099da52d4a5301881fe26dc08a3c746ff6bf80625db80da003972612a8d322a189ea1bf93dd17dc5f67bf498b63da13125ac00e01884fd1bfd1a27fa411f3a48481026c5b29b240637eda02a00384fa13c86fe1a0866e379809a1789d9202d80620aaa02e33e95a1018c00e12982aa24c9f925c68fee3d28f5e018811e7af890a2a2895aa079e15026cde600386fe1a084fa13c858e02682aa80b866e19a89ea2a18d326bf409b37f800e129809a1299fca7af9f924508fde5c6409b76a9d6a76e9dce450809a3f78406772493378582567af42670999e8e0959efd099c2720999de51bfc00e13c852e1bf85e2379a7d261f46ff14b800e13c8dfe37986fea4c852e345893215246ff00384f213e8de625a8d86362852e12994b610797120629aaa1c6a0aa85d82ae026898a0188e9e8619f7a0dc86fea588fee43188b68a8890a8668a8633389fe340a61a97788d26d4496b699971277549330ab89ea3164667098a85912ad7de199408b41e9d79020c08a9b4400f020800e5db84aa5c99b8e6c38f4261d85de0699a7a47aa3461b8886259783a65df9ad22939bfe4dc44ab3d4808300380828318e0283a408302084b6623408300384aa020a13619996825cb4667199a13512ac00e12a852b831975276c41c788d81c512ac00e02bc0ae12e975d02bddbe12fa121020c00e020973a81c408312b84aa848400f02b80820038a5214a896a24c85e20b893a124cc92e24c496b3d4852b294852a0ac808219c93a2374452b29480ae020800e4d1852a022aa2e8d1808e52392e626d896a2178819523c5d25bb452b1788dd26e7852a3778ed297953472949b82a0397ce6aa4a5302b8082003948e29486721a08f5224bab81294d48e02089330b8867d24bce9219caac102bdb066c382aa29482b202b85d3022968224d8a8605896a29b040af0aa800e)) (q (ReplayFast.packedGroup 6 0x435a4dd17ad436592849617a99e64d0963621889ce55345eb762961d16fc7a60d09fd1125cc12762880e16f85ea295894a36b8c62213849622b961653f82f6396911644790da3ce8fc279b83aa43d93b917ac5be76285ea89b8c6253f85f24f782f666a999244696bd17cd5fe50993365849606273954117ac5be53f85be66f859e16f9d8a4f799aa6648a4a23d90de3cea57a39045bf03685ab3c09649167d36e670936e3bb99bd139caf688784e5164e2ee33097b1163d96a65b8dba5964167059878d152ceca201450f06d9945142cb520bd837913fcb5279b82f68b244e728aa359126d2c24b18eae2e18d36a0343f306c83f1125c9ae17389b1106d3ba03693310e1d6ae0369545099e86209942ab0cb8429096c2f60969f250a8d52a2fe96e50a3e622a429e9d09ccb869854267529879e531425f52c94a1096d1ba78741f70db913e1eb990505dcc7e3239e7e34f415f29c93dd038c33e0e98c060bda3d690940df0bda7d690940d75ae801a53e40cb06f8a0e86882ae7aa406f6809d8a677405b0ea995100dd13e028401b2e1a5cd003c036006a2ea00380364d88019003c28e00d84ea00d801a035800e016889601ba302120a20e16988669f8405b0038cca006806e8c08e9a016a20e0329ac101bc4de00d401b00d801a1db803613a801b00d800e006a2fe00680e203780366c49b3a6bf854a168401b01b80e21c680de0068036003867e16f859216d815e6c38b2e19e9a1607d84ca28b415f057a5e5038c0de0039c8603780363438b0a0038d5a006806e8ad8685037c036139800e037838605d85a26c4800e05d871a00d841a038800e037838605d85a22cb417700380de0068d5a01b9b16099899e366406f225806d038e5e6357850d037c96a006819a003803625a801a19e885e34184de12885a600b94d901bc01a003848206682662628969006c00e00d806e00680de0ab82a63418cca0868d3e8bf80e23c989aa9bc40df003806e006980a00d838605d85a25c59b123418cca086984e34f80de3a68b8a0aa415f1068d063328d2634f401b05d806e00d800e057801a0969afe979871a1068d263329eb5096cf9230d867221787861258bc22fa8c6e358401b006848107de0aa7b4860a818401b057867205d806e00d800e332914607d8b2e6c38d9e1428c828cc849a685801a03880de13284627009c068c341f701b984e00d415f05d806e0578f1e168858e00d415f057806e00d800e332a0ca07d415f05d800e9c1815e2cb8cca9c685a107dc2ba29ba41505dc036343800e01b9f3e12681762969aa505dc25a003406f01b84e600d406f01b871a0168036106800e05d9afe341807d05dc036016806e341815f217871a00d841a003807e1289b1200b94da168407f33288d101bc0360038d0e3568ccaa0a8d9e0798dd629684ea0ae405b225848100dc03607d805a1a1806d00dc1f60169b8e003807e3568cfa366a3c660c806e16d9f3e00da1d501bc00e01681f66e38f1e17c983617a405b003807e356805a01b85be8f9406f003825e07d9afe016806e262819a01f983234c85aa3c782a2122a9f901bc05a003807e3568d9a0799831016c1f6003807e016806e057817606684fa3534177003a846356866e1a08d9e338860501bc05a07d800e01f806e09c819a13e817509ccd5a19ba3e501bc07e07d805a003806e06684fa071419b4f78f064ff406f356866e17d405b01f806e13f807e003983214b8d5a366895a07d9afe34c8f1e0669ae6129983613d827201644ffa1b85a5066c06e003807e057cd5a27a99d501bc00e01f98321ef815e09781f66b984a6003807e356852e2758cfa3668f1e375808a13f894a167806e26881991efc00e01f8d5a8f9800e09781f66bf955a261899601f8d5a3658f1e022819a6759ae63739929066caa206645eb1ef9fe90a8c5ea84c41f700388960a885be895807e3568d9e31e81f6229867e31f9a720978d9e338a2562179ace9fd8cf21f942a322588a622a867e00385b60a848ab003889619a807e3568d9e1a08ce222a42a30a882e122adc6e18148a7003807e225867260c45f73698d9e296a8b114ccbfa1b843bf00f83bd144e60a8ef406f01b9e7113fce0a17da0e5016c25e3a4807e00389d613f986a831a0f276f9e7284ca25205e805a02d902614444ff38285e9066cc363b9819912ad9c658e425f003904201f425b332a829057c15e096825d0d6c35a96f427722988aa282415f12a9de501fc15e225807e0039836003807e8838276003807e359841e1c684fe6bfa5e6143cece69c44ff05785f26e3425f7bc825e84c44ab79c826a7a3440700ba6d909dc482057889501be0721439ef284b806e101a72aa07425b09d825a7bf415f0038cca898807d02bcd32057407f01f800e02b96de22584a902bca52263800e01f8ce23e48c369798bc22fa8d6212a80ae6ff83a102bc98e294a5e63b3800e3578be212a886201f841602b92d269c40af003807e294898e3388f92) (ReplayFast.packedGroup 6 0xc8532216a26e1b8828a0db82f60cb8cce33182f60db8cf20429d6e05a866a52f9f1133cd8be643a4426554ccf07e92761a04cc706d82f62d482920f398c264490a23ed462706c8625269c28a0aa853221181fa07aa2022fc8682369938a26949c7538858252449a71a0828a65898463b289a500cc2aa14ca26e331a562297803227181ea21693b24eb932291093c5331c53221186820aa828a27181ea9588a024f193ea1609225271c2aa14ca26e271a56229780320cb81ea21686e20a28cc616e94c654794a636e85cf8fa94e116ec2f69d781fa17385ba7c98e027c44cc70a2991e5458cc3631a44265849c714c82aa9588a5e07aa2022168bf20a2884607e8da61a0938a680991e271996107ad3420aa853207a8cc6958a3820ba92ee03a89d289b86e22809ce258741eb50d853289b8cc233189d221686e258795ea07a95cd331c2aa14c8cc289ba562297803221686e250d95fa57a97d257346271899e09330c28a14c884607e8682369959658a8c8378781ba4d04c5b190981d271cdba3b2925a3a289c63eb453312580da14c99c1306cfae0d1ab292ceca7689243233988b3a0c84beb2528bcf4d2982921bd2ea4fe4533212853221b432339883212e5c0da66743232e0828a30383212cecdae24a9c152bdcd322bbd75a1eb9909143c0da0a2999d106ce6e4478fc20bd80da20391ae0f383aa14384191c8c0da46c45330aa8b823a68ec21c8873a14c8356378a51514cc2aa2e0849620399caab480da14c99b1281c94623c8a0644890e225c4a9790d8bba9cf8b8230b81720d5aac6a844a0b58d961ea438dba2824a630179731277e24a24d8019244ce2e3cd43df3b295f90aaca6224499e60f7a26e1b8a73e0aa89de2a5952a8089a4267b98de52a9a212a5c9de298828a67989120f7a26e3fc86e29cf82aa2118a92690952a67b997a1a0a02222c83aa3b281be2a09a21277ca6224499e60f7a26e1b8a73e0aa82f62a5836e0cb9a4267b89de2998a327c84a9729899e624483de89b86e29cf82aa20388461a099ee28b83aa65e4a630a282aa68343df0aa83de5014a1f1a089a30ea8a1d244d9e603682aa66f471b2aa80da0bd89110aad9e60a289a2298a73e89b86e23fc8eee0aaa24a8088a021c68b4e68499f625188b223ca6568e198e636292550aaceee0a299e62688a6289b86e29cf9a1267d95322a58e720aa98e52a5c80e21199821a083aa28b4a87420a5d92a0ca0648e90e24404a630f7a749294c32e39c842928bc8b2287c2f6396a1e697d49df54a89de68c4a0b23c9c5d277d8de0be9a2251e99ed0f7e26e0f748af2e1828a363834ea0d839d0f7c9de167828a203964a3fc86e222b9a42683a24a06d8a0a63782fe28396e6216997a64d83aa0f7a505283c1b62b183a69969a2229799ed282c28a2839a0d22bc59e277964a1b8828a3fc880e28286e23fc952a68398de0bd8b5206d83ce3eda3fa4449d1e39ba4f664d88ae287885aabf4a1f0bd829267b8ac61e1a8c26884a0b2a4859e0a2884654a9a42683997a1a094763b283aa3998fae67b923a55b9a2100ccd8e0d380322ce49df16786e220399e227781b62878a0928ac3aa1ac4a1f16799e2277828a283c8464b38681282e09e3bb98e5277c28a3bb9a11274c28a58a49a34db89a1273c0da65449b73a683561e348d7235a5925e549ab03696bd25dc20e0e981b22e58975268ceee670428b9428289265d436263c0da53f498b181a5550a2e73a0a2498759280da66f496b3c09615254d63603699a9252d6be036954d0c3c30e54a48f739fa59299d428b304a2020a248ab1e68951229c6423709fdd1efc0da4d0460b036961d17ad9ca54045330368e9a3b0995238b9b45125d6163be964d0a2cc12433828a54a84960a29321125e26e0a285ea12586e214c860a0cb885e099ce72529a67e09982fe7db460b125853221885ea1b88c060a29d8a211950654794565388682287925a9578fad14cc28a0c3ceee54c428b17a8496203828a218830e182935a89b8531182e26e17a84961b882f60c3828a2189d8a67b9a2244696e50c3e26e12585ea0a2830e1b88862762880e2a48b6a4fd93e24d78c2223c83a695580e20cf9e6e3acaac90c3c30e1b89d8a182832e39c842a632460b30188466778a4a182430f1b882f62189d8a203830e211832e39c885e7ca8e3a1ef430f0c386811f9c42a1efd692a1880e10c3c1b20f38fb63ee90d63dd8a2a23d897608396c10a2c30e0a29a211e1c3a60cf84fd0a2e26e0c3940617a84961b8830e762828a1e1997a69098de910885a64d478720387850a2c6e20bd880e211868206c83ce3ee8f7667b86520a247871e1911e3f0921679b47870bd8e6eabf911a67b430f17a830e1c6ceee689460b1a099de65a865204283f10c3c30e9d245f72fe935d0c3c49617d830e89b86e117cceee5ba430f287810a23c880e17c8fb643e9e6e2ea83aa27482120c389ce5aa45f776285f5181ceb603845f73bb99f517ccb6a))) (q (q (ReplayFast.packedGroup 6 0x29996922be96d50c8c2fa00c935d0a3c29e0be81ea01b82aa14c880e21183221b88a929588a020ed83a60f785ba0a38a6622c8a92302868206f84a28be8e2e362a3c9128d51e12894e10a3c80e07a829e14c82aa0c886e20ed828a01b82fa2118a920f785ba07e8da64c88682562a8b60a345bb0e98fd5128ceca2a043df0e9a5622808c0a1a081be4f88a6630999de6568d8a2518eca46f43b70aaa56228085320c886e201b88460a782fa07a80325b083b651586828be8d8a06f8f710edc8b2396910a43c935e299a2e25b5429f0be81ea0aa85320a2880e0a783b60e983de4faa26e1b88bfa89ba5622998a022e09516680927a23c991e6f9821661143df07a83b60a782fa0aa85320a2880e0c886e22a48b4a9588bfa5459c6230993ea64799622998e8a0d18eca4719a010bec1ea0aa853220382fa0f781b628d84a20e99d323ed911216ea26e1b890b244e90ea99694a516ec1ea0f782fa06d825201b82aa14c83221b888b20a444a30be83de28d81ea06d825201b80320aa85322e0880e89b86e222c90b212894565a4a2fa49e8e2e5a6a3ca37985b9128c5320a288468a08da607e87067a743df0be81ea0aa85322e0828a203a26e1b8810a0ed84a20e99516631927a0f7a4bd128c1ea0ed82fa14c82aa89b86e2042828a3fc884654599621a09c6249683df306991d0edc0320a296c90bec1ea01b82aa14c8b82203a26e1b8829e0be83a63cc99129048e2e8e595068e8873a49e42fb01b80325b0429f01b828a674429389b85320a288468a08ac9042c0320a2880e04287865b241eb01b80320aa85320a281ea0a4961e58aa2022fca26e1b8a562280934250d954e2998a9658d8a0a57a95963a2834619c83b50a4c2920a282aa14c806e07a962a8808bf289b86e29588a024d08a6658d8a0a36e9596ad188460be95cd0a4c06e58741eb274829214c82aa89b86e29588a0201b80320a2880e5879436553a90e988a2fa38b913a442907e07a88460f795fa71895ce0eb88021a495e907ac25207e8da61a0959607a429327482aa14ca2022fca26e1b8825201b80320a2880e587954e042833e037884657e95ce40f82fa38a86d695440df07e8da60a7406f55b82aa89ba5620a4806e037a73e00c8b820a293ea4c893f64d783a6128927a4ec8346a23939d0a4c06e9cf934101bc29203780320aa828a203956e01b85f62b1934a61545f700c956e0a482aa037a26e9588b8251596d636e84a25a4927a5a685bb8fa96a501be26e3fca562280956e24296ca545806e0e9ab2236e82ea9b388d9128eb221ce8ec224da5d10a4cc2600c82aa14c828a58aa56289ba20255b8a021b88bf255396362a489460838dba9d890fe0f795fa0eb8bb1037c4a214c829289b86e2037836e9cf828a17d832e16e45f714c80de0a4a73e0a2884655944a30a480de9cf8c0a00c880e4d784a2a8593ad128c0320aa8532203832217d86e10a4e73e4d082aa9588a0255b80de00c82910a7d59632086810a4d54e58d833e2518dbaa4e83ae57e40df274803214c828a20380dea27a1da2fc8c0e08186e20bd96ca05ac3a64b240df274a73e00c828a4fa9a025b2820e95b81ae65840330aa8032037816a0a7953105ac532128829205a80de00ca26e1b8828a54c940a67d988222b8fe606d88b2190889279d44a3037803227795310a4c16a03780320aa853289b86e29588a0250e92ee8e080ea0ba89de7389621037c03214c82aa20380de05a41eb06e9e9d037c85a89b86e2593993e42983420bd81b60a480de67d87ae34c978505ac0320a29a1100cc5320aaa26e1b8a5622e080329cf88fa05a81ea128829e17e94a6541951e52482fe24045fb03c85f90a7e5624bb829e36345fb50d920ea2a44a305a853289b86e221680329cf88fa07a84a20bd836e0cb885219c8dda0a285fa22ca2827d48df67df45fb3339839128c3de58795ea58d899a56d41eb05a803223e80f214c82aa2168b82958828a07a8cc6481a8aa50a41eb05a8532216828a58a8cc2647416b00c88fa0aa8532880a73e216a26e1b88bf29588a022e0828a203884605a84a207a9436271868107ac8fa03c81e9128e73e958813e4bb8d8e5e896a107ad2da087951505aca922d4816a07a82f61a081be12888b27518a2e152d1162ea8ea9128d83a160995907ae26e5658a0905ad62a3099a02611991e674868265888f21418e8a0d083aa449908e152403314c885a89b86e207a803205a84a217e93b24eb93e20bf863b751910a18e93c5128c16a00c81ea14c82aa89b86e29588a020a2880e21184a217e93e24c8a2fa1cea38117ec28a05a93e9128e26e12886e1173d37e4ef85824e444a34faa90a28793c505ac1ea0a285320aa8b8289b86e2880885a00c89a6958979205a8cc606d8bba30b85ce363834e3f988ae489889227989ea08d8b3e3a584a233388b27a89e7617e9e55333d8c26448fe265645cf52494c65298dbe1734cc7611991e6318dbe8fa996105ac1ea20389a6) (ReplayFast.packedGroup 6 0x63741ab0a780d689b828e00c885e01b86e20a28ff206a93ae4f187164ec41ab0358032218806e20381b606a969228a96a506ac3a61ac83da62981aa625429f0a29a0e0a38032035806e89b86e2218828a20396ca1ba98c50a3c0d608e8b863158a0201ba26e1b8828a211828e297a6220a7868236981be36281fa7a788b233985cd0a3c28a01b80d621181fa369823a2e18c562808032218880e1a082aaadfa8d20a396c50aac0d608e88460a28b863158a7e1a0806e07e8da60a781be3629e863ad9eae24da9750a7c28a4fa80d6211828a1a0806e22481b207ea79108ee26e08e428f4f999fe25d97b908ec032035886201b828a20386e208e832e217828e0a78bfa0998e490a7c32e39caafe51582fa5b9428f0c89a0d08ec23a0a2806e035884607e8da64c7868108ec0d601b86e20a28032218880e5b28bfa54541eb03694465b696b26ac8385035c84a0a7803207a80d690d8b3a2f0898697984321a9a2921cea5e9035c1ea2e1829e01b80da00c828a30b880e03583e60e9828e3a4a34610c86a63958b9608e836e4fe82aa4aa92a674ca65e3eb8f9297988d28868be2990a4cd0dbc43238b83a603693de0369d323ed911244e999108ec4320f98d1a0dba6ae8768dca08ea9e28ef436f3a483a603680f20db91da4f48d2650b938d0dbcac6254428f0e980da66693da06d8a3e74c8fba3dda72260940d707a806e036803203584321cea3825af40d72e1836e0a7806e03680320a2999a4ad93da5ae92ba03581b6219a24a3638d3621d8a9e6098686641a8364c9975507ac3b601b81ea0a780da00c880e0a394fe0f7cbae955428f0368bfa53e41eb07a829e01b80da261828e5af41eb01b80da0a2880e07a83a689b83de68194f24fe833e9129d310f7c0da0f78bfa4c6934a52243df0368bfa53a41eb07a83b70a7806e0368032261a34666c41eb0ed829e01b80da203894a26194fe4f781ea0bd995264287220ea834234c8aee32b43b70a7806e03680320a294ea666a3466818bae106429f3ab83de10a806e03683b60a7a0222cea24a2808b4e2aa8952037999237996650a7c3b60a7806e20383a603693de06d9d3228f8fba3dda72260a442b01b829e20380da2fe94fd0a7ceae0a783df89b8c610a7c06e036829e5af8f6e9cf88fa01b828a2e580da25494fe6ac99910a7c06e03696be01b828a0a7801a89280da126429f0ed8032219806e036829e53f43b7143806d0beceae0bd82fa4599f6d0c8c3b60c895150edceae5a282fa512437f08498290a7c06e03699520ea990a0a793dd0c8e4ee63142fb0db8aaa29442ab5b680da21b429f0d087b632b424b217991901bc24a0a7a26e01b80320e8828a0aaa5e69588a661a9843239ea36257042ab89b86e29cf82aa80895ce58a961e5928e3a04996350aae26e39c86e20cb95ce50d842a592424b4d08032092829e01b83a2217828a592a5e6224a26e95886a610c8e7a85ea3621368c92375956e57a95ce57e95b6a438692190a1150a7c06e212424b4d0803225a885e21895ea09295fa553a76a08295b5092c06e57340df66c889a66499aa300a8c901be26e2748032037a73e01ba2029588bc2299a5e636c963e587963604acb4a23ca52293fa4c101bc9d289b806e1b88c020a288465658da6037a73e00c964a587a90e2d38a32042a8ca58d410b28ca7562998bc2867a36209240df0a2810a21180de274410b585810a0f989d200c85aa3a4812a935873a2c0412b89b81290a4c58a1e887aa55c412b1a9843238b8e56483921250d95fa58f95b60cf83ae05ba88e3f2895287ba65e44ea6ae587410b042812a553828f9588a669cf828a2e080323a4a2022f08eea556a3622ee8862219884e233a1fa3758c7234f866e10f85d904ac10a55380320a3aa8604a428f277812b00c886204a961507ac86600c412b00ca346203934258f94362d4866221995ea1e985be223961e42a8d328fe838255d410b553964a00c886225a406f25a898500cc28a0aa853201b812a958a26e1b881ea0429a1200c8a666398afa689403304a828a14c806e07a810a684a26e1b880320e9940a0df98e500cc03201b96e9042c1ea14c82aa89b86e204aa562280806e00c880e211810a299828e5ba85ba22c8b4a689868254c81be0f7428f0a2806e684410b01b940a04a853289b86e207a810a22c890a06d8291042c53221181ea0a2812a89b8ff20aa86e201b80325b393ee04299665f0951a4969c623eba68664841eb01b81ea0a2812a01b80322039a125ba940a2b19a2655b99f507ae73e67d412b593806f20381ea0a785320aaa26e1b8832201b85ba958828e0be8b820ed8a6604a98ca547996a0bf927a3b29d46649945a442412b36e91a604a82fead543df5e6a2f90edd3224eb927a0bf863a4ec406f0aaa562203806e07a82fa0a7828e14ca26e1b883224f88a663028b820a299de6308dba0bf858ea85a3ea541927a644432314c82aa89b86e295881ea0a3829e01b80325b08322)) (q (ReplayFast.packedGroup 6 0xea8a4e9a4914e3ec83d60baa3b1038c73a935406f00c805ba7399ad012c05a21781aa016806e012829e538a3461b8880e5d295fa63e80e25a941ab016885e06a805a012829e00c952601ba3461b8803220399325df964603896e106ac05a217829e016806e8d186e22d1804a06a949247c91fa531945650da0ce0d1a9a6290951e0c4950506ac06e8d186e2211880e1a081aa08e824a2e2a4c66e98e2e955992e22486467ea429f2188059092cbf609295ea202961d092c3ae0cf824a04484fd08ecbfa55d41ab203969a597954e0d087ae0ea8239016c0320aa805a06a99b653d829e5ad960e00c880e2feaad266b42ab016880e0a7ab0a53f9616252aad22fe99b10a7c866016c03201699b9096e7d24b8405b53f828a012880e2bb990a58583428d199b20168239038c7ae038404b012885e096428b06a8032272425b01281aa00c825a66d92ae4ac94f66538d1e34c8d2a234a3f666388660a298225ad992a0cf91ce669425b012ab0a34caad2654a9ce21994fe00c880e665825a3eb8fb2886914e05ba40629096ad0a2ce561ab404b012828a01ba3461b8803220388620a7921a4828bfa47b429f01b8d2a34788461a080326e6a5e660ca7d200c82aa549428b012803266e404b0a2829e218806e8d186e2203804a38b91f2487a556483429f218806e34ca3461b8829e5159436541a9160e9828d0a7c84600c8d1e34a829e9f498321a082ab21182a241680a61cc9d990a8c892415429f6e6a5e50a2c28a654428f2909b250a2eb0a0a294fe8d180322038d32642a9ce665834209683aa13f8fae3ed8fb28869112453a5ba396a69224396ad0a2eb0a53fa34600c828a38b999620383aa46ba9cd0a2e34600c880e9318d32a7399962c3825a3ec914e9a4a996662947e8a6426750894d25108aea52b425b0ea91d107ec1fa66e41ab3ab81a908ee4268f491d107ec0da591410b0c7810906ac02e00c9afd00bc8461a0802e096802e2179936592997a00c9a3a2ff806e203a5ba0d18fca886a4da3ec914a0ba925a501a4a267b8b56342402f00c844a3bf803201b81aa21896e2217987218a889200c81fa97a814a00c987264c834665d88461cca3025e9ab660af802ea9da32e29699ea4739a1d07ed87264c977e1ec846e613a0c106ac0322c980324ff81b265d83aa203885e64ca5ba3f28fb290f83da2e6a5da61c406f01b964a00c844901bc8461a081aa01b81fa08e825b21896e507ec1fa2ff880e2fe86e23bf997a45b8a3a2909a0e0c199ed08ecefe07ec0322c9803265d98720ea8846203833e949816e2e68fca2fe8fb21b8a8a20f69a0a069830630599ea4739a1e891a312a26406f211868201b81fa54a406f07e806e00c940668e997a28f8db507ec84601b895a06f81fa3bf895a36980325639e1d042cc162b7406f211868201b810a06ac03206a410b00c9b1604280322c9803265d83aa68e8846203823a8c4a89a0c1825a1b8423b19481b22248239096c60646b423b1499e0906acd7a549410b2938db62bf40d739b86e101bc0326828efe683403303580320428e922e0886201b828a30b955a06a83a2217a5e6224a26e880a56210c86a63fc86e22ee8a0238ba17a8d88e7a3248dd62998a5e278a2922cf833a08e825a0e380ea49c8266961828e63086de4f8428f5a1966e0a39351099c2664d5968a59c828f19086e5099c2660bf86e63808781099d3aa62f83f65f8425b0d2885e0e28cba1e2423b0428b82035803201b81aa8808bba3a4a5620e8a5e68d8a26e10c86a639e8c923758a5e8a489ea299889221788520a2955a218823a1e285c218693c64d793b24eb88e64c8423b101ab3a49ca87d06ac10a0a28b8200c955a0358846931873606aa43648d8bc207ea5e6224a7d241d41ab04280d600c806e8d186e2211828a556886220381aa07e8682562a8d254583de5b241ab04280d62e0803293187361a988463a4a73e880a5622ee8bc2224885e979a2929f491aa1e2410b035806e06aa26e1b8a73e00c828a042823a0968266808a24a28098de67b9662688426709680d600c806e89b86e2218880e0a8425b03581aa9cf828e203803201b80d6042885e89b8e721b888620cb87e6099423b683885e89b86e22188322337976a631991e1f28eb9042c0d601ba26e1b8828a211823a042825a8928a021a0997a1609879096c682362868236981be0969529042c0d606aa73e203828a00c806e211823a042828f3378d41042cda61a0a26e1b8a73e218885e04296a651595ae268410b89ba73e1b8824aa4583a630a8d8a89b86e22d38a923fca73e22c8a2e042951e5318e86281424b2fe950508ec0d601b81aa89b86e29cf8032218828a203823a5b1995e6738bfa544824a808834667f91ce610423b06a823a0358032217a0229cf88620a299625b299d2680991e0d191ce611423b035806e89b86e200c88620a2880e545898a5b241ab00c80d601b880e08ea26e2e18c560a3829e06a940621886e25b98a0e) (ReplayFast.packedGroup 6 0x2e492c6094802e30f87f2349a4c634c8866979a362395a3be3c286866e99b8e11f89d635c864211b85d66c6422f03680ce66c82ee1f0915e3de8a460058b9230f802e00380ce0d380da1fca4c638b8f0a72886421de41370338c3e00b800e00580da04d93dd087e2521ff83d9050c42210583d904dc0da26192322088b9262e92c608740cf21880160d38c3e08b8252033813619a8892412868200381b2209828a4bb93a2158a7dd04dcc3e6ce8016033889600b858e0508136489834e08b885a30e8b928e08e26a0ba78219084f60a8458f005834e30fa1c66ce40cf163822e21680160d38b928e092ee489843a033a3de49c86420a88892090a9b50a8df867f99faa7f886ce1d682a1033c0160d3885a2e4843a4bba382021822e0948c3a245855e1b8a3820ba8a4e9a49ca24578e2e3de849a10592264bb80ea8e080862e4834e30e8a4e19082860819812100806e2f7813a0338e960ff82067ea9ec21808c867ef422f08b858f30f9b3910ecc3a4dd93169f0422f005a3824bb80862e4885a0d38c3a30f867a921926a08b8b2e6c3858e8f7a82ea6d92720be82428af83d6387867218d8439163c02e6ffab2600386822099295157caa23a397662e48e8e249452b3bd8efe64e43f3293a54d0a8cef6626428b3bd82a103bc3f20a2404b2a68ad1005c0162188049005c01630f80e303683b6003922e01fc822654404b03687f2216a9b2005a9b63bd993e8789981005c04a30f9afe012807e14a88663a48c3e0368bfe53f9952162819a2d783aa0d092be293a40645391528d08fb287ba3faa738e5a0bd8ac2acc80e254d837a32f80ee005407f01f804a60f453303699b1149c0da5d642ef036999101fc55e14c85260128e9201fa342a73407f036886664283420bd807e6678a3a3e1a3fe2bd999101fc0da01f8a422889992906a9c901fc1e60bd80da30f8866642834200b92c66b99ca28ff8e2e2bba4c610f866e0bb8d1e2c385a601f947e87e458b0369909157c04a14a4533012898d0bbc02ea4d40e30bb80e114ac0da1fc4527036804a5ea802e30f800e143c0da209995113fd74a63e91864f144db1f787b65cf43df60596fa50497f10efc68e0f7404b2188c3e01240631378061061c1860ef44a32d2a4c1126c02e9fd442b00ba2090ecc02e2f940e30ec80e107dc7d207d425f525825d106c29614a44071bc9a510fcc02e52043ef3a398690f7c02e1d243db00b87450f5c02e21443b700b88490e5c02e71d438b1d583950e1e35e1c2436f00b9b890c8c65e2af430700b87410bece9693342cf15597d50afc02e9a542ab25b8701090c6c6090429303682910a8cefe65f429f1ec8769012c29e2ff86826ff9b526ce867a3bd8a4e953914e454a1ee8fe885a64f8342a68978610f804a00b875234c82ea54d99f50a7c02e00388265e3428b209800d092cef664f423b08588f5035d9c2036964d01bc34eac3894d012ce2e39880d500bc032012997600c802e1208032012806e64c802e68f88461a0824a591406f00c804a08e952600b806e6ce423b00c802e6ce80320129646211868200b9a3e08e9932092d8723a28eca36f8a8508ec03201296462038e9a21696e22fea3421b840e31a682cd012c02e00c848200b80326ce80e2012802e20385e601b86e22d18ef659396ea64f8346936864a0ba8a4e290940a92899f5038c02e00c9b3a012834e211868200b8b924bb8ef64c2964e4c3821e50285624898892189404b00b80326ce88461a0802e203823a3bd964e54c99825ba8bfe01280e23eb8fb2886914e96ea54e64f8a429048b8a67d423b211868200b880e3bd964e54c99822ff804a0388fb2453a54e2938a4228e8a2250299f6684a41aa6b40e30ea94760f58ad6684406f0d581721cea3b1012ce2e3989b461b8402f00b80da21f8032665402f00c823a65d804a01b884600b9af208e873a03888621a0824a00c828a61c93fe18a850608297e50a2c0325b8423b01b802e01285e61b88b462178862038823a57e96a663e8f5a4f1423b012806e00b85e61b880e2217886208e954e57a9b564d0423b012806e211802e6bc873a1cd85e61b880e2092886208e424babd867d08ec846203a3b20e3833a03a83aa2fd868208e83ee3f28fb20f681a66189146157423b59e935e18a8a4e0fc40e3012806e211802e6bc87361ceaa8a3a48b9297aa4a28afa2928c49a2e0a8868101bc03266eab0a012806e3a980e28e841ab7d5a1422ada14501bc86a2199952012828a1f8803206a92ae608ab2601b868659d98224f586426139fa901bc04a0d380321f892aeac993d6215806e0128e9234a80324ab8d1e34c998e2d2a4d62348e561ce8db264aa30a66980ea54341ab012828a1f8834e3a4885601b8bf62d18b9230d880e06a92c25d6990a585982aac9846e0ea86361a193de293a69245391524578fb24358f7a0f582ea8c280ea21d8ed670999aa2cfa52a23b891a66441ab012828a0d3885601b8bf620397a258593de)))) (q (q (q (ReplayFast.packedGroup 6 0x28981e20cd82ea889836a6eb838e13d9f8a1b49f8d05ac0aaa6d882202c813e0128bfe30f816a04f804a30fa9c62d68b2d0a2c0aa04f804a02c8bfe173885ea45a64a886914a458828a2088336a8582eaa66428b3d594a5078d2829e8416b88982ea2bc8b2d04fc0165a9801631780aa00596922088c3e003804a163816a0c4969a6bc8692224967a85e810b1909fe102ac02e01280b230f800e0a285ba209868202a813e0c7a2266c48b5a042413f30f9b3a00b800e20986822178cda96e8fce8fe906e22582e26c49196a829529042cefe67b40abab485bd012c04a04280b2305801630f9b1619e97fe30d83a221783ee3faa5e636c935e47893b20e9a65e86d93f66178ae1012cc3e042804a02c801604f87da02a8afe6ce8c5e2178cda9cc834624199ed04fc04a0428c3e0f6867202c831a2de8a9a005813e225a9b620381760b7978e064c01605a8c3e09286920d19ffe93687960baa5ea6c341770d5a2c6210ab6a6c3aa2e40e82f904fcb7a04b97fe19c81e63058c360e89af23faa5e68d883620ada8eea20824e05d819235a410b02c804a2de8c3e4e0810a0c7813e6c5404b15885aa2ff804a4f193223c693ad012c04a53898a62d782f23bd998221788aa63e404b02c8c1600585ce30d83a23fa885e13485ce0e8885ea4583a602c8bfe5ff8e92979a64a3f28fb2012a46a6cc91f252482ea88983ee541a65e286951d012d4a64a097ee2d78466a698a4263298c207880490f6c3d60f685a5173cbfea6d8f1aa6c456316a80b230f85ba1589b168d1867916ecafe8d1978d158c0b230f80ee1a085ba16f8efe305952a1198a222909a2215899ed16fc00a2a68b765ff8e622b383ee91f8cfe5c0849916eead22179b3916ac0165a9828a0c4858f21781690a2c0b2005828a8d1816902acacea2180a9158cb72230893914acace3468a6e39488c50f6c52a00343376cc88223eb8af2886a5ba60140b316383361b180b21b885ba1588e3a2bfa9aa21783d9158c6e202c833616e8e2e2d185aa2e4a4c6904856116ec2fea8645ab16386e20cd82fe16a885ea459852936882253845ab614a9b1163c6e20cd82fe02c80162ff8a4e9a4874e5a94563005856205a43370cd80165a480b21b88b46a6d885e293a0ce62545633d682490cdc58e0cd80b21b88b461588f5a63e456316383360e980b21b885626018a4e2ed458f217833602c86e230f8b2e5e38563a5fa21a45288350cdc33630f802e003801605a967a3178016487922202c86e22d18bfe6bcaa8a3a48e2e3958a4e190a692728915e0f28f7a497877a08182122cd96d63d1a5350cdc33602c86e22d1858e1588a4e901458f16394a5169c68203b98a5163c02e0cd8c3e02c86e22d1889616382e216982f60cfa33a041a6a9169c6e202c8b46a6c885e293a0ce531458f0e9868206c80ee538910e8ce4563454a3fa4538fb2452a21a0e982f60cfa56eac0ab310cdc0165a4833602c42a35b994560a8969a2c583423e58e8611b87750cdc02e30f8016225800e2ff816a5a9885e2098a4e5a694561a0a6620b842a35b98336515426752494c692e946d05acef65ba40cf541811e54540b305a8afe05a80b20a886e2158885e2d180ce6bc8e2e6299b220d198f9033c3a62d1801616382fe61494ae09994860d1a1b634ca0ce9369b223f3945e38286fa1c3900a033458f2d19886526a0ce21c8a425c78d32628456305a80165a9452b20c868105ac0b20a8885e1b8816a0a283db1f68cda0bf882262d416b0f680b20a883a221786e26bcaa8a38ba36205a8b469fa8bfe4eb98960d8a5aa96e416b0f680b26bc82a20e8a5e6aa28b9205a43db02c82a20f6885e134cefe13487da33688e654a44d3005968e514a1e25a543db0a880b21b8885e2d180162ff8c3e0c4a916992864a3f28a423eca43e0e1923e52998c221c8d323b14387531a46a625431300596922d094550a8c0b21b88b460a88afe00596a6217929663ea0ce4a68a22290996a0c499590a8cc3e02c86e22d180ee1a09bfe6c5801621791e24d791e64eca0ce2888a424fd83124f8428b0058c5d04fc02e04f9bfe97a84620e1416b02c83a28d8801630f8e7a3288c923278dd64d796920d8882204b800e0e788920f5834a077a88102cd78e1b8828a2ff8c3e3bd8efe08980b250098e20bf9b323eb8fb2886914e96ea69214a8a4267c884205b952d02cc2263bd8b462ff80b2a6d82fe9fa9b3238b8fae3ec817291fa21a453a5ba9a493b6290a45264540b30898ef62d18bfe1f5a9b6208a7ea6cc8e2e38f8fae3ed8fb28869112453a5ba93da69229082a25bd878605a87c601980b2a1094c10a8d4ca5789509089cef6089428b30f80ee1a08c3e6ff8679089c0165ba40cf11b84d1005c01603389cd04dc34e089401700580ce30f80e200b9232003401730f80ce038813630f80ce00585e66bf413730f80ce04d80e108be11a380a16504dc1363ab80ce60f413704d80ce30f802e003a97200580da261822e) (ReplayFast.packedGroup 6 0x318bd109ccec22cc8e9634f9c3e27f421f8808bba30b8b929f0a5622f0a5ae1a988629318e92979a36234f8db2915956eac8893624882ea82b833a087967a4e79262611421f09c96ca5a696d64d78212087ab1509cc3be617846e7b79ec61329d6506bc0aa002a56206b887a55f801a363808624d96a1087eb5a97141af02a800a8808bba30b8bc296b86a62188e928d88d3e55b8b8e0ce954e56d95fa58aaa3658d400b02a8b9200283568e8a5463a6a4121dba0dd055c242591406f2178241002c0aa06b800a01299760ea993200b98d665d880e2e4987211b8c1e3b29a3e3899f95002c1ae02a804a08b85e61b8804a64c93fe197822e09c9a3e3a28c263018a92179ab0e00292fe4bd8b9261c846e36f82de5b8834e8e092ee10e99760c5855e0ea8eca1b08ede47091ca87b912a91c894205590621859a1e08185022e8806e1009b1a2cc8e96a9d8bc627d966a67a821e5748b4aa6485b20c142df40ba1b909ceb0e64c8b9293188626e9997639596e261c86c2a5f846e0828fd27ed9fae91caa2506bd64657a80aa56d81ae00b95ce57e8e26613aa1d06bd5ea06b82433bd964d06bd34202a8a4e21895fa55383ae0d182426c995ce17986e102ac0aa0b78b8609c885a21799e665e9a425b9987a5018312a5f9c7e06b9a2109cc0aa0b7827203a885a21783223bb831a5ba432321799e50c6d40a620934a68483f6a3e42df6ce885e02ac2de00c843e0c6993602a82de0c696e6218922665e9a425018e8a3b28dbe3b791ca91cab160818d8d0c6c2de2e183220d38862489843a0f683190f7e95a1b843db1eca7c50c8c0aa5a680aa0b783225a987b22e1803230ba43689b8bba30488961b8a7c21c5967a4d796925b2846e06d9e4e5bca53216c84990c8c32221899e50c8c0aa55342df04f80aa01296e22189b3902ac0aa060c2e211281775df804a55d40ab05d80aa060a50a0f7418302a81764cf95e657d83460eba50a892a26e5898a021b895b2a23820a58ca15655b8fce58690d61cb40ab05d8b8630b8446942a43689b8bba1b8a7c20ef83461ec82de0f9838296e9fb23f3881a41b81b698c832278480aa60e83da060a1d90f9c3460e9939e4faa88e4fd956e35042df0f982dd112c032225444757e934256d838257a417705d813e0129a3905dc13e0e99b1205d8e86519443f0b888950f7d70650143db869a7660e343bf64798064d293b10e1da3a65da73264c4383a82820a41c436b23996e10c6ceee64f42a329d901e9844267129831a0da82f60e082a20ea82650e0c3aa099935d0dac3aa09994550cdd98260694e22d484fd099d802531952a3a182650c6d3c65a998fa0e984a686d8fce8fe906e0c683de0e08ae692e431b537aa0a52143135c196e50b7d3c65a999624d29819092d97668f9932635a442549422f003997620898d5089c9f627e88fe8cd41e392ca1ca95b419318c820a7619ebaa91a86505dccda64c416b18d865e4e1413f1129649047c5f25b940cf7caa0320f29e2502ad856a829771012c0aa0058c5e04f80ce02a804a05d816a04787da9cc8cd9047c0ce0ea80aa0129a0e64d98de96e8346208811e3f299ee3ec947674c8682566940505dcefe05d80b20c7813e02a804a68399360d1811e67ba4a26ee940505dc13e03380aa012816b336a5ba886914a3bf9a0e554952904fcefe02a8ef62179a41033cafe02ac04a02c8a9a0058c3e2dd80aa8d183a23a4a5e621780ce5b2921e488969a5a9969259e83121a4aa8a38983ee8d8a65e55688ce28e8582a878682597866a34c8a7a08b40cf04f80aa02ca3460e8885e979804a30f955a033aa8a38983ee05a83a60e8885e9798e9205d8822003889206486928018e027f841934a2928e601a65e50b992505de5e63a49286078942e5fb416b36c98c664792da4b79846111a5ba9978ba63f49a0243f8ef1033c13e02c80aa8d1885e0128bfea45a64a3f28fb20e1816a28e8bfe02a80b28d1885e04fa9169928fca3ec8386886914a3f3906e012801630f846631080ce52494a62b98d3291d8ec505ad8c6239951504fc3a602c80aa8d1885e0129962629981a63e834686d811e3f3995a41b8d325d28a3a1e5846e923a0cd02ad78e02c804a02a822604f85e638983aaa6d824a208a5ba11181923f28eca5028fb274c9a1104fc22602a813ea6d824a239a9b104fc22602a80b230f8e628d080ee0fb8e821a0849a10fa91630f824aa6c9b0e96e87ae3f3a3aa41b82ea0ef877102ac0b2ab48ef60129a1230f83da089813e02a940a4d28b2d02ac356ab48b762a680a904fc0b2ab485cd02ac672a088175012c04a05a8afd012c16a04f80aa01280b230580165ff82de30d83a29798fea36c8a264a5996a293a65e1198e526bc94e10b7c16a5e3428b0cf946905ac28a04f80aa01280b22ff816a1f6885e2088cda9cca5ba0d1a21a936914a0ba87f90a2c0b25ff8b7604f80aa012825230580162ff828a0c683ee05a8c360e8885e9798fea3898db2)) (q (ReplayFast.packedGroup 6 0xbd82f24aa965649f40af47580da477403b01180b203c88a200a8c8a31e803a02b815a06c920247f87d204183768fe915207ba8ae34f41ef4bf823e0fc41b300e802a02c80ae05680463258c9e3298c8a31e80da48a810606c40af02c802a00e80ae0118c963278ca63228c7a48480da3f681b346d804602c80f2228802a0138326a2b832a4a79d7229292a22959d75011c046002851a00a81ee3258c7a36781b20f5826613c867d06cc00a1a0802a31e85de151802e11a40b3098828602c800a2e480f23258c8a31e803271f844a36a956e0ff826502cc286002868209880f230c9b3e00a8c9e013804600e92124bf91e64a380b200581b2179a1ea78486ba4a1834678388321b4a4d90a1d2c609cc0da4844267325804614885e1098c02a0118b9207c80f271f9265093c99e8c5424b652994222c9945090cc1243341370fe8135078c6624fe419355581e20368191087ca222e741e355888125574193208974105cc5527b2416b05a9de215f9ed505ac57615c9de9052c14a15d8572787414b77f857e7e7406f012806d040e312332836103ec55a6a09171002c00a094852e078880e00c802e052824a05a9a3e5b896464bd92fe63592f24be99760e981726d48ecaa8581926ce82f28ce833e30295c61b88fca3f3903e0908fb290fa3fa1a599ea0f388062d9817a0de810203e417305281e200c9b3a087800a210835605c424b216821d090c1e6305852905ce3a29218e9a0d593968378171087c14a078802e00c816a68f9646635993265da3ea36f8b2d05ac14a0788032087414b2178862078802e0e8803205a96e259198d664c9976239952661c8242052a5e5090c1e200c997600b98d664c96465b888e65498692203800a19c9a3a566879e9da906a35085ee849a5e905ac1e200b8032012813e57e954e57a95ce0eb824250d916a1e6816a2328b761b84243078802e00c813e56d83a297995ce57a95fa052c14a38981762c2aa1d052cd3200b83a2979800a19ca5ea0529af21ff8b920e7834a0e3812e00b803234c97f617185c2110a8820b082b60cc8a7a2b6824d08bc3a696ca339082cd462ef82a1078dbc200241af7cd84061bd86ca7cc41835eb95aa0849549043d8daa0940c732d9901002c00a06080c5042c2f22da87ce07840c7043800a04280c6082964663593fe65d952606b8d3267a822e21696e108bc16e872828906bc1ae6ce420b06b8209031c10a00281ae6ce8e9a05c8b92031420b012824106bc85e042c10a06b820a087c04a055420b092964506bc10a00281ae2188d32082804a635993265d836a549420b4d095ea59195ce57e943656d954e5878b5e1e6820a32c410b042821e01298d664c997668fa5068fa908a8d5a1ba5b88dbe489421f055810b002866a0e881ae218a5e6389821e01298d664c93fe65d98721a48109087d34257a964657395fa55395b6293869208286427bba45684641af087886206b83865b841af01281ad087d5ce01298d506bd5ea59295ce553a73257e41935919852549418319a9bf105ac6b685ea305047c2629be410f00c800a19a8895031c356985a35e13aa0dd008c02210a40ab2379559002c18202a800a03181ae043885a00c8b2e0129b5219e81065b88892064410f06b80aa031800a216810e89b86e2301821e0bd822e04182721f78266047816a61e426730b8e9a958a2022e0a6d62ee8e2e954833a0be89228af422f0bd8b52099935e96ba6d68ce93ea38ba70e3f2421f1d8830d043c85a012822e61c9b3a19eaad21b89b5204199765b8a97e0cf810e3f341af03180aa00281ae00c815506bc896216861e59394364d095fa55395b60418ef60eb9c561399646587956e58d416b0cf810618c820a95b8fce3f4a3fa3dd850a0f78285043e3fa14240c721780ab031803210f80aa08780c6002810e06b816a89b86e20bd93b204182721f7993696ba562280833664783aa0d4427376383067c641af043821e03187ae5f1846e09c81ae099427330ba2022e08f9e7ec42679d29405043c00a53180aa08780c6002830e4c8a26e96ba20295886e25f18bbe0c38b82538953254583aa3b28e8a36f8ede47091ca42ea472547906229782065418272043891102ad5ea00280a9087c0c6002886289b86e20878c060b782f60b893b2041831264d84da099431330b8e92880a5622e084322ee8bc238ba362954a2be0ce89210c1e80292642e31b888724d7838a11b8b150b7d4c621882de3a4a2029588b822f09ba68d8a5e68afa45655b9322524846e50f9eb10b7d322538952a5248382515421f57a821e89b86e221887ae0b7846e0e293410b7d32a54e9292567421f2189312508941e503941a0d183ae0e0820a50c83ea8808fd22f0a4729798db241840c7031817506bc1ae5f140c7031993201295e9031c00a031952661c846e0e293fd06bc46e0e240c7002804a02ad4364d0992e0e2400b00282e21128176002c0aa0029c6200280aa95881ae087887a55f801a3638086) (ReplayFast.packedGroup 6 0x2782e112bc4ae002437b1128eae0dea73e04f437b002ab76002ab7200c81490b0c19e0dea31a0b0416b05a857913ddd4695a8979121cfa61214183094818113ae81a1d944e71b48a61108c2d600241371078135106c09610640cb1088e22032436f13d85d1050c1420db426700b82650b6c0da21f962a50d963613495b608582da62244db23893f24d682164e6437f036837e25443e30f88951117dba20f3c3ce14d855272543cf720853e740429322081f611787de26141f72209759028c5de0f3876500dc0a20a4803607d94f9134c2ee58744cb0949a2a6179ad9039c0e601444b386c83cd12bc03249b40134038faa1a786a20048c6614544ab73186d26e1449b6929a4e2fb413733e8135124d3fa4f288b24f3448fa31931911ac12e2fb4463056846200b98b9118c0da00b95cd117c98e509445b56f80da627444720f80da20e4443338a325101c50e101443f32da2cd101c406585442b2099975101c81657e42a714b82a500ec52e00e440314ba2b909cc52e09c43fb2ca8681076c1da1a0400b0028681096c52e09643f714ba3110fcc52e68b43eb14b93690f9c52e69a418714b81850f7c52e3a7426309886810f6c82a1a043d714b8fc50f3c52e9b2403f14b803d0efdb4e1a043bb14b84590edc52e90243b314ba31d0e7c52e6f4438f14ba53d0dbc52e0db438b14baa950e1c52e117438314ba6710dec52e35d437714ba9310dac52e19341df07786810d9c52e6a2436314ba7d10d7c52e9ed435714b9c650d4c52e8b6434b14ba22d067c52e067433736486810c9c5ca1a0432316d86810c6c5ae1a0431317086810c3c59a1a0430716c86810bac5861a042e314b84610b7c52e19f42c314b85190adcd961a041d30748681079c1e61a042b30ee80510a9c2a63e3427b09e804a592429b3418d3909ed972209964106ac27a06a856615a9e9e7ab8ab677e41ab06a857e61b427b84f827a15b9f768608ab6865413735c80c900ac02a04d41db00a81d908cc02a08c428b00a8591099c02a144426300a95d1089c02a34d41df00a81dd082c02a0d741d700a8d2d05dc02a997414f00aa3bd04bc02a8fd40cb00a8ca9014c02a014409300280929ce8da5024e73e112867635080929cf844a0538dda19d800a1a0a56296b82b2490a04236299d25da81127674093112814e376812e024800a1a0951e49095323bb952a96b8da64c080ca545414f1128676299a5620828a66958844a04fc676350412f04b8a6695899e504bc44a376a73a04fa73e04b8092002959636999e695882b256d8dbe7769436044961d04fc44a19d957504be73e89b86e2024943a2d4844a19d957a187800a1a09622044a73a58b960a3008a32362891e43490d6439918a25c8e0e2508db256e8a669a38c55040e8ea58a409302486760a84093024812e89b86e255da73e89ba83e988800a3698032225a24a0ab810104bc09205d4103a0fa73e19d809200286825da976236281be61640930028682129815a040813e2e4a54604b839e0e384920d28f226ae8092089814e00a800a1a09aba15c854209981d68f98d6675584ca798414f00a82260028682040813e2e4812e0e3a54612984920e7834a3c8815a6ae809209981d6053854e4518261099cc7ea4b4263768a04a12fa05d089c00a1a0810204f8b9204b838e95184a6124839e0d28f220569aba36980930998262024822615fa09a81584be76b426715d826677184ae76d426713284b2838426300a82660a684be826828a1548262817429b00aa05615f85520538262812426700a9dae15f85520539da2098c41e93c4227053857675784ca7a1414f7549e2a12f9e3904fc15a129813e2ce8d4104fc00a1a0800e04f882609840ef04f80ee0984103129814e35082a2056814e0aca24a089800a040422700293a20a682b20a98682276800e067892e08982660ad84a9099c26615d857e79042b70ac82a60ad89ba305808d0adc2a640c42a3056889503ec00a03e86810a2c57615f9e390a1c15a0ed4277722a51e6da427300aa3123678c9a35688d1099e0b215c9ea5052c14a34442632bf997508fc00a36940f303c81ef4b080da48341bb07c85e106bc1ae69641b31078416260859503cc0f2056c00a0f540f34a080f20028682003883248340f34a08ca21058c7e10898661b640cf31ba79902cc02a69c40af00a841e9b1404f62e804703695cd00ec49a0ecaab6118402b00a803a03c8c8a4998b6e36b8c0e297848d00ac2724b1800a00a92663258c7a011402b00a91e602b92c60028682327803a31e8e6a3258daa4b78ebe06e9c2a7ab402b02b92c6002926600c8c9e00e8c7a39a80f200a804e299a0229d5921209d832a304836603340af4b1800a1a0926600c80f200a8c9631e80ae299a75609d89f230483666988daaae040af47992c6002868200e93064998c9631e8d9e5fe9c2a4b78ebe06e8eb67a1404736797f900ed26600e80f2299a56100ec0b247e804602b803a48482ea22880da))) (q (q (ReplayFast.packedGroup 6 0x25b822255a960243087d23e2830102ec90a047802e0548cea04c9fa6031872a1b184162a3840e0569f6a78b9c7a6da9a467229c727259b2e0b2807a22787ea32d817ea98901641390be3c591361aa88ba22d80c202e875e3868ab22ab895e3df83c609a415b00b815909ac00a09a427700286c605e82766df9d1a7369cba0f2806a35487ea14595ee55790161f4845509dc02e00286c601c81de1049b867399cc61fa826b57b955e1f487a20c0821b0048f81077ccb625b82ce08840c7720830649180c66e84133047815200b890a1058aa618781de09d9ba20869e2e80483ce04c893609a9b7a73e9b427409cfe01e8cb65ef8962999901509ac11e00b9ba218783ce002872a00183121fa9cba7319b3672f9cae258826a22093cd0c4c11e00b9ba218783ce7e9800a00183122209cda737a8de73989624f043135d0865e4ee421b04781521ca802e09d9ba2077800218780062a68b1e2c89ade6b882c66ad85de07687ea220823e7e9994a57b97420bd853a533878e04e821909dc1de04780020548cea07f8276a939af909dcaa204d8dee6c041df047800218780062f78bda2f58b222ee944e07781fe6b882c66ad849a13388820dca8126be856a0029fa651841df0478b225138b062c6893e000861e00b800610581de6ba8aba09d845e08f9f6610685a20da948909dc02e6a39cd21338aba2c8944e0029fa62229461077cbda2f7811e054872a6e88b2251380022f58bba14d9fa60779ade6b89ab612687ea133837251741df047802e6e885360c99fa614d800a18781ab3808541054c1de05481aa07f9ba2729811e00b9d1214d9fa60029b922c882766ab944e73d84ce0dc88825184277077815274981aa07f9ba2729811e00b9d1214d83267508cb66e4807a242841678b9b5a5ef901642f88b6258893674d41df60381a9054c1aa07f811e00b800624281de09d9b6a72288be01e909e3d38442117ab7260282520c484a6054829669d8f666cb44430029b6a1b18a9a66c8f0239342d797282d61979759077c11e00b81de6ef43131058aa62c68b0624f811604c41df06a81fe6e8853614481dd0b5d37219693dd07fc00607f41df0479fa60b5413304c81dd0b5c00a2a6853213f41ab06a8a9a1b8853258f41ab335811e001890a06a8312001811e335844209d802e5d1853e06482ea0b541ab110827600b97466c2853e06481aa10b453f36883221539ba1110c61e11080026c2453b0009ae212d909a6b242c700b82c5110c2760008311104dafa74083ca6e143b724d80f506add266c2822232d896e00082ce09d82ea6e8419306481aa5d1842e0ed857e6c241ab2a6963d064ca9a06483b61b881a90edd74610b857e0c4dab62ad9aed06aca9a14c411f49c811d064db926c283ca744411f0a1811e0028191047ccd67ee831204780062a88a9a0ed81da34c9ba239da81206a8c61064ccd6a839fba2c8944e0a1853a06495ce097c25e6e486f673d425f1be87126dd419304783127ee82861108b062428a9a2c780da06484123b0a389064c0da7ee8b22513853a2a684526e881921378d325fa825e8e29cf514eca9a5d18aba54841930368aa22a68aa61af819214e852e62c845a0bd87ea6dc453b0368a9a20887ba53387c66dd44ff5058dc5110ca9a6da9c826b5827672987120f295c9104db926ab9d266c29d4274483ca5dd435f6ad9b0a1bb9add0c4ca9a2a9a95e047838a0c682ea0c882d76e8815b24280c76af9bce6f19bbe6d7817a0f280c5047de3e603a70a02580061058b1a2c1927224faa2e33584de34c83820c4811e0a581d2039411f9e98a9a2a88e760568e022a69d426d2811e6a7415b2a69b6a72082767298712633400700182d60568cd60e0415b0b5800614f8a6a2f58bba26f835e0e28d32104815a6bf42d7001853e29a8a6e2f58bba13f82d626f802e1058bda2a68b1e2c881167d9841213c868a60d800e1b88eea6e8854e1109ab6a1781568c282f66d4441307684110b5c02e001853e29b899e0b584f214e44c774084c6720453b1bf845d13fc02e001853e13f853a267980e117453b13f9ba21c980060d5802e2f58bba26f81da338814113fc00614f8a6e2f58bba1bf89be13f836f3488475076c1da6ba85366b541db153853a72040072f58bba00189be1058aa2098800a14f8a6a3469afd019c0da00599b9001c95a24284162a98b22076836e04e944e002830e6e883120c183262a68aa62c68b1e2c88b069ec87267e985420019c8e73e9a960199cd9001ccb600145437259ce66a79d02019c4ce07d4007354843e45d917a40390be22d800601985166a387ea69f436f0c39ba20c9853e29a8a6e256890a2a68aa6a4f836e6f39bc66d79a5e32d805e22d90c645f843d14fcbd62c68bba2c189ae26ca01224f452f011949d14adba21539abd132c4ca617935d029c0a699a45231c9a7c9146eb8200245136f19b5e2ad9bdd039cb222c68aa603941737ba9a1a15d81727ba450f49b800913fcce2) (ReplayFast.packedGroup 6 0x18a9a023944e24a8aa233b890a105834a1298d3213781d634884f2352811601780b611d80b902dca9a6e8845e23a81d9017ca9a6da9ca67099a7677c840a02d805e048952a53191f65488f3e38d8e3231a8472524411771e9cd22a6856a04c88ea739407764287b653f4013004861e045807606884526e88a9a001a5d61058aa2098833623a808e7d981d634181fe3ff41a32a68006975811601d84162a882622c78b22341878d01dc1a2045800a7349cae07d830e01d9ba2036827507dc47a00141a3001847a045800a004830e6e881a2220a14e65441a32a68006975899200481f67404117004861e0018a9a97581a204580fe15a9aea26481f73819cfd068c0060d2801218781432a6814104cdcd21599ae103fc0061878a9a9758cee2a8845e0459afa26480bb04d80fd004c00602e80120e3813200180ba004834a2a69c96050c8ea076836e6e8401300280c67299c7a7209c7272586fa1149ba21fa98a665484467e990925d287a200440c70b480c502ec00636080ba71e80c600181320e340bb00180ba0e38132047c0063608a9a9758cee2a8845e0459ad62649c9204d8dea72740bb36080ba00280060479c8271c847a0c382766e8411f031800502ecd8200180ba031c30611e40bb2219c8101dc30e6e887ea57e4007242800604786c600b80ba1c980c60029fa6050807607d81a27229c8271c81ce25b9ad60c39ba21fa99525d284461e8801242441cf66780da58a41a3242800604786c600b80ba1c980c67e9814201d81f600281ce0c39ba2068821b5d680da55d41a300284ce086999e09b81a272e9a7e258893672f426f73e9a8e258893673f421b2209bbd073c90a08680da2209cfa6ba896ea9681cd086cd82667975a133821a6bb83b66a5421b258896e6bd893669241f70029cd271e9cda72b81a26e8830e6b8896e667976a036865607341a300287ea654974a111862e42d909101dc0c601d9ba2114811e02e8b1e2c8872607d878e7e99b6e74e829a05080c601d9ba21149c9604780ba739802e74088821c981f62c78b221e39fa60028d1a4d8844e6d29a9e17f84ce5bf407704780ba1c981f61d58142031873e00b86c610581a201d9cd273d9ce672b8e161fa86a27d9905273b901a56941a37209c721fa8012424844501dc11e02e872600b81f60319fa6027890a105821a74083261408b1e2c8878e2f78bd62a99f66341a286068828a01d421b0278416220826e73183261408b1e2c8878e2f78bd62a99f663419cca8a18d56068828a086426f220800a09d41f7050811e031800a02e872600b826e6e881f60c99d027259ce6731888209dc7ea654426f050811e0319fa600280ba1c9802e1149d027259ce673188826139fda71241f7105800604780ba1cf87260319fa6050984e07d421b69f9b36133866501ddcfa6ba9a8e7429b4201c817a13380765949f0d07dc502411800a7d981fe24d81f66b89c7a7369cf672b9c3273b817a2278cbe3858d56285902201d41f700b821a09d81f609b9ac909ddc72ad487ea16295d509bc88207d9c2e7109c461fa896665141f712d81f5086dc827428dfa73f41ff00b822207f9c826ba9c3a6a3821a74242236b89c7a70c9a8673b821b05e84ba6a641ff002821a07f9add086c7ea08680da220ab52575421b5d098eaad4875a1339a6d07fdc7269f9c2e732826e2208ff5050c11e0318f0e7e980ba1c9809e00b800624284162c78b220c182ea0c89ba207f878e0509d027399cc66be9c4a1fa875a63c972a03d84be24d9a9d07fca9a2a98b063418d7e138984e9858329050c00a2c78b221e3814273e9cd272d9aea70e8cb605e896e1d696d2054c0da63f41432c78b221e3814205f81de6b781526b2417f72e9c42054c7ea82041436b881de73641333358141045c11610d9c81045c56615f9c95031c0ba0278a9a2a98b2233582e2ac6832902ec11e00b80062c78b220548cea1ca813202e944e031811605f81fe60383e66e8845e71e9c721378d3208f9df21fa878e5378fbe533417f04580c604c811e00b800605f9ad6076857e6e8a812725417f04580c60548cea0019abe15f853e6f3415b154854e6be4117047802e6ef40c7047813200b890a0319cfa72083060ba83226ba9ba27408d520aa40c70479fa600281522c880ba51381321ca86c603181fe7da9ba271e9b6a71c9a7677c87ea533945e03687a208684e5031cb2202e944e04c800603182ea1149c7a6da9c8a7259ad677c896e0f29429031cbba2f7811e7e9800a0548b2202e944e04c872a1b1890a2f68bd66e880c60c882766b79ae26ad849a1fa805e0dc898e09a40c771e9b6a71c9ad677c87ea0f2942102ec13204781521ca802e1b180ba5b79c7a6da9c8a7209c7201e81167e984520c99ba26b580c31fa83ca09a40bb04c815233a811e00b80ba0e79c82725845e15f81fe6b540bb04c811e054872a33a802e1b18006242800a7e980c602e9ba20ba81fe71e9b6a7229c727259ad60f2806a)) (q (ReplayFast.packedGroup 6 0x1084320048e9200c80368088a663118bbe2f08bc608aa5e63738dca053832e21a84ea492805617780960f581d2014820a0b9405713a895624ca86e0ae89f62cd816500dc0362a5886900dcb82312843238b801230d8056036806a2f08bda3b483a2967814e0be833a00d807299292d614c407307a96c901ac05603696be0368b82312843238b806a68190ca53a406b0e980da3a4806a8ce8fd24b590fe607a892668406b522942e53b405750d8b8231280563118bc25538e920cf962a25495b6040a595015ca762e08c4a10c8e2e5e082da55296ca55181265b640432e08c4a556a56200c82ae29d8a668808bc2979882e0338cfa04d83fe178403754894ea539812653b402f35c8d5a1d9402700ca5e68a4a3c66d88c7213a401300c8012762a73e009401310784162e0803200481b21d9824e55640132e0803200481ed009c41e1058026010955a06e401303c8c9a10784160108c8e31f8e92002a4c609ca2be09985e219d83dd000d80e2c18bba3138a9a000a252004802e2f58bba26f9a0600d8bca2c68b1e2c88b062a28a7a015808e27f403703d9aee6be89626bd402f0c880020fd83fd004c036004802e0e2832100dd80e2ee80120c88b06313800e71b8529004ca9a2a9801200d80122a680028948bd62ee807a01c872a5d1806a26f819200280826bb9b7e73683ca88e4083134a90e22c8b9501ac07a2a68002894801201c872a5d1806a10580960c185526e889c206280820e780b9020c18a2708306025841631c83520a980e501cc07a01a8a9a000a252020830601c83825d18c7215491566e840832a68002894807a020924a00440830649746002825e013407b004802e825406b0048a9a000a25201a924a10b40730f5830501aca9a2a9803702787260cc401301a9ce67318012118831a12a86d60d59d41004c06a7319ce62a680028949d1a2f58bba60389be2c78b2274080366e889c21e39c4a1d6801210494d657640132709c4a73982ea2a680028949d1a22783560048cbe385875a0d8837674e9b4a33d860e02f8486352851d00ddd027319ce62a680028949d1a2f58bba26f80361fa800a221824901acbd62ee8a9a000a25260389be01a84d62709ba201c803601e817a0208d5273e9cba73687ea1b285168998445020c00a25b81cd01eca9a000a25201e4073118831a0ee9252155835d01aca9a2a9806a027807200b833101ccbd62ee8a9a000a25260389be02082ea6e8807201edaee6ba9ade1faa8a501cc2ea6e88b1e2c8878e2f58bba2a6800289489be01c9cfa05f9cd901cc07225b8079023c4f26d840832c78b221e38bd62ee8a9a000a25260389be03180fe045875a020857e73e896e64740832a680028949aee64788b2644407b0028b960728f62460843d01acbd62ee8a9a000a25260389be044839613b808e33a80820fa92461b19ba201e9aee73e9b7e72e9cda01a80c101ec00a2c78b221e3807a25b80b67349cb670e811e1d6815102dcb1e2c8878e0489b7672b83ca02d412304780da0f298fe6d9875a6dc411f55a96021e895dd01ec00a2a69ae26ba9ab66b7807a1fa824a0368269044cbd62ee8a9a000a25260389be2f78bdaa9b811e0ba831a6e881126bb9ae26ba9ab66b7849a1fa837244c41136038bd62ee8a9a000a25226f811e0c6808e38b82ea6e88b1e2c8878e04881126df9a960dc9cd9044c2ea6e8800a25b81de13c8a9a04c956a58095de04487a26a141330368ff20bd98fe8de974d048cbba002aa6e2f58a9a000a25226f812214b9fa604c896e50a80da53a413373e9cba6a59c4273687ea12f945d048ccea1b1aa0d047c11e00b8389047ea6e2c78b221e38bde2f68bd62ee80c603f81161d6811e2ae857e6ad8372126411f2a68002894941e52e900606f9aed045dae215f9cd103fdcb615f9add031dc3a15f9ac902ec3b2039408f2ee8a9a000a2522f589be064800a0ba808e6e840b71fa95f1023ca9a000a25202d80da66799b2654889a02340b72a68002894963ea4395fa023d7461fa9cb9017d3fa0788c5900dc15a74085566ba40136c2857e75040030a18001001e906abb93dd000ca9a001a5d633b84162a88b22000808e24a805e002801239e8e6a1cf9fa6346a30a09881aa00d405f0018cee2a8834a03184f202d8136131805e0479c95017c56a03f40132a6a5d62f58bba0b4830626e400300080122a6800697584162a88aa62c1808e14886be945805e0b488ea7d982c6031800a7e980ba09880366e88d06346829208840c700182d20508349017c00611e8932001847a6038bba2c18aa60048aa200086be2a6808e148a51624aa5d62f5845e0029fa60fe82d600ddc7a77c8995000c0122a680062c8a9ba1c9808e513805e0029fa600080c604840032a680069759fa60028b22023944e1058aa2000811623a82626b88d1a00d41170018a9a9759fa624a8115048dc7a77c946e53187a253f41172ee8bd60fe800a0b540bb0c3845211e405f004a9ba1c98b22) (ReplayFast.packedGroup 6 0x979963e2f8902a9a440730a1800e0028826055406b0a1800e0028826207964601b95ea57380ee05588628d1954e58f8d320eb83460a3961d012c00a0128429018c27a002403b48b81c200e405f1209ae66bf81fa3a4a5e6661805203880563988e56397a9ce05d8b46254821e3c7405707e998601484826bf8e920158466935898d015c1fa6bf8482290ab2e1344053661801626a404f0a18149011c286003402f00b8495010ceca654403f66e8a4e66e9616005894a0e983461199b2653f85e666c403700584662524033004898600c8dae00d99b100cc012261803200d8a56297842666c403362e895200c99b20048986585a48a44282fe280803e252804295793dd010ca7229d999e469999100fd9521c58e4100cc01226184c200f8eae62e961653f82f22da87ce00c886625296f601095862958951010c7ce2da82f25bd810a561820e057403362e94fe00c990a86b811a654403f62e803b01f961500dcb4e62e8e3a585a7ea654402f120802703680264f7a73e036859e2e080264f78c4a667a26e66c80326648b4a22c802e8088a6623e85ea31189aa0bd8e5a2ef83a60cf910a447918e8868f3a06981be95b850a08180ea27d82ba27e88fe0ff83bd00bc0da89b99b21678b8200993de312999e03589528b888f243e90d61284027036a26e66c859e2e0802617a82f600b999200f999e71f8952229982900bc0d6036a26e66c802617a82f61679d8a6678a3e55b895200b8e2e0108e021c7982900bc9522518c06036802e00d850a0d0a6d6642403706d8a3e3e68fa24398f7625f8e029f9402f036810600d4027035859e036a26e66c80260948b8207b802e00ea4368e0a24a363a5ce30480865e4822608d816100ec0da00e402f036859e762999e2fa8b828928936973402703698ba0119992762999e06d8a3e0bf8c06094859e2e099c200b834e363956e4de8206254975a33480264418f7a09f80ea973402f90d8bbe03699c2762999e06d8a3e094859e26a83a600b83d22548fba34ca1d23dd975a08180260a040470bf80da011a50a667404729281b6302969e75188b2152404306d8b52043403f06d953e38084f500ec94a00e8bce667403b0e9859e2e080da7629c7e6648952235982900dcd325d6402f06d8dba3b88e027d64027196865e4f7401f2f88bc25e78d6d000c0120008ea2007823e762a899007c02600780022cc8b1e2c48862002801200c8c3603e802e06783760b082020d889fe304816a0de84d900bc00a00c85e26faab71009c0022c49bea007803222584f2002ab7200c8366ae04003000801f112a73e004813d000c01e31c803600b84ae00b80320078c7200d800aae0800a000a50aadc4003007844a89b885e31d800a000801230dab72026803e30486c286c80260e84037147800900bccca007c0320078895009e8060af401f0028036007802600b980e00e402f3b9801e009800a0008c1200b803600c8c369ce800a12c851900edd8a3ba8d6e89ba251009c02e002803600c802617840378c984023b48ee9009c01e304802e218800a00ca73a3148a5626782461328171007c01e08f803200b850d007c026007402f00283620fc402700283e619dab71007c01e2db800a00480263ba885e3b38e6a0e884f200e401f0028c4e3158bc23ba801e009c032002836208fab81007c2aeadc401300c8026007801200282de09684f21a98272178a5aeadc40139588b820048026007868600ba5e600d86a605d83ee71f8d328a084323728dce05380aa03284f213e89ea0138032010832e4048d8e951a1a601181c601a93364cb933a1e49c35011d0021b286f27699e368229ece0958886124404306b9f3500dc02600786862e08c5634c979100bcece3b480b1007c02610c801200c8c3600d80428808bba2f08c12303a5e60078e56397817600b924a1cf804667680621778096adc8f2e07c9fa6015a382219aa4601485de3cb863e0f8992e7b6405721a89b6a91805218f81827ae4053149837e263810675840471ef93dd007e2022f0a5e6010843200c805201183869b483da0078ddd011cb823a4805249ca2020108bc29798cfa2ee8036009803230d8046177a1fa0178056036861a4f7406b036894a60a999e4d293dd015c0428808bc29798c0e00c8046009805200d843218f8055017c9ee06580d1015d5ce177924a377901242b404701484de34ca2023038c12009805202581f2404843249280321bf81a62fc8036015aa8600190ae01195ce14b98aa4e998ae54f98b1015c86a26d805618f805e036871a123822e4d340579dc90ae1164053010a2022f0a5e600c802d010e2022f0839a97940370028036332827100dc00a004825a218802610c803230d80fa177845e0288cea108ab72061818e3478c1211a4027010a26e1128b82312955a010843200c8c3600da73eaa188fa8808c562ee8bc2979882e0338e7a00b873e676806200996821779fa60a58406029808a524402f00b84e900dcb82312955a))))) (q (q (ReplayFast.packedGroup 5 0x5809a10e806a00b803d000c00e0028f020008031006cd8e00e834eac680160029d8a022831e0208c062a483160c280460ea8092081802a08c80627f3803e01e81b618c8a1200680ea019827e00c8f6a004923a010808d019c0622848946308803e18c82062df8c2e03a813a09f80ae3da906643c923a1fba8be1fd829e79788ee6e8877e019404f036804e0d3808a01c839285a8146025a83602180da013834eac680162df806e06d9abe1279e0211b803d025c35a0ac40030048001018c7be025402f11b8061000c00200b40430008041026c0020b5409700093dd024c00207b408f00080d5022c0022e540870008589020c00214c407f00080dd01ec0022544077000894901cc00248c403b000803901bc0029ff406b0008685019c002642405f00099b9016c00266c4057000999d00fc00260a40330008985001c00200f9616000803e60a8026003805600193de00499be00c81ee219a26e6428c620168952090999e54f94fe2e1a24a0898d41016c002370821204a83c2667a50a53f4057000801223ea73a89b8952667982a3188dc204a403f3c0803d013c002013404b00094fd011c002654403f036803659280da004964500dcc3e0034027182800266440230008075007c00200940170008219003c0026bf80020038406011400f0008056012800e0ad801e000805a00281fa0058869007c002016800a1209ae601781fa3b9812e5648d1a00d8a420bb400f0008482016800a007819a008847e219805e07e8ee62938bfe564800d008c002066805a00f8065007c002016800a120804a079801e0198e6201a8a0229b805e00d8ee635b959297fa252008406b000804a079919a0174067000803a011401f000804a079801e017404b000905e012805a28e99b9013c066002404b016804a013405b0008489014c002226400f000800e654916e5af404f0028037000898e00d81f9012c002120804a000804e016905e6bf8482564847e07e8a3a014a7ee654404f0009afe01185e600e404b3b9805d003c0023c194fd002d616000c00e0028002024400b003806e01a804a01a806e0028072adc804d01ccc1230b800a0b08b06313406f003823e00283f6762a5aea26406b002806a0b782a101ac4f20a840630a1a0c5012c286143400f0a1800e018804a57e40630a1806a003800a209881e573964655d806e57a8072218954e56d992e96e85061888fce3f4a21a41ba472452aa0a184861601882060858db28d19636) (ReplayFast.packedGroup 3 0x368036017801e003a26e00080da0058026006805628c800601d801200c8b6200280620168052008804a808807a01f8de604a4023036805a396910a886816e011401b005800601d8002036800a018a83e012833e0098046090807a473803d005c00a9cf8061002c01a002807600080da00f934a005401b002807600080da00f8026493804a011934a08e80567608079005dd8a015400b00080da391800609480020368756005a50a002801a013401700080da01283421d5801200c802200180460ea9d8a0158cae3188c0ea27807a3b6803d002c7560018b7e00080da0d3ab1a)) (ReplayFast.packedGroup 0 0x2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  intro h16 h56 h62 h64 h78 h80 h87 h92 h93 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32068 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 3 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.1.1.1.2.1⟩,⟨(R Z772 u80 80),(zp true [7,47,62] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1489 u31 31),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk45.2.1.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z156,(zb 38 4 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z156⟩,⟨Z1042,(zp true [11,31,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(zp false [29,53] [40] 1 0 (by decide)),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2049,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z480,(zp true [47,62] [32] 0 1 (by decide)),Z480,Z480⟩,⟨Z1322,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1322,Z1322⟩,⟨(R u43 Z2225 43),(zp false [5,54] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u56 Z3282 56) 64),(zp false [6,29,53] [] 0 0 (by decide)),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 3 (by decide)),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.2.1.1⟩,⟨Z921,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z921,Z921⟩,⟨(R Z1545 u62 62),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2457 u16 16),(zp false [18,33] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z181,(zb 44 3 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z181⟩,⟨Z1100,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1890,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1890,Z1890⟩,⟨(R (R u116 Z2679 116) u120 120),(zp false [53,57] [40] 1 0 (by decide)),(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1211 56),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2066 56),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2968 u62 62),(zp false [5,17,39] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1354 u92 92),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2242,(zp false [6,29] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z3352,(zp false [9,18,29] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 1 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z960,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z960,Z960⟩,⟨Z1636,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1636,Z1636⟩,⟨bk113.1.1.2.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 53 5 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1119,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1119,Z1119⟩,⟨Z1969,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1969,Z1969⟩,⟨Z2734,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [14,25,26] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2099 u120 120),(zp false [3,24] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2999,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u95 Z1399 95),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk107.2.1.2.2.2.2,(zp false [9,39] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3412,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 33 3 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.2.1⟩,⟨Z1000,(zp true [11,26,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1768,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨bk49.1.2.2.2.2.1,(zp false [24,39] [46] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z268,(zb 62 1 (by decide)),Z268,Z268⟩,⟨Z1138,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1995,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1995,Z1995⟩,⟨(R u56 Z2797 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1306 u93 93),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2178,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z676,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z676,Z676⟩,⟨Z1426,(zp true [21,37,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3458,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 1 (by decide)),(R (R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1520,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),Z1520,Z1520⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z161,(zb 41 2 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z161⟩,⟨Z1065,(zp true [11,37,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R Z1858 u52 52),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z310,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z310,Z310⟩,⟨(R Z1169 u31 31),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2053,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2053,Z2053⟩,⟨Z2893,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z495,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨Z1326,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨bk107.2.1.1.1.1,(zp false [6,9] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3319,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 3 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z926,(zp true [11,14,59] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R (R Z2485 u80 80) u128 128),(zp false [18,54] [40] 1 0 (by decide)),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z186,(zb 47 2 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z186⟩,⟨Z1104,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1104,Z1104⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z353,(R (zp true [22,35] [16] 1 0 (by decide)) u87 87),Z353,Z353⟩,⟨(R u56 Z1217 56),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2076,(zp false [3,6] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2975,(zp false [5,18,29] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,14,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1359 u92 92),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp false [6,54] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3372,(zp false [9,23,33] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 29 0 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨(R Z983 u87 87),(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u95 Z1653 95),(zp true [25,26,59] [] 0 0 (by decide)),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨bk113.1.2.1.1.1,(zp false [23,39] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 2 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1125,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z1982,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1982,Z1982⟩,⟨Z2770,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z382,(zp true [26,62] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1255,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,29] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1414,Z1414⟩,⟨bk107.2.2.1.1.1,(zp false [9,57] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3420,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 1 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z1011 u52 52),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1774,(zp true [25,47,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩⟩,⟨⟨Z276,(R (R (zp true [61] [16,32] 0 1 (by decide)) u62 62) u126 126),Z276,Z276⟩,⟨Z1142,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨Z2018,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z2018,Z2018⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [3,29,53] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1310,(zp true [14,38,59] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2203,(zp false [5,20] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z693 u16 16),(zp true [7,31,38] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1430,Z1430⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3464,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 5 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1525,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1525,Z1525⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,20] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z165,(zb 42 0 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z165⟩,⟨(R Z1091 u87 87),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u116 Z1869 116),(zp true [26,37,62] [] 0 0 (by decide)),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u116 Z2664 116),(zp false [33,54] [40] 1 0 (by decide)),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z330,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z330,Z330⟩,⟨Z1202,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1202,Z1202⟩,⟨(R u56 Z2057 56),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1340,(zp true [19,25,31] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk107.1.2.2.1.1,(zp false [6,17] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3324,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 4 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z932,(zp true [11,19,31] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u95 Z1608 95),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z190,(zb 48 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z190⟩,⟨Z1108,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1955,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z359,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),Z359,Z359⟩,⟨(R u56 Z1221 56),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2082,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),Z2082,Z2082⟩,⟨Z2988,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1368,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1368,Z1368⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3380,(zp false [9,24,53] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 0 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z988 u87 87),(zp true [11,25,59] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z244,(m.conC 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z244⟩,⟨Z1129,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1129,Z1129⟩,⟨Z1986,(zp true [31,38,41] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2783 u120 120),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z389,(zp true [31,37] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1276,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1276,Z1276⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,33,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1418,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1418,Z1418⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3436,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 0 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z1021,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1021,Z1021⟩,⟨Z1780,(zp true [25,59,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z286,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z286,Z286⟩,⟨Z1146,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨Z2028,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2028,Z2028⟩,⟨(R Z2839 u87 87),(zp false [5,6,17] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1314,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1314,Z1314⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u95 Z3250 95),(zp false [6,18,29] [] 0 0 (by decide)),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1434,(R (zp true [22,25,37] [] 0 0 (by decide)) u87 87),Z1434,Z1434⟩,⟨bk109.1.2.1.2.1,(zp false [17,18] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3489,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 22 5 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.2.2⟩,⟨Z906,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1536,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1536,Z1536⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z174,(zb 42 5 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z174⟩,⟨Z1096,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨(R u116 Z1880 116),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u116 Z2674 116),(zp false [39,54] [46] 0 1 (by decide)),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z341,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z341,Z341⟩,⟨Z1207,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨(R u56 Z2061 56),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2949,(zp false [5,17,23] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1350,(zp true [19,26,37] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3328,(zp false [9,17,24] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 4 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z954,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z954,Z954⟩,⟨(R u95 (R (R Z1622 u87 87) u93 93) 95),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u95 (R (R Z1622 u87 87) u93 93) 95),(R u95 (R (R Z1622 u87 87) u93 93) 95)⟩,⟨bk113.1.1.1.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z194,(zb 48 5 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z194⟩,⟨Z1112,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z1964,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z366,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z366,Z366⟩,⟨Z1241,(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),Z1241,Z1241⟩,⟨Z2090,(zp false [3,20] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨(R Z2995 u126 126),(zp false [5,23,29] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z579,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z579,Z579⟩,⟨(R Z1383 u31 31),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3394,(zp false [9,29,33] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 5 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z992,(zp true [11,26,31] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1742,(zp true [25,31,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z261,(m.conC 1 (by decide)),Z261,Z261⟩,⟨Z1133,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1133,Z1133⟩,⟨Z1991,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1991,Z1991⟩,⟨Z2787,(zp false [3,18,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z398,(zp true [31,47] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R Z1301 u93 93),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2173,(zp false [5,6] [46] 0 1 (by decide)),Z2173,Z2173⟩,⟨Z3056,(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z3056,Z3056⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1422,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2312 45),(R (R (zp false [15,24] [40] 1 0 (by decide)) u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z148,(zb 38 0 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z148⟩,⟨(R u116 Z1028 116),(zp true [11,31,41] [] 0 0 (by decide)),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2575,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1152,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1152,Z1152⟩,⟨Z2043,(zp true [35,59,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [5,9,23] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z471,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨Z1318,(R (zp true [19,22,25] [] 0 0 (by decide)) u87 87),Z1318,Z1318⟩,⟨bk43.1.2.2.1.1,(zp false [5,33] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u64 Z3270 64),(zp false [6,23,29] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(zp true [7,38,59] [] 0 0 (by decide)),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1473,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1473,Z1473⟩,⟨Z2329,(zp false [17,23] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3496,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 5 (by decide)),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1490 u31 31),(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z158,(zb 38 5 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z158⟩,⟨Z1044,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1044,Z1044⟩,⟨Z1833,(zp true [26,31,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u116 bk113.2.1.2.1.1 116),(zp false [29,53] [46] 0 1 (by decide)),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩⟩,⟨⟨Z300,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z300,Z300⟩,⟨Z1161,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2050,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2050,Z2050⟩,⟨(R u56 Z2856 56),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z483,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1323,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1323,Z1323⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 (R u56 Z3284 56) 64),(zp false [6,29,54] [] 0 0 (by decide)),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 24 0 (by decide)),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.2.1.2⟩,⟨Z922,(zp true [11,14,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1556,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1556,Z1556⟩,⟨(R Z2482 u128 128),(zp false [18,39] [40] 1 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z182,(m.conC 4 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z182⟩,⟨Z1101,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R u116 Z2680 116) u120 120),(zp false [53,57] [46] 0 1 (by decide)),(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1214 56),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2067,(zp false [23] [40,46] 1 0 (by decide)),Z2067,Z2067⟩,⟨Z2970,(zp false [5,17,53] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,14,19] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1355 u92 92),(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,29] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3353,(zp false [9,23,24] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 2 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z962,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z962,Z962⟩,⟨(R u64 Z1638 64),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 3 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1122,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z1972,(zp true [31,35,37] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R u56 Z2747 56),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [14,25,35] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2100 u120 120),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1401,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1401,Z1401⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3415,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 4 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1001,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1001,Z1001⟩,⟨Z1769,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1769,Z1769⟩,⟨bk49.1.2.1.1.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z270,(zb 62 2 (by decide)),Z270,Z270⟩,⟨Z1139,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z1996,(zp true [35,37,38] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2807,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z406,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z406,Z406⟩,⟨Z1307,(zp true [14,37,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2200,(zp false [5,17] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨Z3105,(zp false [6,17,18] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z677,(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z677,Z677⟩,⟨Z1427,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1427,Z1427⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [15,33] [40] 1 0 (by decide)) u16 16) u80 80),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3460,(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 2 (by decide)),(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1521,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z1521,Z1521⟩,⟨bk109.2.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z162,(zb 41 3 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),Z162⟩,⟨Z1067,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1067,Z1067⟩,⟨Z1859,(zp true [26,35,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z320,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨(R Z1170 u31 31),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2054,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2054,Z2054⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z499,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z499,Z499⟩,⟨Z1330,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1330,Z1330⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [6,15] [40] 1 0 (by decide)) u16 16) u80 80),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3321,(R (R (zp false [9,15,24] [] 0 0 (by decide)) u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,(zb 24 4 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),Z35⟩,⟨Z927,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z927,Z927⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [18,54] [46] 0 1 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z187,(zb 47 3 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z187⟩,⟨Z1105,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z354,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z354,Z354⟩,⟨Z1218,(zp true [14,19,38] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2077,(zp false [3,6] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2976,(zp false [5,18,33] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1360,(zp true [19,31,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3373,(zp false [9,23,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 29 3 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨(R Z984 u87 87),(zp true [11,25,26] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u128 128),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1677 u80 80) u92 92) u128 128),(R (R (R Z1677 u80 80) u92 92) u128 128)⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 3 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1126,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z1983,(zp true [31,37,41] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2779,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z383,(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u93 93) u126 126),Z383,Z383⟩,⟨Z1260,(zp true [14,26,59] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1415,Z1415⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3432,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 2 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1016,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1016,Z1016⟩,⟨Z1775,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩⟩,⟨⟨Z277,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z277,Z277⟩,⟨Z1143,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1143,Z1143⟩,⟨Z2020,(zp true [35,38,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [3,29,54] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1311,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1311,Z1311⟩,⟨Z2204,(zp false [5,23] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,31,47] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1431,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1431,Z1431⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [15,54] [40] 1 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3465,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 21 0 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.1.1⟩,⟨Z883,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1527,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1527,Z1527⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z166,(zb 42 1 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z166⟩,⟨(R Z1093 u93 93),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u116 Z1873 116),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u116 Z2668 116),(zp false [33,57] [40] 1 0 (by decide)),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z331,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),Z331,Z331⟩,⟨Z1204,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2058,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2058,Z2058⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3325,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 0 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z933,(zp true [11,19,41] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R u95 Z1617 95),(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(zb 48 1 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),Z191⟩,⟨Z1109,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z1956,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z1956,Z1956⟩,⟨bk113.2.2.1.1.1,(zp false [3,6,18] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z360,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),Z360,Z360⟩,⟨Z1222,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1222,Z1222⟩,⟨Z2084,(zp false [3,17] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨Z2992,(zp false [5,20,29] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,19,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1369,(zp true [19,37,41] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,18] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3382,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 1 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z989,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z247,(zb 59 1 (by decide)),Z247,Z247⟩,⟨Z1130,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1130,Z1130⟩,⟨Z1987,(zp true [31,38,47] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [3,17,24] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z391,(zp true [31,41] [16] 1 0 (by decide)),Z391,Z391⟩,⟨Z1278,(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,25,31] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1419,(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1419,Z1419⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3437,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,(zb 37 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),Z139⟩,⟨(R u116 Z1022 116),(zp true [11,31,35] [] 0 0 (by decide)),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1781,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z289,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z289,Z289⟩,⟨Z1147,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z2029,(zp true [35,41,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [5,6,29] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z455,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z455,Z455⟩,⟨Z1315,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u95 Z3252 95),(zp false [6,20,29] [] 0 0 (by decide)),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z724,(zp true [7,37,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1435,(R (zp true [22,25,38] [] 0 0 (by decide)) u87 87),Z1435,Z1435⟩,⟨bk109.1.2.1.1.2,(zp false [17,18] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3491,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 23 0 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.2.2.2⟩,⟨Z907,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z907,Z907⟩,⟨Z1540,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1540,Z1540⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z175,(zb 44 0 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),Z175⟩,⟨Z1097,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨(R u116 Z1882 116),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R (R u116 Z2675 116) u120 120),(zp false [39,57] [40] 1 0 (by decide)),(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z344,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z344,Z344⟩,⟨(R u56 Z1208 56),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2062,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2062,Z2062⟩,⟨Z2960,(zp false [5,17,24] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1351,(zp true [19,26,41] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3337,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 27 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z957,(zp true [11,21,26] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨bk113.1.1.1.2.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.1.2⟩,⟨Z1113,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1113,Z1113⟩,⟨Z1965,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z369,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),Z369,Z369⟩,⟨Z1244,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1244,Z1244⟩,⟨Z2093,(zp false [3,23] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z2996,(zp false [5,23,33] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,19,62] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1385 u31 31),(zp true [19,41,59] [] 0 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3395,(zp false [9,29,53] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 11 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z994,(zp true [11,26,35] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1754,(zp true [25,31,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z262,(m.conC 7 (by decide)),Z262,Z262⟩,⟨Z1134,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z1134,Z1134⟩,⟨Z1992,(zp true [31,47,59] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2790 56),(zp false [3,18,53] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [31,59] [16] 1 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1302 u93 93),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,(zp false [5,9] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z3065 64),(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,26,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1423,(zp true [21,37,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.1.2.2.2.2.2,(R (R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u80 80) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3454,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z149,(zb 38 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z149⟩,⟨(R u116 Z1031 116),(zp true [11,31,47] [] 0 0 (by decide)),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z296,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),Z296,Z296⟩,⟨Z1154,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1154,Z1154⟩,⟨Z2044,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2044,Z2044⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [5,9,29] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z472,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨Z1319,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1319,Z1319⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,39] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u64 (R u56 Z3272 56) 64),(zp false [6,24,29] [] 0 0 (by decide)),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1475,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Z1475,Z1475⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3498,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 19 2 (by decide)),(R (R (zp false [15,24,57] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1492 u31 31),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u87 87) u93 93),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨bk45.2.1.2.1.1,(zp false [17,33] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z159,(zb 41 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z159⟩,⟨Z1063,(zp true [11,35,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1837,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1837,Z1837⟩,⟨bk113.2.1.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z308,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z308,Z308⟩,⟨Z1164,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2051,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2051,Z2051⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z488,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1324,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z1324,Z1324⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3317,(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z923,(zp true [11,14,37] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R Z2483 u80 80),(zp false [18,53] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z184,(zb 47 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z184⟩,⟨Z1102,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2681,(zp false [54,57] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1215,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨(R u56 Z2068 56),(zp false [3,5] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2971 u62 62),(zp false [5,18,23] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,14,21] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1356 u92 92),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3357,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 4 (by decide)),(zp false [17,24,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z970,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨(R u64 Z1643 64),(zp true [25,26,31] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 55 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1123,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1123,Z1123⟩,⟨Z1973,(zp true [31,35,38] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 Z2750 56),(R (R (zp false [3,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1253 u120 120),(zp true [14,25,37] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2101 u120 120),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z593,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z593,Z593⟩,⟨(R u95 Z1403 95),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk107.2.1.1.2.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3417,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 5 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1003,(zp true [11,26,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1770,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1770,Z1770⟩,⟨(R u116 bk113.1.2.2.1.1 116),(zp false [24,54] [40] 1 0 (by decide)),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩⟩,⟨⟨Z272,(zb 62 3 (by decide)),Z272,Z272⟩,⟨Z1140,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2000,(zp true [35,37,47] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨Z2827,(zp false [3,29,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,37] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1308,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1308,Z1308⟩,⟨Z2201,(zp false [5,18] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,17,20] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z688,(zp true [7,31,35] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1428,(zp true [21,41,59] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk109.2.1.1.2.2.1,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u80 80),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3462,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 3 (by decide)),(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1522,(R (R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u87 87) u93 93) u126 126),Z1522,Z1522⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [17,54] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z163,(zb 41 4 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z163⟩,⟨(R (R Z1089 u87 87) u93 93),(zp true [11,37,62] [] 0 0 (by decide)),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1862 u52 52),(zp true [26,37,59] [] 0 0 (by decide)),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u116 Z2662 116),(zp false [33,53] [40] 1 0 (by decide)),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z323,(zp true [14,47] [16] 1 0 (by decide)),Z323,Z323⟩,⟨(R Z1173 u31 31),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u56 Z2055 56),(zp true [38,41,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk49.2.2.2.2.2.2,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨Z500,(zp true [7,11,31] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1338,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1338,Z1338⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3322,(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 5 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z930,(zp true [11,19,26] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u95 Z1604 95),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk49.1.1.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z188,(m.conC 10 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),Z188⟩,⟨Z1106,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1943,(R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z356,(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),Z356,Z356⟩,⟨(R u56 Z1219 56),(zp true [14,19,59] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2079,(zp false [3,9] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2986,(zp false [5,20,23] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,59] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1362,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,57] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3375,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 29 4 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨(R Z985 u87 87),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1678,(zp true [25,26,62] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 4 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1127,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1127,Z1127⟩,⟨Z1984,(zp true [31,37,59] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z385,(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u93 93) u126 126),Z385,Z385⟩,⟨Z1266,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1266,Z1266⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1416,Z1416⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [15,18] [40] 1 0 (by decide)) u16 16) u80 80),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3433,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 35 3 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.1⟩,⟨Z1018,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1018,Z1018⟩,⟨Z1778,(zp true [25,47,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z283,(zp true [7,31] [16] 1 0 (by decide)),Z283,Z283⟩,⟨Z1144,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z2021,(zp true [35,38,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [3,53,54] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1312,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1312,Z1312⟩,⟨Z2205,(zp false [5,23] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3211,(zp false [6,18,23] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),(zp true [7,31,59] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1432,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1432,Z1432⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3467,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 21 4 (by decide)),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.1.2.2⟩,⟨Z904,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1531,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1531,Z1531⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z167,(zb 42 2 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z167⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u116 Z1875 116),(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u116 Z2669 116),(zp false [39,53] [40] 1 0 (by decide)),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z333,(zp true [19,31] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R u56 Z1205 56),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2059 56),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2942,(zp false [5,17,18] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1342,Z1342⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,20] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3326,(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 1 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z934,(zp true [11,19,59] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u95 (R (R Z1619 u87 87) u93 93) 95),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R u95 (R (R Z1619 u87 87) u93 93) 95),(R u95 (R (R Z1619 u87 87) u93 93) 95)⟩,⟨(R u49 Z2505 49),(zp false [20,53] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,(zb 48 2 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z192⟩,⟨Z1110,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨Z1959,(R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1959,Z1959⟩,⟨bk113.2.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z363,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z363,Z363⟩,⟨Z1238,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1238,Z1238⟩,⟨Z2086,(zp false [3,17] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R Z2993 u126 126),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z559,(zp true [7,19,38] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R Z1381 u31 31),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk43.2.2.1.1.1,(zp false [9,23] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3392,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z87,(zb 31 2 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z87⟩,⟨Z990,(zp true [11,25,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,31,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u113 Z2521 113),(zp false [23,57] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,(m.conC 8 (by decide)),Z249,Z249⟩,⟨Z1131,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1131,Z1131⟩,⟨Z1988,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1988,Z1988⟩,⟨(R Z2785 u126 126),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z392,(zp true [31,41] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1279,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1279,Z1279⟩,⟨Z2155,(zp false [3,54] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z3047,(zp false [5,53,54] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,25,37] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1420,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3439,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,(zb 37 3 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),Z141⟩,⟨(R u116 Z1025 116),(zp true [11,31,37] [] 0 0 (by decide)),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1782,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z292,(zp true [11,19] [32] 0 0 (by decide)),Z292,Z292⟩,⟨Z1149,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1149,Z1149⟩,⟨Z2032,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2032,Z2032⟩,⟨(R u56 Z2843 56),(zp false [5,6,53] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z459,Z459⟩,⟨Z1316,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,29] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3258 u128 128),(zp false [6,20,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1471,(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨bk109.2.1.2.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3493,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 1 (by decide)),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.1⟩,⟨Z908,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨(R Z1541 u62 62),(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,29] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z176,(zb 44 1 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z176⟩,⟨Z1098,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1098,Z1098⟩,⟨(R u116 Z1883 116),(zp true [26,59,62] [] 0 0 (by decide)),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R (R u116 Z2676 116) u120 120),(zp false [53,54] [40] 1 0 (by decide)),(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1209,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨(R u56 Z2063 56),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2962,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z512,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1352,(zp true [19,26,59] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3339,(zp false [9,17,29] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 3 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z958,(zp true [11,21,37] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u95 (R (R Z1624 u87 87) u93 93) 95),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u95 (R (R Z1624 u87 87) u93 93) 95),(R u95 (R (R Z1624 u87 87) u93 93) 95)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 2 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.2⟩,⟨Z1114,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1966,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1966,Z1966⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z372,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),Z372,Z372⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2096 u120 120),(zp false [3,23] [46] 0 1 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2997 u126 126),(zp false [5,23,53] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,21,26] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 Z1397 95),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.2.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3399,(zp false [9,29,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 33 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨Z995,(zp true [11,26,37] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1755,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨bk49.1.2.2.1.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z263,(zb 62 0 (by decide)),Z263,Z263⟩,⟨Z1135,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1135,Z1135⟩,⟨Z1993,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1993,Z1993⟩,⟨(R u56 Z2795 56),(zp false [3,20,29] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z402,(zp true [31,59] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1304,(zp true [14,31,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2176,(zp false [5,9] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R Z3076 u52 52),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1424,(zp true [21,37,59] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3455,(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z150,(zb 38 2 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z150⟩,⟨(R u116 Z1034 116),(zp true [11,31,59] [] 0 0 (by decide)),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(zp false [29,33] [40] 1 0 (by decide)),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1155,(R (R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u93 93) u126 126),Z1155,Z1155⟩,⟨Z2046,(zp true [37,38,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2850 56),(zp false [5,9,53] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z475,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨Z1320,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1320,Z1320⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u95 Z764 95),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R Z1487 u31 31),(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3500,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 0 (by decide)),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1519,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u87 87) u93 93),Z1519,Z1519⟩,⟨bk109.2.2.1.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z160,(zb 41 1 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z160⟩,⟨Z1064,(zp true [11,37,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1850,(zp true [26,35,37] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z309,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z309,Z309⟩,⟨Z1167,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨(R u56 Z2052 56),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 (R Z2863 u52 52) 56),(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z489,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1325,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1325,Z1325⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3318,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 2 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z924,(zp true [11,14,38] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R (R Z2484 u80 80) u128 128),(zp false [18,53] [46] 0 1 (by decide)),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z185,(zb 47 1 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z185⟩,⟨Z1103,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨bk109.1.1.2.2.1,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [22,31] [32] 0 0 (by decide)) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 Z1216 56),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2069 56),(zp false [3,5] [46] 0 1 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2972 u62 62),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,14,31] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1357 u92 92),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3359,(zp false [9,23,29] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 28 5 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z971,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z971,Z971⟩,⟨(R (R Z1646 u16 16) u31 31),(zp true [25,26,41] [] 0 0 (by decide)),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨bk113.1.1.2.1.1,(zp false [23,33] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 9 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1124,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨Z1979,(zp true [31,35,47] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R Z2759 u62 62),(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z380,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨Z1254,(zp true [14,25,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2102,(zp false [3,29] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3418,(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 0 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1006,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1006,Z1006⟩,⟨Z1772,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1772,Z1772⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(zp false [24,57] [40] 1 0 (by decide)),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩⟩,⟨⟨Z273,(zb 62 5 (by decide)),Z273,Z273⟩,⟨Z1141,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1141,Z1141⟩,⟨Z2017,(zp true [35,37,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2830,(zp false [3,29,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z429,(zp true [35,41] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1309,(zp true [14,37,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2202,(zp false [5,18] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,17,24] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,31,37] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1429,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1429,Z1429⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3463,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 4 (by decide)),(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80) u92 92),bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1524,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1524,Z1524⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z164,(zb 41 5 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z164⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1863 u52 52),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u116 Z2663 116),(zp false [33,53] [46] 0 1 (by decide)),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z328,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨Z1201,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z2056,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2056,Z2056⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z501,(zp true [7,11,59] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1339,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1339,Z1339⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3323,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 0 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z931,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z931,Z931⟩,⟨(R u95 Z1605 95),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(zb 47 5 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z189⟩,⟨Z1107,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1107,Z1107⟩,⟨Z1949,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z357,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),Z357,Z357⟩,⟨(R u56 Z1220 56),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2080,(R (R (zp false [3,15] [40] 1 0 (by decide)) u16 16) u80 80),Z2080,Z2080⟩,⟨Z2987,(zp false [5,20,24] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1364,(zp true [19,35,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [9,15] [40] 1 0 (by decide)) u16 16) u80 80),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3378,(zp false [9,24,29] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 5 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z986,(zp true [11,25,31] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 5 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1128,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),Z1128,Z1128⟩,⟨Z1985,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1985,Z1985⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (zp false [3,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z386,(zp true [31,35] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1275,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1275,Z1275⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1417,Z1417⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3434,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 5 (by decide)),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨(R u116 Z1019 116),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1779,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1779,Z1779⟩,⟨bk113.1.2.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z285,(zp true [7,31] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1145,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z2025,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2025,Z2025⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1313,(zp true [14,41,62] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2206,(zp false [5,24] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3237 u31 31),(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z696,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z696,Z696⟩,⟨Z1433,(R (zp true [22,25,35] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [15,57] [40] 1 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3488,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 22 3 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.2.1⟩,⟨Z905,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1533,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z1533,Z1533⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [18,24] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z172,(zb 42 3 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z172⟩,⟨Z1095,(zp true [11,59,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u116 Z1879 116),(zp true [26,41,62] [] 0 0 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u116 Z2670 116),(zp false [39,54] [40] 1 0 (by decide)),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z335,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨Z1206,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2060,(zp true [41,47,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2946,(zp false [5,17,20] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,(zp true [19,26,31] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3327,(zp false [9,17,23] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 2 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z941,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨(R u95 (R (R Z1620 u87 87) u93 93) 95),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u95 (R (R Z1620 u87 87) u93 93) 95),(R u95 (R (R Z1620 u87 87) u93 93) 95)⟩,⟨bk113.1.1.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z193,(zb 48 4 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z193⟩,⟨Z1111,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1962,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [3,9,15] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z365,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z365,Z365⟩,⟨Z1239,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1239,Z1239⟩,⟨Z2088,(zp false [3,18] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨(R Z2994 u126 126),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z565,(zp true [7,19,47] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R Z1382 u31 31),(zp true [19,38,59] [] 0 0 (by decide)),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,23] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3393,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,(zb 31 4 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),Z88⟩,⟨Z991,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z991,Z991⟩,⟨Z1731,(zp true [25,31,37] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2522,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z258,(m.conC 0 (by decide)),Z258,Z258⟩,⟨Z1132,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1132,Z1132⟩,⟨Z1990,(zp true [31,41,47] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [3,17,53] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z395,(zp true [31,47] [16] 1 0 (by decide)),Z395,Z395⟩,⟨Z1284,(zp true [14,31,35] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2170,(zp false [3,57] [40] 1 0 (by decide)),Z2170,Z2170⟩,⟨Z3052,(zp false [5,53,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1421,(zp true [21,35,37] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3451,(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,(zb 37 4 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z146⟩,⟨Z1027,(zp true [11,31,38] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1784,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨bk113.1.2.1.2.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [11,47] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1151,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1151,Z1151⟩,⟨Z2041,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2041,Z2041⟩,⟨(R u56 Z2844 56),(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z466,(zp true [41,62] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1317,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1317,Z1317⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,33] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 (R u56 Z3269 56) 64),(zp false [6,23,24] [] 0 0 (by decide)),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(zp true [7,37,62] [] 0 0 (by decide)),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1472,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1472,Z1472⟩,⟨(R u109 Z2328 109),(zp false [17,23] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 2 (by decide)),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.2.2.1⟩,⟨Z920,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z920,Z920⟩,⟨(R Z1544 u62 62),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2435,(zp false [18,29] [46] 0 1 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z178,(zb 44 2 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z178⟩,⟨Z1099,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1885,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1885,Z1885⟩,⟨(R (R u116 Z2677 116) u120 120),(zp false [53,54] [46] 0 1 (by decide)),(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨Z348,(R (zp true [22,25] [16] 1 0 (by decide)) u87 87),Z348,Z348⟩,⟨(R u56 Z1210 56),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2065 56),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2966,(zp false [5,17,29] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1353,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(zp false [9,17,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z959,(zp true [11,21,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1625,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 4 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1115,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1115,Z1115⟩,⟨Z1967,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1967,Z1967⟩,⟨Z2731,(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z376,(zp true [25,31] [32] 0 1 (by decide)),Z376,Z376⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R Z2098 u120 120),(zp false [3,24] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2998 u126 126),(zp false [5,23,57] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,21,35] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1398 95),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3405,(zp false [9,33,54] [] 0 0 (by decide)),Z3405,Z3405⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 2 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z997,(zp true [11,26,41] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1756,(zp true [25,35,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z267,(m.conC 6 (by decide)),Z267,Z267⟩,⟨Z1137,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1137,Z1137⟩,⟨Z1994,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1994,Z1994⟩,⟨(R u56 Z2796 56),(zp false [3,23,29] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1305 u93 93),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2177,(R (R (zp false [5,15] [40] 1 0 (by decide)) u16 16) u80 80),Z2177,Z2177⟩,⟨(R u116 Z3080 116),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1425,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1425,Z1425⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3456,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z151,(zb 38 3 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z151⟩,⟨(R Z1036 u92 92),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,31,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u116 bk113.2.1.2.2.1 116),(zp false [29,39] [40] 1 0 (by decide)),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1158,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2048,(zp true [37,38,59] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z478,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨Z1321,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1321,Z1321⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,53] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 (R u56 Z3281 56) 64),(zp false [6,29,39] [] 0 0 (by decide)),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u95 Z767 95),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1488 u31 31),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3501,(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80) u92 92),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
