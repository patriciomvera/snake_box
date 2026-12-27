import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s30574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 6567806592340562624548) (lf 57349)) (node (lf 8191210140627843104918) (lf 1144014371850010678) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196298398) (lf 1144019866924613660) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 778271) (lf 7822347334334842257472) (lf 778271) (lf 778271))) (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046766631) (lf 7084261372214724771856) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 819754099502661672) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1071979319612260414) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 1008889885857382424) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 9371900847131911159852) (lf 53331750363153) (lf 53331750363153)) (node (lf 1908945) (lf 738678309214519308) (lf 1908945) (lf 1908945))) (node (node (lf 99516071190661) (lf 98967322124328) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 98966649946140) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 1135012671294242880) (lf 1826967) (lf 1826967)) (node (lf 2072827) (lf 8781695092272004923406) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3195179) (lf 8707908128071660404772) (lf 1204363)) (node (lf 1008911880453030032) (lf 954868685058244672) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 9297915704756752678942) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1004380791624548364) (lf 942187) (lf 942187))) (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 102264245534736) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 7527109343968265453608) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255266859) (lf 8559955857719852957704) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361898509) (lf 10200834072) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920813158002606098) (lf 6862963498122637312024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101206733) (lf 113261912113206) (lf 15101206733) (lf 15101206733)) (node (lf 8389566549) (lf 7674584201973245181964) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 16845856939) (lf 1008898681950502940) (lf 16845856939) (lf 16845856939)) (node (lf 15101272277) (lf 7527109351664846848054) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 1044925284241702948) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 8560226092389193351210) (lf 4630814725)) (node (lf 125905692598437) (lf 1135019269370642508) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 139648580960286) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1062972117136277518) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3342701) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578930204834) (lf 9297978747454954586128) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132676) (lf 9371864816135868874792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 9002749773083725561864) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059469) (lf 1008913529116033048) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148056213) (lf 864790094702706712) (lf 12148056213) (lf 12148056213)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8707664920497642422284) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565599989932) (lf 13825064988) (lf 105565599989932) (lf 105565599989932)) (node (lf 1827037) (lf 7822347328837284118582) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 1071950180540858410) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 8781713156148537688168) (lf 2617368583)) (node (lf 127005875314855) (lf 7822104113566684741648) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 9371810767442782191646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 134154579869812) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 9371864802941729341456) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532684431) (lf 1144013272942362668) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 8707800026287440527368) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 109964249595932) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 7379562404179991855128) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778311) (lf 139653010145376) (lf 778311) (lf 778311)) (node (lf 16980599027) (lf 1062937482520002574) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279038238836817932) (lf 107215270084672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216672799) (lf 900819985864507420) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 9371846811632964010042) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 1098982773421408318) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 8707628904894762926116) (lf 155655)) (node (lf 88521357598865) (lf 864793387533336634) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575601) (lf 954875276826345500) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 9371900858127027437632) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 810740301567426576) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 927840490559750184) (lf 15772262603) (lf 15772262603)) (node (lf 7047258185) (lf 720652915320127496) (lf 7047258185) (lf 7047258185))) (node (node (lf 113810124972175) (lf 878301992559493136) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390276241) (lf 6715326495137909162008) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858317001) (lf 12886376512) (lf 114912858317001) (lf 114912858317001)) (node (lf 1071986469257216176) (lf 801728703997820940) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 810731505810817156) (lf 837761900606865448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909018) (lf 900806791724777500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002143725928598) (lf 1135017069340753992) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072797) (lf 855771900063236116) (lf 2072797) (lf 2072797)))) (node (node (node (lf 1597587) (lf 3178801) (lf 7010555472807673069606) (lf 1597587)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 7379472335485979164702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1004396184787566604) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3162467) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 138548129792016) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 9371783751342576058408) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 792721504474628104) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 98966986489880) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602945179827) (lf 12080840728) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085524113) (lf 139650191573046) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664330421) (lf 9002749775282748817420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 10671546503) (lf 10671546503)) (node (lf 138001260109995) (lf 819749693805658140) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 7379562420672666271798) (lf 15101272217) (lf 15101272217)) (node (lf 2089153) (lf 765703206855852070) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 8781695107665167712298) (lf 13221568645)) (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 7822239229252087496734) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 122606553661476) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3342703) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 8264979093723850162192) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9298167911833444024360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 8560036922513145774088) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520417976457) (lf 1144021517937393688) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098977826827436180) (lf 1008905282778824728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 112163608428616) (lf 134704470204565) (lf 134704470204565)) (node (lf 974965) (lf 8781587004781436207116) (lf 974965) (lf 974965))) (node (node (lf 972865490711134344) (lf 14228414548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138550948823212) (lf 17046683676) (lf 138550948823212) (lf 138550948823212)) (node (lf 1728715) (lf 9371900852629469298742) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 936845490254381104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 1035920284480454790) (lf 711647907975233552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 9371900839435329765406) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1004407181514620964) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686309) (lf 9372080975723843518480) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125265038) (lf 7527109346167288709164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 8781695088973470040072) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 123158389325852) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 9298023787849274884120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974871) (lf 918834391621926966) (lf 974871) (lf 974871)) (node (lf 17114816699) (lf 8707601871202370748430) (lf 17114816699) (lf 17114816699))) (node (node (lf 10478164980977407000588) (lf 116561320247380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405471) (lf 1144014369366392860) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 9298113878533520130106) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 1098986071956291652) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 8560081973902582349860) (lf 1138821)) (node (lf 123705863954577) (lf 954870335869190202) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581233) (lf 1144027563506122780) (lf 1581233) (lf 1581233)) (node (lf 1585320401457348688) (lf 9298167936022699835476) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454791) (lf 3359067) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288670217) (lf 7600815242275805528080) (lf 3288670217) (lf 3288670217)) (node (lf 8634004080183119200394) (lf 1144013272673927208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241449) (lf 8559919828922833928200) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600770206283894702214) (lf 900827137522073616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460905) (lf 9371657641756916432920) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573321) (lf 14228553812) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 1044923083876270092) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813060) (lf 1008898681950502947) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325107) (lf 11274616860) (lf 12819325107) (lf 12819325107)) (node (lf 729173) (lf 1144027567130394702) (lf 729173) (lf 729173)) (node (lf 14093884496544902529118) (lf 8781695095570539806740) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 9002947947960004640806) (lf 1409359877)) (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 100066161770526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 936825693877698572) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 1135006071808557072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 7822284270745919422504) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1071944681372106760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035244958226898321416) (lf 878304192119652376) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213631667) (lf 109961363914776) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 113262180548666) (lf 696403) (lf 696403)) (node (lf 1135041812513849524) (lf 7010528436916257636364) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677910037) (lf 1474723) (lf 1677910037) (lf 1677910037)) (node (lf 16980123835) (lf 1008900880973791260) (lf 16980123835) (lf 16980123835)) (node (lf 1007709) (lf 8265006136212335362102) (lf 1007709) (lf 1007709)) (node (lf 1843393) (lf 1098969579281874982) (lf 1843393) (lf 1843393)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8707718983484380266544) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 7527109338470707314718) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 122607358967856) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 7527136352371890192400) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 105564659515436) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 7674638242969750470664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844559501) (lf 1597468) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691405335) (lf 8264961083723387158552) (lf 3691405335) (lf 3691405335)) (node (lf 9002984002601856041108) (lf 116561923440716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 9003056020057410568204) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244511) (lf 112162266251292) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 7527136375461634375738) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 1098975076840013872) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 837748699420655632) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 100066832859176) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 1004399485067329574) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611185293) (lf 98966247276568) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412365) (lf 7600959372857044434988) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958121) (lf 720654015100207116) (lf 1958121) (lf 1958121))) (node (node (lf 46731190509587) (lf 864780749256523806) (lf 46731190509587) (lf 46731190509587)) (node (lf 532535) (lf 9371846792941266337816) (lf 532535) (lf 532535)) (node (lf 1777863) (lf 1144014372990861366) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 8707628892800135020558) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 139650057658494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866551) (lf 1008908577555300380) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980386013) (lf 7600959383852160712768) (lf 16980386013) (lf 16980386013)) (node (lf 3293461) (lf 1099005863165591656) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 8707718976887310499876) (lf 1138823)) (node (lf 864779649745617040) (lf 1144021520219095098) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 614467) (lf 810740302506950686) (lf 614467) (lf 614467)) (node (lf 15101206689) (lf 1004407179635572744) (lf 15101206689) (lf 15101206689))) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824421) (lf 8264916043329066860560) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 7527091329569755938856) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 6124958618387998687240) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 1144021517400522768) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 7527028270378879615000) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 102266795671606) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 1144006675268616232) (lf 2080563207) (lf 2080563207)) (node (lf 12550824107) (lf 864783491727163420) (lf 12550824107) (lf 12550824107)) (node (lf 6510288921) (lf 1135030263480287328) (lf 6510288921) (lf 6510288921)) (node (lf 17114816703) (lf 801730904363253796) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 9002803834970951778346) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 1144024269602144328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 113260301500446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1004392886386851854) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3178861) (lf 2885804043) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 7527091316375616405520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960629957) (lf 9298059825442386935848) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590604) (lf 7674584199774221926408) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389090457605734408) (lf 918817891967852568) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148170917) (lf 123155503644696) (lf 12148170917) (lf 12148170917)) (node (lf 1990867) (lf 139650460008506) (lf 1990867) (lf 1990867)) (node (lf 974903) (lf 8781415867995595816972) (lf 974903) (lf 974903))) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953493677) (lf 12482723868) (lf 12953493677) (lf 12953493677)) (node (lf 1007691) (lf 9371846809433940754486) (lf 1007691) (lf 1007691)) (node (lf 3219847) (lf 882798996190953514) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 8707908152260916215888) (lf 1006706695)) (node (lf 10847144912192706764834) (lf 83572547584016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120437257) (lf 7527136360068471586846) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 114359947386960) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888517) (lf 3473785) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416805) (lf 7527172381168909221904) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 123156845821996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 7674701293364533772296) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638247921714299016) (lf 107214597963804) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015642841239) (lf 7527109335172172431384) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 123159530176596) (lf 729111) (lf 729111)) (node (lf 8389615675) (lf 747685508603494414) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579275) (lf 100067639058486) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 138550545711132) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 9298023806540972556346) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 882809991307231294) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 86871082516496) (lf 3288670247) (lf 3288670247)) (node (lf 8560226109437932765320) (lf 116559507521576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1004407182319927344) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 900803493189877784) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 8265060173910305767468) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941737) (lf 8559928838321111941132) (lf 1941737) (lf 1941737))) (node (node (lf 10182981046450943836164) (lf 954870333990141982) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532521) (lf 9298167903037351002136) (lf 532521) (lf 532521)) (node (lf 2023635) (lf 918839889180065856) (lf 2023635) (lf 2023635)) (node (lf 1711436586065756252) (lf 8707800029585975410702) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 88521357615247) (lf 954870335600754742) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019871287689398) (lf 918839882200645660) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1135030266232471756) (lf 9371846814931498893376) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3391773) (lf 7674593222366639472676) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 7010528450110397169700) (lf 90117)) (node (lf 8191210140627843104910) (lf 1144021519950659638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 1008916274136809500) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 9371873836529263165504) (lf 1843423) (lf 1843423))) (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 8264852992934283558928) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 837768498012176424) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1099000917779185732) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 878294295977984016) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369129474381414440) (lf 1143997876691763224) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12396644407632502292496) (lf 9371954890327439704108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1908913) (lf 747685508469276684) (lf 1908913) (lf 1908913))) (node (node (lf 117108257235077) (lf 98967321337896) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115755) (lf 819741997224149020) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 1144019870549000256) (lf 2023623) (lf 2023623)) (node (lf 16980599029) (lf 738678309751390228) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1335435) (lf 3244331) (lf 8781695104366632828964) (lf 1335435)) (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 9371702681051725103134) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 87970326142988) (lf 942147) (lf 942147))) (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 105562780467216) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458639373) (lf 7822257249148155150376) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 738678308946083848) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 10939990040) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920815357025861650) (lf 7822194189957278826520) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556881) (lf 116560447045686) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101522781798484) (lf 8560027917512914272268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 107214464712748) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 1134999473395925020) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 7822257256844736544822) (lf 14564368585) (lf 14564368585)) (node (lf 2089213) (lf 1062939682751217700) (lf 2089213) (lf 2089213)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 8781587021274110623786) (lf 9463472261)) (node (lf 99517145063557) (lf 1144026468625399884) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 954862087652933662) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 90170691575844) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 1053936882281627786) (lf 9371765723749927010320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 8265096200508301541416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 6494001586253917896712) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520417992841) (lf 1135014318682636312) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443154597) (lf 900818891721736216) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632900) (lf 123158187999296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 7674728317161321299980) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1135012671697354924) (lf 14227767324) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1810635) (lf 8265069186607118663734) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1098971778305130538) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9003074085033454960744) (lf 4764852231)) (node (lf 127005875298439) (lf 8264825971336519286800) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527523827993837576) (lf 9371846796239801221150) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 1004393987374891044) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611234469) (lf 8265069165716397735952) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 6863008545114027376684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 8781587002582412951560) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 112163272884252) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 7527136356769936703512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778263) (lf 139654889193596) (lf 778263) (lf 778263)) (node (lf 16980598971) (lf 1098966279539032078) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164980977407000588) (lf 109963243708488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11732417495893935570974) (lf 918834384642424860) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8389369941) (lf 9298077849736501100602) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 936856485370658884) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 8781415881189735350308) (lf 155659)) (node (lf 106113677910169) (lf 878307492936286266) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581247) (lf 1135019264605519900) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 9371954901322555981888) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209030) (lf 3359063) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2751766537) (lf 6715371526736136437776) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 954862088324022312) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 6051162634893771505672) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124955787) (lf 878304191582781456) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686313) (lf 6862900447727854010392) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573325) (lf 13423247432) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 855771899526365196) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 864783498371137576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 954849988058529820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 1144024268595511368) (lf 1777753) (lf 1777753)) (node (lf 16980549869) (lf 1044923084413141012) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1144019866924613667) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 8264916051025648255006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1004399483322499084) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3195235) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 139647641436176) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 7379562412976084877352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 936836692550746120) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 878301993096364056) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816485367955) (lf 100065759117336) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027399313) (lf 105565599039546) (lf 14027399313) (lf 14027399313)) (node (lf 134705544077493) (lf 8560036924712169029644) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 954870334929666092) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 837764092583575580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 7527136373262611120182) (lf 14564270233) (lf 14564270233)) (node (lf 17114603713) (lf 792724804620124198) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10000375941) (lf 3326271) (lf 8781713122063677227050) (lf 10000375941)) (node (lf 125906229436549) (lf 1144030866671910996) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 9371765731446508404766) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 116009886548010) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 9297996761853464100880) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 12081004588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 8707610875103090622472) (lf 16980484301) (lf 16980484301))) (node (node (lf 97316510998665) (lf 107212987154460) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 1135006072345427992) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 123158724870216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974953) (lf 9002947933666353479692) (lf 974953) (lf 974953))) (node (node (lf 972865490711117960) (lf 14228676692) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138551351476396) (lf 100067638165532) (lf 138551351476396) (lf 138551351476396)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 1044931881311469616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 9663905808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 9372080983420424912926) (lf 128106595147913) (lf 128106595147913)) (node (lf 9003074085041038983332) (lf 1044951123033391140) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 711652306021744664) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 8264979109117012951084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696983758) (lf 9003056017858387312648) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 138551552344092) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9371810764144247308312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 954863188640956470) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 8781388847497343172622) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279072873654419468) (lf 123157383241824) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691372703) (lf 864793387331960860) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369885) (lf 9371900854828492554298) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 1044949473497514064) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8707655926492527198244) (lf 1204357)) (node (lf 106113677861009) (lf 1008913531397734458) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581217) (lf 1135023662652096540) (lf 1581217) (lf 1581217)) (node (lf 1585320401457315920) (lf 9372081013107238862932) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046832169) (lf 9371702673355143708688) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 6863008542915004121128) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 9002641686692668473352) (lf 15638012073) (lf 15638012073))) (node (node (lf 927820697673220230) (lf 918841536031588368) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879653521) (lf 92369177608216) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 15033860192) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 1062937482385784844) (lf 16846348531) (lf 16846348531))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 12819325099) (lf 98967321116700) (lf 12819325099) (lf 12819325099)) (node (lf 5973385241) (lf 1008922876843917396) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902398014) (lf 747687708834709540) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 8781695105466144456742) (lf 2483101701)) (node (lf 1351717) (lf 927851487487967304) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 102265185058846) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1044951121422778380) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915957384) (lf 1144013271063314448) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871693) (lf 8265006128515753967656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1098966279136378888) (lf 1941613) (lf 1941613))) (node (node (lf 10035389073414974177288) (lf 864780748853870616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 112160387203096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680003) (lf 116560715481146) (lf 680003) (lf 680003)) (node (lf 1135041811574325428) (lf 7674611223571009454092) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910025) (lf 1474627) (lf 1677910025) (lf 1677910025)) (node (lf 12550840493) (lf 1144008871808172060) (lf 12550840493) (lf 12550840493)) (node (lf 761883) (lf 9298023804341949300790) (lf 761883) (lf 761883)) (node (lf 139654889996480) (lf 792727003643379754) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 9003074054247129382960) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 684626310076760080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 8264979101420431556638) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 116011228725310) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 7600923328666862616592) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 112161729380396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298226494919463764140) (lf 8560081958509419560968) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97317584773257) (lf 12080930844) (lf 97317584773257) (lf 97317584773257)) (node (lf 4228309031) (lf 9371765728147973521432) (lf 4228309031) (lf 4228309031)) (node (lf 9003002017000365523092) (lf 138552156323916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523849851) (lf 9003074034455920082956) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595987) (lf 16913031292) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956091) (lf 113261777895452) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 7600923351756606799930) (lf 2056347) (lf 2056347)) (node (lf 3195149) (lf 855781796473192498) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 11208417415) (lf 11208417415)) (node (lf 2751782949) (lf 864770297587531792) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906121) (lf 102265856147496) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 792726998475997226) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401546) (lf 3441023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906218149) (lf 819738698689249304) (lf 15906218149) (lf 15906218149)) (node (lf 44535523155985) (lf 8265042159511796252716) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040927409) (lf 6051171644292049518604) (lf 16040927409) (lf 16040927409))) (node (node (lf 46731190542357) (lf 878307491057238046) (lf 46731190542357) (lf 46731190542357)) (node (lf 450601) (lf 7822338305145354944536) (lf 450601) (lf 450601)) (node (lf 2023641) (lf 1135009372759359546) (lf 2023641) (lf 2023641)) (node (lf 68727732084845) (lf 8781415869095107444750) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551960982613777399822) (lf 878307492667850806) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866527) (lf 1135009369000722460) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 7822320312737077985344) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 1071986464424575084) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 8560226089090658467876) (lf 1204359)) (node (lf 1008894837821472912) (lf 900825489529700416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1614019) (lf 6862945487022662680606) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 950373879711924232) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 9297933711458680799248) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 7822239234749645635624) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 7674485120582419595272) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 107212584484888) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 7822176175558769311768) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085556937) (lf 105565330604086) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566579) (lf 6493992581253686394892) (lf 8389566579) (lf 8389566579))) (node (node (lf 3691241495) (lf 1144021519011135528) (lf 3691241495) (lf 3691241495)) (node (lf 12550824091) (lf 900812289282998300) (lf 12550824091) (lf 12550824091)) (node (lf 729161) (lf 1144052855897833596) (lf 729161) (lf 729161)) (node (lf 17114783983) (lf 855774099891798052) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 8707664936990316838954) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 927853686511222860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 116558836432926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1004396184921784334) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3195245) (lf 5033287691) (lf 5033287691)) (node (lf 90068884532266470469812234) (lf 7600878292670588829712) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793800333) (lf 9371846801737359360040) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590572) (lf 8560027915313891016712) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 79724190736521) (lf 918841536568459288) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170901) (lf 138548666662936) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 109964048269376) (lf 1728659) (lf 1728659)) (node (lf 8523800691) (lf 7010555458514021908492) (lf 8523800691) (lf 8523800691))) (node (node (lf 88520954912905) (lf 12483584058) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980123829) (lf 12885426204) (lf 16980123829) (lf 16980123829)) (node (lf 614427) (lf 7822338321638029361206) (lf 614427) (lf 614427)) (node (lf 3227907) (lf 936842191719497770) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 8781695128555888640080) (lf 1543577607)) (node (lf 10847144904496058220550) (lf 6715299469142098378768) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 7600923336363444011038) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 127554087092307) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 9298059812248247402512) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967751) (lf 138550008840236) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584176538450182222) (lf 7674728314962298044424) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7674638256168252850316) (lf 107214866432028) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322675) (lf 8264979098121896673304) (lf 135802505322675) (lf 135802505322675)) (node (lf 680007) (lf 138552693194836) (lf 680007) (lf 680007)) (node (lf 8523833459) (lf 765699907113009166) (lf 8523833459) (lf 8523833459))) (node (node (lf 12550660251) (lf 107214598996022) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 139650057355292) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 9371810782835944980538) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 936853186835775550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 810734804009205776) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 123156577386536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1062972119417978928) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 112163272884259) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 918817891967795224) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 8265069181109560524844) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906709713) (lf 8707502790911056789516) (lf 15906709713) (lf 15906709713))) (node (node (lf 99516071190675) (lf 1008913529518686238) (lf 99516071190675) (lf 99516071190675)) (node (lf 532505) (lf 9371954879332323426328) (lf 532505) (lf 532505)) (node (lf 1728663) (lf 927847088434823232) (lf 1728663) (lf 1728663)) (node (lf 1711436586065690716) (lf 8781587005880947834894) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 105014166282383) (lf 1008906383028650038) (lf 105014166282383) (lf 105014166282383)) (node (lf 9371810785588751548574) (lf 927847081589604380) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 794719) (lf 7822338327135587500096) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 8560036937906308562980) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 7674611236765148987428) (lf 155653)) (node (lf 8191210140627843072142) (lf 864793387331960867) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592305) (lf 1135017065582231580) (lf 4362592305) (lf 4362592305)) (node (lf 1827023) (lf 8265096213702441074752) (lf 1827023) (lf 1827023))) (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670245) (lf 9371657637358869921808) (lf 3288670245) (lf 3288670245)) (node (lf 7181295691) (lf 864790095776448552) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 1062977069569114216) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 13087408144) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227708629008) (lf 86871619387416) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632502259728) (lf 12215287862) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15638077617) (lf 765699906978791436) (lf 15638077617) (lf 15638077617))) (node (node (lf 117110136316053) (lf 107214464679976) (lf 117110136316053) (lf 117110136316053)) (node (lf 11584834533905444192282) (lf 837756396002066460) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1630359) (lf 918844287226576968) (lf 1630359) (lf 1630359)) (node (lf 2072821) (lf 765699907515662356) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597579) (lf 3260715) (lf 8781713118765142343716) (lf 1597579)) (node (lf 319523) (lf 1008911880586788928) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 94568603549726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 122606285062156) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 116557896908816) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 8264979106917989695528) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 747685508200841224) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 10201096216) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619602099) (lf 8264916047727113371672) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 123157516910646) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 8707601870102859120652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546515) (lf 878301994438541356) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610995) (lf 1144006672784883740) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 8264979114614571089974) (lf 14564368537) (lf 14564368537)) (node (lf 17114833089) (lf 1071946882005975076) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 10000343173) (lf 3162431) (lf 9002947950159027896362) (lf 10000343173)) (node (lf 125906229469349) (lf 1008922877850550356) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 6863008537417445982238) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 116009483894820) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3211631) (lf 10403045515) (lf 10403045515)) (node (lf 8633913990596238000266) (lf 7084387473004291375120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 9298113868637915480104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 6567788562548890320904) (lf 16980484325) (lf 16980484325))) (node (node (lf 97317584773263) (lf 1143997876691820568) (lf 97317584773263) (lf 97317584773263)) (node (lf 16443154581) (lf 918833290231250968) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 138551351017536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 8560226075896518934540) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711134356) (lf 13691805772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138551351525556) (lf 15033171996) (lf 138551351525556) (lf 138551351525556)) (node (lf 2056413) (lf 8265096208204882935862) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 801737501433020464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9003083092232709718120) (lf 9597689991)) (node (lf 819747502366670982) (lf 9297843639466133225488) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877768) (lf 8265060166213724373022) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1004396186398179364) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119232770189) (lf 9298113855443775946768) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 8264961094718503436332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 9002947931467330224136) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 116559171977244) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 7600923333064909127704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974919) (lf 864791196093382710) (lf 974919) (lf 974919)) (node (lf 17114816755) (lf 7674584203072756809742) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072873654468628) (lf 112162266964044) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11732696719620923932726) (lf 954863182198259740) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6241820701) (lf 9371864826031473524794) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 1044942876427747396) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 9002776810074652622884) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 900827140340645946) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 1144026463994478620) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 9372081002112122585152) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209028) (lf 3408215) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7046766629) (lf 7084306408210998558736) (lf 7046766629) (lf 7046766629)) (node (lf 15772278987) (lf 1008905283852566568) (lf 15772278987) (lf 15772278987)) (node (lf 13282128667113555558440) (lf 6124949611188743929864) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124955783) (lf 864780748316999696) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686289) (lf 7084261376612771282968) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 13691682892) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 882793497290637324) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813074) (lf 878307491728326696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104749883086422042) (lf 1134993975837704220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288981) (lf 954875283268862028) (lf 6510288981) (lf 6510288981)) (node (lf 16980484317) (lf 1062937482922655764) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8560090982201348735014) (lf 1089541)) (node (lf 1368227) (lf 1144019869408149568) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 9371720695450234617886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 950363984375562252) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 792726454291169416) (lf 864790094165835792) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939107644646129676) (lf 7527136365566029725736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 1044923083607834632) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 837753097467224088) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213615283) (lf 102264782405656) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101206673) (lf 109963645616186) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513980628) (lf 6494019602851450667020) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159239) (lf 1144021519279570988) (lf 12282159239) (lf 12282159239)) (node (lf 12953542837) (lf 918828887084204060) (lf 12953542837) (lf 12953542837)) (node (lf 1008925627771322520) (lf 7600923349557583544374) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2072801) (lf 1044926383753330726) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9003074050948594499626) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893165191) (lf 7084387480700872769566) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 122606956314666) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 9371783738148436525072) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 100067101294636) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 8781397851398063046664) (lf 16980484269) (lf 16980484269))) (node (node (lf 114908697043081) (lf 92369915805724) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228309043) (lf 1144013271600185368) (lf 4228309043) (lf 4228309043)) (node (lf 8117540287063797563540) (lf 138551887888456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 958569) (lf 8707908114877520871436) (lf 958569) (lf 958569))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 105565196386332) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 9371954895824997842998) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 1062946279820984368) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 98965710405648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 94569274638376) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1044957720103157796) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686285) (lf 756688302966538264) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 9371783753541599313964) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 9003074032256896827400) (lf 1958125) (lf 1958125))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526761) (lf 7822320290746845429784) (lf 4362526761) (lf 4362526761)) (node (lf 1777875) (lf 1008906384169500726) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 7674611224670521081870) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 123158390014048) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 900822184887795740) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 9298167921729048674362) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 1098992669026058320) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 9002803831672416895012) (lf 1335429)) (node (lf 123705863905425) (lf 1135014320964337722) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 1144030862041055260) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 1004379691844468744) (lf 15101304993) (lf 15101304993))) (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 94567664025616) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162635) (lf 7084369471799921393704) (lf 59928820162635) (lf 59928820162635)) (node (lf 1049465172316979368) (lf 720654014831771656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927828394321764490) (lf 1008913528579162128) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12953460881) (lf 7084306412609045069848) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 16912908412) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 1071944681640542220) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 1008898681950724136) (lf 2080579607) (lf 2080579607)) (node (lf 12819325083) (lf 819747494782369820) (lf 12819325083) (lf 12819325083)) (node (lf 6510288969) (lf 1135023666410520660) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544365527102) (lf 765702107344224292) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 954873085252239432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377247941) (lf 105563719991326) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1062972117002059788) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 1044931881915941000) (lf 7084369458605781860368) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724033677) (lf 9298023796645367906344) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 6125057697579801018376) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10035389090457605750796) (lf 878307490654584856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061900174174208146) (lf 113259898847256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 123157785346106) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8560054939110678544396) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 1597620) (lf 1677893641) (lf 1677893641)) (node (lf 16980074677) (lf 1474588) (lf 16980074677) (lf 16980074677)) (node (lf 1007699) (lf 9371810780636921724982) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 801734202898137130) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 8707908142365311565886) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 5829855753602429288464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 9371783745845017919518) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 122608298491966) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3424633) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 9298023783451228373008) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 113261241024556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 7674647250169005228040) (lf 1957999) (lf 1957999))) (node (node (lf 6493974569610265067656) (lf 13087703068) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228309015) (lf 7084387477402337886232) (lf 4228309015) (lf 4228309015)) (node (lf 729159) (lf 139651667968076) (lf 729159) (lf 729159)) (node (lf 8389615731) (lf 9003083041655174840332) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959676955) (lf 17046986878) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 116560312827932) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956932425629850) (lf 7822284280641524072506) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 1044932980823097394) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 954842291477118992) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 105564391079976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1004399485335765034) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 837753097467166744) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 7600977387255553949740) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958097) (lf 6272532573176966791180) (lf 1958097) (lf 1958097))) (node (node (lf 46731190509573) (lf 900827138461597726) (lf 46731190509573) (lf 46731190509573)) (node (lf 450585) (lf 9371864807339775852568) (lf 450585) (lf 450585)) (node (lf 1777815) (lf 1144016572014116922) (lf 1777815) (lf 1777815)) (node (lf 14020088513050675347548) (lf 7674728318260832927758) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777367054) (lf 918841538581725238) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 1144016568389681180) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353237) (lf 8265042170506912530496) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 1099008062188847212) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 8781587017975575740452) (lf 1335431)) (node (lf 1008911880453079192) (lf 900827140743299136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 7084306415907579953182) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1004417075240370184) (lf 843877) (lf 843877))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 12080775184) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 9371765736944066543656) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 8559928836122088685576) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289668611578869858322) (lf 8264898033328603856920) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14027432137) (lf 109963377180726) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415253) (lf 6567779557548658819084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268893331) (lf 11543085091) (lf 10268893331) (lf 10268893331)) (node (lf 16845856947) (lf 918826688060915740) (lf 16845856947) (lf 16845856947)) (node (lf 5973286937) (lf 7084387493895012302902) (lf 5973286937) (lf 5973286937)) (node (lf 17114783935) (lf 882795697656070180) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 8560145027595900534826) (lf 2483200005)) (node (lf 99517413531813) (lf 954875282128011340) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 123155906297886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1004399483456716814) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 7822239221555506102288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886822541) (lf 7822338313941447966760) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 8707601867903835865096) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417992845) (lf 954870333587488792) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443154611) (lf 139648178307096) (lf 16443154611) (lf 16443154611)) (node (lf 1744981) (lf 112163071557696) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 8707655913298387664908) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280490633) (lf 13087752250) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980123821) (lf 13422362652) (lf 16980123821) (lf 16980123821)) (node (lf 1007643) (lf 8265060179407863906358) (lf 1007643) (lf 1007643)) (node (lf 3252619) (lf 1044928582776586282) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 9003074071839315427408) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 6862873421732043227152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 7822284265248361283614) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 129756533358700) (lf 15638241445) (lf 15638241445))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 8265060158517142978576) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 139649520484396) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103782) (lf 8560172030501967134728) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7674638256168252850312) (lf 105564055535644) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642742935) (lf 9297996766251510611992) (lf 105015642742935) (lf 105015642742935)) (node (lf 974931) (lf 139652204838996) (lf 974931) (lf 974931)) (node (lf 8523833451) (lf 792721504877281294) (lf 8523833451) (lf 8523833451))) (node (node (lf 12550627475) (lf 102266662314042) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 837769590141796380) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 8265042167208377647162) (lf 8389402717) (lf 8389402717)) (node (lf 3293455) (lf 1044939577892864062) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3342673) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 6715326490739862650896) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 138549740404776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1044957721847988286) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 878285499884830736) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 927825091356753944) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 9371873825534146887724) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941713) (lf 8781289767206029213708) (lf 1941713) (lf 1941713))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 117108257235091) (lf 117108257235091)) (node (lf 335897) (lf 756691601501437980) (lf 335897) (lf 335897)) (node (lf 1827015) (lf 954868686199095360) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675347548) (lf 9002947934765865107470) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014032031887) (lf 1008913531129298998) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019871287689374) (lf 954868679756480540) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778319) (lf 9298077853035035983936) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 8781397866791225835556) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 8560054952304818077732) (lf 90119)) (node (lf 8191210140077751713934) (lf 864793393975787578) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028272) (lf 1144024264971190300) (lf 175926223028272) (lf 175926223028272)) (node (lf 2089183) (lf 9298113881832055013440) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 92368640737296) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 918833291304992808) (lf 13893214411) (lf 13893214411)) (node (lf 7047274569) (lf 1099008066416705644) (lf 7047274569) (lf 7047274569))) (node (node (lf 113809185431687) (lf 107214464483344) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369129474381381648) (lf 810734804546076696) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12396644407632368042000) (lf 12483723322) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1712305) (lf 792721504743063564) (lf 1712305) (lf 1712305))) (node (node (lf 117110136283269) (lf 878301994170105896) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909034) (lf 864777994168942620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023575) (lf 954873084245606472) (lf 2023575) (lf 2023575)) (node (lf 2072813) (lf 792721505279934484) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1335443) (lf 3309867) (lf 9003074047650059616292) (lf 1335443)) (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 6862963501421172195358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1004392886252634124) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 123154966773776) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947140) (lf 9297996775047603634216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 765699906710355976) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 13087473688) (lf 44533509398543) (lf 44533509398543)) (node (lf 100617462112403) (lf 9371720692151699734552) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101206729) (lf 138550679928886) (lf 15101206729) (lf 15101206729)) (node (lf 134706483601589) (lf 8781388846397831544844) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282159251) (lf 900827139401121836) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 11543085084) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 9371783759039157452854) (lf 15101272265) (lf 15101272265)) (node (lf 2089185) (lf 1098968479770247204) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11074084997) (lf 3211583) (lf 8707908131370195288106) (lf 11074084997)) (node (lf 99517413499013) (lf 1135023665269669972) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 7084369466302363254814) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 90170691674148) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 7527109330774125920272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132620) (lf 9371900844932887904296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 7674593206973476683784) (lf 15906676941) (lf 15906676941))) (node (node (lf 114909770817679) (lf 1143997876692082712) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322458773) (lf 954862087250280472) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 139650862661696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365750) (lf 8707800028486463782924) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 972861642219094152) (lf 13826023502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551351525548) (lf 16912449564) (lf 138551351525548) (lf 138551351525548)) (node (lf 1810587) (lf 9298113876334496874550) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 882802294725836848) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3408201) (lf 9003083094431732973676) (lf 10134560903)) (node (lf 1035927981128999074) (lf 9371630615761105649680) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485861384) (lf 9298113863140357341214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1004399484933111844) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234445) (lf 9298167898639304491024) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297806) (lf 9371765739143089799212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 8707908112678497615880) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 116561319460892) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 8265006119719660945432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 581655) (lf 900819993112412214) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 8560027918612425900046) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468620) (lf 112163273736268) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691405495) (lf 1008906378532012060) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 8265096210403906191418) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 1062957274937262148) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 7010555471708161441828) (lf 1106053)) (node (lf 106113677910161) (lf 918841538850160698) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575601) (lf 954876376337989660) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348696) (lf 9298167931624653324364) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 7379454313390888255504) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 1135006073419169832) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 7674476113383164837896) (lf 15638257833) (lf 15638257833))) (node (node (lf 711647915559436422) (lf 878307490117713936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751733905) (lf 8264852997332330070040) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858316945) (lf 13825900622) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846332147) (lf 936836692819181580) (lf 16846332147) (lf 16846332147))) (node (node (lf 954862087049461892) (lf 918841537642201128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 1144001175226662940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385289) (lf 1144026467618766924) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 1098966279941685268) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3260721) (lf 8560226090190170095654) (lf 872488965)) (node (lf 1400995) (lf 1144021520621748288) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 12080889886) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1004407179904008204) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044931881915957412) (lf 918833289694380048) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886871749) (lf 7600923341861002149928) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1062937482117349384) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 837753098071392280) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 105563317338136) (lf 102816619585683) (lf 102816619585683)) (node (lf 8265082710607389065360) (lf 112162668904506) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1135041812513980596) (lf 6567806579146423091212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 1474595) (lf 1253401) (lf 1253401)) (node (lf 12953542829) (lf 954857684640038940) (lf 12953542829) (lf 12953542829)) (node (lf 761931) (lf 7822284278442500816950) (lf 761931) (lf 761931)) (node (lf 2072769) (lf 1062940782262845478) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 8560145030894435418160) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 1144037463741677664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 7379535385880762466334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 96767761342512) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 7379562399781945344016) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 102266124582956) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 7674611221371986198536) (lf 15906480301) (lf 15906480301))) (node (node (lf 97317584773261) (lf 1335324) (lf 97317584773261) (lf 97317584773261)) (node (lf 3691405351) (lf 7084369463003828371480) (lf 3691405351) (lf 3691405351)) (node (lf 9003002018649834406036) (lf 139651399532616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825560) (lf 8781695091172493295628) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 2080612379) (lf 15033983072) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244535) (lf 109963242962972) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 7379562422871689527354) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 1071953479075741744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 819734300642738192) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 12080971816) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1062972118612672548) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906250925) (lf 10200776728) (lf 15906250925) (lf 15906250925)) (node (lf 44535523156041) (lf 7527172396562072010796) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960177) (lf 9003083039456151584776) (lf 16040960177) (lf 16040960177))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 4362526745) (lf 8265042148516679974936) (lf 4362526745) (lf 4362526745)) (node (lf 1827033) (lf 1135007173736103990) (lf 1827033) (lf 1827033)) (node (lf 9372081034555501134010) (lf 8560054940210190172174) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10551960965571011592206) (lf 138551552802940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911309471) (lf 918836583665713180) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 7527172407557188288576) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 1062977066146562152) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 8707664933691781955620) (lf 1597573)) (node (lf 123708011454617) (lf 1144016570873266234) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 92369580261406) (lf 565315) (lf 565315)) (node (lf 15101272225) (lf 1004392885984198664) (lf 15101272225) (lf 15101272225))) (node (node (lf 84122371432581) (lf 3539291) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766601) (lf 6862963493724590800912) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710789) (lf 7379517376979811090472) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 6051171642093026263048) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 1135014318145765392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 864788446778294416) (lf 7379454317788934766616) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 17047126142) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 1098966279404814348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 1008913530189774888) (lf 2080563219) (lf 2080563219)) (node (lf 16845889723) (lf 837761893560287260) (lf 16845889723) (lf 16845889723)) (node (lf 794713) (lf 1144030865665278036) (lf 794713) (lf 794713)) (node (lf 14093884494345342271550) (lf 792723705108496420) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 8707655929791062081578) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1135017070347386952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 109961766567966) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 116009215311886) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3342697) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 7379517363785671557136) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 9371810772940340330536) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 6493992579054663139336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750792) (lf 900827138058944536) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 116558433779736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 1040503) (lf 8707628891700623392780) (lf 1040503) (lf 1040503))) (node (node (lf 10330573011789929414664) (lf 12215148598) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980074669) (lf 12214255644) (lf 16980074669) (lf 16980074669)) (node (lf 679963) (lf 7600959378354602573878) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 855777398426681386) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 8781695121958818873412) (lf 7231862348606289805445)) (node (lf 10846928731713944436742) (lf 6346364587667236257808) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874309) (lf 7379562407478526738462) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 107762877620292) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 9371810759746200797200) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 116559775957036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 8560090965708674318344) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674566190327676371080) (lf 100066497314844) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105015642841255) (lf 7379535382582227583000) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 116562057658446) (lf 974937) (lf 974937)) (node (lf 8389615723) (lf 738678309348737038) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671579283) (lf 17047249022) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 123157382692892) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 8265006138411358617658) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 1062947379332612146) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 1134986279256293392) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 109962437656616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1004407181917274154) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 864774695634042904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523123217) (lf 7822338316140471222316) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958065) (lf 7674485122781442850828) (lf 1958065) (lf 1958065))) (node (node (lf 10182981044251920580612) (lf 918841536971112478) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362412057) (lf 8265096191712208519192) (lf 4362412057) (lf 4362412057)) (node (lf 1728711) (lf 900825490670551104) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756268) (lf 8560226076996030562318) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 86441664369572064459407374) (lf 954863187500105782) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864796144299327646) (lf 900825483422728220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980353229) (lf 9298059838636526469184) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 6494001601647080685604) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 9002947946860493013028) (lf 1597575)) (node (lf 1008911880453079184) (lf 918841539252813888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 7379454321087469649950) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1044957718224109576) (lf 942183) (lf 942183))) (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 100065222246416) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 7084387486198430908456) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 7674512142180183867400) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854093) (lf 756694357796782104) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920815357227327522) (lf 94568200896536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912724066449) (lf 112162400469046) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566565) (lf 7010501415318493364236) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 11543273516) (lf 10671562903) (lf 10671562903)) (node (lf 12550758555) (lf 954855485616750620) (lf 12550758555) (lf 12550758555)) (node (lf 729113) (lf 7379535399074901999670) (lf 729113) (lf 729113)) (node (lf 17114718399) (lf 936838893184614436) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 8707718980185845383210) (lf 4630683653)) (node (lf 95119098552453) (lf 954875284275494988) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 138549069316126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1004407180038225934) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3309933) (lf 10403029131) (lf 10403029131)) (node (lf 837764100167843978) (lf 8264961079325340647440) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629901) (lf 9298077839840896450600) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 8781388844198808289288) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 97316511015053) (lf 1008895936929988632) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573477) (lf 819754098428919832) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 113262583201856) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783987) (lf 8560090967907697573900) (lf 17114783987) (lf 17114783987))) (node (node (lf 119307817394313) (lf 12886237248) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980025517) (lf 13690830876) (lf 16980025517) (lf 16980025517)) (node (lf 104576584825608356753915930) (lf 9371864823832450269238) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260675) (lf 1062942981286101034) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 9003083079038570184784) (lf 4764803079)) (node (lf 100616656707719) (lf 7084234350616960499728) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877828) (lf 9298023791147809767454) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 129757338665068) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686315) (lf 9298077826646756917264) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 918833291573428268) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648378493627318350) (lf 8560226073697495678984) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7674638256168252833928) (lf 107215269134364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 9371783742546483036184) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 138553498501216) (lf 679959) (lf 679959)) (node (lf 8523833403) (lf 936836692953399310) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550627467) (lf 105565197197376) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 864791188308672540) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 9298059835337991585850) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 1062953976402378814) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751782921) (lf 6862900443329807499280) (lf 2751782921) (lf 2751782921)) (node (lf 8560262142083443753096) (lf 139649252048936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1062972120357503038) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593089371192508422) (lf 107212047613968) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 954846689523630104) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 8265096202707324796972) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941681) (lf 720657313635139596) (lf 1941681) (lf 1941681))) (node (node (lf 117110136283283) (lf 98967321116707) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271735889944) (lf 10603446300) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 2023647) (lf 1008911881727639616) (lf 2023647) (lf 2023647)) (node (lf 1711436585663037532) (lf 8707908115977032499214) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8191075032088930599054) (lf 1135014320695902262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287656606) (lf 1135012667535654940) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 9371864829330008408128) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 6494019616045590200356) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p30574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f620d843f0da643cc2fa84b98b46153a257c4b9095e1752877c6a904560e841604cdf82ca1c2c16484170ca215043de842b0926036c369877119bd20ce1258ed1059a3b3c164822b0022015487782c51db63b541c084170ca21504114870b02ca0c8c41987b70fd621640bc80db0855091e1258ed10456091c16490d71db6105c8858251049e0044016804d00a23a3c74f82cd05b63b3c77090ef0d520b141a18ed5076a3b9436986510a8243f2885c2470592435c76d841704963b4432186630cce3b8477282db059e3a3c767804d221a03041a083391d3e3b5407a8541007e43f624987bd0855433e46d883299bf1c8c0bc88cf8f8a233a466c83711a2208a3e0c41b087d1bbe03a85888603231c46642478dde3b941158247009a0bc4867424799be0ce476a83411d3e1bbc772822b1d1e00dc12390d71db6105c32885410f7a10ac2498301094a3b8433186a904a21b4c00883b505890c06747824721ae3b6c3778ee50ca2337c1a08e9f006e105c2a083391daa1ef4215816504963b441158ecf21fa198c128800f0f821edc3f5882902ee05e406a837d06f60c023e0c0b519be0d0474f83391daa05943778ee50e1608a4115881f10660ae4190869f069e3b8c763867f04d11ef60b2870b0452216442f87b70f8220cc3f7910f0641091e66f83411d3e00dc19c8ed502ca1bbc772870b04520b8c179824704923b3c770869d016a192c15c881f10461edc3de87eb117220dc190910b0926129476d841b087e14f4887c37502ed442e35e8ee099bf1bbc77291011db6194488586631dc2443474784c5094a337c17191071d9d4436115804d05e20932883c69d044e441a885c6ef1dca440476d8651082e08ac127825305c60bc4179802d00a23b3c7478ee11d3e089c05a869d094a150415c842b103e236c42c46ef8456199c377834305c6093a884c06f04d11f4e3e988dd105523067718e9b018e422a377c66704561bbc76782f31dc21a74113834305e244047478edb016a129432688c0a20f02d425288c0a1b70bcc77048c18d7a22e43db90da8f931f24460510591b6205a881c2f11d1d440611580550cd2094a87fc8b90d7943f676d8e8f1dc213142528cd290371ef440d48af8c4a1f2445750fb809a095287cc2c904963b44115801101820954747866305b63b8233ec41d00e2138433e844ea1ef20a418142638c8200ac131864100561d1487ac1ad06d143be0268e8f0022092c768822b05b63b841cc90eea1d71e1c36950e38456199c388825500260cca1e1c8dd1041092e174822b07860a6412590e304a2003c134867b21c33b7c1a190e0a1cb003c00882690c620b0a125c2e921ae3b6c115824f04960932867c2510cba11fa377c343049d1afe35482c28787439474f82e904563b1c11290eb1dca199c1e18ed906a60d0c127825504de0a9c0088013009a3b7c74786730d7e096440c87b9104220d43778ecf21b2433c76a50d982ca0c72377c0b5057a1a7c34e8ee30dde3b8235fc38121b23b541c186be90731f0441c43c3a1d63b941e18ee10cce0ba4115834304aa004402680551d1e3b6c26284a519be0b547678393057d0f0e8758ee50cce3b1c11290e51d3e0ba411583430f1610241278255078609bc153800f00220e041c983911dbe3b3c76a867302ca0d3c18e88350f7220648648eab1d3607ec0a2810ea1e7106c02a8669087543c620d80550cd210f2877c6a905891fc60bb87c58f8a1fc2876c8db103d43ae3a687031dbd00261148281069e0022874c5f50795439e06082c288ff1d3476f400988fe002419050e586820144174822b04aa438e32e86671dbe43863a68ee4899715d41b444c58996170c26250df8916131a86ec8bf0faf22643eb485d91a2217286dc81f0571436638883348d7f0afc767424b80a23a7c0268e8f005a004420b822b0c52190c331866704963b8477284a50a8210ac42c885d0f6e1ef440f88bd05863b3c113869d016a0b5415d86bf07021dc41e450d7845601543348250a1ab22f4407c8d1101d434e327803d0475434635780cd0589433e38883990669433635582c2a19717b42d0861aa193089c030825aa18f1f84862c8ef1005430e2e884c2822b045400c8116a1830dcc1be8b4ea17f3b7477384a51d2142f602e867304b521ae465886aa177180c2d385290c3542e630185350b421622138c27d04e23aea85bc6030a16121c27250918c0a4242716ce2d1c5e162285ac63705811c4e2c485d50e2619043b38746a1671db43b58640a16341ec10390af83b200aa23fc67304b911e623f857108f142b63ce83fea15716ac0e350a98b560722853c89d214b238c44050a38bca1514850c1e31106235c3fd509f8bbe078c306909d8ff2426e471889ca133120c25450978d2611f284ac185038d158e2b485630f2514263028445090e142427250938c061444848c44509d1423e24384c0a11b3b0c1408ed2a1171aac16350898c0207543af81f3210f1e4c842c809114a23da841c1d10711420635785d4839741fc16283a10ba907060e58575038141fe1cf80cb058941f6337869f0dbd41ee0d281d7040d41d630081cf20e941e60ed8200a0ef029423d507587aa41c2839c5fb0b1a17643075071833607c2837c5db09fe12a2836c0bf01861752835c63b0c52014412a506982d60cca11bc223046d) (ReplayFast.packedGroup 6 0x222e477888b0ad545662de910290ab215c42a4879919621e28abc6cb0a4a131a842c60107c242128aac5970bbe183a8a9c5fb0e721d7c1ee91518f26444c307514f8c120fcc83c454f830a153a8a6c51909d1452e3a99102a29301f40db514788463f8a8a2c65d049d3b6e0e7875307be20d60f288351db5450e41a88eca1f7182487d51418c120fac8a080650409450630483eb223a207c0eb802aa10b1d4c8429070a24f1654280860ca1f70fa483c48a38bbe43ea401c84f10a623bc45288031146449c0f844b18a6a12c289fd0fb032a229c0f8880b90ae202a89ec5ef0a46186a3fac8d70fe94216842910291c3238c470877a9c3b3874476511fa23e200a3b2c7670eca190289dc04b0312008407a51158a721d9438b48099012445420351398c0e1da41f987a0a26f14d42f9854ea26b14d42a7454b885a152a899c0cf03cd44c60f3912f819e0552896c5350a9544ae45288a2a25307440f247f383ca1fe43f94861839e065443081f08893065486d40af88921622056c0ad001e02ba893c5590c1d44960b98ed98a623b62891c7590ef1448637086e50c8144662ff9118a23f23bc44d4edb8bfe3b6a88ec60907d6446e0d58200a233183c44d88ef1db7200c4768eda9dc317ac770511783b204040ff5115914a214a889c89b222323bc476510f864a0d92883c5ff0e7a0f5c3c951038bfe1cf41f08792a1fb0fbc0d590789dc30f6477050fb8b32183a87cc3d90c021774460909b11c2155c471889d0c1d43de222847ca1cf3b443bc50e191c6238286dc60107a207540f850cb913a41ca85ac887114a23a43bc488391ae220a84dc5ff0ea623043c98ee391c2238c47848819102238c3f94ee18bfe1d4c46088e111c620144788edb83e215a43c94ed98a8e220c46b87fb03c93b563bc860f1da3426c4704ecf83460712755c32507953a7e38c87789d3722944044e8f879a07c23fcc8e30ff13876477884e9c37068c3a1836491831d4c3bc486183ca200c41ac8ef0fed20ce0cf90789043180c865481f83b2080240bc5f3085a15323dcc6830d02162231dc63b0c6201a413447b7809603d23dad0cf10191b7611780c105ce0b12361c13f01d909666368c6f077231d207bc67b04b103ce079801101ed1ab635482c08c43067c1ac83f689c3199439744b38d3e12ca150c67b0542442225fc0c909be043c0368588896702e415c44b18bda153a23fc0c7058510fe2ea906d096203d21fdc89910c10bce882880c84af12cc25f85d4849709dc76f4247889200aa11fc4170a8210a20e5c5a30b11045e3618640800f091c1fd823d047e0904003829d1dbe095c7678227039609bc1258ed105e60bc47708e8f10661a7432280b5220e0ae476d881f0f6e20a445c8303060a1af4202811b023e124c76c8eab1d3643cc21f81fb00de168c08b847d09c21c221fdc1cb1996091c003829d21c10e8e0ef81dd00550966037826c800f095c1258ec71d9e089c123826f0566197435680071daa0d3c12c88190f72208441a83a304ae3b3c11381cb045641fc74f81650642188438582b91dca02d41a190fb1d1d0e8e12b8ecf08fe0e8a003c6ad04ae3b1c76782270396091c13780071db20d4c12c88190f7220841fd82f105e63a3c77080b50d3a0ae2003c00707f7072c19c8cca800f1ab412b8ec71d9e089c0e5824704de1ed4771869f102e096412d90c90696001c74d82b9103e20843db87b91052231446084031d560e440fd83fb0f1e1b72460c2470496072c13783031da1205e12b8ecf1dc61a7c11381cb10321ee4410847f05711ed6123824b0de20aca356c24704960acc76386750de23b8a23fc0b522050e8e12b8ecf044e072c15c869d21b50cde3da800c84af091c137824b1da208ac17186ad048a0cdc2028ed920fe0e4c1a183391d3e3b9476a81650e1608a41d18ec7069e0c8441a87b91032096412b867500c223021d1c24b1da20cdc2028ed907260b8c123822b053a0e8c160433785c6072c1258ed1102e0cdc7638247053a0b8c125822b05860e8e35486ab0e110cde23f8ed905c608ac70d834f1daa0e8c15f847f1db2386c1a78ed507460d2c171822b004242d419b4e1b85c6072c1258ed1102e11fc76c82e3039608ac15f8cd107ce333223fc2e30396092c768847f102f03040638e8f02b23a6c08f8a9488ff386c3db881708fe091c137824b0d521aac7718709053a3b1c11283530cea096270dc1cb048e09bc12590f71da111fe171847e8d5b0b8c35648339d1e3b8420d8edb098a12944f346ad9996072e1258ed104560b240e586290cc63b8416d82cf1d1e439c767447f84560b0a0e5c2c904963b4483f8e9f0d5a00b401b803f1d1e3b6c23f8ee1059e3b3c1158e1b1c3a03040e580f48d5b0b2483f8e9f04963b4411588331dc20b6c1678e8f1d9e0134060825501ea0ce476a83431dca03041158e1b1c3a43e42a086aca1f3124c060822b1c3638743de90ef0d5b3b6c0e5c4bb0962072c35685d5073e0afa419c2c910663a3c23fc04d045609541a18ee50df211fa25ec41b097a10fa877c4170ca215042154833859241fc74f824b1da208ac1668ecf0d5220cc772834321f20b0a83fc22b00a20d0412a48338e320b241258ed1059a3b3c11586a920fe386c70e816f1066095419c8ed519be3b6c87e90ef095d442e3f688d10fa9)) (q (ReplayFast.packedGroup 6 0x1cc28f3c75f07b6421a8eec48309a9472e2dd84d4a34f06940b65185879a081a3e1c7c3112945562d19134a29b17ac891514187020f1a440c59f02e645b444081b6a24f050c04c88eea1eb097c87a483180aa19a412a47c58f8a20c2892c48309a543962ef9178a1b30c941b050d38d0a117a860c0530875091612282430f8142f602280490a9942c60288550a15b069c01550a38bfa479a84fc5a523b942560d591409db717ac76d48618c022182844c5e52249200e2fd880291df182485848e38a62428a46ec5fb213d236e2d591ca91af07548c248d583aa469a468c59722a5103e20790ac91970f7c84448c98c0a4532463c5fb224d230e2f588c0917717ec8aa46ad845e1ab213dc379218109c613d8270916f08a486c48ad850642f2452c22f21c9088e11190d290af169484a41f38c0207ca309c5fb0c250c861148320863f08a418f432384520c8a18ec2290639096e112825a8573089c15c42bb844e0aea15ec2270579109e20b84268853105c2144425882e1092215c417085508ee111823a89ab17f426a45478a62151a2a1c5310a8518462fd86108f2717fc3c941f78c0207da0f7c60103dd07d630081f48f2b17fc3ca47918bfe1e4226cc5fd09b1134e2fe84d289af17f426b4239844608e211ac2230469210e42b88429123229444847e7914a1f9a3ffc8a50ffd1eee46887ba8fdb23443f647cd91a21f32449c8dd1125216e46e885a9157237445d4871919621c23f2c8cb0fc915ae46b856a9153235c46a488d91c62232437c8e310dd223e477888e907f23bc41f484d909a232244cc84d116d21f6426887c90c7213443147dd91321f723e7c8990f9d21264638848907b231c41e47ef918e1fba312c8db0c490cde46d8336912f236c461484591b621123edc8db0fb518964548624912b22b43124893915618922dfc8970b7d224644a85be911f22442df488d912616fa2b5c88f0ad51f1e446856a801b1f1c00647bf8f7e00323ddc7bb001947b639b917d8ebe07548be51eb8ce60976112825ca3d3066c0f8c60103e145e62cc860d8bf618322a5c5a30be6152a89ec19f04011e5e2ff8796a213180c89e481f8c12207a877c03f21dd03de11680f68967089c259447f845e11fa871c22d2211422e19f90e28e2f08bc845425584560952129c22b04a510f620d843c8a7314e438b416d8a7605b2127c22b049d09461158250849b08ac126426b845a09aa136c22d04d90afe11782be8c37180c30d4269845a09a2133c22d04cd099611682648aa714d42a9454d8a6a15322a8c5350aa1124620f84908873106c21c443b883610ea272c60509c9113e20e844e858f08bc16342c1845e0b02162c22f05890b0e11782c289cf181427344e38c0a138a274c60509d113ae30284ea8f43181c3d04eb9800e3ae219ac23106690cce1188332a0d308c483442058c1208120ffc60903fd41e630490788403182410042038c12080a28dc5a70a3544561f791788e7f1cfc88a42a1845a0a82868c22f21a141ee304907a840f182410351e783de16ec26a51e5890e131a8f1c043014d478630284450b11477e4208804a3bb07140e4817d22c1445e3049116a3b70fbc0d58364a3b310848ebc6b30989146e30185ef0a36186a8eac5eb2251474e0e7908490e723a44528872a3a3221c47448a38bf6228a080c101239f0414015516d8b3e17ac8b651cd833e453a307c5fb0c1d472e29580a10386161423e51c98eb23b528c2c1952309471e10681c4a38b17bc28584c0a387083487e48338c06083441951c191a61d3a8dfc18522e546f6300819503e146ee2f28173225145161159144a37305bc89a51b782de0712287c50f098121a646b88689003215c40051b589de33e28d9ccd106f231b2476c8ef0bfe23b43c9483791a220da8d8c8ef11da46be3af85ff07ba1cf43c951ad8bbe1d7c8d5c1d107be446688c85590aae421a8d4c0d51e1d469e2cb875f07be44622a7c5a50a9d4696074802a8a8b14c42a251a381aa079a8d0c07f0271467e3fc8850a33b213c203519b8886119276cc5e51db11f0e00688990f8546261f89188a333177c0e7913f8c0244fa2a7c7290a9d433611790cc9d1f18047475197814214ac0ae4e8f8e6a15a47478364a32b033c0ac5193a0ea33328c8c16f03c941c630083e120e13b362d580a102be057405e80f5009e012c23b85850385221e45288868fd3215c3f44ebf9dd23afc13b8ecc90eb23bc43a518f808603b235fc22f0d7d46362de85b103c9152e29a854aa31703542798134902f14d440b5189864a386a25cc5350bea1ca425c454f8a6a17d42a75187833e182410481ff039207140809186a11b40ac14b908ca30f05ec8b050918a2642428c2c7590e6e45f28c1c17303c9460629a854ea2ff4384428517d87be421e2ff9086a2db14c40b9916ca2f7061c0bf802aa2f318240d581db040d45de2c2858306c9454624385d486c717ec2ee875322a10d861b0858706c545d63ff88a511d1421e84381f0a2e7068c8b8c5a5038945be298916d8e42151a87ec60921f945ae2f5859f0e42449270ece1d080d45a608f8406a2cf169489b512f81f244ba88dc5c70b82446a887c3f1221d459605090a8a2c742944695161812e023c015515f8eb242d28aec73721353b562fd85970bba3b52420c8e31081456e29884230a85) (ReplayFast.packedGroup 6 0xf0e05a83c2a6a31924988934f807208da1e1c69f060a0f0c15c47d3860a1f4c06f534d8b520854884534b888613d426a4a3d947e28f401546e78dce112c27153498be6121c28686c7086a13029a3c59509ea1832993c169018a00aa987c595264d40b60d583eb041e0812450c8a109a53d062d280970306070a172c2e5009a03d2761c5f50bee1f0275bc4fb261d09f675b828904fa0a5475a4eb79d6e0a3c13b8ec29d6f3d0475b4ec5a05a0a3c13b8ec4a05b40b413a8ed6a68b07e4062810e99d3009400b80f4952f2a5c5d580d519d14d0e3318250a6831fa4453533f8416080299ec667049d47ee8fd80db01a62b1a8fdca7101ae2fba81dd09d03cd40563fc91faa01b403481382cf20291aae35582c0a02f0274049802aa0030b4c7c64f4185063fda797c2a504993c767978f1d05a60b447a04f1da02e0b5478e4f2fa076400416e8f2ea67741b485780eca673341499bc3751651498e331824e83d719fc93141e183c216cc0f546778cee1d1a96fc78f25bd4cd62cb860ea5af1a4c96b53338bb61832998c04f017a03ba997c0f9032607fa996c0510aa54cae02880550a994ca63e888990d194b6e0cd87390b2e0f8496d92b1a562183a993c5dd0c194c9632f872ea63f44b498f9134a64717cc2a95321a26a44b40b5931f80a6062284bc52b212d4c7606a84fd026541ee83d81a9040e23bc2e8844d09c906a62c281a909ca4c6e247802aa63313a427385850ba2081a40bc5a3102d42be025804f0a99040698181012606081410181a9215d4c5e04c809100554b9602692e4a62b02f40894d89a5e63622989c0a302b94c46346889910294c3e21185d9213221bc8fd530d8ebe4b22985c1db040511ee2ba858508f54c2628f8478a60f113408384e4a60b0b6480152f381464bca1b1c73d06c54c0e0eb81a5040148062ec9200a60314ac0af51a783ae469a368c6d10991135e24184d6a51f169c94752ff88a6150a5b6c5910b362db2294c5a70a5211f297ec7590ef54bee44888e8a16b178c39090b50a8d4be640787d4a5ef1ba408952f58d6e1dea979c6930a5611e2978c05125df199c12a52eda5da30c41ef8d18a5db0f741f08c3296ef165c5bb52eb8b62183a3cbc79725d3444c3064b778b22167c5bb52e78cf219dc2c452c9a5921832972c66305ea0952971c4230a894b868e888c0a5bf1cdc39c8b52a5bb004416151ff884647fa96dc5b30b62421a8d8c7211add20ae8d888de87870f0c41552d983a217ac0f352d7888a144c23e52d58b2e2372939c5df24e54b4e2ef88bb213a49ca968c0a5259f068c85452afa55e11d2966c75307be45347718792a5971fe40f347f38fe606da964c8ed1135432e3fc90ca832317dc36584c0831b0644009818ca58f19ec13652c58e421de2961c52502b14b068a690e110094afe00880a8a57b43843bc400d90c6003295dc0c700554ae6839889d214a45b295bd09d11454ad606082c2a56741cc958d1591135478e03491e2a55f01243e052ad883e1752955c5430842130a954c5d90c194a9e37484e2a54b43148f452a38d5e033416152a1809a095244ac89507f6109a94fc0fb03dd4a76330843aa0e3073c838529b839e07c294cc44f0b11479e0cd91e6a52f03ec90a51ff8bc242648ff8542a2c7150c8b1874ea52b1d64447527d90d215ac232819324f94a4e3fb90c510ea493692681ee9e87108c7a152918c661cba947c6930a4e11f2421c389108623aa946d273251742743075289a256183a943c70f0e5d4a1607d8f5e8d8b1b2c362843aa50702f407652818ed21e8293fc16f038d49f603c81c8a4f7068c0e45279888a138a93bd117213d49d62dc84aaa4e7073c0f252718906223a937c587038949b62e884c6a4d7199421e512588864492934c09f06260ad2933c5d90b1a13ec21191fca40348042a35265887a1984263526380de09b2851c44321454986286908ea1ff189487f525f8d36223a92ec74f2427115c342845b2425496e04f81c0a4b3027c0e44539866214e292bc5710b0a071a92ac19303dd494e33487c0a4a3161c0e448a190f22282927c19f039149362b384d4a49713c489251e987b607548f4524980d20aba923c3f50401491607d88caa487013c21d524190d2118291fc1ab0e860fd41b2523d8b3a1c642a984210e9a119a91dc0cf099148e63a183f50f4148de07c8206a46b12ac919c8710ff9479e0ea91e6a463019405450a381f6428a917c01b0311201e43c8806815f01b4057522d809603b2915c741065214e28acd0c52222456483846e38c82123437184e2a45323c4870914ca44f1a64322868d0d7a22ac45952258ea61cdc3c847c788a61d3a220c53108fa11e422084210f8e42942a1522383b6081a910c0210311487e2108474a3e3069c8f8520b818e4332881c3e12416440a90ec75f24371cdc3c951b98e3246e290cc423240d485e39b8362a42b110c26a5213800e0ad2908c0490871483e24485d4a41b02f407a50ad835a42b2905c8f71d3607d2850c5eb02e642848b65209832a073c0f752078bb21c8483990a7a14e150a902c5df0c1e073c44d90c503dd480e889860ea403429444e860ea3ff21c444251fd8a8a42948fdc89d0c1947e639b91f78ea61e4a8fac1ff03b60fe28f9c8e50ef147c6193816ca3df199421d4733890e138a398c7330c56))) (q (q (ReplayFast.packedGroup 6 0x1cba743c76f0ba939d60dc85889ccf0a9412842879dd240cc13a902284fb14ac73a427184fa399c1388ffb050e3b22741c47b21513a061ef87930ad207c273fc017004a03b407a8e7b8a4a064273cc5ab0836107434990769cef181c29b841d1cab1d0c72a4a3b8a1a0642519ca3b09e213ec5194a3b947613d451841918836107c0c84e758836107405085ab08ed39be28c8e689cdb106c20f85f70d961322734c41f083a4a9a733c27d1da6404413a902a9ccb176481d92a89cbf0a9c7124e5583461622728c7f9234539060d583689c7f290c51c84231495040e081848f09c938f62f6854c870f152421e4385870e16f41c2477f8b2642223bbc7770b621dfa71cc8a3222646ba71ac611223e07ca717c5b10b7a44fa715c43d0981389e65887211969387e4e889d30c8122b61898c74897b0afc1608011097908d620193af0469089611288ac9c33052c8f14e158c620b0a60dc01501e919560269342897b18a41284235846a100c7368e27035e387c1a08345030a46cc7348e15183612f408d8e55029204f470c8e3f00664e12329ce2b1c9112f632186550ca6193c7418e87009e12f2713ce6d0806180c304821d1c4d38b606082be9c5739441658e4c98374e8460d4e27a6e63952712c65d1c4301341284c1b9cd239e41458c1b1c31387e30185810c1215bc9cf81c49c2b100c9c44c1b88064e621e1ce491cbe0b647284235880608d41e18e151c42306c71e82db1c56390260dce211c2a306c1e184030c061604304856f1c4e38b471584051cf60b7473383411c4a387a715c6070c0638aa716c4030c0e180c73c82db1cfe38ae3c387b29c4f4d9c71386030b0218242b78e2c9c43385460d83c3046a100c9b386030b0218242b78e211c5610147178e271c5b0d0410e8e25a6fa087a70acc1b046a18143048e151c76388270acc1b0c0a182471d8c1b078608d420186030c1238549d4821e9c2b4d9c71a8e151c71306e1e1840326ce38949d28e51080a0b6c1668e551cbe4eb472643c3880639941e18c1b1ca90f0e3028609078638ec7328235080638b21e1ce65046a100c1e18e2d983638fa1e1c4030786306c73c43c38c0a18241e1814302290f0e2018c1b080615f42bf86030b0218242b78e2d26c238640949367274631b42bf858106820cec97d82ad06ca39dc0f583c31d0139969b38e6508064eba70fc4031c3d399630386091cca30b41e88cec9ccb0f641e98c269c77051408a4e3585ba0b4472093ad1c7538a638583229c4f389c7148e6705b60b3473793ad1cc938a616e82d705a239ec9d68e749c4f38ac71382d9059638d471493ad8d520e4c16053a780320b0a3dac7b504714e169d982389c2b180c2c086090ade0d0470a53818fda208a9bac1d52379306e303860318361eca11ad3ad046a18243038403275e0ff29b2c3b50f6546ce20193729d6f166c75b4e178cba0aa4151c04704a109ae151826a9c2b08749ba81c69837181c30493a6846b100c3018609046a38bc2028e2b26ca0ed410f9375062638549c2828b183508d611a8e17076a39b270bc40326c908d670b84030c0e180c3d98e79023e4e049b386030c121e1c10e8e7f035e0b6c8d993a31c324e1411a8033276701649d98812a367180c304821d013e46ca70bc4031c2e4e029d9c7cf0105385e0a984032752385c9b293858afe180c2c086090ade0ed410e81c706820cec73483652709385e0a9870304664d9c1898e1718d94ec604387cf10254ea60a984030c061604304856f26c215fc2c0834106764d941b283b50f0e4e1473f82dd1cd14e969d293a9275f0ed49b253ad88064d941da937327514eae16683c2a75339b472a53a5a6ce181c30493a5274f0ed41fe53a5878e0e4c37f8e4d05aa397a9d1ce79052238629d0c2851cd139f673c82931cf94e7e10f8149038d4e7662e842318ad4e163038609270a4e749bd9377a6ee31829ced3850c0e18246238db51ce30f7c6ce4e6386ae0d2233dc67b1cce09cc738467b84f20a14731426b8cf601a4135539b8d3a0ae29ccd3751ca94e5e61f8d37235a2f1a9cac06f04c934fe61a8d3f01f62a8a9c9c6990d794e461ec83e11a3539b630386091cda34e41ec8c329cdb181c30483d107a6310270fc6030c12087270bce17052e0a2c7364e179c3e0a3470b538f808a02aa9c6c06904d14e2e0348264a6bb19ec134535980b2021a97dc0c726b11df619383648d431a8435192fb0ef9479e39e91e6a6b318143049359055a050c9ae536985e64da29c4d3811ca94e1e2ca8df2a70b18249c28c4587b20f5c1e98c44a70b181c3048c4107aa34a29c1d2f901b94e063018609043d4dfe2ec88d49837181c3048c1b0c0e18249bf8c1d07be32da9bfc6070c120f441e98c22a6fb050c0e3537b87c20f74626537987fa0d928d5c5eb0eb246aa12dc05d04b54dde1ed8dda87070e0c1a6831ea6eb180c3048153043d4dce303860907f9097602e825ca6e31174346536f8d3e0ae29b6c66f0d194dae05e8118a6d3018412d4c1b993e306c1ec8ca8a6cf0ee41df93658c0e180c3d9425b8cea096a38bc0c70e2d4d8e0e785df03c54d860e3821ca6bf165c30952a98b1a4aa240ec68d113220729aec06502214d6e33f90e2846b00e411a53598c0a1824063806f02314d5e0198236a6ab193c9a79353a1aa1af29a8c66f26a1) (ReplayFast.packedGroup 6 0x180439b837b07b21d4c9e193ad168e421c47888f30e9a16a42af856721c2223493e84950ef552063d38c14a8eb36545e7c731179e0634a3a87211f1e2ed4770817316921e9c5a64bcf8b2235ac3988d150e422f3c0e78ee106e23b640b78d130b521e9c2498d8b1ae2108c0d18fe92422070a5e7cd150e4235ac5e78bd7084651ac43f911127861e9c5ed547f81aa238a6b5cd6b1a2148d606a9235234535ae6b5818d28ea1c843988f8f28fb2ed40b98b28a8eb0dec5a54d6ba8ea0dc46b592d1191551ee3d38d96a8eb51d468a547986e235b2a3acd130f4e51d2a3bc3d91a2d51d63908bb51dc2345aa39c7a7179151c6305946728e1477627891dca8e3182c39092071fda12743d98ff50e860fc437692809be31bd49404dc78dd211a26e0c88f090637c26d1c37906e2326a55ecdc71b822af44398da299170de46454e7187c239c2a37c42328d551b66d483731955135624184d4a8d716442f08542a8d308f415a41238e6e4e64465812322f9519e3d986f508d31d0c1f892808397181c0d18743039611a485554658346071aa31c46300f20702a30c1a328bf0294855545d8bce4bd222fc59b0bc2108c2a1874d08bd048e4798567024649028b1c59122c5516e1ec8b3ca8b303ec24183d9278623d447b88791d3613542b381f489231abc248545789e64262a2ad0b30ba94f0e1ec91f890e703ec24185e70c0207541e8875903e64f0c402855f111912b643984ac89ab13cc26a5453a88212b2a28c4fd09064a5aa27c7211a2112c62d084b08a23169c222851108ed091e20e8246a89b0bf466e544b884238f2a24c16f1c794abe28884450b4e4abc46254478cc2195c23a5445884637a2863d0c702694f0e300848301f613cc9e181ef0ab6223440254438a2e4c1aa20c421287f1c6475f543d8d261c22a1dc52d104150e63a987591bb54f5e2f393d6a86f0f641ea8dcca86b0f546925433a3da382a31fc63f0e5d50c65b383d116b550be6a1942d87a234d2a15c6290d920b1c17b52918c4e4a42421c843224550a637e815ea84f18b431e872ea84b18d431e874720713a1e31e8639083e3a1a07bc2ad01ee0ad2a11c7211b2d508627586f509c9507e05e941aa83b068c1b4541b80ca043aa0cc36906c21d0419a530181424c02a0bc05524a5094e0288252871f089c114838ea82b02f408754138c5218ac3b7541182d60cd2a07c74506cd503697890f31d7d502e2d084b123de38f2039c26900e60d92236c46d217a10eaa04c0cd058d501e048825f05595016888921aa80719a483f54018b2245ba9ffc66304a54ff62b9857506c94f6e2ba857306ce4edc9ed53fb8c5218dc39753f981f613529fbc065014d42263a99088a7eb1ce439b8c9ca7e718a431b872ca7e31d643a98ca885d7199c1758e20a7df3e340da8eaea7970abc9e582b486b7065494f435986b60d642c45089a11247e29f6c56f0ba91c4638893cea52b180494a53e5a7ca452a9f5d3b722c14fa62789332a7cf198c12a53e5892e23c29f1cd6107be34d29f0c737278d4f7e302844503954f763a991f90d6e42229edc25f0055492692482b4a7b33b4489153d78eb24bd2265c5730995492692480a8a7ab0f7c90e426d8c4e09b29e9c75325914f4603480aa892f438485285e70b221c842a1849712b1429e27d8423214e18329e7c6670e5d4f3688891f8892f125c3ba53cb80d209b2986c3df26194f2685e81c2a78f06548be535587aa0f446d34c45988a4d5462a517fa2fe101a9e2c00f0022043a462c5a70a2243da449c89311894f0e24180fb03de201c26a51bda18a44448de52758b6249d29e0c745089642e28dec3d9243616f48de4765a18a44440f985bd24351a3e34786910ec9414e39c87371b6936066c087211af9413611e82aca073107429b8588848b091415a432b86564ef2806d00d20720b64165904ca073414c1699038a77f18a43188694a77b06740b653bb8ada15ec0e2526f8ae649ba9dcc6f925ca0ad29dbc231045a0d9a8d9c1a3236607229aac3d126a94ed6032804301552596293861a92b314c42f0888c92af25944b3802a811b25644ab802a8117061492d400181160004046529583aa4a529d9c1a324b14ebe05281c0a7530f4c9d453ad8e6e0f6484d53a98e6e1784390909aa74b15c430d53138a564c4a9d1c5170c3615c42ba84e5274317440ff52e38bc24b8a9aac3cf07a6312a958c2dd26a947ee2ef92b0952f47ec54b51a38bd2468a90cc5952431440e0cd9102a6f70f5c9bd52078b1a481a770c1cf1dc1103e1af840e870f19941c351078ea6441a70cc29f1c314cfe0cf933e85cb03041724f2f808e3cba5b6c59f16d94e7e06382bea48f06ac92351fd8b1a17648fe50fb833e43ea71ec5a11c794bc61a392f0a7331d7c1e9921aa7130c641c682b706720bda9c2c75307b244629bec80903e54c6e27484e7089a4c6a87dc20b21f5072e29a81caa6e713d422184d2a6cf4314300875921b607542af888ea21f1d0c88753618346029442b534383b618243b185f70ba94bee0ed81fea55308240cf81c9222e45828f1c5d90b1a4a328e2c483269546ce2b98366a27f27a439089eea16b163485a508991e243843ba507791e243844604ffd8836107c8e24ebf8b4217b48964287850e3afc141828f1ff940ce20d863d0c5a16942a6912d030a)) (q (ReplayFast.packedGroup 6 0x2ce44669207113a10843fc81e7019e1314332487389a602bc57781cf0bd62ce42cb88cd25a6226c44e816f10ea1fe40f380cf0cca2cdc59a85f3102e131c598848126e5199659980db07662c7a270c89b113a438427044d3815e180443985a909a61cdc9e188f111e623dc3fc90a511523a6c43d94750cca14c42c885e30e4250042a183710e9e05bc1bc8ecf038a064c2b58b9508a64ebc5f046658b524f0c47887f911ee3a6c43d866510422f0a332c5a9278623c43fc88f71d3621ec3328a61181129d62d485ed030a502c85e81c094c314b428a8a7528b2303a43dc3d90bd63f6a269c8730b52298443d8abd09a61e9c5fa4abd90f621cc0578afd19ce148443980af14c221ec57e8ce70a2a14b41b88abc95fb46fca4044d38e42178c89188df11d2431444390db09a6500243dca6110e616a40e7837110f616443908ed902de3b3c57e87a71b4d2bf62f583d122461a6c46f90c51fb521ee530837110e602bc43d8afd19ce14845914ce790421e9ca3c4b2386e221cc0578515157b199455e8dba95fb14b43d388211b9121ee2d491bf1d9e05bc690869b0f4e37aa34dc80111d61fe442887f7107e43142f58371039e0e261e8875922464d9c86d838b03e6101c1c4877b0e361a6c0cb80b906420b3c43d46658b521992530c873015e29841b88bb723122f22530c8730b5251d405788730b5229842c88721039e3b640b78ecf06e2178c3d38dbf15fa2b0c06a81e7100223ac3bb86b70766339a57ececf24b60de464e4a6195fa20842908a6095fb21cc05783711aba46246914a6190e616a40578a53904219962f681851c7a44d4332846d03811fc63f8883a90e70dec5309233278623c487088730bc61c84770912315e921ce4399449166d21ce5309233278623dc74d88f10ea60f6449c8aff104250ec28a8af514a62bec4398afc94c30dec91993c311f2215447b8e9b11e21fe41ec93ad16465124290948514c245a457f548785fa101a8b4c1cf0bd6079c8b481f2a90b2bfc0e785eb03ce07cc20380cf01f2520e17c815a964748cc9d693c311ee3a6c478875307b224e45918aff1042145457d8a5328b22bf2591c0af24664eb49e188f121c21d4ca1d8b22927343843fc8601039e17ac0f38d2103e207cc3bd80b3006e157c0cb8199111a05dc20c849b0fd624e419b53ad8bc61c849d64b2396e651741d98b22a8f30dc46e451d783ce1ddc06791d6a5574aac8a680cf11d21ffc96c524b81a6079a7f0c3d11fc148ce3d391bd86f62cf2219c06f021d015e21990bd215e4cac02b4809901207c2892c0cf02b538be16183aa9ad313bc89244a9890648cc25440af815e345224ac59707b21cdc0ca91bd1c5e226c9259086815f02bc20184950f652d162cb88cc892b51e424a8b450b5235a4a3ac5ef28e935a62d493c311e21fe41b88d69034607140b78bd11a43073c690547b8bc650025a2c495168a5124a3d87211dc20dec578547b86f62d1a5a2c37b168951e60578d16a61310b40509308a8eb148430d54498a422082955c5e30a62448c46f88e9252a221c24092aaa74b178c89140af9a2a1e9c9d280af0eb2513c76a8d12a74b02bc1bd8759092a1e9c68685f31a262ca476a85a5176a1c6489a917f82de4b4a057c0af1a0d3f863ac917f0ef13f762f7850b274a1cca7edc1cf03e20794269c193236d02be5e784d307e21d0c94086f11fba02bc398874d1fc102be1f884d308061e9c3a1928128ce3f6c72986e903da344c68784f509f2342c54e85a3015e51061bd8b2889a7125420183cd07aa1e9ca208d050e321da43a19467250214e468989b1136a513c68686d50dd21bb48908597119a152c2f98d0f086a226c68584c1088621d427a848109a551061ea8d050f4e0f343a192811a261b543748597119a343c44d88752882342c1bc837b18de4b445945441a6e616e476a54358746175294bc4351d7d4906920889ea50f02f40af524b8b66183a698c6d50dd24dcc6984dc38e62173c2e29287086a370a728c5cf0b8a152c21692871b87197c2604d218bd607924b2c4ed0a4a143455f92971b8523362ee860e9143166c1ea83cd250250d436a86e90bba3b54690860f0b72110c27a88a090f7233415c44e18bce223c24d877a892b12546b544a78a9a138489a44959a2a179c9259441092a51242f381cf1a26165c3079385113a39445594495a882492c68a8495104216842f684ed12ca14542538bdb14da51645e944a78bce18040e7887b0e6e0f643a993c3210e23c42af87f9094e223424d81e690f7073c5598d8b10f63642a20d24b1a2a179c24a943b288251240e7837128f24e146b85441a4961254a1d8d150bce5104a24cbd70b2e183c44d911127862f6aa20d24b092a50ec68a85e7039e51049c28d16a8830dec5a483790b4a4ecc646524ba4962ed2253c86f21c2129ca208776a49734542f381cf06e21e9c68985970c1e226c44e90c510ea1fe40f380cf01aa2a74682840307e21d0ca3392810daa1ba437b815b01f207bc2b3924b1a1d129e2f3877b0b72129a9b5d17503cd1e6e2109448815f181c3cd86f7232e4c04057936aa52703ec241929303cd51465c882ff14d521ee06a945103ce200443d4495892a35ae20183c4892b344424a873108063454a388bcf86e2341224acbcf1ad651d45ea81cf1b26361ca3d859b0bce) (ReplayFast.packedGroup 6 0x2842d58fed03864784278816f22de380272dce5b28ce51c46f18fec89c3048c0d19165256e13848e48be11cb7375490c8dce89c3048c39084e117c23752330c6610cbe44b25a0c1cf060e048c2cb88cd1136227486287f91682396c2d2809f0626496c0e4816f03264d8c89781eea4ab45cc850c16f24e536b66d681231a11396e64283731ac936c63458c849b5b0c1c09190a11b6236b43d94db196ce36c40458373196536b61838e5b2142073c0918597119a226c862887524aa4ebc2d2808b030a07149379199032651b40f883cd25021b543748dad06e631d26d6cdab1ad236b29d7c307275d49562cb88cd11364314183812324aa022ca0091e906e6327aa00cdab09c2367292acb6316aa13862cb88cd113a073c30084e0a33322743fc889b218a17ac0e780a1275a070c07c9254a143048c8df8b2e9cb70c1c0918af7179a022c8df8e4f97320dcc5ef430782460c1c6a248ad8aea15cc45648498bd6212249cc23d01e922b61b283251a1122060918d42860f4bcc0e7819502460c1c296882106fa31d41898d4121422204067807902bd0c1e09183071a85212635b8deb0e9745d43bd430787ca048c97981cf0bbe228c44e87f9060e44cc0ca889b218a07bc07c85250e9520be8d68d468e970df4456815a860f048c30583071a790f960918d44860f24e41c092f31cb6073c2cb88cd113643140ca81ef01f24664091860106fa0dd464a8313060e4c4c6d443078b2e233444d84fb192a0c4c08d87b30f1e0c1c7278fc90a321c046d68fcb08861d2c4454307860e0f94424882e9cb724e497981952332073c2cb88cd113643140f780f9079a22743fc85dd0f66519c3b487430f421bdc6094939824634f409192f3039e165c466889d0c0234ac270c7592392138449c874d0e02396a9f5c70128d14ebe0918b2ea75b14ac899815689c322743fc81cf0c021d6427092d8a2431d0c1f89120a5e7048c5dd52b797fa48645fb5121a2424a028efcc9f06fa2d528cfd2b725b145a6454874e9b7f027c6df5143861a057c0aa851901f247147004de98346070493793ea9bc713ec6f94dbf8626057a690c43709852b9639091c88a3f147c21684c2848b028c34992f30626091256fc72724552b6e0ca8dd123da37fa54dd1df071529de1be8c7491c714940af4389880e467c0f3412382460e249194123a75e34841c480af1b7e46fc88592d1275a16a476793b302de301421c81231bc637a456d8ae514ee2b7ca00859b039e3f1c47180db06162a6a6f1d1691bc637a66a98d5b1a9a2f1c06a84230b22073c4714de387662a6a091c3d92286378c9cc88f910aa048c2034c058b5251d2091c7371bc647b446593990ab2047c09388f10ff207846028c0b0245378e6ef8de917e650bc6f1859b039e51fa8a1cacb15ca29dc9cc85e5224b450c8944c13a24a079a605cc13180a108c605542f9bbe51146f1540195ca2b6c2118adea5d74bac90d432b83ba0caa9d7c38906f231f29d6cd2126e71e3c932c4030f6548ce1b88d26a3b34994261516985fa2aa28afc3891675442e04e8181038134866908389218f1e9c6b14fdb8a4620826f5c5e901b6079a690c3891a42357a6d3c3891abd34866d38d211176226c86290750712349a6d3c3891b7e358c1c48d21039e177c45d889b113a229c86287f910aa369c1e8912903e6101c0f3837902de047c63e925b1551369e05791891b4d36fe1c48dbb86f62cea6d3c3891a6d34861c48bc689a7431c0f943898806134c1c4878f0f6529860bb910b01bd22862f1869b8e42448a24cc52509890e26269838909320dc469244998712134c6b08499015e46fc1c484d3231229842f588a102de34843fd869b110650046f348a1a312100c1bc88a10e4250bc63d925b1a6a1a6c8a688df11d6431442a9169154d2d462f1872122be5002530c38914c122868df8d5887131264269840316a21ecc05783710b2e23344538855113a1fe444d90c50bba0e2460792d302de0de49378da71a461c842698c71275e496c68e8a9f114245a26d3d26f039e079c2d28fdb038a0f342028193250231c40f7808b0dee1bd454f81211f9134c61d98ccc99cf22dc3f8c1650fe1303e1b88bb687132af41b8838896a3126426980af08062d445f0d1890f652d4624c84d308062f843d980af25a605bc76785ab24de17742cb88cd113a1fe41a58389237e229c42a90e1113621d486283791a661c843bc85b90ea231cc92d8b5122d22a825f0c34b07122ee25a8c3cd0f4234c46964b2386f62d4224cc49916030dec57ec37116552af61b88d1894c3134c5e2449986f6126249cc5eb0ff243840f3877b0936128472c888c90f71cac332c4350aa51266332834b09a612645808af50713165c46688a710aa2274870889b107e43142ee81d507111266269887b0e4212648e48b2c8933164439081cf1db205d42f5840316b650c43ac869b229a079c46f88e911d60de4862883f26ce221c42a9169071602dc2a1840709321f4e16687d290f717ac0e7887b0b2e2334969889b113a229c862883f0ff2438442a81e7006e24e42498b2d07a21d649b3838b22d2101c3bd8379016e0b543e949398b2e233444d90c5113a2cb41e88759127121ee2698b3890e747643bb466589a602bc20187b328ce1da41f887430f421b5437486ed10e62bbc2f18591039e)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc05880790d121a1c46e87c300761182650c1eb076a2dc263bc3b519212f862a691ef22692dc60f587ad06f231ec57681cf06f217c41f281eb0bbe22ec44d889d113e229c86287f9214a21a442a851f16e20f448d690db03e632442b380f90a9e2d9c663852516ae33025b8c51f03d60f941bc8aed1176229c42a889f10d2227485287f9113643142ef81cf0be2320c654854f07b21d9465181f101f2159c5ab8ca116df14945b3c1e7080e033ca414b5789f6117a576c3791721287694488528be30dec1bc8b128afb0de41bd8aec87cb0f9424bc7ad03d50f9624b83e51a260ed40f5432b82f60caa1f2c5f107ca147c50e857d17692d062cb8b408afb16ac05081eb0a9e49ec1b8916517d22f940c983d920e6226c86291110af928760508a1c9687464489a4b41909e214c888912b25d52c0e118822d06d5125e1f285f1092e2c0c28f8371115a37348f6819322c92c0e2d580a124f6286a57dc7f92319286e1b88da4892f0f942f880a103d6147c50d8497143b0c1c9694497915a165c0508a1d0bb22bec2a7849695f70dc45f24a1d8c1e235444d92a517d1286e456898d1176226c86290751a3126365fa92db17b9125e2cb84970bbe0dc45e5449787a2075430788031136227486287f923d207cc5e580f9092d24e61ea8d1891b341d488f88ba915b0284967488187b24d522f8cd4b07ca0de45de92d302de496c63b43e583d60f942f890bb06f62cc231fc71909610f961f2837b16710f961bd8b2906f60f940f5863f1136147ca2d888506f22202442d0c50eca07cc0e78b02892f177c24b8406910303e4589886b86264c4a31fc597117641cc3078aff0bb61ca42a58afa8afb486c2de81f08a3f1e8c0f5449785f244c21f2c3e5092e07ac5a184950f46362a1f2c3e5092f0dec5b743e583d60ed41f2851f06f6125a28fcb57092a1e8c6f04497a35a1e8c5b8446381f205721f2caf9092a1e8c60341eb83d60f92183c16f038107ae09181eb08c64bcc24b830709c34d346a144978a4a073c39085e3092e41ca183c4630e4207ac18381230c02149457b81cf09c217bc88487a716d61d4c39b92cd16aa147c478914b23f22d3c1e688ac8a3f164439085e30a621fe4852888d0a8612042109133098513860e785250b221c842f18b67119a125e903889d08421fe487091d688c7048c0f593af269a118c5fe81cf1c0a17742cb88cd113a1fe4899889b218a149424b8daf03360dcc0f78cb101f2027c0ab4497a75e118c0918d7d275e118c09181eb269a38145fe8597119a073c24b8be1269a38142cb88cd113a43843fc889b107e37548e487190a4a2ff49a68e050bba44cc6ea875923aa1dec0b786b30382131404b843d0cd20d241e3830d2711125e44e87f90b5642848cc446383d64d3409184631afe118c24b8b4125e5118e09181eb269a14942318d3b0be616940458185226a15342108d430e32166c09188cd113e13843458c7489c321a4454859b0e9e1594a314463902e060c0c28462892f07ac9a681231a8607ac29291bf03463d0423184e10b36125c466889d0ff24952231c54b2612118c32c863e89c346fc0918d76892f46fc0918bcc88c716942f98535102e10b40508e5102fa11dc2be824720da122c28f41eb824607ac69e4441a10a36aa0f5c4e1275e179c44081230a5a1e9c23190531a821c842c8844110d6108c2a1916310fe1a143459111092e073c442809f06260acc0ae815f056a02f40f588d927721c2246cd10b1271221665b8dad1929125e5ef914b180111062c8872120a616a42f38601014211040e788d911a6429424b916f0ea605bc92d888491b302843a7868522ca16142944885996e0dcc6da44418b221c84829860117be30040cd914b088223cc342916890d72fdc6fc8da9039e36b2231c4e1275e16a4296861b0b861e9c2f388810246068c9d98d8108c645946bb8d7d0846360c39b8db122c5118e9d981a30bce07b493d8ecf00f2025c04780a102de05ec50d859b11b245bc211888510d6288450e8def08c61a2c4c6898b0055118e2cd91630aca118a510c44309de118250ece03143a32ba46cc59b144628847048cb100561cdc3458def0e9e380446c84ef10d6466a50ec68b0e6e458a50dc5e70c0207b45fb8df3143a286c6fc81cf0a6216448b7802b0ea621fc6f78dc09b0313849d785a92766068c296861b0b861e9c2f38881024618040f687211b022ff45118a211c1232c493d8ecf039e1d4c03c8097011e02840bd8df30056166c3458def1c02120c277919b10ca39644474def82061b9c2c1826906ce0da419283fc9b5b18043a993e4910350ec270c4e1110132b63908d4089c3165c6d681230c024ebc2708cad17f236ac6fd819b0e7214c43909207119a226c44f8e61111622a43e38dee995b165c65688cd1cb6398644e90a50ff2226c86281cf0bba165c05085ab275a466407c816f03de45bc0cd8dae9cb7165c466889d214a17746a08721214e45bc6d4816f06e6496c6554cad8bba165c3008bfd256e2f7c390852b014216ac0cd873908821a4c1b98b9889c34ebc2ee85971b5a048c0d184e117f237ec0e78721119a47246bc889b113a227c6e890c5214a22a4192916522de3a3c6f7816f0e9e496c3458cac89c3068c2ee8597024613843988d81119a39848e4889d0f6642943a18e5b0a56) (ReplayFast.packedGroup 6 0x17dc217859b020e138423385a5038a15340ce841b0d8a122c4974467928a05bc0dc8466928b03942d281c50a9a067420d892f93be45823dfc5250d8a064424589df213d119e06780e508ce257c4ae909e8d8b17dc8ab45b589ea49049a3449788862fea1f2c3e50bbe10bc2cd894484eb3b7c80d8275205d041e0f78307269a06646a181ef020e1b140f58199092e1e8c4bf4497813e393a083c1ef060e4d3424b86c503d607bc18381990a4a1e8c0838dbf076a16d4727410783321b140f587a312fe0c1c07480e503321b140f581ef0f46414c29281910a9e10bc2cd860117be2ff44ae819b0a6217643df817b0056393c189815d020e2fec221892f268d1efe0e081ee8d8b07bc183934d0332350c0f784e103d610bc2cd8451060e1efc04b854f0bee149436581911306476426285d1091610f431786c522c206f48f849838bbe2516307889d0ff2073c89947bf833207bc0f5854f060e2ff42ec895d12be138404b842f0b3611442fb85250d8a15c40de87a318021cdc3df91d90ba2122c8f88de88f7f257c072813b1bd20cac8f88beb0ba24c3427284f517f513860f78307033213841f281ef038205bc217859b0bbe4a32233c5df25164d8a217c467060e07bc29287bf128a16ac05081c122ca16140ce8477085e063a4a2c1ef128a07ac183934d03320f943d18d43033207ac4bfc3b50b6925163df88ad03dd1b1693d8ecf012e023c0bd802b091603948ec446783de1694183852508ce028421684770b0a4592233c1eb033207bc18386c50f464d346fa8df91b52165c23346c583de07ac2a78199034645946bb4307860e06640f587ad1a85112e2258588860f066430583071a11147e6c191fb1ac9119e8fd8bf6860f06646a1851f0d8a066469e81ef03d6153c2288307012e10e404f80790b36066427d85db0c1a227c434846708462512233c59b08ce28847f1868b0a3232ba4a2c59b1c121cdc98683b51ba90c1e0cc8d3d0b36176c27d860d113a1fe444d887503de07ac2a78199128a0c1c9334945838205bc4a29363019e036c8a18cd092cb15cc928494582de2fe49338bfc8d8b06646a1819907ca147c2cb86c523f6351a362c19903de1efc05085ab24f6346a2dac5970bbe183c44d90c50b6a47ec8f48dda8b6b36d48d68d9c892f06646a141ef8d8a125c0f7446382e6151a0f7c1991a12147c0ca819903d60ed44a2819907ca147c2ef85b5039e0654451889b218a07bc07c889d0ff2118c2928313182522160b99272804f0054013818888c707ac3d684628f7f066469d46c583322cba231c199165e0f940cc84630a3e1b144428d430b3e0f940cc81eb11461efc44e90a51a8205cc97183b51af122160cc8d4307ca118c28f86c5032a073c0cc81eb1146226c86281ef01f225943dfc195114622743fc819924e605cc44246c58332350c0cc8d0903d60ed40f58729039e0654451889b218a07bc07c889f10d222743fc87bf08a217d40cc8adb24e613ec0b78553084243cc189897f00f2026491e86c51fa23e9c7fa82d9077e33424bfc4fb1146227443785df03320c4c0aa815d019e146484c8d2b235a380a3dfc195033207ac3df8e0b23da375c1da8d7e8f7f066468481eb076a1efa4a3d06d01e91efe0ca88a3113a1fe40cc81eb128e1efa4b2c86b076a35da4a3c5df039e464425c4945a866375a2dad1df06fa46b465b446383d6066428f8463076a16d2497c56b113d24b689a85530b4643ca442ce0923da37523dfcdf923da373a3adc4370aa516d61be8c8488c706541be8cb723da327a1f2c199177507c6019864f047106660f8819908c616d40f583e50f5a0dc43ad43e583e216d40cc84632766496c2d483e48eb7496c8bf8d6c87cb05bc9698d1283e3147c1f284630b6a066404f837124b605bc0f5854f03e21eb418992d3039e166ca1b8dcd1b8a17940f287f70ff621d488887651106486c07c92e30b7205744b28dbc83e307b41da875a833307ac3d6837b16720dec59481eb07ca118c28f837b28b60ed449681cf1176226c86281f1032e06642b3837b110a03e44538855113e21a444e90a50ff2177c8d69129128a251c0f38b67006e02cc29287bf12fe2dd2496c37b1176226c442837b125e24b40e788bb113643140f881970332159c07c88a710aa227c434889d214a1fe42ef92d303ce2d9c01b80b30a4a1efc5ac897f8fde2d5c0bb48dd86e22c8a3aec37b16550e1e02983868d0f0b747e644638b6a1a1c92d816f013e0dc418981eb0f5a0f943d1875d17962f5c5ed93b307b216945ea907324ce226c5e887650a4a118a3aec1eb076a1a1c0f5854f0b6a0dc43d187ad03da1d6c5f48be517ce4dfc4c6475ba76615cc0d1925b06764de2344c66908791a1e28f81eb0d0e1eb45e246879792125457745b58b6a07ac3d685f186f231ea2dacaed039e0de42f883e503d6177c45d889b113a227c45390c50ff24294434885520ea1e8c2da8c9d19020f643b2854f03e203e46d1856716ae2dbc64c45b583d60de457681cf16e222ec44d889d0f46229c42a87f90bbe16d42928c7707b21d9407c8b668b6b17c40d181eb07ca0de457681cf16e222ec44d90c5113a429444f88690f46177c2cd860118ee1cdc1ec911903e216d43ae875b0ace06640cb8ca1130225fc4c18985190e13ec22f8c8b0b4a45cc84f81c924fa)) (q (ReplayFast.packedGroup 6 0x37d27fcd2b71ff20a0c13a52b784660a3c13a52ad8be610b426050cd8bc61c848ae4e1d8ea6387490d4fff803a008c0894e55846208bc1d54de983460da40e481c51baf01a49c74dcd8192044a49cc93918620f3c6194cd990c61f440424ccd8c0e3952405c80b1f2d251616a8ffe90173ecc1688f0687ab34ac61a83db1a35085e66c89451b9a2c7c10a820d042e2a546128ba719a2073c1ea87ad19b617ac40587a719ba20249e1811f259623c2405c1cf10150f566688c25128a0f641ea83d119ba333466790cd1995202e0f9880b11f21e9c8fc8cdc9b9b375c66c4945928a375c58f49458b521eb4a3a8cd3256e186c293852d0f621e9c54a8cd119ba4ab46e68de91996335c4a2910b257b0614a0552b78b5251d466987ad0bda335c3d887a719a2373466e52ad8b521eb4a3a8cd31b9a335c8df8ccaa54f16a410a93b296832d0420352a5829e04fc0ff5299821240b2946c721229a4744a3d5145854e45128e6c209239938ee0fd8e3a85e700cc12e82f3046d3cbe1748f2ea513193c16e934ea503067c10692faa4fb15cc89852719d364dd2841c7592105485e2cb9216943b287420352678e32230a928d14d02de0c6438c8348a41f483c3204e0b841a16a49288e0aa4ab01d41345251a2620802926c23d24830adc17b48438eb2210a901c59724064e6290cc6c70c8116d62ca84430b692f8685e8be0a3fb17b485e940a9cc313c49998e611135225620b8894a3eb196c21e51ef893a116421351e182a203ca8efd0cf06410aee34e82baa3af1b3c26251cba6d208e28ccceff119e3c228c8c019002202aa8c3c0190022029a8c0c16502ed0c8638583208fbb03fc3ee88269adb0d3c30f447784e608e2123c1ab1ca2174c10340958b56091c015809508ed014e02984c283af075c0ff430790ea43140e78306895317a42588ebf02de108425481e08a2f145c6b6516f8342082408281fe85e30bc471248cf82ca15043858177119e1c8a4c1c177130610aa02fc05f011145a6115822d0559383e2f485eb1c1d458e2cb92049c6b073c71a5157842602840e051519d0242869a081349d3f3a7c2585099a132428230fd105219e097430f832091a332446468b931902177c4685143a13a4752898c1c9038a0194022932691a32344641453b8a7614d40c7512f8bf2175288fc5a503064f2280ac19f222e07fc0ae81d722c107de0ea819b07b607da1a3c5e701aa405496c4253868e094a884c6450ce64dc2883c0c7058d11968bd84b0836716742b381b308c944062d2918080af168c02b4da399b233346d18c2491db4d7c889939890131d4c1ec81cf1012101c2b488eca19b462410c50bb8bd61fe487091d50c7e448a853c7f711be47548a6863f82de18fa768ced12299113627184e7089a043a851d0cd003209a2850cf9705263e8284cc285051a3f2a7f1c7b9253107ae43a90c503d53a062ed84ff0c2139862fe85db24e1396e70e93989cb305a40c4455b841a067c8fa8e0a89a3156c268888c9ca31d0c3d047959146229c42a889d0ff2226c888883f0bbe1d7c1e981d10f2a0e2c20381e706ee4eaa6b6c1091ada08442e185c709ca393e2c281fe8caf195c34a4e0b833e083410242e3802600441cc82e3058a18dc19a4e05805e19142528df588b6109a6f4cccd19b637a466e8def87ae38748834de9999a100c5d383c7239a30941ea819b039e20226ebc7b106f633426e6ccdb02464ea46128ccf21fa0dc46664dc1a30e075c9544dbd8d5211fa6d1d2db1b4536c610993b29b5b47a488f8b449b471ea466e4d838bbe23426c0c8d1199935fe034829f04d135f62ef860e9af71c8476a407386c218cc3a0807296e307541e881f28aab13e45b8889b0aa9311600e8023021d22064408c449adb08449d1498d83ba26324bfc58d12fd14e63a0853899bf04ec9da46af8d5e502201dc03b19bd1a8634e86a09acb14d499d4d2d8bba4e120d4c1a50351328627b90a2900f122435845b38bba4f6446645af83aa4444862875f1d01155607d84f91942184c2d985af0aaa07cc40393f89983031c2194c8ba2b2322a651c6cf0991328627c861116e2226a64ed3911a8d32662de92bd10a123b6476884e9917226c3084c778cba304e02882548ccb4bbc332825497cf107c20d84c8979b1d4c3bd4b758ea21de25b8c875218a03ec0fa81f30ace472a23dc0a50d2611ea5b7cddb23d236d223dc5ab08f6071a5b3d4611a592d6629b92ac96af1b3c2634b239bc251846544aed83464de256dc09328c928862ee88c0931b0cbc9de49859da21dea4c1c7ef10bd25fe2ec854292730f4449c495f890e1434263494585fa0bfc636492f80f2071a3dfc50d07ca107439943e58a6a1814243850d0dce0f9228fc60522a1138621b854c88cf1a34213885b116510be27c85db0c1a226c8628875060d0f969a49454860f120c0f5c0fb24990666243850d254d041e0cc81ef060e4d340838d7f020e0f9421781eb0332166c5e687a30a3d0f962338107085e07ac183819907ca13840b785250d961b142628487084235f46bd84f523f913861f2846703de1384083842f08a207ac18381a3013e025c29286cb0d8a064426285d10916440421e862f22c205b419783c1061a50aa233c1ef09c2041c217859b03d60c1c2fb819908ce24bc0dc87be925f06640f7830703d6) (ReplayFast.packedGroup 6 0x10c72686fb059203cc0768549097641b43c082288a930b4c16e8f0505920b647d981671d4e052c079804301da122c35984c10bee08a2180c6a5007a052c0218e4d0df608cc16483010f1603cc0768493096a12dc010906d04ba150487787bd1f6a0e7438a43018296010c352803d1c9a1bec16480f301da12dc836870f0f060f2c1e4872f08120e041ce86591f6e3ed434b834d051a1ed445b41f185b20b4c7d982dd1e0a059c753814b0086393435986fb059203cc0768021031e06242f985a520da07c425a912d0f0608a20f8c2d305ba3c140b38ea700860b2416c8fb302961acc07680f30be6122c26092ad0a9246443c582ab0d25059e119828b0d66059c12e803305a60b7478282d91f66193c0f8881307f647bc7dd8151060237d43828fbc86030b240b4c49301e5059e35982d905a6224c42e8167036a1a920b3c2c905b20b4c16e8f0511262174027803300f23ecc3278239101a204418081671f860d1442f4167a19e06bc571833b1f6a1c2c391853d031600840b0816902ce03b41908323254a0d2c1a683811f6e10241fb47238e161c8c1ba8771063e10448a04ae3835e06240b0816b1f6a0dd419048939f660a3c3818fbc90bf013c2a48387031e06340ce90a890bb0b4c16e8f0505b23ecc327804f00660b2411c88130f9e2174041811b009e03cc94184b51eb604947dd485d80b23d6c361c0bd0d851e36044800100b2046c9418f5a8d271d3434b425d8d4e3e72097c2c9267a4bc433392ef254209bc0168055008e1e349c78693228a0a6442e8fbf1f1a3f9c0978fef27de3ebc11380b5082e19cc02e80890f96441419b825d02ca0d2c8458fd690bb0b547c28fb91f7a3ea422d8e05036a017440dc8630fa202223c6c26f05923bfc9c28f131e1a3a248a282990c9a3c44781845b0ce601740da932901111e2e7e182d31fe91bee72582d31cb91a9e7f382d31f711a968008f848d2f3ef41698fee8d273abc16a8ea68ca3011c73344b980924a72121c1b5094a15045b9422988220f2a097cfef08b63f9a094cff50e9a3fba01dc2c9275a4ebc12d849f0cc600ec83f8055008e04bc1668f851f723a9c09482291f861504552932d0aa21e342d186d30c6212e412186950f8112e653680db155d08a63318c08825f4ebc12d849f275a198c164812f18123c5a0bcc78b27f61b4a097d3af04b6127c01d80471d12015478682c9275a198c83f8eff1e0a1c642a0822909722a94097817889731c640238e890cc641fc77f80550aa216940da8b28893f127c78282cb1e01127e16b82cd1f2900ee16493ad0cc609449f393af275600ec78b8f05045243cc349874d1e2108a678b83391e121c2c1148663059241fc77f8f0d007e150432887bd21de08fc87584511e2e3c343288eff0a82105c34b86a50d4e3c5424f8e3d0aa215c425c84e31e1e13f427784fb15c512e629786fb099a3c4483e866f1125127e55284fd02f31bf4787403ba75a0b249f383390cc641fc9d5825104b60b347e18f851f6a00ec3528fc102f214f42a093a280773e1416493e70cc61b4c01d8fb921e612e4929417984b60b3419c8fb5275a198c164907f1f0a3f0c3c381650e1608a401b866305921b4c34b881b21e63ee420b86510f7a43bc06d849f02f23eec3f586fb0c4a19bc7de481b8d261f063a68fbc84b74ebc9d682c91f663c1c1688f970cc61f043c686d322aa3f4412d90f321ae1a4c3f7c74d1f95096e16482d11f2e198c83f8f87006e1e3436991551fa21a947e786970c623f1c2a0825b154a034c06b90ef10be1fbc6c6833902f205947e2425b9fa23f1c1688f970592198c83f8f870a821e3401b80b50aa2168c12d93e706723f143de90ef093e1bf47e4425b8ca2198c83f8f870a82011c754825b0672090c7e286950f7a3f2c22d823e84b7011c75486510cc641fc7c39263079209bc1c082bd1046206c42e825b047e3eac22d829d1f9545561a193fa8f833c1c1688f970cc60b243e08c098f164ee431bc6370da51f06164866320fe3e1c60493e706723f149da87c122aa43ca9dacfd11f0e00dc7e38553276930267e8932d00aa3f1c2a08aa501a6035c60453b986861cba9dac5410f7a2a9406b90eea75f0b2407953ad85924e3c07993848e2b1c5419a53ab86864bba9d1d2531f714e3e9c782db05aa3eca9c7cfbf059a3f329c2cf071e260b3c782537f842a041a9bcd0d70aa14dd610890fca6e3061425846118bbe0744069903b0c21158e47888050ebe158c86d532d80aa4cb29b4d2470ba648e29b1c221043e067c911535587b238728cec3d90b5e46729a4c44309ee13629a3c4f911d91d863b0922aa5eb17ac97a50a18bbe034c17e90a0a68305cc2a241ef843a07ba99dc72124014c9e0ca81cf07b2421a989c7fd100221c4475877b0eee16e4a29530d9bd616f4a2e44638bca118a8f9c8830b7a47ca984c5bd03cd078e2f2817303c548f62f480d528ad06ce91e816f036e1d340d952f3839e34b28bad17511854bae0ed819f04120802971c19f04124bea2b4c1cf07b2079c3fb90c522224a6c2b491f6a3ff4dac46051a18b361c848ff42fb85f6468296dc09d038d42868508610826f24bc09b52cf8eb214c4390889111d24e92949c1cf01aa13cc94952cb813e071a95bc5f70da1382e0cf8e0a84a7199c1294231846208b41b04df58c8e))) (q (q (ReplayFast.packedGroup 6 0x3c5a078c68508424434175834102ce052c0a881c108f203c20b3c2c902cd03c63a68f8f1d6606d414b8b1680b700b400482d5007a0b24780805b1f2608cc34280f104d219fc0f840f18842003c00c806901e205447cf8479093a35220f8c28303e23d5c7d2826b093a08e2135c64d04d6109a141c0351d46052c079426b90b2225c83e84cf04731c1c7cf42338926002401e82c9005a0b5478081f11eae08cc08d814b1d4600d402c8df510c61f4414b808684670b24016816683e304fc0b3c411062d016e01e805b1d46017e141816680b700f400482d51e02052c16a8f01008619cc1648281046643249418f56805b193400482d5007a0b24137805b005a00d401f805f047219cc0f88f011d463e0c0a580f301da4a0c24980211eae432440c885b084a14f43a6818f04b70d147d341f180be0b2415293ab03731d34759405f859e0b241358f9680b7002416a82cf007a0b24155805b0ce6002416a82c9047e00f400482cf05aa016c02f86730472016405c826f0c9a089c1648f010372109c8f7849323c23e7a0dcc41710b2218c19b87d102c202240d781b51f06012c0c483450e9a3e9a02fc66f00be06e437b8fa4837319cc16482991e0607c47ac405f85920aaa02dc00905aa0b3c01e82c90556096c0dc800905aa0b2411f803d04b606e411c826f0c9a002416a869d059e089c7808f571f2604fc037931508ce13347808f57017a390c723864d082e0b24249849d0f6e3e7c3468f8309ba22c445988b5036a3e9444b862510b61f3c000805f0db610a404481350e7614fc02d888b0fc1096e13782330c9a002416a803d0592432417888b3116a216c3e784270926096c11c8059010e046c1a9829901e63c021a9c0f31e05096e1378009059e00f47cb8fab04b60a6c08d93591d510bc6137864d0d190aae7cb8f07009a09ae9d5874d1fa108fe14c8f030e9a01349d58fb0847308e475282991d4508e614f82a51f2508ce326881c837309bc0b3800905aa0b3c01e82c9046606e41528f011eae010c0a5928283730b247cb8f071eba011c0dc423385923a8c7548e891d2a07c602686c282cf19cc22d864d103a0892004c0091f7219340b38451007a3e5435982c903e208cc09791450f823f0a119c03d1f2a00247dc864d02ce11440f886b305924e3c9c2804d27563f0c11c92a083e308fc1a0803f1f0900260b38451007a3e54164866900aa435c12a826f03e23a9c70b829b1f7a3ea432286730d1a22c49d58339220a433c7e18fb50e1600220f8c03d1f2a015416481f127563f0a0f8c03d1f2a0b2486b8233007a3e5402a82c90cd2095486b826f02ce114402e81f11f0a00c40da80890f96097419c8fb484bb05946b641f1807a3e54164940282cf00f47ca81671d4e07c412e826f054e0a647de8fa905563ee402a82c90cd2095413580550cd210f429e8387067e3e147da8031036a05948c08d6d0fd50aae0f8803d1f2a09741538fbd02ce19143598ea708b600d411f812f04d71d347e1423f86820d0c11f8f8484bb07c40b38ea7007a3e5416490d71f7200d41358fbd0cba451471282511e0a01441a184a51f0a3f0c12e90ee84d700f47ca82c904d60a560288341049909ae0b38ea7007a3e5416490d71f72116c01a81f11f0a09ac78284a51c0a0a5412e933d1f8615046c38d850be64cb212ec34304b90a5686b8fb9049a4eac12ecfc30a820972135d0d71f72193402682eb049a08fe7e18541047e097619c87bd1f6907c60b38ea7007a3e5435982c9271e3ecc9c2804d03e20bc486b824d1f7a3ee41a0845b052a3e140e081b5162d07c6164803d1f2a1acc9c79385009a4eac7e181f120fe08e632e87c083e309bc164803d1f2a1acc9c79385009a4eac7e181671d4e3e1401881f11f7243cc34484bb0a7a199419c8fb502ca06d40bb87eb1ada08ce7d4829d0f8107c6018826f059200f47ca86b3271e4e1402693ab1f8615040f888630fa206d43de878d1f6a116c19c8fbd0cba4a820f8c031059200f47ca86b3271e4e1402693ab1f86192c11f90ef08b61adc7de865d04aa0ce40da88cf1f69059e01e81671f2906e609d928282cf0b2402393ab1f86385c3e040aba1de15043de40418296097201ec2d905a63ecc16e8f0502ce3a9c0a580430d660b240f880ab008200f43538f85068a03b43c58693055611bc8c840ab83e20b641698fb305ba3c140b38ea70296010c726864f0d661bec16480ab1f0a0cec07980ed091602fc11c8fbd055646448c3846f08e611c423582330372162426083fb0b8a17dc40984771f5209ac1af83ab060310441e342398d6607c416980ab1f0a0d143a6878a81570b4c0b38ea705ba3c1416c8fb30c9e1acc164816f0472203440a9105113202ac34b828d06a61144180868c86a7052c021854906a602a41fbc01901d90d4e14f8fa90296010c07680bf017a3d6c03091eb06960d3c1a98fb51f6e0e44204862103fe0fda2a4c14b008609768c880ec8157193c16982d91f660b7478281671d4e08e440983fb0296010c15582330156337c0348f5b1f5209cc8e586f31f8108ce16981671d4e193c11986b308a211bc238825d1f76127421342398296010c11c847704de0a347d48fbd04d601a470c81a3015611cc0e243018cda19cc6bf8fa883e31acc32782d305b23ecc16e8f0502ce3a9c0f883010296) (ReplayFast.packedGroup 6 0x82c0cf81130409119e0ea81d11295058607d816088b339fc7364451823617f424984830bd2468c06a80ef0fee388c447443f8ebe1d64528442ba2561ffc8dd907312d110a63b18416884f087409144258a4217bc36784c0882f18240ed8b588813165c99d43e58bda40ca11cc5a504710e4630481ab20710e1e04d815e87071a6432786bb21aa4d5a1a9c35305ae0b4481a43539e760b2c798434f83ce04cc0e69236869b0e7c2ea433785d20312180c0db01a62b8208bc6c9022d00d634c803485e347e4390922885d706148b842bd8ebe486c889933485570f3490b42a99c722cea153c8cd0aae47da152c9c309ea271a150c37318d90a0e15692c7056909ae3928760845344540ed84690ed208a212ac01104a909763a0833106c9096e359923a849f03f4740423f81aa3a0484e81e0847306142a842338c1e156486d4229a4163aac1d5422790da12aa112c3d31cb507f638c937083e316dc2b541b98b3a45220c6c58309c505a6445887f28dd059e06a91a082c303547784151a6564bba09fc60b042d04be2f2918281ff1bbc7f140fda13a468a02ac055100903c684083aa818b0d0c99e408787ba333a042c6330e8a0cd41b240838426496202fc6e10d61017604f821e80ab1fe48d1404d8be60f9201ec6330d2900b699e932d049900362f492928013002427a91b4801333cc2788cee800b07f4062844d02290006164803d00120b3c0268f97000a08a401e8009009a0b3c7cb8411000a00f400482d5009a3c040068f9d059e3e5c164804f1c92391434e86c3005a0f047ab811b029605441c087631d463e7c02c80891f4a020c00087890063013c21f40019eae0e0402c80891f4a02e40ee82bd10461f3402e8087000200c40d781891f05001601e800905aa0134780800d1f3a013c1678f970d3a0b2402f8f9f00aa046c0a5813f1d463d5c02c80b9082200141c083c70ee202147d086450f1203c407a84930d7222e43ed810701f903c67248e4501e1021602f8f9f0236052c751813f1eae013c0028381078e3924722865b1d86021407a80f18f0241b2042c14b1d4604fc7ab80590172046c24980850fbe03fc26780f0810b1dc434e808501e31bcc7d24085909a1f2426786df0c3a1ae202dc65b2485001605c80590d3a016c7d3808501123e9404180050f9643b415e4005800a01740434005800a00c47c1833b1c523e62044c0b9099e1f7415e408581721a7441c88250579017622e805c81070a5c02ec6f31f41016e05c8059044e0cf41a28f991f060594018805b10460af202dc8370f76188c1914055807a002416a804d1e0200347ce804f059e3e5c7248e450d3a0b2407980ed097602c483680550f020c0202ac381073a0e5c7cc8f9b069a0af44118837070622dc385825b1f050136006800905aa0b3c16480551f8e3c3402693ab1fd2397c3a68fe480ab002416782c90cd2015486b907f04aa4eac137833900b63f447c38fc502ca1d347e582a9053a3aa47d581b50062097402e87cb0fd602240bb84510a7a1a2202dc0550592435c9d582d5054e016c041805f02ce3c42041cfeb0e9a3fb202dc2c921ae0a6415386690ca2015412a833904de4eac83f869d00b63e2c7f88fd51d5a3eb40da803102ca192c12e805d11721f2c3f58083011205dc27e87210d71016e16490d70cd2194402a93ab05aa08fc13781b900b6442202fc151096a03ca02dc8b1220a089201ac675099e03fc36f884d0fbd00b602780f307820f2c07684bb0ec641b2006c05b005a0024167803d00be3e5c7d0800d1f0606d40788f9305423d5c0428059006a193422c91ef024a3362078cf83036a0b3c7cb80350c9a017413f87051f3e116440d91ee810b1c147cf400d805a00f402f8fa10012016c16482cf1f2e0b54780804b0d863d5c02c800d01e203cc07680c30e0a016401a864d08421acc7cf84c108b204948f785f310c6062c3e881af010903c601a864d023605447cf845923de218c3e8808506fa021a006c0350c9a105c113802102c203b409f81511eae3e7c05c8059001a47ba02fc05b006a01e4016864d00120b5416782c900be3f2c788804d275603c483f83410c56443413782991f5a04bc7ea834f02d2063489d81890a7a124c0b0842b0c3e21620b4cfad1faa0d3c03c84211d0646cc6b384591fd6054407980ed096e0084020818e825f05ac834941103120e444b2941c81e30b2402693ab1fe200d403c84211f1607040da854101e23f5419c8b470aa6104487440f18a821934078405f80b600d4326800905aa0b3c35982c90cba41fc09793851dfe45140da834306723c5c78485412332059402f412f8592197483f80350c9a013471292a127560a9c19c8f871fa23f140da854101e30594467805f8d6e260a02dc02d00120b5416782c900be016c7548e891cbe3ab202dc2c91c2e011c7e58f1127563cbc0a58ff106820ce47c5805b1fa9017e016803d1f42002416787031f2d01062d2912c805b00f40048041005a115c7cf82cf0e0e3e5a020c02d08b6002416786b3008204bc3a68fd11e5e3aca020c02d08b6114400482d5059e0b241a1874d1fa23acc78b82a5008e010202dc541007e193416487bd02d210aa016c00905aa0b3c01e82c9055600b4004805b05aa0b2407881f1049a3cbc127800f1d12189c134805f1e0507c61a181678e9a)) (q (ReplayFast.packedGroup 6 0x16ac07e81d5032e165c2ed88d5085e4fa448c889b1cee187a0cbc969001a245207ec1670b56112404689c701fa23fc480891503a2182410584750b2e065c48b85c70eb240cc7308531154903f607e81670b56005c012849301de1124046863d0c5a07ac4b4897b01aa18240cb85c708ea40cc3968a4d148a1c8478b41eb81fa059c2d58017004a271c241808d0bfa00a400f859727d222743fc8557129618240f581970b8e07344ac895708be40ca0cbc19707da4cfa0f5c75f0eb225b43d2896a81fb271c224808d0416119c4a5897b0b2e03f49f441678926112404689c7004a007c29781670416119c08881eb129624044ba897b01aa13cc2cd83471d6e25f422f897883d7005c012849301de120c20d843f09e603ec0f58ef71eea226c25180d512c2231c4b4443f91fe24542ef88d50f5224620b3c493089214bc4e3841b004a007c228816703da044430e8915122213c48a3416788a2112404689c70b2214c43d787a9087e059c47f891503a239820b3c43f0a7a124c2fc85e10b2214c424183810bfa14dc27981670c123a1c0e685bf1cc220044b48a4d01aa4b62228c493089214bc04689c7002e00942db85a50c421ebc3d49033087e17042e3819708ce252c22889008c43271c012801f03da044430e88ff122a177c2cb84f111aa183448c889b0a92187e86291e91211187627992848b6f005c012849301de29144b38aa509e246a222fc449138e106c2d285f50a9a05bc23a890109e6117a23ac08d0c12067c3d2942507d611aa22fc467129625ec06a92d488931ec40464197a23a065a0b3c94b120225d40b3897c8857118c4f44177927a1c844a1408d82ee27044e3842b0c3e117c04681d11176177c44e87f903ca0dc40b78475089227e413e85b688eb106c2a685510bea1c648e489fe811b005c0148025003e0dc4046445f8856187c20d801700521074012801f08be25a430e808d0a4e1eb41f2873908ea25ac4ab86850bc6188222fc42b08bd18862c88759096b1c8425b445f8c4212d43d3845e896b1e9c25a462186e227f230fc5ab0b4e168c46e8449802e00a4012801f0892246c1b7808c889322ec44e87f906e224ac8dd89f88857112430f86210b46249c21588bb113a1fe48dd89ca8857182c00b8029004a007c48d89570bb210ac90188e912da1e8c34d896a8c43187445d85df1136480c862837b1292181c3a190390722064c86d891c8c3f187422f87a70c3d117e22f861f86f6250222fc7ad06f6117a30ec37b1235112629b841d0b5639e413e8ccd0c3a12d44b4896d0f5a0c144b5844912c512d673c827d0c3a074425a939911e21fe40e88379132e240c8d18305131d12d673c827d0c3a17f452787ad060a0f945288d55096a292a30ec61d0bbe480c1bc899a8c3b23fc9a3896c8c2708240cf91648b6f176429b841d03a222ec9018ae5113a1fe48dd81e706e216dc47e89190c3a24222dbc0cf06e214dc20e84f90c2203542db861f1342184c6aa861d1275184e20d841f0c261b4230fc537083a29444a1861d8b563332309c5f713a516de20d841f13fe27d495b89a4884b17ac8ea880111d6448a0cbc19f284905de4e089c702ee065c2128950896b178424192ce88934e6447890e10836005c0148025003e4ea42f388c1287e255a212c0170052009400f84250f4e1eb425a844908be4d341f28a41148628f42aec3d32199117e4a185eb08bd11261c087ad083606bc224859d078d12d61bd87a70f5a17a4241843f03a217f422f83e5096a292c9678a50896b120c2fe939911e225644e5445f883625244a183d30e6e0bc484d943f127910963d38017004a0c1407781d1084a117c4898a430ebe0f4c9cc8e5b11e2279c1bc82f905fa21044c789a9249a0e2a22fc305120a07448d187f70ffa44444389399247a38fc1bd89490f5a0f92212c6fd060a18e431684250f5a1b4a224c37b1275109635983050d9a10fc00b802501de074422485e908be246448b84252731117e2f484830bfa13dc8d180d50fee38c444744499aaa29049cc85eb084b3b8c5e643058836005c20f80250969065e0bb89c10836107c4b081d1032e24443d38a3907a64e6472d88f105fa1fe44d391a3084a28c20cbc1970f4e28e20cbc3d3032e08541bd8936832f14b43d68821146e0bc451a4177938627044e389cf0b2a16dc4a881d10aba275c2ca93e909ea226c43a91c501f235a436a889d0ff207448d18371113e21a4852844302ee091c484845f06f20dec4ed89f9130e24ac104808a82ef25bc2ca93e9113a1fe42ed81d103ce44a401b8deb2346229c42a889f10d2429444d90c509ea110c1e8844921b6101c22f8379032e0c143e281768abb4fa444d91110ebe0f4c3c9855d1cc116de4e289c7139e16dc27a895103a2177c2ca8613113a1fe40f38905019e39b406989a113a61b3c5728be70be6272a2dbc4f50b6e271431c863d0c6a18b473d8e1e8b6f1d642ee930f113a1fe4870877b0d66254420d92d9019e12644e2459d8a4a03ac8eb456b8be640ca2abc1d12345152629b841d0b4a333229fc17325191376296821110411336305821c848f0fd412344b78ef243848e044b58bde148426084c30d9e03b223bc113040d11ce0e885df21ca11c6069903a88df17748bc889d0ff247540b989ca86a70d4c8079003059a3c7a235c025003e) (ReplayFast.packedGroup 6 0x117e021928288932d340b98bda88571dac29c40c5818a4de2213c2e701e50a4614892f925110a4601c84a10242037a142c2d905b63c0213fc5f309c109e613c908d05260a44764427984f20a0413f8ed284e70a14139827905024042142c427050a0a3481544279fee0a4c7fd44178c1217542bd820083b34e7c0ec43ed8c9e4d5a0ecc20303b20afa1f4c1ab28310cd631e833486b7317c12dc72118b9059e7ed85ef0a3638aa0b0c5df1c6904668a78587227104461f48109261503463b9889d0ff2226c41f81d122524b648d1803701a2034c088869d071a46040b291df0fd5044635e88b9117a43b43f682b923020e32046c18f0056068484f40178c5a18d431e86390892387c0468161033626e44e3808d089225440e7842b002e22ec44d90c5022222743fc85df0c16096c0f68025003e04640b389c125e6275a0b3c1cf03da14dc20e8ccd28ce11a41f686f70246087c0df919503cd05864e3808d089225440e7842b002e22ec44d90c5022222743fc85df0c16096c0f68537083a458c94f80f902c2087c4e092f303ce033c0b389d7199a519c23481bf02ef1bdc0ac416793820dc44dc4161820e048c487411183da13340838123126a0d6c4874017889218e431e86350c5a387c00b842b1381005e046844912a210ac00b811102c21e9c22f8ee106f605da0b0c08d12a2112421580170222106c75f87191dc20dec3d38948822307b42138a26802f023422489510856096c20d8017144e29341b889fd082e293c770871902ce08e44f64017938e023422489510856096c0f6863d004a18b400f83e50e5a4dfc08880171452288c487872101f63d8c30c8f7d09e60c1450f4017a6fe0f9400b8aa5122e1c841b889071dc224248c48918802f4dfc1f285a9002e0dc42f5929302c228fc4fa87211cee3b846aa4161a6fe0c1200bc30501f6005c01280ef02c2290427980d50c323bda0b0c017004a03bc48b81611481020e0d185a5010511be3a9884882cf059c52641698b2214c42fe844302d1116620d87190e42255411c896688a30bf49aa44498f5a096c04683b5139e165c1db845912aa279c4d181cf1afa42746f54417a31227b21f6d18913c10236224808d07da105c509893106f61ec4505444988de25bc012801f089243f42399114889311241f687b108a111ce108811288a324d41ba89f2889311441f6c96f0c12067c1f6844908de16a48e1942488df105c4e7444992de11241f6c96f082e023450987a7011a067c30485a9207208344e3863d0c6a28643a387ad28ea28541f28a0f142211bc30d84ed0a5a149c4858a0d07da4682237d11b079a433220bc4170857023421589bc88cf06242a9442b875a26d2014c41b002e00a40c494270aa110a60b99200882f25bc12d860b0856105c3d985f50851105e23384170ea210a44e98d7b1395119e233860b0bf211ae1da89b488cf10ac305841f0a6e4d0c3d9445f945e0dec4a44451924e0dbc4dc443fa6c64c2a215c769082e175c2cb860f113621d43d1860b0c1210fc0d5911524721d0c22880f90daa40e42fc85a3085510fe21f8375137111461f9841b004a007c88a82290b3a044a21fc3f303b6009400f8451087e24d2228c44906e224aa224c3f303b6009400f843f833e473423b442f8e421dda215c9c71466135c26c8443146110560e781f287db256c06a8a0e84fb249c13e89c2858b028485542a582de24ba12dc08d137907ae3a9898483c7177c8c1419782de1c6421241678e42291207ec5eb0836107c3fc90e103ce096c3bd408d8892273c07e808d138e25440b387af03c6250c2ef81d10b2e106c57291c9168a24f438c889d0ff2065c0f2893b02de4c8a0f1c8a3113a0c542ef82a503c607aa152c7f903a2106c20f852503ce033c24c84c30d6617cc87087f903a207940b992fd149107ae2ef889d0ff2438444d8597070217f420d8639004a29044f3875923922b9496c91d50e321dec51f816f0aa2168c518844307720b144d482db05aa39cc3a481b11115078e2ef889d0ff207440f3889d0836165c0cb89ef01b60ee466d4197a1c21fe42ef81d10eb24b64730877b094a104c72b4167920a254407e808d138e059c1f68197129224f457281ea832f177c2cb84f90c1a227485287f90836107c23981970f5e0a948b6834725b226ac51f80cf1945065e2ef85970c1a22743fc81d1032e17dc3d28a43149603540f141978bbe11cc2cb860d113a42940cb82a522da0ee44d543ed8bbe165c27c860d113a1fe420d87af054a47241a391d50e3205bc2a985f30f52290a152c7a914a107ae3d2894282cf03f449389c70e6e25442ef859709f2183444d91110ebe1e4436c86d7113a42940b389d322da07ac30885df0b2e183444e90e10ff2106c20a91c9068e475438f871b0e321dec0b786bd0aa622e42f988fb0c4907ae2378a48832f44fc21541678f5e023207ec95102ce02343d480fd13ae46b44b740fd811a03f40b3821304fa18e431e86350c5a065c1f5911b0f5e40cc15289c31396387c98787211da1065e04687a9032e1ce439b8a02832f271c07e827d011a059c2ef87a9138613d42cb89d713721d7c1ee92c882cf11244e740fd8892273c07e808d02ce25443d481970f5e25dc4be856b15ca25e20cbc5df11aa275a0b3c167081602320b3c46b011903f622489c702ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac14c837e863f3b9c25093931dd10a66536853714f50a363a68e911e9a3d3c145935707060bcc406871b1e56433c18f83571e7d0186030828d05323d547498f510cde0a2c207d35708ba4c4214cc4a120ce3bb4831828b05310a3613a905f1dca3d2c82e934f05e6203481890ed08660aec063904480c32abc146827520be3d2c030905c851b0a347aa8e931ea23d4c337828b08ba489a146c12b1dda3bbc7758699051a4ac21d2c3a50e9a3b04794901f204e04ac22e84a115b10e96791901b1d76408409584a1155d09d613790e31ff209d41468eb8853311749a841f583f6103424a83ff07fa051471d87030432087c30c86150b5207d43d6818f8dee068c14c818f097e1b9c00290e3074a0d9a0c7c6f70346127c9e28583081e138c247941b038e13840c742998dee1bfc0d18559278a0c2c36182990b06103c271848f28360f2c27094648533007c9e284bf276e1b9c8ec8005216610e41d2866b05320d9a0fac1fb081a051410f87ad03f6051471d8703081a086410f86190ab21c6424a85a905f20f3407c85bf092617242f484d30bb607d470445db8bd214dc634915d18cd134e2f484d30bb617841bc85fd088a21fc88891f919b60c2c61045fd983e0c2c61445e18bd20be4404841519b6201418590a5088a0de465c45db8bd2124c0fac1f50bb5134e17c85e11bf2318456b81cf01aa13f426945e18bd20be42fe844510fe1784862830b082a30b22fec53718c5178643f90c5082a0de461145c98b9230045d9830b06f22e922e4cbc30bfa4f342f0887f0b9117f62498c0b171a51ac3b2887e8b9311145de45bf83f605149e28e3b0e06103410c821f0c32156493586150b520f3407c85c90b7d1256206814503f6087c30c8615043216a471d879d097e12522e4c6ff0f4e49846aa85c90bfa0c2c66d90cd19ed17f665f90cd197917262e483791bf517262f2837903ea31622dfc1fb028a4f1471d8703081a086410f86190ab249ac30a85bf0dfe49841bc8bf88b7f38ec0fd8145278a103410f86150c321c0c10c85590b9249ac38c85bf0d66423c5df45bf881a05140fd821f079a16fc5d18b9f0f4e178c8448ba48b931b0c5d6848723b116fe206814503f6087c30c82190b521c0c71d85c9021e16fc03883ff17c61e7c39945c983f6051471d8703081a086410f86190ab218549e280bd019247645df45bf893e4f14a0d843328ca0ac411e818e8ab316ac37b85be897f18142e484be800b138c00284de892b05143cf80051c761e6426f879f028a07ec30c84e30b921252012c14500de10cc9a280c909be138a00fc01f004a043a222c58f22b507d66a291f911e223dc8528e9b03e607d40e7855917f22ff42d1872117ee150c222921e8bb7318462f835b22b9175e27e8f428b7f49e487b848f283514de0e7937c89c30d041d982b1062d137e302857709be17521acc60506b21724271449f803600840874495892a123c087449580da01c430b86050f3a1622179c67505e5018634c92b0806b0184059803488d7127c40541918b6e11ac27087b3083a005c20f85b7139e11ac4e9819109da13844eb85610daa13ac07c85970bba183445387e90a32241428989c30a1a271424a8951068e4c744de807d21f6249a270c41d002e107c37484eb01f2064428989c308d6274c28689c50b6e273c2cb84ed0bba183445387e90a322414270931d12a1138600b81910a26270c23589d30a1a27142db89cf0b2e13b42ee860d113a42942d189cb0a32241424a807900fa249c0cf8857136911ae23587a313ad11ae0c885b7139e1ebc4e084ed11da11aa24ac0170322146420f841d04fb009400f810f284106462df84e1138214dc4eb841f002e107427285b7139e18e431e86350c5a175c70f8191138a13fc27d890504fa042424a896e8b7f14dc4eb85b7139e13844e086390c7a18d431685bf1c3e06444e285db0b2e183444d9111273211ae23589bc8b7f14dc4eb85b7139e005c20e841f09c61b542b044e18a6e275c00b841d083e138c36a85b7139e13842df45618bba165c974922489c3005c20f841d09ca1384084896f01f216dc4e786390c7a18d431685d71c3e06444e284fb0ac209f22ebc5b7139e14dc4eb8017083e107427186d50b2e489447b912b1afa2542270c53713ae005c20e841f09c61b542db89cf120a165c2eb84ff138a13844e988cd222648922ebc5b7139e14dc4eb8017083a107c27186d50b7f4d7c3d7889b13a6444491245b78f5a005c3d389d70e6e107420f851509c61b5431689d30ea6489447888f3214a438445485b713961c842f187750d6613c42c8874f138a1a142d192af138516de1f287b1124e0dec4e045a38e4251ba2b0c599032a48144a843d592720f52268c56109a10d1e27f83468853163421445938bd62f32266c1ed0999017e3b3805e8aaf164c9a0453d8b4247f229cc13b283d118e2c9846285c70ce417144918bbe383a091c77102450bd617a8654819b033424845379cd2005a297ce6f002d13c67fe801689c328ec00b447fa1c618c423f42638462098a26cc5f30f7d072e0c281ca89af028c84b44c387b239c2255c34100a20622252d2c123d1128e27f915088ef17a423b85bb0b721d2c8d144778bd20354255923510e216f4473877a88eb03542f387f921c2468c0f085bd02de3a7a239c1cf2495) (ReplayFast.packedGroup 6 0x18bc92183cd00f2254c24880270a9a27944f1859509f64ccc3cb889f0aca1cf44348461084627da011c3b700451a2608481ff25f608142e883f90cb6160c9db41118212199428c8315041e05740ad804303521a1c37481108d0f042428c84e71192174472741a9821200ac0d493a1260d0446084820f0222067c205820482234a6410781110a2e254c49489eb13b2277471c89f0807b18ac01e46758426496a339d39527160552334c00f003203d2332c41f0cc9199e20e841f09c6005a272c41d083e005c28c84e48cbb030432e44e589c6482c95184e48013002467d8cf509f633c2044c69f0111199620e865b002d008e0118c1a80434f8c61e40138042004c07a465d808603d232dc51909c914ee2958ecc837b06f429d8e74877b0b2c0608284876308c4500425588221e1c3c2841307620ef41dd865b04aa0ffa32dce2d00020b2c950865d025119561189299002e040231ac231136d1886310904e859f0b3c31a42d7849a0a542ac42cb80020b5c1658fcc85af00047df42cb85963e8a168cc431b2e23546c9425584aa38b4142c2d1050a3e8c16b8f1285a33e5c3438f068017002c16840cb857e4e7c06581fe8ca317d42a9464d808e0a6c126425585820afc31482548c97054489642d185a2192c16e89448c973c6c1698f2c8c87341c1ee8d048c6b18d480740ef816a03bc944463da5ce1a5231cc5af0fed18d682882d3206918b606087b68c47075454d91e8859f0b3c80c82cb207d0b3e16793048c434154167903c8c3f199c950461d808e0932308c3dd05e117f63a181ab06d217869b4935b0409176e0c281c087d307444214085a60606ac10283e9010a438a2e4cb1908462c6a2acc213012e07021b1c64b21fd0c6e031819f04161ea41b188d127e231cc0cf820b05d64fd418d8ae519350c6e0cf820b05d60c6c2d581c502de4a342ac431b86361c842accd83198d0c6e2cb85dd229a12dc46f88e9222244ac44391af0c1a331c18d8cba86c7165c9fa85dd27e22e5c5ca8ba507ba47dc9648b9311e223cc17590a511522e7ca3d872102de25fc3a781c508ae16ac5cd431b88ae25fa031c063182d07de1ee836280c731cc638877103da176c5d0855906e232cc2f58991132a0f6c0318cc303ee218458e8185094a1c648f480bb100a0c64420908283ef26544c8806319860dc465983db02de129438c91e9100a2104841831901760dd458e40bb8b4a1722031c7390bd60f6c0ea87590336180429885910e424a348a684b7108605d40b888df11d20c6c862883f252a222c44381f707161a8c05d80630ce2150c32387c28bb736b463845c986920ee406245bfa1e60d222acc5bf0ab232322dfcc8f1902306464181d50b7e421464845bf99020dc43d58c848ab330646478c831b5a320229bc1071869143e18a88e285f7034c17d44eb890e143a270d017038112562ef924b290e42840e6849489a71d5c92f877a897f16f4962449581f24612247c89d1d01123689b8d2e889b1da41d542d18016404c81b82d11e7910ce203884f10a60a9e888912b054d103616192a30582077c2ea43ffa71e4e12148c2dd05210e9675f90c109610e0e063811286ff1bdc3d0436b8c920a3c11b436780023c4c7df82d11f450d663959134863f07442f5936b22990c76941800f26290bfe067924085e709a4007922e858f09841b442bb80224882158c7b906d5007e20e80170a5e007c37484ea8533196c32c912c851b084c456416582ca00dc3f883208517048c5bf4275833e083410042538bd61d442e287f921c207948dc877884770bfc63e422390a2101a0fdc64f26a6088a0fac5790af60d920c7c011058d06361d98cd081df03bc406410f85364e32077d0ed273502c60b98b5c80c3050c9fb4039822e0bda01ac56d27d9009609080348017002c16b82db059a4022005c00b1e4a0b2c79b400b859e0b6478c400583f6051471d840d278a1c0c10c821f0b52185430c8559092a0ff41ff81a30696001416483170d861bfc37b87ad23ca002c0c78731064a0d140e3941b053e03240c6836680170b240a2821f0432502c0c283ca800b07ec2068495028a08641ff81a31c761c0c10f86190ab218542d4801f278a0be41e681f527821bfc37b87ad000a0184058800300164794a0d8433021e1134a05801d00e2123425f818506b21cd43a086410c86009401c823b0e3203ba11dd3c5281600941fe838105f20f3407c83a504762034867831d1d8a30646428537172500e6879825322590096185940d056100160fd840d092a0ffc0a28219034638ec10f83fd03ea4f0438186190ab218542d493c505f20f3437f86f70f5a00e438c806123ca502c0c280050b9e12fc01287350e1a4f3c0dd80ef85624f14a05816f01f203bc6bc8d77190a2ab427e827481df101c4278851218a44443fc80ef17b2463420a879318d503be42890e10ff2213c88890c523ee35542f387790b7a46340f98b8e800b0e5c0024061a78a02f4226848701dd00e6206814503f6087c37b86ff092a0ffc10c81a31c7607d49e087030c32156430a81af09623afc88081bb007202f49988487089900e68f293c5087643cc32183fd07020ffc17c83cd01f20e94030874d051a00e411d880d21da0a2c13a905b20b23b7c17982bb205e3304820428b807208ec40a87c9102220f43a6831f0516)) (q (ReplayFast.packedGroup 6 0xfd43668209040a1784084801700ed1c568628b708b971fe442085ca8e1f15cc2c392ca8e1b13fc06a8e648e0b1bbc01546fb8c4e1a449e546f38412496a377c18125b5142e28591e48dbf1d0c3b483f106fd1b463a183f503560dfc2e992470da2081a361c6f70d851b6e0d5910e8a9b2c0c1b2854d05691b0e08c86c30da3051411046cd8e860fd472046c3a2720fcc2c392228d5f0fcc0ed83aa844f30645448c87191213cc113401f883e007a2e6d0e7119901d60cf860700ea0da22e5d0e10d5d01d603a9239048e172c3dc90e280eb0fd40cf867f26b609a410380750b9a333235dd12924e630ca35cd193184907fe2e381fe8d63018c66446afa10649448ea468d8a422d5a1abcb3706f61a3203bc209276615c492d809f0346445c885817b02024f6c0158357020a01da353c1d103cd10fe1f9843e8d4b02d49cd938123011a5e0f6821902451a360c78d408c7306840e445e9a50e0572251c1810ab111be31c92d8860f073c237422781aa17a42418307044d105e06a84a2819b033420b4689882643f20c7cd11075a063a317d0e10ff24c320c7c18f0f5e356a2a6c327262d0dbe0e88dea831f2f0c6888d33031e35443ac81d110920ee466b431ba50647620c7c7b1031d0bfe1ef93d50b5e479c47887f711be21040b242a183b200020c7c4931ab2014c5e140d18d660bfa029c31b06961a240c7819f00a606bc1b78d510c5e0a841fa8743160615340688aa48a9b14bc2a640d18bbe03446ad459d81a60bf41c4431b9a460dc40298d40831f35441b7868900a60a841c0818f04671e8c1e3418f86360d2c15081af0bbe0e0431783c5031e2a946a0816118ce034645d87592392227438f90e101a21dea0b0c1d10bbe0f4440184070466079c096811f02c108ce3fb87f9218a2274119418f8d9e0d2c0d781d1061a03ac34b818f0d1a319a0c7c1a3031e45fc162418f8b3a0c3429286cf01d643c417b83810d5e131c2e2818f0d4a027c1568159056a1c5c8fa8e510302398a352c1d111764b4c1bc889b02de331441f83490eb24e220c7d3f3031e49aa34bc34b035e0744703868d8eb222ec44d889d107e1fe4870938902ca0f3470d462f8f460a8218dcd2305421e8c1b88c5d1b5a381a168c09f25850a862ef8d5d24063502029c7a900a503f600088e080a735441b7868903a2177c0298aa50d4a082c168875f05420fac88e911b046217443d788bb113a1fe48708d5b01fa475496c877b02de033c35981c10992012484a42d18bbe22ec44e87f90d3634043d7868d1c263b541dc94228543360c69140539aa20dbc34481af0bbe182c10985250f5e0c5434682a10696068c029831b1c262d14168889b113a0ee441f87f921c234048ea92d902ca1dec0b780cf079a000433a926f02b611fc1b4431ba35a30ea029c21307d6447432a911b0ba215640748052854335441b786891a461ebc18d868d0542357218dc697063631a46d68e12863746b41ee862e85430c543d78525042607442ef83dd235e23c43fc884121c20c6c0b786a70ef60e2c0f486b3056e033c16a93011b7e126415090f105ed1a9e0cf9117148e29246ca9015030205ec8e7431b8f5e0e0430586750d4e0dcc18d46a786e63312352cc3b235a3572351d38906911a7e03e85b48d3707449254697989246b46e446939136227441f87f921c20592346c75f0eb2384a344c36f0d122cdc1bd8d408d131ea42ef83811a222cdc451889b113a44443fc90e11aba48749ea875f079a30ec3d78d5b25b21dec06786b30772335c0698aa5062a083c0ec83fe86df0dbc5e14687841243f22e4c6d906c50dbe1b78d328af70fd43a190f5033e081c47785cd013a060492b8ccc8a9b08242928101227a025c07485d306fe057a1b7c36f1aa215342e4857a8cb71b0490c457b8cb6068c2bd8d411a2246241928c3b1aba356c87e83ef117608248bb889b113a229c55291110ff221541d9922519ae1b5424a84ed09f21ccc6ab465b9a820dc4691462f98d2485c63345c98a9a0dbc2e48d410af634448c485648b93350446c8d228acb35749798d5a86df34cc2b2836f0c1615ec2e481ab1a22443c3d945c98c1608746a08c3b0246356a2bdc3b51a211596699854d875a344226fc41303ca073488e436f9a222cdc26f836f1a45147e07291a486df0dbc6a044df875a34ca248c0d303c10596841914d23aa059496c4423a36e47521bbc5c9162d0d7e1f5810086bb0d741af80fe810b43f4042436d8d1612da0d4c5a9041a067c0e141118bde147a038c0710aee175426f8dcc804f09cc13c804727fd008e2a985ac802b042408880270a32199401180150352052c37b868682970574021815a804f04441048b2906f63422011c1090a321ba498c83f30f460f1200ac111002a08240118027021244544ef892906de2762013c22f04560f041e2830d0d9a0bda011c209045608b40a78149055a042428b8023222a277c08d802706ee24a2013c98b1332264c48f894d0f2a2622011c9df13020db44ec4015802a044408485190c12008c0ab815d05da009c2bd85850cb6170c2e78487128d008e34381090a32008c37b815a804f4bec1e040238d0e044408485170d1215d42c281ab033e196c2e185d1090e080c1fc8023004e27ec512836f127d009e0a5822b045a009c43586f104e62602013c6d513e2) (ReplayFast.packedGroup 6 0x1e0c1d1879d024e185430c879f1aaa484406a85d68f3f122c8ec479d819e03041c481e7079a20041d588eb16e91c4606a831e8d5f1e9c6b191bd0c0a17943908c410b520834a3a8d5501aa0c7c69c811b10660f3468b85b707123264203465f86f60dc45a9462d86f62c420c0c32b030118163d381271ab917f60b18d5a8ad3308c9d98c4a8acf04143c14563a6fe2aaa2afd1252731049e3d681268aaf199c98d453d81ca181215cc2090571148e322939289e70fd42fe40ef85a603ba09ec13d25050a460598290818b0a54062445f8ed21aba173c2e70c590dae019836a827704ec22f433f867e1c4224dc5e50aad11ce0c78bfc884b16943ce41f38dca1b8437480170c81058e3a985eb07b247e447890e10ef6109430081cf0e6e421c2af888d0936202447b8e9b03e6047c3fc81e5006e0b6c059932702c6433453041b38b3606ca114c3ef045110ee2f3931282cf148c0b344258bd615a20bcc65f02f10d761ef856283bb17ac23941a994ca048c52a4127824e20842d094750a4e077453a81a91b7508ee079828483bb34540d4c1dd0352049c41085a128ea149c53a8d6a83bb06a43d3837b0f9d06a60938123104216841b894750a4e077411d91bf030a30c429e81a88477048c61791c31a0907760918b0121fa0dec582417f86e235c2093c17f084a13cc554835d0f3e05fc3de81851c7a108421281dd0e6e168421d8d2728ca01e41bc823b26c234dc6a6822522fa16bc465859b0ace219409384608477329c11d82248877479c69b435d82fe1ef40c28e3d0bda4404393872b084a0f942d0837106f2349c0d19465217a274463e936115b60d7421d47bd884a34523cfc42502fe083461f442583ba05fc106879f0f7a30cc0ee817f07ca109410687370bd617b4880871921360f343b082b18bda4404393872b030a1684301853503460c94118946521b20ac485e8069074510960ee879f02fe083461741dd8f4e358c0bf820d09e61e9c2f685a10bd61f7c3f09101030a1c641bc87cd0f962b345428a93034607443ac90a707a2109418f81dd26c21bbc41f9367016e00dca05838b09261f4a3e6c7a702fe08343ef87e10bda440438c8c410f9a34e23efc17f07ca1e9c3ef87e106f2068c2f691010e561c9c2d0818528ca42f463f936115b6502c4ea835d864a17b42d086030a6a0e8c3da804d0f1a0d74a0747e18f4e345a3efc7a70fbb0dc469447db902e0d142a5417f86f62cec1bd817f0f4e1f3a254c0d509511f3e59e87530fa2486c47890bb1659088e35b82228f6b0c941b0826104be0e8c3c6476b819e16d22dbc3b30f01164e1ba8d2888eb076c2f685a10c0614d419281ab07de08c415883058ed62b7a0bfc7a728820dec0bf8b3d0f3e2c120bfc21102fe2cf452c837906e2076c2f686030a6a16dc599892316562c4c23a832507de44548ed83610fc623c407c87450e82097c8fc87b5080a1cac8c5846502162cd20bfc211167a1d4c1b88737060a1f042d0827f0a4217ac2f687cf213647dc70e871911e223d4258854b21c216d443c817f0b26033c359895f098e122c24487db14b60fbc21582628fb70b6c38d811f12422494598848516691f3e0ed85ed0b42180c29a83cd0e5a18d43e7832503561c9c15847cf83b6248c595832503561f3a3e8c3d316591f3e21582b08dc7160c3a086e2822301342e981db02220862158c7b50e8a0ac23e6d0a707a2077418f90c5023e10523e5c7cb06e21e7c56147cb86e229f23e2c371153d1ef63de9398869b0e841a647c386760cf425847c18e564a5a3dfd1af0f7b444485344f3842a50ea13fc18704fd12a618f84f309511e7e2f581cf07b23b843a98719096205bc41a448782fa2632111c5eb01b64c4c6f541dd87a242ec11141118a4617b429a84870222510c0ee851f1a420e8a2dac5eb0ff243842da8e9e8d930d6432040958a3a025495646058a4a437a225c6050e8a112a216c0cf258502562458817085a14740be80948907120c3cf42498d9209223ddc1d10bd61d6496c80d1871603443bd457b8e86068c1fa8b030a6a16946668e77030a071c03a80a50cfa15ea1f4c5eb07d11ed685980f10c811eae552824f00a51e9600b85190ccd1e7e27792148b77490c2a844ad8d6e036c42492f50b7612b23cec18304fd1e6e57d889c8493092417b44a98e3212a23ccc79b03c11e5e7408795047e2274210816f21c2499c2a8479581aa3a04127889d0b7621bc837478da166483a3c5c5350b76120412985d48207171c0e68b42802b040c00a478987a634ca3c2c8312161065e40b81970a951a366ba914d1b3517260298cfe83ff07fc30d42a5854a04c22dac16f03c111162f7868c864304140c0c215033e445c28b801703010ae604f924e8303458401581810351075e0eb801481bf0ae44118827106e1f5c190844501bd017602e946489ab0e4c1cc8364879f0f3c694448589ee110c90a934909aa12142e445418a8216d23c1c9d5032200aa3c0d44d15551dfe06784988ee71b5c36c88ae8ec7108435984991a3d1d8620183d7272230c2248c16f09211d5e8fd8b3e8e9b05bc767474b8342023c0e4442391e21fe421147498b3a04fa2c4c5890f724952231c5e50efe47cc231473b87a634da397c3d31a690f3e1e78d388e5b0f5c5954547a5c2151a392c33900151c8e0d18743276e))) (q (q (ReplayFast.packedGroup 6 0x4dc1c1803900ea145c27987230b9215ee39181d121c22284552857b0b4a094c91c44f38bbe22ec44e87f9225205bc2798a9c8b931e8c55444f384121bcc2794517917622743fc85df027201d4894816f06e200e454f820924b608a61bc8c7080eb00e455e8aa10e46341a01cc7a30a2e046c2eb88bb06f2074412785cf113a438403a8039117622743fc85df225205bc870812719b6334c45091c90452172203ac74307ea01d463e85a5114231e22e7c3711a3e173c45d889d0ff2177c894816f06e2438445091c90452348a2ebcabd199e145c08d837918e600e6185823d07ea067c3a1836904c243d470d8329160600e22e7c7a31a4d145e3d18d6a8707337468b83bf0ab50bde50b8a19159a01dc65442298e32459a09bc09d0272173c09b810f88061e8c11486cd1b8e005c23486ed0de21b9436f8687222a01bc9ad8383262a0bdc0878516826f04dc3438aaa826f445407c83ef0d0e0d2c0ed88bb114e1fa444e90e10bbe067c3048d17076a0c9419593fd03ea43641d887b900de438c37783b30f0226b466d802b0216031c67e83ab09f21d4409b92c5030a34022e7cbcf06e234c21c8c5f3220106fe1b88ac2813b17f42db85d70c0a15a409c821707ea386c19482310d9a1d0c391819f0c5a08f418590f504c200e60df86f10dd20ad400b809d11de1c5c01c41bf8d9a09841fa874321ea0c2c11e8e1b06520c9c118872324724da412385cf0ece441c01c810b072215c40df84e30e020ad21c8c19f07221c122a4c7670b8a15242d281850d9100e600b9315007118b609385f08c0b16dc2eb8d6a8bfb049c0d445d7824e16c436d83b31a0516de1b881271a4916c60938d128ad3049c6b041a98f46358209cc403024e06a410e862d027106a60d481270ad2197c59c45698bfa06a222dc78f0713100c9b241a9967a1e8c22d81a908060f1a0d4c45b15fa16dc2018229167904e60d481390ad2296445d889d0ff2177c31a41398ad2049c22d8b2514c62c3c06982fd039e0f641c494870b6204e22b4c45b0ad2177c45d9203114e21542eb8b2114ba1f44a434569824e100c110845b164a298c17e822516b643f446e41a98c0a049c20182210ad2299c3d181a88ad315a445d889d0ff2177c30286358c6a492c0e78b048c6b116c58f460595fa049c201822108b643f430285df117622743fc863514ce297452b93690da21a9c35586ed271d18d60938403044243f422d8233164e1a6c5af46058806088487e823316f5116e302863508b6197e2ef9203165918d6302845b024e2d6c9cc83d3044a2d24478837905f21fe442090e1163a08f43dd83bf16f118b60838b048c0b116c2fec78f024e100c9b28b288baf049c201822121fa2bf222dc45b0b6e049c20181ed043a457a22dc45b0b6f1e8c59e445b88b62bf45948b3d0ad22c141fa87430356049c20186d1165a2cec0e888bb113a43843fc889b107e177c3ac92d90ef6033c359938906c9153687a81ab0a9a0ad489391168ad3049c59c45638e32157e0c385f30eb5156e09392648a2f1da41f881db1caa1d0c8ed82b506620904890445b87662ca21aec3d9039e1d7c1ae82250ff2210435382cd071510162f28321880a089209cd405109d049e3d683210272058c201812726fe36ea202c7370809049e190813902c62aa422d81270bca0c8409c81630e6e145c69b8405880a0d7228bc1390642058c1128d3688b70c8409c816315520c8409c83d9039e049c2f2874907660c8409c845782c63452093c127064217f409c440591961fe408f86a684eb083460241818b221c842a34139830216a409c8321024e356c61f85e5041a48cc8e18ecf1a6e05bc2af41819b7604e61908139080a08542d481270a5a186c2e38181254e108c28b8275002e0f3486689c91b823442211c379182d060629685a9042a186c2e3878f080606041fc82751102433461d4181830243341e688330ec1060661d852d0b52085430d85c722de27240c08d10880b049c1ab837b219a1f442ad872c82730c8422d85630696068c09c8191080a43341e683d30c6a382c61944058b52049c61d8d33041a108c9cc41398ac6470c53c91c30b521d4c2f58737024e30ec61785910e42433425b83791186151c2028c1711d205bc1d987e7110e5194a308c250a8601e461b80d308ae04e22b1c1270ac60dc4691855d1a31158e09383711a4630c486683cd1065116e3a985eb0e6e049c1ab85910e420dec86684b706f2230c2a383cd0fa21cb42028b1311d251f452c8b05222a0c943f3888701f20ecc8bb8543163e034c098807908b64a3c5984321a18e0c842db87a70806158c8de43218f4e0c822add37516090c862db86050ad20c848de85a90bae0854316855b18a918b610a85a90c0a145c00b862d11d2221c3a6947a8c5b1c849d2868d142e37022ebc5a9150a2b34106855b8e9a4a32190c4030cbe0fe41b88ac3189635c450082150ab64c0c19045698b6e15a48de83710bad15a61bd85b7069618b42d491c3150a08541bc85688c5b16dc53393750c59175e5618c4b1ae22804971832b064116de3d38d630f4e181435785d70b6e34e22ebc7210bca22847f0831f11be047c38a45b79a2e046c2db840302361a5c68b832b039e0dc469483250b5216443908ed902de51940d1819113aa048c2f2837918fe517c56d809d1a9e) (ReplayFast.packedGroup 6 0x8a205bc3bf003d01d603288bb113a1fe42ef80b7225205bc44d9111273200e409c81270806037c620813700ba01d209bc039084501d661d8ae500e902de01c8c33016e1e3c09b801e816f00e405b8c32821f1a3c34881f30f4102de00f8139007202dc06fc03906e230c205bd189188101d63d18c3e803f01d400f8065016e341c8d680de816f01d400f80b70696019445d889d21c21fe444d883f1a0e3454057c3d102c9007e00f87a300ea073c09c8065117622743fc889b218a177ca3b841501f202bc0878313013e05c46658deb03ce10b46864171876e007a087c06500ea22ec00f87a328ee229c42a8a9d290e0edc66540af86f231ba00fc0b7007204e4201810f02e20fc4234801f0dbe386c11886e50dc21bc41988641015e027c15a8241079502be093840300ea00e410f80ae821f01d40e78139016e019445d889d0ff2177c01c8127080605c41f884690e86519c36f86e525a6079c0b780cf021d05c603a84571a2d01762d2805d22e5043e0d18369271a438c0e08159043d037e3d18d16816f01d403288bb1136431483a8d0480ef071c0c98587240a4a6c07c83cd1be2056203ac039185d01960b881390c5a019404f85b100ea01dc08781a310ae02dc09380df0bca0d7469a40b7842e01d403b85b1077e02da087c127021e479c692410f824e286a032c1390b6201d403b8039024e100c10f837100ca05fc8df810f077e06640d48ac9154a17941ae41a987b2073c093859d05fa17948ce8de68333049c6758a99080a33fa087c163024e043c6f684051c2105fe0b181271b96369455f854f064217946e24065807216c41da8127080601920b8c5b1024e116c03a40df824e356205bc163024e357a03ac5fd0b6201d401c81270ad216dc0bf8077021e357c0938139231250b40e7860103460d2c2f5862d013e215c69a8d590eb214c439088a1251a4b3c1f4831f11be23a40b7817102ea02dc41f8887058a0e2c6a582cd0d42037a0bfc13923120d2c09380771abe049ca168407109e214441f87f921c234d40b2c8a102c9043e201821f02462b9a03bc127007230f203ac127035200e409384030236019610f8da7187900e609c803900ea177c901810f06f20dc4032817f03222a844dd8c7300ee34620bfc06506e20de445d88a710aa22743fc85df2406067c6398d1902fe333c069849503c214040b78b6682ff05fc032810f03320efc39d41999176227487085df24061d4c51092c50e321e242d28797030a12320bfc065021e22ec45388550bbe480c90b94871a6e0efc6674137824e0e22032c10f076a0192087c5df2406341c5e78687153a2f3c1f78231222a03e40ed819f0c1204dc17e810f19960edc68a4137979e0fbc118911501f2076c45d88a70fd222743fc819f0c12043c68a83b7199642840df85010b56342a087c19111762274870889b10ea2884a2787190a6a16943cb842b1a1a152c2f98d0b225a1e2c9a584351a1e112c3c64075807204e409380750b6e043c06489cd1a2601dc2f8410f8f1e049c20182b9044a34d49b285b08193005c084866480eb00e42d88075077e085a04ec327234d01d61bc85b1024e085c63d8d5f047a0ecc3978d3523f2172c4784065824e4dca01cc139007204dc04e82090236019445d889d0ff20de42ef8403019201d439182f7225205bc92d8c7e80eb100c0cf8065013a082406482c9019600041bc810f00ea0dc4638410f88060fe41e7855b0f0e3f7a064c2c90781027604e806511762274064810f15561e8c550857b1551043e0328232819322ec45387e910aa227487087f906f2177c0cf80d3092a0bf4a43869b2496078427f8501079a07342de816f040e2c8c07c87a3037e16942d58053258a377a04ec0650f8a22ec4538855113a1fe41bc85df033e034c24a869b03c214040b783711926517c6cf406580ca1a1c8e687dc80cb0e0c0ed88bb113a4384852889b10ea177c164819f0c12049c201809d0656032408783f30ed210fc3d18e5501f205fc1b88909158218bc55c819924164a8c06382c3227218a431885730af2160c38986ef0be600ac552806524fe51ea0ccc3f303b61da472a819f089a0cb419d833d0672517c55b819922720dfc37d81f2833315cc2c1913703322a9455d92c50b724d2a0bfc8bb114e1fa442a889d0ff2067c24a82fd037e13e428085730b560dc489c86e91b6d03261c1809d0656076c45d88a70fd2227487087f90bbe165c164819f0f0228741e6837124460ec407c817f076a0c9486c91db27fa098412f87410dde4a0c0df8ae9123218bc0158d550192031c32d83ab0b8a1d4485984c9258a10d455241bf81a60a940f0417f9176229c42a8371070622743fc819f037e034c24a81e10a0205bca2f8db8813b0e0c45d88a710aa22743fc82c9033e100c04e817f1566034c24a81e10a0205bca308d8a870722ec1bc8371113a1fe409384030706043c21f80f91516124445d88a70fd2215444e87f906f2067c54580d3092a0bf4098850100f242ac64b438386f231fa119c2c908060f0209bc569007204dc1648403046504de2b481370db616da15cc2fd154d05ee07985f31ac904de2b480390592100c04ec7a3079501d692d817b057215b404f910b033e445c304852f062645a4015916f020a171c2e9815502ba14949f58946807304e404e88bb113a)) (q (ReplayFast.packedGroup 6 0x178c05b402f80061ec418b40038e0e1c0c37f86f70f4e1ec43d6860b05920c3417682df05d2000c01980b309de2a3456a8ad7244a23c488890e1016a00bc05cd049051e402a05acad515ae1d4c30580750bd60ecc9628ac5214e2a92059cf811ef63bf47b5812b051e2a32019c2c9006613245514033806631d45518125023a3c841478f4480672a8c0198f7702563be2019c0331ef23bdc0598f64806711740958ef3051e19241fc836a80070ba416f82ed061a0b2438387030dfe1bdc305801f000600bc824900b051e0a42017c0b5017213bc017901d20b610147a4402f80b200bc7938f4f00660a3c22e93b106d500be05c802f07e61f643e4887d01ba4184811864f09421a7435e40dd88ba101428384a1204902d67c08f7b1dfa3dac05a812b0809000e00f87070e061bfc37b860b000603742598823101e11a4092811d1e8e3c847a2828f07d9037600f87070e061bfc30580ef081e03747798ef9051e2a1a06ec02f016a03743ea87d9101e1f2443e84c11efe3d9c32784a1272513061b5845d1ed21284283440f9dee3d947bb80b5080903be38186ff01de04ac7798ef91df60a3c322866f081d03be38387030dfe3de477b8f651eee02ce14780ee8007132400180b3099e13cc78c8f35051e117426044f3805e0fcc3ec887d0a0a140c22e84a1208d02ce802904101663cca001cf711ede3db477a84a1000513be092811d1e910a468258f731e72410c148900a8993132479981251de9132608e812b1ed913065479091152112fe31386310da502ce059840481db4b940af4043808603b425a82bb102d12d600c92be846f0c0c4168829101e43b411b44958cfe428a248c6270c524e9c13443f7801e0fda246caa308d3007c535446395aa01fc6fb445b8b8e49b222bcd430883007c5e2443d80864f42133c26504ce006470a442da8a22eea215c5f30531108e5b5841586ea36d21e8c3d116fd101e0318ba285c31c840c740e3899e2f02070c2e12569000e322852301c622fc00187d701c11016019938306d508de9b78003046d0fe640a889926d9038e07190dd27250fce059811d01b90fbe5dd8bb907a62f221f4cc0d180e13bc60843d194d603ee07d8bc0879f2bbc1ba8bb6878329cc07d8bfa876f1c8423943b186860d04496439ba1a21304263804f087a18a436e43958e6e1d4c25a4389820e31321c2c0011fe50c1e00f8e071aa20c1c62e4383820e317a1bfc4411bf90db69ce8c5886bb30741b98c4683d31794a3d88891106200447284bf03d103460e885eb235e0f7447887f91082438406881e8865b4304348924885ff0c7c390801f05fe3172190c5a905710bde6ea87211bb10bbe00f8c5f189a311c41588c285a3007c62f8c4d18ba184462342cd8bd647fa163c01f1c1a2b5c6ed87111bfd0ae60cf91c6854b007c54080d518b1012e02580450a1d014630e824d00a20702120d33d0f0a0932119c20f21f908a6315863683e7067484f41bf8ea64b120a8c5a51062054402041a9a3a2168a0ccd17503b9036e00f80d301b62b420bfc0e5213e06740d0851e812b109404a4171803e034c06d8ad7269a37fa0b2c6b70875058e0ac8d2a82c30e541cd836482b316bc8534139969e4dfc55a41278bde0bbc176850a8103049c5468081159d049e03e807b1955047e390846281bf144c37193de816f1c841b640af8b4a40cc898407580ea344a03bc5eb22b901d63d88065803e342201cc745058d007e1bd807500ee037c00f83d907a2049a00fc0df0f46019403a88bb113a1fe40e78077003e226c862841501f2177c0f380cf027202bc08f809f114e215420382f9258604dc8d680390d7605bc387883f080602dc5768319070a0b3466e4137999e37ac69741278f4634e208fc07700ea073c03288bb113a1fe42ef801f023e0f44550924b199d047e03288bb00ee007c03a81cf01be226c86284150f4622ec4538855113a1fe42ef81e7080e047c3c09203154102de05b80de803f007c1df80df80ee100c1e38139015e049c03288bb113a1fe42ef80df00ea073c0f380cf003e064444d90c5047a156c184809f056a068c3a193b7026e0f3470d810f8652043a09bc41501f21c040ac412780ee01d40328039024e100c10f81231a6e058455440df80ee019445d889b218a01d483a889d21c21fe441f80391a4e346449c816480ef007c1da8076816f019445d889b218a01d483a8d2900ca22ec44d807507b21d9407c80af218a41d40e7889d0ff2177c01c8139016e1ae46f5924b03ce2d0468f8a9f019e066203bc01f027202bc03288bb1136431403a9075039e227487090a50ff2177c2cb8039024e100c06f91891a4e048c96981e7043e05bc0678313013e01dc2d285ab1a46347421792070b461d8a06fc01f027202bc03288bb1136431403a9075039e227c454889d0ff2177c01c81270806037c0d183251d1e05c409b92d303ce37ac925816f019e517c02e856502fe058c1ec87651682354c55480f903330be4168417f8b2e358c6aa8aab1a9e1c8490385250626027c92e41718766007a06fcd271a5a34a2057c0af0f46037c03285df06f231fc9018c7281bf007c1da80af80ca22ec44d90c500ea41d444e90e10ff220fc06f837918fa02bc639413799ba058c66d40df81be04e400f81a3221e156a06fc0651176226c862807520ea) (ReplayFast.packedGroup 6 0x11e42ba947501c22cba001c7ad0f620014095808900061bdc38387030dfe1e9c30a80710616042a08ac37d196d043638c8076821729dc59740dd86ae037405c83570bc61c842c888c1072a23a44438543084211e426280ab06ee03868b6812681bb32d41be8b6880e3199c0fc8211025603e417c8317078e0f2c66880dd06ae35140708a2d15ae30045b5807101a617ac6fc807d02621f8c3fc93090b6903860fc821101f21d4c08a88c5021a042c0b4818101a616d43f18131026a03844998b61022213f45b14181921a04448bd944b03fd05a64ae8af708ca1cac1ba847517bd04563a980f91ffe2eec55180d30b6a1f8c0988071165e038603e8d3a80e3180c9478479088e01c421890b281bb334407c859101ba02e407c8cd10b22037408a85e30e421cdc3a980ef0a8e12dc47487e7110e150c210847901c2498409380d3023e04c409a845d16c1049e5fc85a317ed0456539811f14bd038639085910bc6150c2108737063a1314597916d03622fec5fc816917ed03765b48ad517fe05cc06985e503c21fec3fe88830fca1514098842100fa11e46fb40b9980201fe08f8b6a80672a341be8a5e800b022400187070e061bfc37b87a70f621eb4002882100660c4c1c1810718c22e1c60e835b18ba1cdc3a985eb0b2212dc0c080b902de05cc46d8b0c8067208408a93c5093e23147ee80330b52186c2e180dc806710e40c580e119a20c2c17682e9006631d4055807f1dce3a847748ebb217e1a640fd40e186ae03847068c0116d60c0409240e196da0d5c6a280e10ea61c842f180ef11d21ffc443854306da07745dd412582e607a2002c08900061bdc38386670e061bfc3d387b10f5a185c30a8d47028a045446293c5188a0864002860b024a0ba4093803f0766351495e843904ee51940d18345067619ac0fa836508961b8a13bd2ed027b090c8fc4125828a4f1408a82190796334409e848d12be35145dd92bd0249092e3a9910303322f7a090c1211b5d090e3a988f111ee438474d80ef08e631748388dae83932f7c0e48daa83ff29cc56881c98bd612b20b3c5a9249d02261bd808882af007c5da414f803e2f1a044c7a70f5a0224003812b8b52067c10681c881bb138c2c281c8816f0f645bf408985f20222001c00306161ec43d687a7062603741e583c719a202dc940848d1a8a351c3a98bbb0bd604940c28e9f11d230d43ff81dc824b30d46a081218e42066205bc00306161ec43d686f70dfe1c1c18980dd078e123405b9115023b038c59740ef8bc64b12071c3751a3502de6688219016e34fc3018f611d2a3d7c71b800102564a8c1d0839f1de217542f780f281c3297c53982191042047c1ab40dd80060c2c17c87a70f621eb41e380592502022600f8bc9003e2dfc00f9355178d01661bd8006805f0dc4012c01f176d001e00f8aee8007022400f87ad0f621e9c37b86ff0e061c1c001800705f2016430b8025005e2e945d18e1d1bde0f641e98b9516fa44545cb402f862e0bb400f802f1dbe3a74748812114d5009600f80070c06424c5c8847d0aee160c2c2801f062e16241748287004a038c763824b1d71016602c801f000e037407040b7816e13a2070c02f1d5903764108603212611e42d3847d0a3616142c18577282e07fc2c483d1004b009474e40898f62022463a40ab8d160df45b040898f5a1ec43d386f70dfe1c0c3838003000e0c5c17680891dbe3a747488121091902263d887ad0f4e1bdc37f87030e0e000c003831705d2022430190930b4e11f42c285830aee16240128d3f03fe08341be8b2e807f01d45dd40259d3209dc74b4007861a009419b829521ae001c23c83cb067200fc055802f00b102ae0448c74807f3b9c7508edd1dd63b5c01f849d015502e6345810718ad009618683c701720374012805881bb0c347738ebb1dd23b7c74e84cf01ba053c09f82dd1d21037600f80dd178100961868025005d037646480b789ce15c42e1861a804b180c2d385290b0a160c2bb8589050e02dc0a78025027d02de97d80b681730f1c66880b901ba31d205cccd11dce3aec16e8e91029e208405c40dd8112180c2d385290b0a160c2bb8589050e03740a7802581c209dc75e8e971d72009474540e19d1a3ad416e8eca81bb4bec29b400380060de402c40b7803e041c5bf4059803e2e42017c68b003e2ef2001c0030f4e1ec43d68059005d01fe231807f1be602dc6fc4059852a0cdc25880dc805f1ec438387a70f5a00bc02c814f1042037663a82970173351c6a28d41016f178c059c591072902263458d3a80b300bc08d80b300061ec466887070e061bfc3d6860302ae18541e38c7507020a5c06e808900b202dc80d408981723d9a02cc0590111037607080ef05ba411c74280dc81df38cc06e8f3481c339ac80380dda5460d3205ccef905ba3dfa05bd05905ba3d12059c0030f62334438387030dfe1bdc3d387ad005e02cc19b8295096202dc05c8e21029e18a407083848173435c14a84b102ae131410a829720c23d3c8328f910486415a059c02f00061c1c38186ff0dee1e9c3d887ad0166053c41080b7050e037405c80c125461244452816701e90376668829720c20b4c81140b7996a32dc6588e27244a178c83b40b380061ec466886f70e061bfc63a829720c2408c16e8f4e80672a3456a8ad7154a2b3c39b87530b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x30046ff80750bd604ac5b5803f06ae137456b80d501560ecc66880cd82ca088c0f085bd02de512c25640ab9bfe2b5c5b585ed0c1601d41d885a11c1a376c16384a90e32380c2588ebf030e0df465b92d7065900fe3d687a70f62047c7064033801a04ac088809d001a037400187b10c1600fc06880ab09ba17b41d881810066076c1d98cd101e6062c30c85150dfa002c1c983a10199062e26e83b319a2036c2f685a10ea616d447892250daa199c0c5847505321984384418b81b60dd4071cdab03160722040c375156900ce0c087ad0f62000c06e809d02220344055860b007e003426e83c701c613b429386190dea1c0416485ed076234f415a80330102035423b8ea91d463ab47448eb10d6a0a2421382371d4d038e2f685a109ba14d430180e3035634f469581d1214e444491291f90daa0f34333848d01aa12a48d1831f08761c6435984b10e120cec14c92e706fa45dc1b28231074a4a3c3718cae83031ec406e8b2e81571d4c1ab80ab017203bc293817311d22d8c5b088870b4505d63d68d4482231eb43d880dd1a89027600680dd00061e9c3d887ad0c1609d40f881111c1a30045b58075023e0d5c3e0809d08ea105204ec5a116d6182c600807506fa32dc13f8a2d078e039c04e8422822307c400687ad0f6209d429080dd0006182c39b8d450ea602ac26e80d100ea1f040ba847501c60ecc66887db0b4209fc290882112662d8452f81110b36034c5b285b509ee110c46988670fc60bec58a81810e320d0c3a78685249106062588ebf06821084869924882eb1f6c3e085a104fe17ac29085350ea61cdc30183c70d9e05a40d58b2f0b3e0df40738175214e444491291f90daa0f3438486850c7a12dc82687190462097c2324175940e327c04ed04d04be00ac8bd809c81cf122c073844482d3038c5aa87bf169d034606e87b1177502ae3a983570b221c842f180b901de0e544748685110e150c2108479015603440b98b6124262c52068c685084211e45fb92131731003606e80030f4e1ec43d6860b02ea06040688e0d180231846ff80750bd6073c9bf8ad7001a468c70187fb1002220c47581691c1206141118e9f19a20ecca1c41698e4251aca3784210a2237e2068c1810b52182c6a28753031a17b40b48b8718b201d42f58185076238f4a3280d108420ecc2568cd082d317b43a985a902d244040c287191c7a51940e38421032647b40fd83b319a206740e48bf907c2179c9ee418d9a8a16a4305803f031a2e1c62c835b18ba230c05c88e902de221ca32946b06ba108423d836c831b16a40d0818d28ca05bc0d480b907660c1c668418d834206340d441a18ea611cc05c80ef02de237ca32911122962f7a0c0cd47030230d20c5c1650f3103466238b870ea60f1c62682ef0c7e03420c0cd450316182c01f87531776073c0c083b319a2212469e418182b206045aa418d831a06760e7875310920dfa0c5c35702ce2cba0bac0dd00061e9c3d887ad0c06182c24985ef03e2062c2d4934d03ea28b47068c0118c22b5c03a81cf02ea382429a8425220206143ed871928ca37e40e38db5032606740d084a50056376c24581df0baa01341298e03100a21dc65041758c02073c2f58a2b0a6216443908ed902de05d4a3290531b6a066c2528ddb076633440ee87f70ff6200444588a9110623ac3a7854301de134c338864708a61d5444a41f58f5a1ec43d3800301ba07c40c585a9269a17bc39b81f5084a35143a981f9220206143ed8719068651940e38193034207fc5c38c570bd6166c25b86850d160ad460e41ffa3da07ec1d98cd103fe474c0cc8ab483ff257453983a3049601341e041fb898601dc5f541f98c161ec406e803e83eb062c2d485210c16351401f81f5170e0d6c62e85eb1186164405c839511d205bc44394650a860d74210847b2426315a0fac5a903520ecc6688d410ea616a40d780b901de05bc46f88e928ca45643ff813903ba2f7a0d4c1a908e637548e98edb1b5e05bca3241a98ea602e4077816f11be51942d791591b39062e6a38c35165e059c1ab85211a8a20840b485a104fe1f0429a87530e6e167c2f78603032a0dd40c0818b06fa31d40e1830522d204440d441f18a4213c437686668353005c0d483cd0f6906a63a98737210e06a40e7849683872f7c9c881b1839e421a0d4c7530e6e17fc8fc908703e223ca0c5c7db1a7506069f08d2a82d3182c01f41679a8a02e40b98bba81c3041c1c18c5718ba31643a980e0826b12bc00540eb81d6111206ec01f0f4e1eb406e8059029e048c09a8167171d04d63d680dd00b2053c2d4924f0246007c09a85db170104d6091801f1716433405c83d702de2e0c0d181c28217007c57f810b219a43f41eb8af28263007c5bf4127a19a2f0a085c01f15fe157457a40e1835203ba06ec01f0f4e1ec43d6861700b2085410681571792007c0a7837101ba0ecc070946502de061405c8bc281c30dc400f888117062f7486691ed17ca064c42b40dd803e1234038946502de061405c8b8b08a22eba05cc5910e42178c2a34071803e2e0c038935481131eb40a74071803e29bc17e8ba8800b007c5e4400381121c1c38186ff0f4e1ec43d680050256000c410807106160bb406e407182560f1c6a2882106ae02e441083570bc61c842c888c111be23a4888888723f2150c1e6842120f2) (ReplayFast.packedGroup 6 0xe3418c83490822104c0958e17031901ae21a872b225a154c034c33b27f9019e00183ad1a69018684e836e80b317cc43d4055803e346a01fc72508bd00be3ac81d1111d007600f8d3c801b1d7c1c54003801a000c00f9472800700343d88003005e007402c801f007d007602a802f003a0034001821126ea13745e7801f06f6042c04b808f033e4bac1959117079a43344ab405581120032017c055001a007c3d68bc7001a055c00e802f001a007c3d883b3091a01848fc88f910aa521c5d34061a386007c05b402f801a2f3c00e800d0766018441981f5079a00ba030c37100e1007600687ad029e007402ac059001900763d687b1078a1e9c006801f0b5200740fa82b907de05bc0178bf516a2305200ec7a7001a007c5e487b1001a007c001801d007f4dfc04f837916f90076006801f17721cdc00e87ad0f620f140d187a7001a007c1e990cd03be17b41f291010f860bac3958619044a0ff42168365007229ac00f8b7f129e232c37180fa805f007c093401d805e00363d881750f622eec02a87b10c1617ac3d38075012200341d98cd1003a137403480db007e03346ff403f8f6201543d38091001a182c03a83b319a2007426e8069007e208406d85ed0b42000c85e875300ce16d40c588f106ea47e41e680e3222a436414f806080d31ec402a87a7012200343058075003a07c43e08475023900761ab807f06ae02e40b98b2e801b0154048860b0f4e01d43b887b100060f1c04e85a10bda137485e801d076201a45168a2f1bfe376c56b8423058e12a40d587191c0612c475f93c1001a02b4185832c80d3000c3d880550f4e02443b883c7013a182c03a84dd003a00fc3e185ed0b4242f429a94390c061cdc0b481ab1a7a01ac3c891f90daa0f34034406b8ee21ec4478911121c216d406a80b480d3199c1b08365046201a43dc8741014e02a408b830b2879019e04881fa807f17b41d885a1000642f429387070e02029200ec60b0f4e01d43e185ed0b42000c85e87b1287201e4249852103e21b3c3ed80ad015248c4185823d00d201ac85b801d1bb62dac56b803f0846380c2cf84f706c249241e686850b96219c8cd401d800617b42d090bd0fb602a4033806b21721cd4034801d0f821f0c05587410e8a0d8432083cd09121e4c263876b11e102ae3d88168813b50e41ab80ef11d2221c8b68b2e8123182c3d380750f6209d40fa809d10660ecc1e68cd1015638240488d5081571c8403b817103f207a204ed4391a8203bc474888703f251ea048d1f90c5e23c202ac7b11776182c03a87a7041a02742cf81af0f621dc402a85eb000601e40e78195020e45ac3f986170c2a05240a9814306ae05bc33280ab01222f8405181148123000c25883750f6236d4516872706860d6471e90bd0f8614d4301837d196e024406883c719a21ed41d18393072e04d2068c0eb01ce1744856816d262d02ae04e800300f206bc0e7916b06ae167c2f581950fe605bc258871906ea1c9c02a87b1020e185c30a83591c7a42f429a8771028619940a9852d0c061cdc3a99087118612dc1e6837d11be1a1488892250daa1c2405584b9014631d2055c6cf078e070c11887b518e9027602a87710f62000c04e8b0d18c202849a682150326038204ec0550f624dfc59740558f621dc40018055035e086404e8c6102ce0d5c2d085ed217a2084a3a85270e0e1c041d880a5a49202b204ec59f035e17ac03c81cf032a45ac3f9835702de16842f688211c7a0d64a3a846c80ab08343d88d470ea61ec404e83b319a2073c02a8849014a34f42f685a103e251d410c82b122020f3408640a58f6202741d98cd1014a066424640a58f6232b204ec7b10ee20f1ca1c8d470f62058c39b81cf013a029496682cd158a03546e840a58ee21c8417b8aa51aa2035417f409d8e6e073c30085eb0bde1b3c04e92cd0ef20b346ea88e9019e14c422284811121027639b87710e420bdc55282ff248a033c4af8e0080ab1ec43b8800320a601545408b0d18c2027405285ed2202061438c8e3d08421ec41d98cd101a61d4c4b885eb000601e42da886711e20b3491281cd095a1b5462c84d90fb6316c0d484f70886166c23040a58ea617fc62385eb04b6071c1ae80770ef214c42c88395014a237c4748355034206a204ec2d103fa0bba02ac7b1013a01541d98cd101b6073c2f58771033a079c6ff880102ca1adc475842f1c11015606881cf01562b5c6da8ddb1bfe01548f440aba3a647e46ce8159048502763d88003027a0ecc66885ef015604848808719013a474c0cc81388243048404ec09d15ad04868e98121027102ae0558b6a827b17bc29085eb01a250e409e8821043206ec8808e9f0e32237c03b90c516dd04f606885ef0a42072409e8e0883931c8403b81c91bb508363d88c3483ff007c5dc41fb8f622cba0fcc16f064107d60cf820d05d5077e00f8bc2839316449554193842a4d340c941c798ba007c5c541b59502007c53441a998ae007c5c441a19116221c97f41938b52294a0c6c7ef1fa106060838b0c807f00fc6aa412b836a3aa2068c0d126ee36d2068c4c301a1044687080ee81bf0ed469540dda5461752068d37b188d02ae5a791d3161902766da81dd03361fdc8628c9d253500fe3ed8df880670cec1b2400d8862037a001c0dd00061e9c3d887ad0c16003404e80331c1a)) (q (ReplayFast.packedGroup 6 0xb243ac838103b2036a0a1c0a514b104f62ee88a3000207aa09cc8d516fd04d62ee88d515d504662c6811882572c9446b8c2a824f000c22b4123846249f41b441219a4e0aa45e34025a0e622743fc8bc7004a2cea08fc0cb00010476107835e823305cc081411787d603a432a411587d6128c32a410f803a351a086c3b90766376a085c3b317d5041e16a92d88207450c46640f78b2e01b438c80f705ed03fe0cf82ea81fb11ac07dc6ad0509039e2c6938680db17742e6405d9bc6014a01bc053004b07440f1401d804a000c00e8440804b000c3d48d43003b009400e814e804b1ea46a2801d804a00dc3d4801d168a2274870806d01ce0dc4450801f00062edc5e1818506f201745c840e7803e017a036c01f01d62dfa012c037003e17745a2889d21c2039c03683711142448c38c8459004a1b345e183f504621d0c0cf86070a6a169411c8589039603ea036c06d006d03ee13083f51c360ca43a1819f0c0e14d42d28549199a03fc37792390cfa136c83d40e7806e1ea4001806d07020dc41e3875d07ea06ac36680e70442040a073c191045a007c07e857c80db007c00e805f974e0ecc5dc40378f522eec03687a9003a33441d985dd00062d1444d889d107e1fe408381af006e03ec3ac81d115ca4b64349807f019e0f341ea86b31c36068c9c4830d043e0bac3d54037835e2d1444e87f9113620fc2ee85fb069634ac1ea875903a236b48e48ae5005e475496c80e721060e3c1c5807f18ba25c44b987190e361c7c06780370632460415b869d0d66440439f87eb0b86189402f830d049219b43204107968a22743fc889b107e33441d985dd1a561d648e491d525b201fc06786b3165e041c1be8258820f08f40b7871903a20d24185938882074da4086820480db1ea45dd806d01f503f63a183f5047a0c242a6810f247d03ee3d4801d19a20ecc69540f7830a169411c913708421e546e8406d8f52007403681af0bba2d1444d889d0ff247540e881e7006e20fc8e487190eb201fc572859701ee0f3484186a5071503de6a085dd0ff247540b785a5020644dc89e82091a7a0d1c246406d8f5201b407b83f51a3503de0368ae506ae17740e88b45113a1fe40f380cf23aa05bc44d883f0eb201fc35991c90e321ea400e8cd1020e06ac36680f701fa17840858247040e19fc9c680fa81ef06ac001822101ee4da4086c81f00de4bda085c105028a051c9ad935d0e11041e5a2889d0ff247540b7889f0fea21a48e485970f522d3c0838ab5068e36ac2f98817012e36a2083c7a9003a3344083827b1929041e2ee81d1168a22743fc81e7019e47540b7889b107e1d6403f86b323921c6407ec23d06121a8a017c4190a6600ba036c7a900d903ee2e981030ae61e8437a817681ef080c1028575020503ae266812281cf2d1444e90e10ff2226c86285970bba1d6489180ef0e3203ac8f48b8701ce0a9496c40eb97be2ad46d78347030a169489b8daa803b03ac00e814e81d700743d48d4481c71d648f483db0c46201415b80fc81af01f42a081b8803b035c00e82c90f520f1c8c48c0f1775038603f8ed50d6e1c641db839117f1036e2ee800100fd035e00e82c90f520f1c06b86db079d035e3d480d7003a000c10e828a81af00743d48bba80ab2d1444e886f0bba1adc06b84ff24ea01fa01fc62f091d00763d482c9078e00fc3b48607000601548e681db087e03e406d8b45113a18bc00e80e301c2014a071cb45113a438485287f9113621d42f5801f258a16f42dc80a503ce033c040851d0a1a2b3c9a58ad2803b2d1444e862f0039038629a81850b4a17cc89b85d5067a4a8c22f40558f520b241e3803f2312007c06d805501c2038c62340e78e320e441ad40e38e72165c00f8b45113a227c31788a918b2149407181850b4a44dc38c834306e61d3c60e868524d1038e5a2889d21c242943fc85eb003e0d6c0e38ed5010216f489940e180aa036c2cb87a905920f1c01f81af070217ac00f81cf1afa226c44e90c50ff24294870862f24e6079c0b780cf01b234f4292808100a6169489b85f30e320cf41a187770d66116c26392a3089a3c741e68ce706a24a6a02ac0db007e007c3d48b45113a1fe43178055036a316406980a503c216f40b78ed50e32459c1ad4055968a22743fc87a9003e0152040c5910e4221cc2a1405583ba2a8a01fc7a9007e007c02a806d86ea2cba01fc0030f52036c01f80d10a5e0b241e3801f07e21b6c10e818112e222ec08f889d06ae18bc1828c5900d6448201fc0db0f520b241e3801f0006088404080e101c610fc3618119229e01b490586e90dda4c5401f40e3803e2c341ba8c4681c343f461a40818b2e0b241e3801f03da073c6be8081014a226c6e38a5f218a34fc9044081917622743fc801f03ba020452f40db803e1ea40018d4281a307b40f740a78e321c8405340cd82de0614946818e816f084c18a83b90cea027c1a080f7050605740aa80190a4a1eda05ac7f90d362aa2056caa90e1a354a055c16f030a49cc865818e815305bc0c290b5031d029e1c8818e814b17ac2388b44813b1c64390855f031d025e03e85010365024657291c90ac6063a044cae5031d01fe4c28b4480d717cc0354079819e1acc16d828506723f12038cb45113a43843fc889b107e17ac1dc81d123921d6496c91d50e321dec16a816f05b6) (ReplayFast.packedGroup 6 0xe841cc8e531e163e6c7e9834105ca1c2c1918f8910760fec01890ef1fb100c625d803080af00240ff803580ae0eb401a4069875a017461a40578012015c0488d2a80af002402e80571a562ee43a9806f031e01a42cc88a300da227444f87f90c5e21a43fa809703ba2a8204bca7f18a21f6c2f98097189d01a652e8b0b039e029202bc01d000601a40048bb900ba00240018057012208741c440918772333a02bc00900ba0b241e38b2d114622743fc862f00ae31440e7813680af228c44e862f0ff242942ee90e1179a1acc02b818f0be614f416482bf082604f2043c08702163342043c3b91755015e442805718a1017600e805d000a021c1d6805d021d0156004801d021a376c6768bf501a604945a28055014a063c44f8de50b7a21a43fa85f30fb63b5404b8de0810f0174004801d1a71017602e806b880600d600e803480bb0074001805d00d30eb43d9405d801234ac02e8069041603fa034c3b900ba1d4c00485dd00d201ac5d58af514e22d1476a807f0d6e227c5f788690fea1f6c2f9809717d901ae00483b900d6177459688a3113a43845e692170122021c6714091879a0226209811e80d700241dc8089199e1774451889d21c22f340d5806a811306ac00483b90ea61774590807f00d7104c080406980122ee41dc85dd165a228c44e90e1179a050c667405d80ba01a41d983ad19a201bc2398aa500aa014a034c05d0ea60024044806b17d603dc562405d8ea6177404883ad00d2184c97580e7079a47e447888f721c244ac510860d076e03bc02e40698ea6000c1ab8b7700d102463a9800901120bdc76a4089831e01be3a98d7a80d7000c11085dd16aa28245028dd517d60f1c562842902e6228c164871d047e226c44e889f1ba221d43fc90a521c21fd4367812f03c2126c5e681cd019e1084262850d0a3a374c6e780d7265e121202bc17309360784210877e8013007400180090f6500d600187b28013104c004400d8d1602ca004c00d077200740048cdd0bba23546124009801a00241dc801d19b9002600683b90bba36040068009223a174c0e683eb260606ac40f83b90eb20e042ee8ae50196063c99a807f1daa226c3598719174e2a540c891112456093c9128cd30daa0244035880704c5002600683b90bba36041dc87590bba000c1f5911d205a4a6432a911b039a03e4572818f030e015c2cb80090c1a15844cf899d19aa226c44e86d709a21b648e4807f10ea4774019c71b06c5002688e85d107d6446c32a929909da002408b8d20801b0e0416483c7082601bc01985dd003a0224006803503aa038c5f480a5158500361c0800d033e0b24065875901b50226208806f006600343ac838100060224054867522ae070403182c90eb20e049c580db017f0b0425e93bf04e50226251840b003a067c88b82052606159a037c00d237e0222034c72100d900d65c78a8503a20292019c413028a003401a82ab070200cc976921680670c4416483810346044c019829b01fa0b243ac83811c5a036a01ac2ab08220e040a28003001a00d4037806325da0b2403480bf2716030c07d835281870b2425e8139054502fe3ac80a9038101a6164801d1c5a0fdc079941504ca01a4072918f05ea388471291910c4e18a4284851d0dd61c22037c2c90702068c089806f006618ec9c682c10c4e0a8c05dc41108d500ce0d1896500660702037c1a302260fdc134868100663b3c0e085ab087900d61558315001a128c109814505920e04001803525da02dc031806f028e02ec339815b0e021bf413984bd026902ee05b8213062a128c164801d000638b407a8669017e030c13280e506860d0419c8e211c4a4eec05d94131cfa44ba0a3c0b704260c5425182c9273e4e5403480e504a204e670b8663026b18841408293205101be164801d0a4a01bc332815b02ba38b4047938b01ca08ac1a0833905ea388471290d70a3e189c3148709277a1bac2e384ea81cb04e4167406f85924e7c9ca80690a720d4c86b82510d8e1262034c1c104f20d0437c82ce806b0c5400684a30426051416483810346044c14691bf031e1634034806f01ca00d40aa863b271a0b0409a4035842646fc00185f900d2068c08984a3003a03d433480bf018609a431886330d021dbc019803503890396164939f21c6483409a406f8462068c292806f0cca056c0ae80e5011e4e3401586810ef901a61098db100d2496a037c06f07020b249cf8525046217749ad90e326ba1e9431386810d061c2412883650e661acc1938bcd0a3e23a41a9912b07be183461b84f51871051600683810bba067c10580ff031e41cc44e90e102022f3209cc6f904e504d616486270c621a04369872506c9048e28686e721c6442c968831a82270d841b4833b24dd01c600b811300de048a006c139001a007409a80711791050e107840b023d04e61649140826b007459e800d85920e0400683c6823f0b24150410791be0a9c474409d8a560e1a006c5dd0272027400681070b3223540fb8b82820f04d4006c07103a246ac2ee8b0907ba46bc47887f91082438400681071799027609c809d15de1664466889b222246bc5db41018592047a04ec13900e24b7c20581d1028a248c0c8814300ee47dc107810111e2027487093d7166505161ee8b2a8273104c0a381450bba04e20a3c145235601c4582414587d6))) (q (q (ReplayFast.packedGroup 6 0xfac88d823311462274870889b10ea166400a8017062a1ebc02c8d9b1aea36444f8919f0232040c8a6811d019e063c0b78719013a154c6c584370906363a02cc8a31136444443a889d1a1e177c68389b3135e34543af8045244a047c34c84d10db2477401940158a3201642c281a500290166084911703ad015e0038b2880ab1ea46b14053809e1dd4291874e809f1c7c38d877280673b5401980448093044444e40458bba01fa01bc00700e900d600381788063001c1e44027800e4432012c08d0311008e02281bc8043001c16b401d8eda03c2006c26f004d001e0018007000a0eec22b4007803a0014006801f076a2ee4006801f000a001c2a78bc9003e480c2ec8bc2800f00341bd8007001b001400683bb1775003600283bb01be00143d1800c803b1e8c002400d800a00341dd882f1869003600283b5077634ac00e8005077600342a7861301ce08240e885df077e33441da860f113a1fe41b781e703ca033c0b7925b004200141dd8d3c804317dc365852509320e6c86b8366803b074400680050a9e177c1dd83bf19a21eac839889d0ff21a6c00283bb1545003600283bb076a34ac006800507761e8c6a3400d8bbe00141dd83bf19a2008400e85df001a297a010c1d10bbe00141dd83bf19a22cbc4518e39113a1fe41b781e703ca00dc067816f000a1ca4328841b0bea0eec68d8d3d057a09ac36585250a7a1b1402c8437079a116c24491f104c50076451889d0ff21a6c551400b8a6205cc24d888b08aa06da002c0050006357c00e800b000a358a005c06b000a00840058005272d002e0028021000a008c0058bff1bb2360c6d9400b800a34dc005819f04160bac0c785d9000a165c8a98d26804700146a2800b033e00141dc820b07d644748df81150226446c40f8205039a17440c78071024602b45e34021875a3512005c005029e002c0028d45000a0eb469b8005024100362cb928b0d35002e0028d45000a0eb40058d370e6e2cec9e38c3e801700141dc8cdb075a002c69b8b3b178e228c0308d52801700141d683b919b6002c0c783eb046206ac2f987db004200345f98a1516ba377c2ef88a3023a22744538acb0ff21fa4069850100fa0d3a006cb3b178e177c4518191113a047405a400b87d606ac2ec802517e62d7400588a3113a1fe40f281e1039a034c100820f1595002e0588bf2801309a41b04005800a000c00e8d6100120ee41d680050006002c006802319d62a646158bb1025611bc1ef80d500ee029c67c4023875a00140018d35001a002c002800300462f1400181d10ea6212401880d308de0c7c0538c6480631cdc56e8a83014e4b32011c005001a0eb4011400d800a002c1dc821700ce000c0068bc48043061c13f843727fa0cf42a9400d8bd60eb43a98003154e102c34d880111d602243bd400b87720eb400280030016084c006802119d630ac5d883df019a0bc433a818f18da46fc1b98ce480430014005800d075a000c01a8bf1075a001400e8003004200c41708076806b0014005800d075a007400180210062063c1788bc4806300141d6801d000600841098315077216940c291bf0116176c06291570802018c9c580bf01c9003610983ad0006045430980ff016e063c2f18035006237740068ca4806b178c0018c03001a2e82018c0030c223492005c00b075a0014011c01d000600845e287530006008c5ad8c530e6e06540d84023800647e447b8b3924e230f2005c3b9000a085c0028003178a0014064800b00062ce41ba8d2480170ee41078315075a000c0d583eb205a445c065911b0caa0414005835700622d6c0b980b8801708c4005917b0045002e85e932b215e002a018c0030a7e2ce2011c0030ae64ff41b4833d067200c404d8049004500c600580e90282013c2a985ad048a4d7423c400ba852002a004c127000b007400480310009002600e8009006204346a3801d001201740188053006a06bc2ee83ad19da2fd40e78b45014a02ac44e8acd0ff24294870862f062a084c33a927303ce379465480cf01b2029c292837301021ddc673807880a731541d68052806b00c400e8005003a01740188035075a014c1d98003180233440e780d1014a2b5a029cb8f003e318201ac03100ba002400e8b5f18aa00d420180ea806b00c400e805d001231545a2889d0ff206542ee810d1bb601546768acd17ea0c540e791630c5e079c07c8de5019e1494209815a806300d41d983ad0062334400f8ba68063017c02b8035075a00c43a985dd01c20174018803500be0eb43a985dd23a6073c88c8849079a014c0ce8ed50e321c841c88dae80a7073c1d68003064a4ff4029821f1d9e46fc0b791e30f55014e19281a31daa1c643908053030a08e489b82c50b7d017e02e813100d200d602e8009006a007c5c2805787b2485a01ac03100ba002401a8057010e34ac0e791d30ea617741dc8ce303462d1476a8721113a029c0c787f905d6079c1098a9680af309c1dc8c4c806b00c402e8009059200d41e387530bba015c03f8ed50d6e029c5f740578ea6474c0e7884900ae017c0538ed480bf029456340579daa015c0538da080af084c8df82e0806b1d4c62685dd00fe3b5435b80a718a100c602e8009006a007c02b805f0006100c10e83b3046a1d4c2ee813107b234b487c8433020e07340e98bcd28ba0b6416d80010726) (ReplayFast.packedGroup 6 0xf447ae8ef1025a3d7a000c4130001004629a85f301d250d2000c01700120c441f387a90ee2012400e804300920c44008800107fe187c95086910251010e418839f07420e6403993fd0aa20aec83582c28023012441883e706221bf49f392e50dda1be43338011008e0acc0af82610d7e00ec2f990c30059007629a877100860f0c14282cb073e0e841cc80c122ee4ff4161817b0c524fec00e84d70be644ec2dd4043846217743b886b30dfa1bb437c8667055e0ad412f82610052026405183a3005a00d494e802f227615442c588cd113a43843178bcd1b1d00be2358dbd02b500b611885350be61b1c360865b216601ea014c02900760e6435486bf22ee4ff43699447096900a611885350be61b1c36080430cb642cc235807904b9005e20983e70012068c2d28db1062201240e2927b002e0544013c64d0be60d841cc803a802f05bc00b828500d20b2a00bc6b3168a1e6c02240098826005c18a83e700920024120824d24c6009c9fe82e307fd00263d4801700520f9c18a8231009200b46748009005e0b2c1cc80c106c222948564009802e00a402487a907ce00b43348315005e0b2c03e83990e8a0022017c6b30df242646488753008900b61f3831500920a1405d86fd0732056c23f836080530f9c18a8771009217cc017802d07ce0c5429a80290ade15cc2ba93fd02c2135403e839d00d500a62f9852507ce08c429a80490052012c2c08587035a069c02f851f27f6370c20680ba809700a42f98525062a0f9c118853500920974253804b031239640b583650afe1d143c6865b08560b2c0378708805f14941188771034616947a084870e9601442b5802b0a3e056c063846a802f104c00b808100da00ba040cb9306fa2bc2036c4130ee2020200bc0490c16005c079806d043610441f3804900760e64037917727fa0d841208cc1050a1acc37e86f909d24264113406d802e104c017c0490b4a09040798771082249ec0d181c507ce012401d828507321aa437e917706c21b4ca238dd6802f104c2f983e70ee2012404080170aea161c120805f27f600bc2539325057648b41618366802f1dc420883e704ba02042f98535002e01b49fe836106ca129c3a282f280db0f9c12e823107320e7403682cb010b009c1ff406d8092498c32d86530e8a01b2040c5f307ce08c429a804903461694028911f0ad609740408095264a152a040c3e70346097493d81c5046201246f493d1232215fc3a28361245a196c1b383a9074e037203fc41309aa0004094407d88261354165407b866209741d580798b02103203bd32d08cd01c641880710b8a171c0398551057612ac835816b1c5d01ce9fd833f27564b741d540719062192a037c399092a0d82036c0490062104426a8161059600ec035c25708d501a6060922c80cf16642ca8af880c7067c93b406186e62f2a02fd31f2642069c1b240498f5e012202ecbd9000a366202bcbcb07c22e0202ac0930c7101260038048802f107420f827d002d012602983af0091014e0038bb4809f00dc5d0401b8d62006c2034049803601d2019c01b176900be1988072803700bc00d8049005e00ca024cd37005f001c01780492356001c3d48d16807f1ebc002c0051a2a1ea40c78005007e345a024c0071a0d00ce8d680548043001c617400b8016013c54e400b8f5e0c540c7805320e6227c454889b009e163429885fb0016008410980330092066c39c9205111603e48cb87a90b1a366c6c587210f8e481a024c7a91ae100ce839889d0b1a47ec0248d6e80431ebc99b8b3f236210a2005c7af062a063c0299073113a1fe40e7804f0066177c3d4800b0426068c1d7927303ce05bc067867524de008426a846b19b60124670400b801611242048d9a801741cc44f87f5113a429444d858d0bf61cdc02b916d09360df400584211b12323a02bc0491695014e017804f875a00ce3d48033031e001c3d79073113a35cc6ba8049a1c2177c0df40338f5e00cc003818f0f5246b40244033800e00be00a8c2e8037005461f400b832a002a00ac00700ca1ea43d78033005e001c00d80148067001c00a90fb1aea00bc00a90fb006501265728d9a807f1d4c024401ba1f6006c68b40339ae6190c90b401b8bbe190c15e400f801e006c012402f802a082c88e819f07d6081488d82310bbe1ebc00380af031e41cc44e87f9010a082c0cf83eb103e4c0c11890fb09be05bc0e284e1066a4ff200ac05d0f521ebc0198015000e345a00ac02f002a015c451889d214a001c8b6818f2672228c44d9111244a485c39b89b1135e06444d9875303b60e0444f88a9113a43842cc81ed0bbe007c1a5911507c603e4423884b108a22ac414803f009e343402680531a1d013e45188a70fd2007c06a84ff082e04cc03d8302807f26c44d781911366177c01f88c11a1a013c0268d0e802b00540038a9c805f00bc019c0071a2900be02b8015000e2a7401788a3113a43843fc85990bbe35d495c834702061a6c96c914d031e363c0b78ce1019e1c642f981970aa61b3c4af8d8b08421a7c6c8402fa572063c68387531146227487087f9113644442cc85df0bf60d1c017869b25b2033c5e686b3135e343491285f30d32257c01986d91a1d012602488ba802b001c03287a9002a01760038064802b001c02b801500b30dd46824015841e44740e6902d01f2)) (q (ReplayFast.packedGroup 5 0x42002c7af009200c400280010f620eb401b8bd6800b001c3d480490066010c00280bd241a004e3db8558800b06440028315005200cc2058049001200ac13787af0086084c29d8019008e0114009803d0666016c334801f0076052c01c83a30d2a0eac32c85c5201a01040164039832200ac00280290066102c021826f0032011c33c8049062a084c29d8013007a0ccc33b8669003e052c0ae83a3075619ec01c85c5004616945f04045897e195a00cc0490cd20062021c31504de084c292804502ba4e5418a80450066001401582710322007c3d78213008605fc3984047862a09ca022c26f062a00ac0478033014200640028273008a1a5432c8042808b0c54002802b011e00cc00c82730f5e4a44021c191003e1ebc18a82130092002437c817f005a4032019c005005600ca002c02b062a09bc1098049000a002201fc05717b500ee380814d04e100ae0c8801f062a09bc109804900a200e401d82730e0200ac0ad815f018e07cc8b0402b832205fc015403b809209bc1334039805e0182019c0490012084c18a846a805f00fc01b402d800e000c0c7872100b900ae173865d038100a6024800904aa00c200fc029003e253a014c9bf001b104c2088049001208bc11582cb082208ac11686f9055e00344c04027832208bc95d401d80ca2ed200cc22d04ca003e1098049061e19d404f800f003a0a0c1368c12801f064400c800e803b0acc63b82ac802f00fc03a4009974e00245d38017027e007c6d18cd0802f2e9c00f8cd10002085a008c5dd27a5002600a8216800b498c0424001800e1ebc68a87a90002063c3908001031e41cc44e90e1002216343b88005075a0022008c7a90002063c3b8800520e62274870872114422f6a000c0070001002651085b317e90006000804919950006000877100650006344841300920004418800906220f9c3b88011008601c42b9857527fa132c197833f0c9a0a7403b85f3007601fc37e80ec80230f9c02485a51b620544013927a8003104c00b800100120c441f387a90ee2012400e8029280e08c41e1828505960ef41d0839909ca45dc9fe92a30586135c008862927f60b9c2dd4029a80e08c437e86ed0df21e9415782b504c2026405183a300ce00b435985dd005e2334067813b002622742ab886f21c22f343bd8c0d07d249d200ec01d07860a1416583a107324ff40bd401d8dfa1bb437c8667055e0ad41308028802f104c1f38009034609742d28db1000208c41888049002e08ec0d185a5038a060c02a84870ee215ac1de802a802f169493d92d1034600e411887710dfa1bb499286670cb612e402085c301e629ac01d8dbd09ce) (q (ReplayFast.packedGroup 4 0x2f540e684ff17a6002c5e8401580260044010800904aa001c0e78015156642145584015802200840e785df0012001c06981e70fee43148388d16802700040038d04801b00a40064011802a014a007c403001b001c00e400980920022005c191009900160058007000a0054578801500020dd45e5400b8b2e002c002800d0002001c583875715e10036000800700b1002e3d88d61000a002c0038b4c801700042c94005800a0c3c3d8809f22d2001c0078083000200bc5eb4005800a1ec4006811b000e013c0058b92801b0044003800c80230644109801102fe084c008850f011e149418a815b084a0124004801908d6064406381f3004d00460088005000e005c5c94011862a004400980198426012400380508027084c0248009077a0a1400980188023084c18a80490a7616943d780110ab24a742a88007009208a4992401180921ebc1148011030a008c834801a8047000403a401b832216940c2801f02fa4aa43d787b1000a006c20581910b4a084c3a58185003e060c1d187a9062a012429d929d02fa00943d78229097e00d43a386fd0dda01042f485c10b86171401183ab089e009c2734019809200241de80f5050900460c887b10f5e0c5400282130092253429d8ba317422e740318b9b00022df427d8595172a1ea45d283e10e7a) (ReplayFast.packedGroup 1 0x600040038d128003001c0078d090f5200140088021001a00040048255000e007c009801517b22f6c01f8a6d0bba4acc8428c8b0aaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30574 : (runProg 6 (evenMask 217) (s30574,get4 s30574 0) p30574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h60 h64 h78 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z7412,(R u1 Z3 1)⟩,⟨Z773,Z4510,Z773,Z773⟩,⟨(R Z1624 u87 87),(R Z5156 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5768,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z161,Z3708,Z161,Z161⟩,⟨(R u28 Z998 28),Z4774,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1890,(R Z5340 u26 26),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z6620,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨(R Z1222 u23 23),(R Z4916 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2067,Z5498,Z2067,Z2067⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6917 u16 16),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z499,(R Z4262 u26 26),Z499,Z499⟩,⟨Z1466,(R (R Z5060 u26 26) u78 78),Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R Z5615 u26 26),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z7164,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,Z7479,(R u65 Z28 65)⟩,⟨(R Z829 u78 78),Z4566,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1731,Z5206,Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z6032,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z1022,(R (R Z4815 u23 23) u87 87),Z1022,Z1022⟩,⟨Z1959,Z5365,Z1959,Z1959⟩,⟨(R u49 Z2699 49),Z6759,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z357,(R (R Z4065 u23 23) u87 87),Z357,Z357⟩,⟨(R Z1278 u26 26),Z4955,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2089 120),(R (R Z5525 u23 23) u87 87),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u60 Z2958 60),Z6940,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4316 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 Z1501 94),(R Z5083 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2269 107),Z5655,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,(R Z7302 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7618,(R u1 Z45 1)⟩,⟨Z922,Z4644,Z922,Z922⟩,⟨Z1784,(R (R Z5234 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6156,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1090 u87 87),Z4847,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1990,Z5396,Z1990,Z1990⟩,⟨(R u120 Z2763 120),Z6791,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z383,Z4104,Z383,Z383⟩,⟨(R u94 Z1350 94),(R Z4981 u26 26),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2175,(R (R Z5545 u23 23) u87 87),Z2175,Z2175⟩,⟨(R u107 Z3041 107),Z6988,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4384 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u109 Z2313 109),Z5687,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R Z7329 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7843,(R u1 Z100 1)⟩,⟨Z971,Z4745,Z971,Z971⟩,⟨Z1859,Z5276,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z6286 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z271,Z3874,Z271,Z271⟩,⟨Z1124,Z4882,Z1124,Z1124⟩,⟨Z2041,(R Z5442 u26 26),Z2041,Z2041⟩,⟨(R u120 Z2815 120),Z6870,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z406,(R Z4156 u78 78),Z406,Z406⟩,⟨(R Z1407 u92 92),Z5012,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2219 43),(R (R Z5580 u23 23) u87 87),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u109 Z3137 109),(R Z7064 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4432 u26 26),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1591,(R Z5129 u78 78),Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z5724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,(R Z7375 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z7419,(R u1 Z9 1)⟩,⟨Z808,Z4515,Z808,Z808⟩,⟨(R u94 Z1653 94),(R Z5166 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5778,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z165,Z3715,Z165,Z165⟩,⟨Z1002,(R Z4786 u26 26),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R Z5345 u26 26),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2642 60),(R Z6715 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z335,Z4004,Z335,Z335⟩,⟨Z1239,Z4925,Z1239,Z1239⟩,⟨Z2076,(R (R (R Z5511 u23 23) u26 26) u87 87),Z2076,Z2076⟩,⟨(R u120 Z2889 120),(R Z6921 u16 16),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4270,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1489 u30 30),(R Z5064 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2241 107),(R Z5623 u26 26),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7180 u16 16),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7504,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4584,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5213,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6052,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3765,Z189,Z189⟩,⟨Z1031,(R (R Z4824 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1965,Z5372,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z6767 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R Z4070 u26 26),Z365,Z365⟩,⟨Z1284,(R (R (R Z4966 u23 23) u26 26) u87 87),Z1284,Z1284⟩,⟨Z2093,(R (R Z5531 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2991,Z6944,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z556 107),Z4340,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1510,(R Z5090 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2275 107),Z5663,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z7307 u16 16),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,Z7624,(R u65 Z65 65)⟩,⟨Z927,Z4688,Z927,Z927⟩,⟨(R u107 Z1819 107),Z5252,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z6236 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z4854,Z1095,Z1095⟩,⟨Z1994,Z5410,Z1994,Z1994⟩,⟨(R u120 Z2773 120),Z6801,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z390,Z4120,Z390,Z390⟩,⟨(R Z1357 u92 92),(R Z4986 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2201,(R (R Z5551 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7024,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4398 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u109 Z2322 109),Z5697,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R Z7337 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u87 87),(R Z4751 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,Z5302,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6320,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨(R u94 Z1132 94),Z4903,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2047,Z5456,Z2047,Z2047⟩,⟨(R u120 Z2821 120),Z6875,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4172 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),Z5019,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5590 u26 26),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3147 109),Z7078,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4448 u26 26),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1601,(R Z5137 u78 78),Z1601,Z1601⟩,⟨(R u45 Z2338 45),Z5741,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3399,(R Z7381 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7429,(R u65 Z20 65)⟩,⟨Z812,Z4532,Z812,Z812⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z5177 u78 78),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5855,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z173,Z3733,Z173,Z173⟩,⟨(R u28 Z1006 28),Z4792,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1939,(R Z5351 u26 26),Z1939,Z1939⟩,⟨(R u120 Z2667 120),Z6726,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z348,Z4016,Z348,Z348⟩,⟨(R u120 Z1245 120),Z4936,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2080,(R (R (R Z5515 u23 23) u26 26) u87 87),Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R Z6927 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4293,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1493 94),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5637 u26 26),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3232 u64 64),Z7284,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,Z7555,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4592,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R (R Z5223 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2511 113),Z6077,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3793,Z194,Z194⟩,⟨(R Z1039 u92 92),(R Z4836 u26 26),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1976,Z5376,Z1976,Z1976⟩,⟨Z2731,(R Z6776 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z374 u16 16),Z4080,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1293,(R (R Z4970 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5535 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2995 u124 124),Z6963,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u28 Z568 28),(R (R (R Z4370 u23 23) u26 26) u87 87),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u94 Z1549 94),(R Z5097 u78 78),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u45 Z2300 45),Z5667,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z7318 u16 16),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7663,(R u65 Z69 65)⟩,⟨Z932,Z4732,Z932,Z932⟩,⟨Z1837,Z5260,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R Z6248 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨Z1101,Z4860,Z1101,Z1101⟩,⟨Z2008,(R (R Z5421 u23 23) u87 87),Z2008,Z2008⟩,⟨Z2780,Z6823,Z2780,Z2780⟩⟩,⟨⟨Z395,(R (R (R Z4136 u23 23) u78 78) u87 87),Z395,Z395⟩,⟨(R u28 Z1363 28),Z4997,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2205,(R (R Z5560 u23 23) u87 87),Z2205,Z2205⟩,⟨Z3105,Z7029,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4414 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1575,(R (R Z5119 u26 26) u78 78),Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z5709,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R Z7341 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z4757 u78 78),Z990,Z990⟩,⟨Z1882,(R (R Z5328 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2578 49),Z6356,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,Z3882,Z296,Z296⟩,⟨(R u94 Z1138 94),(R (R Z4908 u26 26) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2051,Z5474,Z2051,Z2051⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6885 u16 16),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z466,Z4214,Z466,Z466⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5028,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u107 Z2228 107),(R Z5597 u26 26),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,Z7103,Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),(R Z4466 u26 26),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1611,(R Z5143 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2358 109),Z5754,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3418,(R Z7390 u16 16),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7464,(R u65 Z24 65)⟩,⟨(R Z824 u78 78),Z4552,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5195 u26 26),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u128 Z2481 128),Z6000,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z179,Z3756,Z179,Z179⟩,⟨Z1016,Z4808,Z1016,Z1016⟩,⟨Z1950,Z5355,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z6734,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4048,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1254,Z4944,Z1254,Z1254⟩,⟨(R u120 Z2085 120),(R (R Z5521 u23 23) u87 87),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2946,Z6933,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z530 43),Z4310,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 Z1497 94),(R Z5078 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2249 43),(R Z5645 u26 26),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3241 128),(R Z7296 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,Z7576,(R u1 Z41 1)⟩,⟨(R Z907 u26 26),Z4620,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1779,(R (R Z5228 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z6112,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3810,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1065 u23 23),Z4841,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1986,Z5388,Z1986,Z1986⟩,⟨(R Z2755 u56 56),Z6787,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4089,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1338 94),(R (R Z4974 u23 23) u87 87),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5541 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6968,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z593,(R (R Z4376 u23 23) u87 87),Z593,Z593⟩,⟨(R u94 Z1556 94),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2309 45),Z5679,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3320,(R Z7325 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z7833,(R u1 Z89 1)⟩,⟨(R Z958 u23 23),(R (R Z4737 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1850,Z5269,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z6269 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z264,Z3862,Z264,Z264⟩,⟨Z1108,Z4868,Z1108,Z1108⟩,⟨Z2021,(R (R Z5426 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2804,Z6857,Z2804,Z2804⟩⟩,⟨⟨Z402,(R Z4144 u78 78),Z402,Z402⟩,⟨Z1398,Z5004,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3115 45),(R Z7054 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4422 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R (R Z5125 u26 26) u78 78),Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z5715,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3380,(R Z7370 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨(R u28 Z994 28),(R (R Z4770 u23 23) u87 87),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1886,(R (R Z5334 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6464,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1201,(R Z4912 u78 78),Z1201,Z1201⟩,⟨Z2058,Z5483,Z2058,Z2058⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6896,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z484 u26 26),Z4232,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5049,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2233 107),(R Z5609 u26 26),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7159,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z752,Z4492,Z752,Z752⟩,⟨(R Z1620 u87 87),(R Z5149 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2381 u78 78),Z5760,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3452,Z7405,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z7415,(R u1 Z4 1)⟩,⟨Z774,Z4512,Z774,Z774⟩,⟨Z1625,(R Z5160 u78 78),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5773,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z162,Z3710,Z162,Z162⟩,⟨Z999,Z4779,Z999,Z999⟩,⟨(R u45 Z1892 45),(R Z5341 u26 26),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6648,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z3988,Z330,Z330⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4920 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R Z2073 u56 56),Z5502,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z6918 u16 16),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨Z500,(R Z4263 u26 26),Z500,Z500⟩,⟨Z1477,(R Z5061 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R Z5616 u26 26),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u94 Z3191 94),(R Z7173 u16 16),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z7480,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z5207,Z1742,Z1742⟩,⟨(R u49 Z2502 49),(R Z6037 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z186,Z3762,Z186,Z186⟩,⟨Z1025,(R (R Z4816 u23 23) u87 87),Z1025,Z1025⟩,⟨Z1961,Z5367,Z1961,Z1961⟩,⟨(R u49 Z2700 49),(R Z6764 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z359,(R (R Z4066 u23 23) u87 87),Z359,Z359⟩,⟨(R Z1279 u26 26),Z4960,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2090,(R (R Z5526 u23 23) u87 87),Z2090,Z2090⟩,⟨(R Z2971 u26 26),Z6941,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4320 u26 26),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1503,(R Z5086 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z5657,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7303 u16 16),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7620,(R u65 Z62 65)⟩,⟨Z923,Z4648,Z923,Z923⟩,⟨(R u43 Z1789 43),(R Z5241 u26 26),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z6233 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),Z4848,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1991,Z5403,Z1991,Z1991⟩,⟨(R u120 Z2764 120),Z6794,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z384,Z4116,Z384,Z384⟩,⟨(R u94 Z1351 94),(R Z4982 u26 26),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2176,(R (R Z5546 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u107 Z3044 107),Z7016,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z613,(R (R Z4388 u23 23) u87 87),Z613,Z613⟩,⟨(R u94 Z1567 94),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u109 Z2315 109),Z5688,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7330 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7844,(R u1 Z101 1)⟩,⟨Z982,Z4746,Z982,Z982⟩,⟨Z1861,Z5284,Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z6296,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z273,Z3875,Z273,Z273⟩,⟨(R u94 Z1126 94),Z4884,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2043,Z5443,Z2043,Z2043⟩,⟨(R u120 Z2816 120),Z6871,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4160 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),Z5013,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2221 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3141 109),(R Z7066 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4434 u26 26),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1593 u23 23),(R Z5130 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2335 45),Z5730,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3393,(R Z7377 u16 16),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z7420,(R u1 Z12 1)⟩,⟨Z809,Z4516,Z809,Z809⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5170 u78 78),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨Z2435,Z5782,Z2435,Z2435⟩⟩,⟨⟨Z166,Z3716,Z166,Z166⟩,⟨(R u28 Z1003 28),Z4787,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z1925 109),(R Z5346 u26 26),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2648 60),Z6716,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z341,Z4008,Z341,Z341⟩,⟨(R u120 Z1240 120),Z4926,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2077,(R (R (R Z5512 u23 23) u26 26) u87 87),Z2077,Z2077⟩,⟨(R u49 Z2902 49),(R Z6924 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4274,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1490 u30 30),(R Z5067 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2242,(R Z5624 u26 26),Z2242,Z2242⟩,⟨(R u94 Z3202 94),(R Z7183 u16 16),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7507,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4585,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5217,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6056,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3767,Z190,Z190⟩,⟨Z1034,(R (R Z4825 u23 23) u87 87),Z1034,Z1034⟩,⟨Z1967,Z5373,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z6773 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z4076,Z366,Z366⟩,⟨Z1286,(R (R Z4967 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u120 Z2094 120),(R (R Z5532 u23 23) u87 87),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2992,Z6954,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z557 107),Z4348,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1518,(R Z5091 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2277 107),Z5664,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3300 128),(R Z7308 u16 16),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3612,Z7627,(R u65 Z66 65)⟩,⟨Z929,Z4692,Z929,Z929⟩,⟨(R u107 Z1827 107),Z5257,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z6242 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,Z4857,Z1096,Z1096⟩,⟨Z1995,(R (R (R Z5418 u23 23) u26 26) u87 87),Z1995,Z1995⟩,⟨(R u120 Z2774 120),Z6802,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z391,(R Z4124 u78 78),Z391,Z391⟩,⟨Z1360,(R Z4989 u26 26),Z1360,Z1360⟩,⟨Z2202,(R (R Z5554 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7025,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4400 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R (R Z5115 u26 26) u78 78),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7338 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R (R (R Z4754 u23 23) u78 78) u87 87),Z986,Z986⟩,⟨Z1873,Z5312,Z1873,Z1873⟩,⟨Z2574,Z6330,Z2574,Z2574⟩⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z1133,(R Z4904 u78 78),Z1133,Z1133⟩,⟨Z2048,Z5459,Z2048,Z2048⟩,⟨(R Z2839 u87 87),Z6876,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5020,Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R Z5592 u26 26),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),Z7079,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4450 u26 26),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1604,(R Z5138 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2339 45),Z5742,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3412,(R Z7383 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7430,(R u65 Z21 65)⟩,⟨Z820,Z4536,Z820,Z820⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z5181 u78 78),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5862,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3735,Z175,Z175⟩,⟨(R u28 Z1007 28),Z4798,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1943,Z5352,Z1943,Z1943⟩,⟨(R u120 Z2673 120),Z6729,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4020,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u120 Z1246 120),(R (R Z4938 u23 23) u87 87),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2081 120),(R (R (R Z5516 u23 23) u26 26) u87 87),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2930 113),(R Z6928 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨(R u94 Z1494 94),(R (R Z5075 u26 26) u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2246 43),(R Z5638 u26 26),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3234 u64 64),(R Z7293 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7558,(R u1 Z38 1)⟩,⟨Z883,Z4596,Z883,Z883⟩,⟨Z1772,(R (R Z5224 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z6082,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u92 92),(R Z4837 u26 26),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1979,Z5377,Z1979,Z1979⟩,⟨Z2734,(R Z6777 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z375 u16 16),Z4082,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1304,(R (R Z4971 u23 23) u87 87),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5536 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2998 u124 124),Z6965,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u28 Z573 28),(R (R (R Z4371 u23 23) u26 26) u87 87),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u94 Z1550 94),(R Z5101 u78 78),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 Z2301 45),Z5670,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z7320 u16 16),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7683,(R u65 Z70 65)⟩,⟨Z933,(R Z4733 u78 78),Z933,Z933⟩,⟨Z1840,Z5263,Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R Z6262 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z3859,Z261,Z261⟩,⟨Z1102,Z4861,Z1102,Z1102⟩,⟨Z2017,(R (R Z5423 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2785,Z6824,Z2785,Z2785⟩⟩,⟨⟨Z396,(R (R Z4138 u26 26) u78 78),Z396,Z396⟩,⟨(R u28 Z1365 28),Z5001,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2206,(R (R Z5564 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u45 Z3108 45),Z7032,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4416 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1576,(R (R Z5120 u26 26) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2327 109),Z5710,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3373,(R Z7345 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z991 28),(R Z4758 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1883,(R (R Z5329 u23 23) u87 87),Z1883,Z1883⟩,⟨(R u49 Z2579 49),Z6401,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3883,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1139 94),(R Z4909 u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2053,Z5476,Z2053,Z2053⟩,⟨(R u120 Z2873 120),Z6886,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z472,Z4216,Z472,Z472⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5030,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u107 Z2229 107),(R Z5606 u26 26),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3163,Z7104,Z3163,Z3163⟩⟩,⟨⟨(R Z748 u16 16),Z4476,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1614,(R Z5146 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z5755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3433,(R Z7392 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7474,(R u65 Z25 65)⟩,⟨(R Z825 u78 78),Z4554,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5197,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z6006,Z2483,Z2483⟩⟩,⟨⟨Z180,Z3758,Z180,Z180⟩,⟨Z1018,Z4811,Z1018,Z1018⟩,⟨Z1953,Z5357,Z1953,Z1953⟩,⟨(R u49 Z2687 49),Z6742,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z353,(R Z4052 u78 78),Z353,Z353⟩,⟨Z1267,Z4946,Z1267,Z1267⟩,⟨Z2086,(R (R Z5522 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u60 Z2947 60),Z6934,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u43 Z531 43),Z4312,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 Z1498 94),(R Z5079 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5652 u26 26),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u128 Z3242 128),(R Z7299 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z7584,(R u1 Z42 1)⟩,⟨(R Z908 u26 26),Z4624,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1780,(R (R Z5229 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3811,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1067,Z4842,Z1067,Z1067⟩,⟨Z1987,Z5389,Z1987,Z1987⟩,⟨(R Z2756 u56 56),Z6788,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z380,Z4092,Z380,Z380⟩,⟨(R u94 Z1339 94),(R (R Z4977 u23 23) u87 87),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5542 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3011 43),Z6974,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z602,(R (R Z4378 u23 23) u87 87),Z602,Z602⟩,⟨(R u94 Z1558 94),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2310 45),Z5681,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3321,(R Z7326 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z7834,(R u1 Z90 1)⟩,⟨(R Z959 u23 23),Z4739,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,Z5270,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z6273 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1111,Z4874,Z1111,Z1111⟩,⟨Z2028,(R (R Z5429 u23 23) u87 87),Z2028,Z2028⟩,⟨(R Z2808 u56 56),Z6863,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z403,(R Z4148 u78 78),Z403,Z403⟩,⟨Z1399,Z5007,Z1399,Z1399⟩,⟨(R u43 Z2216 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3117 45),(R Z7055 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4424 u26 26),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,(R (R Z5126 u26 26) u78 78),Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z5716,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,(R Z7371 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z158,Z3688,Z158,Z158⟩,⟨Z995,(R Z4771 u26 26),Z995,Z995⟩,⟨Z1887,(R (R Z5335 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6480,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3942,Z309,Z309⟩,⟨Z1213,(R Z4913 u78 78),Z1213,Z1213⟩,⟨Z2060,Z5489,Z2060,Z2060⟩,⟨(R u120 Z2878 120),Z6897,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z488,Z4236,Z488,Z488⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5050,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2234 107),(R Z5610 u26 26),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7160,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z758,Z4494,Z758,Z758⟩,⟨Z1621,(R Z5150 u78 78),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5762,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3454,Z7406,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7417,(R u1 Z5 1)⟩,⟨Z775,Z4513,Z775,Z775⟩,⟨(R u28 Z1630 28),(R Z5163 u78 78),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5774,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z163,Z3712,Z163,Z163⟩,⟨(R u28 Z1000 28),Z4783,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u45 Z1904 45),(R Z5342 u26 26),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨Z331,(R (R Z3996 u23 23) u87 87),Z331,Z331⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z4923 u23 23) u87 87),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2074 u56 56),(R (R (R Z5509 u23 23) u26 26) u87 87),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2885 120),(R Z6919 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z501,(R Z4264 u26 26),Z501,Z501⟩,⟨(R Z1487 u30 30),(R Z5062 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2239 107),(R Z5617 u26 26),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R Z7175 u16 16),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,Z7483,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4570,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,(R (R Z5208 u23 23) u87 87),Z1752,Z1752⟩,⟨(R u49 Z2505 49),(R Z6040 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z1027,(R (R Z4820 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1962,Z5368,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6765 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R (R Z4067 u23 23) u87 87),Z360,Z360⟩,⟨Z1281,Z4961,Z1281,Z1281⟩,⟨(R u120 Z2091 120),(R (R Z5527 u23 23) u87 87),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2979,Z6942,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z551 107),Z4324,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1505,(R Z5087 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2272 107),Z5658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3294 128),(R Z7304 u16 16),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3606,Z7621,(R u65 Z63 65)⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨(R u107 Z1815 107),Z5247,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z6234 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3820,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1093,Z4849,Z1093,Z1093⟩,⟨Z1992,Z5406,Z1992,Z1992⟩,⟨(R u120 Z2771 120),Z6795,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z387,Z4117,Z387,Z387⟩,⟨(R u94 Z1352 94),(R Z4983 u26 26),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2177,(R (R Z5549 u23 23) u87 87),Z2177,Z2177⟩,⟨(R u107 Z3045 107),Z7022,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4392 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u94 (R Z1568 u78 78) 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u109 Z2316 109),Z5693,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z7332 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,Z7846,(R u65 Z115 65)⟩,⟨(R Z983 u87 87),Z4749,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,Z5287,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6300,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨Z1127,Z4892,Z1127,Z1127⟩,⟨Z2044,Z5449,Z2044,Z2044⟩,⟨(R u120 Z2818 120),Z6872,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4166 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),Z5014,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5588 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3143 109),Z7076,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4438 u26 26),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1594 u23 23),(R Z5132 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2336 45),Z5731,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3395,(R Z7378 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7421,(R u1 Z18 1)⟩,⟨Z810,Z4520,Z810,Z810⟩,⟨Z1659,(R Z5171 u78 78),Z1659,Z1659⟩,⟨(R Z2457 u16 16),Z5788,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z167,Z3718,Z167,Z167⟩,⟨(R u28 Z1004 28),Z4789,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z1930 109),(R Z5347 u26 26),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2651 u56 56),Z6717,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z344,Z4010,Z344,Z344⟩,⟨(R u120 Z1243 120),Z4927,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2078 120),(R (R (R Z5513 u23 23) u26 26) u87 87),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2921 113),(R Z6925 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4276,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1491 u30 30),(R Z5071 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2243 43),(R Z5626 u26 26),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u94 Z3204 94),(R Z7184 u16 16),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7517,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4586,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5221,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6070,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3773,Z192,Z192⟩,⟨(R Z1036 u92 92),(R Z4828 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1968,Z5374,Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z6774 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z369,Z4077,Z369,Z369⟩,⟨Z1287,(R (R Z4968 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u120 Z2095 120),(R (R Z5533 u23 23) u87 87),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z2993 u124 124),Z6959,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4368,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u94 Z1546 94),(R Z5094 u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2294 u124 124),Z5665,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7315 u16 16),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7628,(R u65 Z67 65)⟩,⟨Z930,Z4704,Z930,Z930⟩,⟨(R u107 Z1828 107),Z5258,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z6244 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,Z4858,Z1098,Z1098⟩,⟨Z1996,(R (R Z5419 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u120 Z2775 120),Z6803,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z392,(R Z4126 u78 78),Z392,Z392⟩,⟨(R u28 Z1361 28),(R Z4990 u26 26),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2203,(R (R Z5557 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7027,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z618,(R (R Z4402 u23 23) u87 87),Z618,Z618⟩,⟨Z1572,(R (R Z5117 u26 26) u78 78),Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z5701,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R Z7339 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u87 87),(R (R Z4755 u26 26) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,(R (R Z5313 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2575,Z6332,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1135 94),(R Z4905 u78 78),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2049,Z5463,Z2049,Z2049⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6879,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨(R u28 Z1418 28),Z5023,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2226 107),(R Z5593 u26 26),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),Z7101,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z724,(R Z4452 u26 26),Z724,Z724⟩,⟨Z1608,(R Z5139 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2356 109),Z5745,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3415,(R Z7386 u16 16),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7432,(R u65 Z22 65)⟩,⟨Z821,Z4548,Z821,Z821⟩,⟨Z1678,(R Z5182 u78 78),Z1678,Z1678⟩,⟨(R u128 Z2477 128),Z5956,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z176,Z3739,Z176,Z176⟩,⟨Z1008,(R (R Z4799 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1946,Z5353,Z1946,Z1946⟩,⟨(R Z2678 u124 124),(R Z6732 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z350 u87 87),Z4032,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u120 Z1247 120),Z4942,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2083 120),(R (R (R Z5519 u23 23) u26 26) u87 87),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2937 113),(R Z6929 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4295,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1495 94),(R Z5076 u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2247 43),(R Z5641 u26 26),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3235 u64 64),(R Z7294 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,Z7570,(R u1 Z39 1)⟩,⟨(R Z904 u26 26),Z4600,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1774,(R (R Z5225 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z6088,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1041 u92 92),Z4839,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1982,Z5380,Z1982,Z1982⟩,⟨Z2751,Z6779,Z2751,Z2751⟩⟩,⟨⟨(R Z377 u16 16),Z4084,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1305,(R (R Z4972 u23 23) u87 87),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5537 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z6966,Z2999,Z2999⟩⟩,⟨⟨(R u28 Z579 28),(R (R (R Z4372 u23 23) u26 26) u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u94 Z1552 94),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 Z2307 45),Z5671,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,(R Z7321 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,Z7808,(R u65 Z71 65)⟩,⟨Z934,Z4734,Z934,Z934⟩,⟨Z1841,Z5267,Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R Z6264 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z3860,Z262,Z262⟩,⟨Z1105,Z4866,Z1105,Z1105⟩,⟨Z2018,(R (R Z5424 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨Z400,(R (R Z4140 u26 26) u78 78),Z400,Z400⟩,⟨(R u28 Z1366 28),Z5002,(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨(R u43 Z2212 43),(R (R Z5565 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3111 45),Z7034,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4418 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R (R Z5121 u26 26) u78 78),Z1578,Z1578⟩,⟨(R u109 Z2328 109),Z5711,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,(R Z7348 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z4762 u78 78),Z992,Z992⟩,⟨Z1884,(R (R Z5330 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2588 49),Z6404,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1140,(R Z4910 u78 78),Z1140,Z1140⟩,⟨Z2054,Z5481,Z2054,Z2054⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6888,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z477,Z4220,Z477,Z477⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5035,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2230 107),(R Z5607 u26 26),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3179 u64 64),Z7152,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4484,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,(R Z5147 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2361 109),Z5756,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3434,(R Z7393 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7476,(R u65 Z26 65)⟩,⟨(R Z826 u78 78),Z4556,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5198,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z6008,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1019,(R (R (R Z4813 u23 23) u26 26) u87 87),Z1019,Z1019⟩,⟨Z1955,Z5362,Z1955,Z1955⟩,⟨(R u49 Z2688 49),Z6743,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨(R Z1275 u26 26),Z4947,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2087 120),(R (R Z5523 u23 23) u87 87),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2952,Z6935,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4313 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1499 94),(R Z5080 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2251 43),Z5653,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3244 128),(R Z7300 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7607,(R u1 Z43 1)⟩,⟨Z920,Z4626,Z920,Z920⟩,⟨Z1781,(R (R Z5230 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z6124,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1068 u23 23),Z4843,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1988,Z5391,Z1988,Z1988⟩,⟨(R Z2757 u56 56),Z6789,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z381,Z4100,Z381,Z381⟩,⟨(R u94 Z1340 94),(R (R Z4978 u23 23) u87 87),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2155,(R (R Z5543 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z6978,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z606,(R (R Z4380 u23 23) u87 87),Z606,Z606⟩,⟨(R u94 Z1560 94),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2311 45),Z5682,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3322,(R Z7327 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7838,(R u1 Z91 1)⟩,⟨Z960,Z4740,Z960,Z960⟩,⟨Z1856,Z5271,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6278 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1114,Z4878,Z1114,Z1114⟩,⟨Z2032,(R (R Z5430 u23 23) u87 87),Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u56 56),Z6864,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z404,(R Z4150 u78 78),Z404,Z404⟩,⟨Z1403,Z5010,Z1403,Z1403⟩,⟨(R u43 Z2217 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3119 45),(R Z7056 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4426 u26 26),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,(R Z5127 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z5720,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3388,(R Z7372 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3696,Z159,Z159⟩,⟨Z996,Z4772,Z996,Z996⟩,⟨Z1888,(R (R Z5338 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u113 Z2613 113),Z6612,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3976,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1215,(R Z4914 u78 78),Z1215,Z1215⟩,⟨Z2062,Z5493,Z2062,Z2062⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6898,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z489,Z4248,Z489,Z489⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5057 u78 78),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2235 107),(R Z5611 u26 26),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3183 u30 30),Z7161,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z764,Z4496,Z764,Z764⟩,⟨(R Z1622 u87 87),(R Z5151 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5766,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3455,Z7408,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z7418,(R u1 Z8 1)⟩,⟨Z776,Z4514,Z776,Z776⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5164 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5777,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z164,Z3713,Z164,Z164⟩,⟨Z1001,(R (R Z4785 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R Z5344 u26 26),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2636 60),Z6696,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z333,(R Z4000 u26 26),Z333,Z333⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4924 u26 26),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R Z2075 u56 56),(R (R (R Z5510 u23 23) u26 26) u87 87),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z6920 u16 16),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z505,Z4268,Z505,Z505⟩,⟨(R Z1488 u30 30),(R Z5063 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2240 107),(R Z5619 u26 26),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7176 u16 16),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z7484,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4572,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5211,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6044,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3764,Z188,Z188⟩,⟨Z1028,(R (R Z4821 u23 23) u87 87),Z1028,Z1028⟩,⟨Z1964,Z5371,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z6766 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R (R Z4068 u23 23) u87 87),Z363,Z363⟩,⟨Z1283,Z4965,Z1283,Z1283⟩,⟨(R u120 Z2092 120),(R (R Z5530 u23 23) u87 87),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2982,Z6943,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z554 107),Z4336,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1509,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2273 107),Z5662,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R Z7305 u16 16),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,Z7623,(R u65 Z64 65)⟩,⟨Z926,Z4686,Z926,Z926⟩,⟨(R u107 Z1818 107),Z5248,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z6235 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1094 u87 87),Z4851,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1993,Z5407,Z1993,Z1993⟩,⟨(R u120 Z2772 120),Z6800,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z388,Z4119,Z388,Z388⟩,⟨Z1353,(R Z4985 u26 26),Z1353,Z1353⟩,⟨Z2178,(R (R Z5550 u23 23) u87 87),Z2178,Z2178⟩,⟨(R Z3047 u124 124),Z7023,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4396 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2317 109),Z5696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,(R Z7336 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,Z7849,(R u65 Z116 65)⟩,⟨(R Z984 u87 87),Z4750,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,Z5301,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6304,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨(R u94 Z1129 94),Z4896,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2046,Z5453,Z2046,Z2046⟩,⟨(R u120 Z2819 120),Z6874,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z5016,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5589 u26 26),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z7077,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4440 u26 26),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1599,(R Z5133 u78 78),Z1599,Z1599⟩,⟨(R u45 Z2337 45),Z5738,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3397,(R Z7379 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7426,(R u65 Z19 65)⟩,⟨Z811,Z4524,Z811,Z811⟩,⟨(R u128 Z1660 128),(R Z5172 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5830,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3719,Z172,Z172⟩,⟨Z1005,Z4790,Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z5350 u26 26),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2661 120),Z6725,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4012,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1244,Z4932,Z1244,Z1244⟩,⟨Z2079,(R (R (R Z5514 u23 23) u26 26) u87 87),Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z6926 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4284,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,(R Z5072 u78 78),Z1492,Z1492⟩,⟨(R u43 Z2244 43),(R Z5631 u26 26),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3211,(R Z7186 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,Z7552,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R (R (R Z5222 u23 23) u26 26) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6072,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z193,Z3774,Z193,Z193⟩,⟨(R Z1037 u92 92),(R Z4830 u26 26),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1975,Z5375,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6775 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,Z4079,Z372,Z372⟩,⟨Z1292,(R (R Z4969 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2097,(R (R Z5534 u23 23) u87 87),Z2097,Z2097⟩,⟨(R Z2994 u124 124),Z6960,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z565,(R (R (R Z4369 u23 23) u26 26) u87 87),Z565,Z565⟩,⟨(R u94 Z1547 94),(R Z5096 u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2299 45),Z5666,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7316 u16 16),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7662,(R u65 Z68 65)⟩,⟨Z931,Z4708,Z931,Z931⟩,⟨Z1833,Z5259,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6245 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z1099,Z4859,Z1099,Z1099⟩,⟨Z2006,(R (R Z5420 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u120 Z2776 120),Z6812,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z393,(R (R (R Z4134 u23 23) u78 78) u87 87),Z393,Z393⟩,⟨(R u28 Z1362 28),Z4992,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2204,(R (R Z5558 u23 23) u87 87),Z2204,Z2204⟩,⟨(R (R u60 Z3073 60) u64 64),Z7028,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4404 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1573,(R (R Z5118 u26 26) u78 78),Z1573,Z1573⟩,⟨(R u109 Z2325 109),Z5708,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R Z7340 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R Z4756 u78 78),Z989,Z989⟩,⟨Z1879,(R (R (R Z5327 u23 23) u26 26) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6336,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1136 94),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2050,Z5473,Z2050,Z2050⟩,⟨(R u120 Z2870 120),Z6881,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z459,(R (R Z4200 u23 23) u87 87),Z459,Z459⟩,⟨(R u28 Z1419 28),Z5024,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2227 107),(R Z5596 u26 26),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3153,Z7102,Z3153,Z3153⟩⟩,⟨⟨(R Z746 u16 16),(R Z4464 u26 26),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1610,(R Z5140 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2357 109),Z5753,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,(R Z7388 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7440,(R u65 Z23 65)⟩,⟨Z822,Z4550,Z822,Z822⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5194 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2480 128),Z5972,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z178,Z3741,Z178,Z178⟩,⟨(R u28 Z1009 28),Z4802,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1949,Z5354,Z1949,Z1949⟩,⟨Z2681,Z6733,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),Z4044,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1248 u87 87),Z4943,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2084,(R (R (R Z5520 u23 23) u26 26) u87 87),Z2084,Z2084⟩,⟨Z2942,(R Z6930 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z525 43),Z4296,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 Z1496 94),(R Z5077 u78 78),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5642 u26 26),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3236 u64 64),(R Z7295 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,Z7574,(R u1 Z40 1)⟩,⟨Z906,Z4616,Z906,Z906⟩,⟨Z1775,(R (R Z5226 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z6106 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1042,Z4840,Z1042,Z1042⟩,⟨Z1984,Z5381,Z1984,Z1984⟩,⟨Z2754,Z6781,Z2754,Z2754⟩⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1306,(R (R Z4973 u23 23) u87 87),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5540 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6967,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4374 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1554 94),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2308 45),Z5673,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,(R Z7324 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z7824,Z87⟩,⟨(R Z957 u23 23),Z4736,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1849,Z5268,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6265 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨Z1107,Z4867,Z1107,Z1107⟩,⟨Z2020,(R (R Z5425 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2801,Z6834,Z2801,Z2801⟩⟩,⟨⟨Z401,(R Z4142 u78 78),Z401,Z401⟩,⟨Z1397,Z5003,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3113 45),(R Z7053 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4420 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,(R (R Z5122 u26 26) u78 78),Z1579,Z1579⟩,⟨Z2329,Z5712,Z2329,Z2329⟩,⟨Z3378,(R Z7349 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z139,Z139⟩,⟨Z993,(R Z4766 u78 78),Z993,Z993⟩,⟨Z1885,(R (R Z5331 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3885,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1144,(R Z4911 u78 78),Z1144,Z1144⟩,⟨Z2056,Z5482,Z2056,Z2056⟩,⟨(R u128 (R u120 Z2875 120) 128),Z6895,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R Z483 u26 26),Z4224,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u28 Z1430 28),Z5042,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2232 107),(R Z5608 u26 26),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7158,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z750,Z4490,Z750,Z750⟩,⟨(R Z1619 u87 87),(R Z5148 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2363 109),Z5759,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3451,Z7399,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z7477,(R u65 Z27 65)⟩,⟨(R Z827 u78 78),Z4560,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5199,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z6012,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z1021,(R (R Z4814 u23 23) u87 87),Z1021,Z1021⟩,⟨Z1956,Z5363,Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6758,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z356,Z4058,Z356,Z356⟩,⟨(R Z1276 u26 26),(R (R Z4952 u23 23) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2088,(R (R Z5524 u23 23) u87 87),Z2088,Z2088⟩,⟨(R u60 Z2957 60),Z6938,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4315 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 Z1500 94),(R Z5082 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5654,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 Z3246 128),(R Z7301 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,Z7608,(R u1 Z44 1)⟩,⟨Z921,Z4628,Z921,Z921⟩,⟨Z1782,(R (R Z5233 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2519 113),Z6140,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1089 u87 87),Z4844,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1989,Z5395,Z1989,Z1989⟩,⟨Z2759,Z6790,Z2759,Z2759⟩⟩,⟨⟨Z382,Z4102,Z382,Z382⟩,⟨Z1342,(R Z4979 u26 26),Z1342,Z1342⟩,⟨Z2170,(R (R Z5544 u23 23) u87 87),Z2170,Z2170⟩,⟨(R u107 Z3037 107),Z6987,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z609,(R (R Z4382 u23 23) u87 87),Z609,Z609⟩,⟨(R u94 Z1563 94),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 Z2312 45),Z5686,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3323,(R Z7328 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7840,(R u1 Z92 1)⟩,⟨Z970,Z4741,Z970,Z970⟩,⟨Z1858,Z5275,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z6280 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u94 Z1123 94),Z4881,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2035,(R Z5435 u26 26),Z2035,Z2035⟩,⟨(R (R Z2810 u23 23) u56 56),Z6869,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z405,(R Z4152 u78 78),Z405,Z405⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨(R u43 Z2218 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3121 45),(R Z7062 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4430 u26 26),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,(R Z5128 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2333 45),Z5723,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3390,(R Z7373 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z160,Z3707,Z160,Z160⟩,⟨(R u28 Z997 28),Z4773,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1889,(R (R Z5339 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u113 Z2614 113),Z6616,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z3980 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,(R Z4915 u78 78),Z1218,Z1218⟩,⟨Z2064,Z5494,Z2064,Z2064⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z6901 u16 16),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z495,(R Z4261 u26 26),Z495,Z495⟩,⟨(R u28 (R Z1434 u26 26) 28),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u28 (R Z1434 u26 26) 28),(R u28 (R Z1434 u26 26) 28)⟩,⟨(R u107 Z2236 107),(R Z5612 u26 26),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7163,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z772,Z4508,Z772,Z772⟩,⟨(R Z1623 u87 87),(R Z5155 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5767,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3456,Z7411,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30574 ok30574)
