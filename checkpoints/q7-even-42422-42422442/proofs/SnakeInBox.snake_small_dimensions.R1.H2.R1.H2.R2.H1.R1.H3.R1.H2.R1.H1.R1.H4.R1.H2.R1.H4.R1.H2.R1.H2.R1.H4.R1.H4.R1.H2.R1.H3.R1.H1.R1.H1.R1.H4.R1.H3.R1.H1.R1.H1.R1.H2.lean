import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s39263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139105067245757) (lf 134151156957240) (lf 90117)) (node (lf 105014032031887) (lf 11275624488) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001394393259) (lf 819741997895434270) (lf 138001394393259) (lf 138001394393259)) (node (lf 761931) (lf 116009886548010) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3178789) (lf 855780697364103206) (lf 110510650499207)) (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181895) (lf 9371756731943835041836) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 127558315638888) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124972175) (lf 3457359) (lf 134153036005432) (lf 113810124972175)) (node (lf 97318390243469) (lf 954846689523630104) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1008906378532094006) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227))) (node (node (lf 14295670917) (lf 107212987195422) (lf 14295670917) (lf 14295670917)) (node (lf 8929061901273753084066) (lf 8265096191712208519192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229322191048) (lf 123158993305676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329169461) (lf 104463134556174) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 17114783983) (lf 1062977066146562152) (lf 1335443)) (node (lf 352291) (lf 918841538581725238) (lf 352291) (lf 352291)) (node (lf 103916332548268) (lf 112160789856286) (lf 103916332548268) (lf 103916332548268)) (node (lf 2056415) (lf 116009483042852) (lf 2056415) (lf 2056415))) (node (node (lf 2885787659) (lf 3162419) (lf 8781713119864653971494) (lf 2885787659)) (node (lf 128104447402149) (lf 711647907975233552) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 112161729380396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3490139) (lf 1099008064067895404) (lf 26939175837705)) (node (lf 3288686607) (lf 7822176175558769311768) (lf 3288686607) (lf 3288686607)) (node (lf 8707800064226900869260) (lf 918836583665762362) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 6493992581253686394892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 1144021517400522768) (lf 10268893319) (lf 10268893319)) (node (lf 16443154611) (lf 810740295393411100) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262509879364) (lf 138553498501216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298262528114529304756) (lf 1044925284241702948) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 9002776810074652622884) (lf 13221601413)) (node (lf 125905692598437) (lf 954865386523361338) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926222979120) (lf 7822230227550390878248) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241820701) (lf 122608164356138) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740957921293) (lf 3359035) (lf 8707664940288851722288) (lf 24740957921293)) (node (lf 3959775243) (lf 94567664025616) (lf 3959775243) (lf 3959775243)) (node (lf 8560262142083443769540) (lf 9371765743541136310324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817679) (lf 3211625) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362477609) (lf 6862999526919656341528) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 9371954898024021098554) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930598572) (lf 8707655913298387664908) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10805780631) (lf 109964249595932) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322663) (lf 100059853537308) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 1004417075240370184) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023669) (lf 801734202898137130) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 9002812838871671652388) (lf 11208417415)) (node (lf 100616656707719) (lf 13423370312) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 1144006672785080360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1044957721042681906) (lf 1843423) (lf 1843423))) (node (node (lf 774698310208405636) (lf 3293509) (lf 103366038847538) (lf 774698310208405636)) (node (lf 59926403964941) (lf 109960827043856) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 8265096207105371308084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 7674638242969750470664) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 63225878470707) (lf 9371783742546483036184) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412305) (lf 1135023662652096576) (lf 53331750412305) (lf 53331750412305)) (node (lf 131407344877774) (lf 747685508603494414) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12550627475) (lf 918841536971112478) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 14227767324) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 1071979316256817164) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 1044931881311469616) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1106053) (lf 16980484285) (lf 127555966599272) (lf 1106053)) (node (lf 8191210140627843072142) (lf 1144008874291871788) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911211163) (lf 837756396404949022) (lf 105015911211163) (lf 105015911211163)) (node (lf 679963) (lf 14161510560) (lf 679963) (lf 679963))) (node (node (lf 92919001325701) (lf 3309861) (lf 801731996895559718) (lf 92919001325701)) (node (lf 31339370061861) (lf 16912769148) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 100067101294636) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 130856850522222) (lf 1876163) (lf 1876163))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 1062957271447273528) (lf 7600770206283894702214)) (node (lf 130304007577741) (lf 6198817661073102192664) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 109963377180726) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960523) (lf 738678309214519308) (lf 7449960523) (lf 7449960523))) (node (node (lf 954862087250788484) (lf 107212047613968) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1482805) (lf 9298167903037351002136) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 139651667968076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662549) (lf 1071960074937548814) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 872488965) (lf 140204310388927) (lf 6494001601647080685604) (lf 872488965)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 138551150149804) (lf 113260301500446) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728667) (lf 1044957720103157796) (lf 1728667) (lf 1728667))) (node (node (lf 11476770955) (lf 3391797) (lf 8707655929791062081578) (lf 11476770955)) (node (lf 97318121808009) (lf 9663905808) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 9371900847131911159852) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 6493893499862860808200) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449485327) (lf 9371702677753190219800) (lf 7449485327) (lf 7449485327)) (node (lf 1695823) (lf 1144016568389730362) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 8707601870102859120652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546503) (lf 1008913529116033048) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 954855485616750620) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 950336496316022792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 765703206855852070) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1105927) (lf 3293449) (lf 7674638258362913259556) (lf 1105927)) (node (lf 125906229502117) (lf 12482797626) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926222979120) (lf 819747495453573160) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305045) (lf 1004400585250062384) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3350935) (lf 936845484885475376) (lf 42334217805837)) (node (lf 129205167038635) (lf 819734301314039824) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 8264979113515059462196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 846766899026231304) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 3178861) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416572945) (lf 98966247473176) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532684431) (lf 954873077803057216) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 103363488710668) (lf 1957999) (lf 1957999))) (node (node (lf 972865490711134344) (lf 286748) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107986125593821334) (lf 12482723868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 122606285062156) (lf 1777815) (lf 1777815)) (node (lf 1908953) (lf 882798996190953514) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13745036271623) (lf 3375389) (lf 1071946878650089508) (lf 13745036271623)) (node (lf 819747502366670982) (lf 13826023502) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713432342661) (lf 116559507521576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 14966816824) (lf 1843297) (lf 1843297))) (node (node (lf 918828891447050372) (lf 3408201) (lf 1098981675117740082) (lf 918828891447050372)) (node (lf 59926403915789) (lf 9298077826646756917264) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 9298167918430513791028) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621353597059760168) (lf 9002812823478508863496) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10109185075051814371347) (lf 3391869) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 92487031301390908245950482) (lf 1008889885857677336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 16912449600) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 103364831592462) (lf 1990771) (lf 1990771))) (node (node (lf 1279072873654468620) (lf 10940039198) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1414197357163462698) (lf 17046683676) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 6510288921) (lf 1004393985898496014) (lf 6510288921) (lf 6510288921)) (node (lf 17114816699) (lf 97867272749106) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 114361961283664) (lf 1597573)) (node (lf 123705863954577) (lf 837768497676632116) (lf 123705863954577) (lf 123705863954577)) (node (lf 9224227824150620029082) (lf 918821190502973470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608356753915930) (lf 130852622024787) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261177481) (lf 3162411) (lf 1044926379994841126) (lf 110512261177481)) (node (lf 57728185999397) (lf 17046986878) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 8264979109117012951084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 130856850538606) (lf 1892547) (lf 1892547))) (node (node (lf 927828394254614662) (lf 3490133) (lf 130854635929710) (lf 927828394254614662)) (node (lf 130304812884109) (lf 8264852997332330070040) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 113261912113206) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 87970325921804) (lf 16846266603) (lf 16846266603))) (node (node (lf 1677910035) (lf 79169334018064) (lf 1677910035) (lf 1677910035)) (node (lf 64325255864357) (lf 756691601501437980) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 123159127523406) (lf 1745107) (lf 1745107)) (node (lf 16980549861) (lf 765702107344224292) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630618117) (lf 2072801) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 24741763391493) (lf 12215148598) (lf 24741763391493) (lf 24741763391493)) (node (lf 140200551833759) (lf 9371954882630858309662) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 1099000915631702052) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624270987) (lf 3408183) (lf 103365501976618) (lf 13624270987)) (node (lf 792726454291169416) (lf 86871082516496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035269) (lf 6863008549512073887796) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 747685508200841224) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449403407) (lf 7379472332187444281368) (lf 7449403407) (lf 7449403407)) (node (lf 100948774286038799349235726) (lf 112162668904506) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 6567806579146423091212) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 11437233557518980268054) (lf 918828887084204060) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 729111) (lf 1004393985495842824) (lf 729111) (lf 729111)) (node (lf 2089207) (lf 103365234393126) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 801730897383931940) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 112163272884288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 837761893963087912) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 122608164405296) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017453136398098436) (lf 3473729) (lf 104466222546992) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 9371783738148436525072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7181295691) (lf 12080119860) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 6494001586253917896712) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773257) (lf 3162479) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879678120) (lf 7822239225953552613400) (lf 11879678120) (lf 11879678120)) (node (lf 8781650092566125265038) (lf 13690830912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735143) (lf 104466222252044) (lf 8523735143) (lf 8523735143))) (node (node (lf 1946378251) (lf 138551552344092) (lf 1946378251) (lf 1946378251)) (node (lf 31339772813353) (lf 524316) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827015) (lf 1004399483322499084) (lf 1827015) (lf 1827015)) (node (lf 8389615723) (lf 1071950180540858410) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 40133852274697) (lf 3490077) (lf 1098981674178215972) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 14227767363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 139649252048936) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 129757338239032) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 43432789811215) (lf 3539273) (lf 9003074055346641010738) (lf 43432789811215)) (node (lf 130304007577771) (lf 9371954874934276915216) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 837769590544482358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353596925313064) (lf 936852085713534984) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 133602945179827) (lf 7527172385566955733016) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858316945) (lf 116561655005256) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880243) (lf 1098966279539032078) (lf 16577880243) (lf 16577880243))) (node (node (lf 156136825397260) (lf 1135014319085289502) (lf 156136825397260) (lf 156136825397260)) (node (lf 105016045559987) (lf 8264898036627138740254) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 122608164126734) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 1098976176351641650) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597575) (lf 1720444884563640414) (lf 1098986071956291652) (lf 1597575)) (node (lf 123156108132496) (lf 1144013272338382900) (lf 123156108132496) (lf 123156108132496)) (node (lf 103916399665325) (lf 1134993975837982750) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056413) (lf 1004396186398179364) (lf 2056413) (lf 2056413))) (node (node (lf 7379454313395251101828) (lf 3457327) (lf 1062952877293404198) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 6641512492847125954576) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 8265042159511796252716) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 1062977070374420584) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 3473751) (lf 1062963873886077008) (lf 44531361898509)) (node (lf 8707709976289488486540) (lf 6715371531134182948888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 123157516910646) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1044923083876270092) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080563219) (lf 10939924496) (lf 2080563219) (lf 2080563219)) (node (lf 12685058227) (lf 927828389891653660) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 103365100175396) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 6567806592340562624548) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044446) (lf 94569274638376) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389402717) (lf 122608164323366) (lf 8389402717) (lf 8389402717))) (node (node (lf 1155085) (lf 3178809) (lf 104466222497834) (lf 1155085)) (node (lf 1044931881915941000) (lf 8264898028930557345808) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595131529) (lf 7600878312461798129716) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 103364831543304) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992841) (lf 3228003) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 116560715481146) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 6567833600744187363340) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261056277933662230) (lf 92369915805724) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 105015642841255) (lf 98960341893148) (lf 105015642841255) (lf 105015642841255)) (node (lf 778263) (lf 122604673761288) (lf 778263) (lf 778263)) (node (lf 16577880247) (lf 1062940782262845478) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 7674647265562168016932) (lf 13355786375)) (node (lf 3691323431) (lf 548928) (lf 3691323431) (lf 3691323431)) (node (lf 1613893) (lf 918826688061112360) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1062972119417978928) (lf 794719) (lf 794719))) (node (node (lf 95117487743109) (lf 3178821) (lf 882809992380973104) (lf 95117487743109)) (node (lf 26941055131661) (lf 9664200720) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 9371846808334429126708) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 8560036922513145774088) (lf 15638257863) (lf 15638257863))) (node (node (lf 6493974569610265067656) (lf 3195253) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 837753097870065688) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1008919572671742016) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 1071960074803331084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959644171) (lf 819744752982736926) (lf 3959644171) (lf 3959644171)) (node (lf 31339772715033) (lf 954875276826345500) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 122608298328076) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 103365905481776) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 9003083054849314373668) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1144030866671910996) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101206689) (lf 14161526972) (lf 15101206689) (lf 15101206689))) (node (node (lf 87420906365067) (lf 3490125) (lf 114361826410552) (lf 87420906365067)) (node (lf 103915460059277) (lf 819738698689249304) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 9371783759039157452854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241449) (lf 7674728314962298044424) (lf 15638241449) (lf 15638241449))) (node (node (lf 14295670931) (lf 3441023) (lf 14295670931) (lf 14295670931)) (node (lf 133603213631667) (lf 112160387203096) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 138551887888456) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 846773496498749454) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1288081172555055118) (lf 837761900606865448) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 103916399648939) (lf 7600869293167915466782) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 1071979316391034894) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065690716) (lf 114359947362360) (lf 1711436586065690716) (lf 1711436586065690716)))))) (node (node (node (node (node (lf 155653) (lf 139105067180221) (lf 12752224416) (lf 155653)) (node (lf 8191075032088930599054) (lf 13087604776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276715) (lf 7822239229252087496734) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 122606956314666) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325703) (lf 3195173) (lf 7674638259462424887334) (lf 92919001325703)) (node (lf 31338833174537) (lf 1135030264486920288) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 7379517379178834346028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 129754989428819) (lf 1892581) (lf 1892581))) (node (node (lf 113810124955787) (lf 3539279) (lf 114361960628280) (lf 113810124955787)) (node (lf 130304007577765) (lf 10200776728) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 12214337590) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 6493893502061884063756) (lf 7449976939) (lf 7449976939))) (node (node (lf 98966248243332) (lf 116561319460899) (lf 98966248243332) (lf 98966248243332)) (node (lf 8929043885775664726162) (lf 116558433779736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 941365585509941392) (lf 9298167931624653324364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13724936101522781798452) (lf 936826793187803150) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1597587) (lf 17114783935) (lf 1099005863165591656) (lf 1597587)) (node (lf 417827) (lf 954863182198259747) (lf 417827) (lf 417827)) (node (lf 138551150198964) (lf 9298077834343338311710) (lf 138551150198964) (lf 138551150198964)) (node (lf 1826971) (lf 122606552809508) (lf 1826971) (lf 1826971))) (node (node (lf 2885804043) (lf 3227955) (lf 6567833617236861780010) (lf 2885804043)) (node (lf 97318121824393) (lf 756683904920027152) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 113261241024556) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3539291) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449485355) (lf 8264898033328603856920) (lf 7449485355) (lf 7449485355)) (node (lf 8707854109071898132620) (lf 954865381221597242) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 6567779557548658819084) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 107212584484888) (lf 12282175639) (lf 12282175639)) (node (lf 12685058213) (lf 819747494782369820) (lf 12685058213) (lf 12685058213)) (node (lf 16443449557) (lf 139653010145376) (lf 16443449557) (lf 16443449557)) (node (lf 2023543) (lf 1062939682751217700) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1351813) (lf 3178761) (lf 6567833613938326896676) (lf 1351813)) (node (lf 99517145063557) (lf 954870335869190202) (lf 99517145063557) (lf 99517145063557)) (node (lf 21475369016) (lf 8264952085320225423400) (lf 21475369016) (lf 21475369016)) (node (lf 8389369933) (lf 122608298573866) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143965709) (lf 3391803) (lf 9002812845468741419056) (lf 42333143965709)) (node (lf 7181131819) (lf 810727102059282448) (lf 7181131819) (lf 7181131819)) (node (lf 7969930299079227113608) (lf 837768491032854580) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3228009) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477585) (lf 810731500105793560) (lf 4362477585) (lf 4362477585)) (node (lf 131405532717255) (lf 138550948364346) (lf 131405532717255) (lf 131405532717255)) (node (lf 1067481769849749676) (lf 801717703244398604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893321) (lf 116559171977244) (lf 10268893321) (lf 10268893321)) (node (lf 855784546461073558) (lf 12214255644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827033) (lf 1044957718224109576) (lf 1827033) (lf 1827033)) (node (lf 2023657) (lf 93469226237994) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 103365099323428) (lf 13356032135)) (node (lf 127005875314855) (lf 1135017070347386952) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 112161460944936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 1098994319501459506) (lf 1827023) (lf 1827023))) (node (node (lf 918813498284261508) (lf 3342661) (lf 1071954575231483954) (lf 918813498284261508)) (node (lf 26941055082509) (lf 7600977371862391160848) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 116560312827956) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 8560081958509419560968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 63225610002451) (lf 900803493190172696) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750395977) (lf 1144030862041055296) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654017663182) (lf 765699907113009166) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12550627467) (lf 954870333990141982) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 1135023662652096540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973385289) (lf 1099000914021089292) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 1062946279820984368) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1138821) (lf 16980353213) (lf 129754989854828) (lf 1138821)) (node (lf 8191210140077751713934) (lf 819754091852234787) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528610987) (lf 7379535385880762466334) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 14966816928) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370117) (lf 3326245) (lf 103365233541158) (lf 110511187370117)) (node (lf 26940786647049) (lf 16912449603) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 9297978762848117375020) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 122609506697296) (lf 1876131) (lf 1876131))) (node (node (lf 927820697673220230) (lf 3391829) (lf 1099009158747635768) (lf 927820697673220230)) (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 8265060179407863906358) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 747685508469276684) (lf 7449960491) (lf 7449960491))) (node (node (lf 116560313335940) (lf 878288798419763216) (lf 116560313335940) (lf 116560313335940)) (node (lf 31339638579237) (lf 9371954879332323426328) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 8265096221399022469198) (lf 696403) (lf 696403)) (node (lf 16443662517) (lf 1071961174449176590) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483101701) (lf 9408965512754617893054) (lf 6567788577942053109796) (lf 2483101701)) (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 116558836432926) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 1062972118612672548) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3506485) (lf 801734195918815274) (lf 13624254603)) (node (lf 128104984289445) (lf 1134986279256293392) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 123156845821996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 846754804398145544) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750796) (lf 3440993) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 2886000655) (lf 6641602569237720039448) (lf 2886000655) (lf 2886000655)) (node (lf 61028331806735) (lf 7822320309438543102010) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590572) (lf 9002749775282748817420) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12282224791) (lf 10200834072) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319574692) (lf 1008898681950502940) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 729171) (lf 1004379691844468744) (lf 729171) (lf 729171)) (node (lf 8523800631) (lf 792724804620124198) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 8560081973902582349860) (lf 1006706695)) (node (lf 125905692565637) (lf 13087752250) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 8264961092519480180776) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 116010288349232) (lf 15101305037) (lf 15101305037))) (node (node (lf 80999653353768227677749252) (lf 3375425) (lf 1044931877552980016) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 100065222246416) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443753096) (lf 102266661453876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 855774098280972296) (lf 1892455) (lf 1892455))) (node (node (lf 97317584773261) (lf 3195245) (lf 97317584773261) (lf 97317584773261)) (node (lf 11215908654132547092496) (lf 6863008534118911098904) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125297862) (lf 13422362688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735147) (lf 104463000338444) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269787) (lf 1335324) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 113254932676636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 1004392886252634124) (lf 1728711) (lf 1728711)) (node (lf 135256306680024) (lf 936842191719497770) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 40133852209159) (lf 3391773) (lf 104466222448676) (lf 40133852209159)) (node (lf 1035927981128999074) (lf 1008922875703066708) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377215173) (lf 123156577386536) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 14161526840) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401540) (lf 3424585) (lf 1098982774629367858) (lf 918828891648401540)) (node (lf 97318390292645) (lf 113259361976336) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9371954894725486215220) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 104462731902984) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237139) (lf 3416479) (lf 1237139) (lf 1237139)) (node (lf 92487031319405306755432466) (lf 10201071640) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396576851988690042896) (lf 17046683712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679219) (lf 882793497424855054) (lf 7852679219) (lf 7852679219))) (node (node (lf 156136825397274) (lf 10603749406) (lf 156136825397274) (lf 156136825397274)) (node (lf 1414197357163462682) (lf 6862945487022662680606) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 5973286937) (lf 1004396184921784334) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 103366039699506) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 129755124072556) (lf 1138823)) (node (lf 123705863905425) (lf 98966985769012) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224227824150619963546) (lf 954849988058808350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827037) (lf 130856044986478) (lf 1827037) (lf 1827037))) (node (node (lf 110512261243017) (lf 3244331) (lf 1071947978161717286) (lf 110512261243017)) (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 102266124582956) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1062972120760156228) (lf 1892515) (lf 1892515))) (node (node (lf 1187857) (lf 3539285) (lf 134153170813044) (lf 1187857)) (node (lf 6936768500368374268044) (lf 86871619387416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 8265096208204882935862) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 103364831576076) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080579607) (lf 107212047908880) (lf 2080579607) (lf 2080579607)) (node (lf 1387172460663054386) (lf 819741997224149020) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1728707) (lf 138552290541646) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 792723705108496420) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630814725) (lf 17047716064) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 12214362166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015844192414) (lf 138549069316126) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810525) (lf 1004396186532397094) (lf 1810525) (lf 1810525))) (node (node (lf 11476885643) (lf 3424567) (lf 104465013604394) (lf 11476885643)) (node (lf 1044931881915957412) (lf 756683906530738192) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455598217) (lf 819754092523339828) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 765699906710355976) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417992845) (lf 3539297) (lf 88520417992845) (lf 88520417992845)) (node (lf 1360113478563840014) (lf 7527046284777389129752) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 100949364644900102929465358) (lf 9371864826031473524794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 765688906225369100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301641) (lf 1135014318682636312) (lf 31337759301641) (lf 31337759301641)) (node (lf 11437512781245968695334) (lf 11543085084) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 680007) (lf 1004396184519131144) (lf 680007) (lf 680007)) (node (lf 2023655) (lf 104464746020902) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 846774597486788644) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 116559171977280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 7822257249148155150376) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 116011228856368) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743115) (lf 3506497) (lf 936852088397889584) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 900799095143661584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99740291179273090748661770) (lf 1135006070465888308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 747672308692598792) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817673) (lf 3285391) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879678096) (lf 100065759117336) (lf 11879678096) (lf 11879678096)) (node (lf 8781650092016033906830) (lf 1135019264605519936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 882808890453426188) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959660571) (lf 139651063988252) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813337) (lf 138546787123228) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023647) (lf 122604942196748) (lf 2023647) (lf 2023647)) (node (lf 8389615675) (lf 1098971778305130538) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40134926082057) (lf 3522845) (lf 1044939578161299492) (lf 40134926082057)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 6715425585324827770924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305041) (lf 130856849883192) (lf 15101305041) (lf 15101305041))) (node (node (lf 5301739535) (lf 3244363) (lf 9003083062545895768114) (lf 5301739535)) (node (lf 103915460059301) (lf 138548129792016) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 7379535399074901999670) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 1062952875280138248) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 102816485367955) (lf 7822320290746845429784) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573321) (lf 123158724870216) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 6567779558648170446862) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 92369580261406) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 122608298344462) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347548) (lf 12617777208) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204363) (lf 14093884496544902529118) (lf 1044949473497514064) (lf 1204363)) (node (lf 123156108083344) (lf 1144021519816441908) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 1144001175226941470) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810587) (lf 1004399484933111844) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793297612932) (lf 3522863) (lf 1071960076548161574) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 7526956208386795044880) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1099008066416705644) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 3359067) (lf 1071971073140834384) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 756688304577249304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 9371954895824997842998) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 9664225296) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460787) (lf 1008893184392282140) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632900) (lf 9371954912317672259668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443416757) (lf 104464611803172) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 765702100364902436) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 1144021519950659638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650796011678) (lf 6715425583125804515368) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321693) (lf 122608298541094) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559947) (lf 3211577) (lf 1062952877561839658) (lf 15944059559947)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 8264961099116549947444) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 936836692550746120) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015049) (lf 3309923) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 94568200896536) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 9371900854828492554298) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307497500845) (lf 792710503989641228) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330573028832560988168) (lf 107214463729692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 1008905279020367900) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 122608164077576) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 1071947981517602854) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 8560090981101837107236) (lf 10134610055)) (node (lf 3691307015) (lf 1597504) (lf 3691307015) (lf 3691307015)) (node (lf 46734412161093) (lf 1008898681950699560) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 1071979318672736304) (lf 778319) (lf 778319))) (node (node (lf 112709673787525) (lf 3195205) (lf 936853187909517360) (lf 112709673787525)) (node (lf 59926672416811) (lf 1134986279256588304) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 9371864822732938641460) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 7674611221371986198536) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674566190327676371080) (lf 3228021) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 32439284441139) (lf 7822257240352062128152) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 13825065024) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452495) (lf 8707800028486463782924) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579283) (lf 878301993499017246) (lf 10671579283) (lf 10671579283)) (node (lf 35737953542185) (lf 13690830876) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 1004410478438940684) (lf 2023575) (lf 2023575)) (node (lf 8255266875) (lf 104465417109552) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 79791760605869319544422404) (lf 3473695) (lf 846770199574429734) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 15033172003) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 14966833340) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 113809185431691) (lf 3359055) (lf 127555966140472) (lf 113809185431691)) (node (lf 130304812884139) (lf 837753097467166744) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 918834384642506806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 8560226073697495678984) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147957893) (lf 3473791) (lf 12147957893) (lf 12147957893)) (node (lf 133602945163411) (lf 9371864807339775852568) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912724066449) (lf 139651399532616) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415221) (lf 855780695753490446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1288081172555022350) (lf 107213658521640) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 103916399648923) (lf 7822230222052832739358) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777865) (lf 116009483894820) (lf 1777865) (lf 1777865)) (node (lf 14020088513050675347548) (lf 127554087092280) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 155655) (lf 16980549869) (lf 107764757299268) (lf 155655)) (node (lf 8191210140627843104918) (lf 1144006675268616232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 8264961087021922041886) (lf 105015911276699) (lf 105015911276699)) (node (lf 761883) (lf 122607358967856) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3227941) (lf 8560081975002093977638) (lf 84122371432581)) (node (lf 57728185999399) (lf 1144037463741677664) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 7527091331768779194412) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 129756533588076) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955783) (lf 3211601) (lf 129755123646520) (lf 113810124955783)) (node (lf 103915728511117) (lf 1134990677302804504) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 1135007169977516086) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 7674485122781442850828) (lf 7315742795) (lf 7315742795))) (node (node (lf 116558434287748) (lf 878285499884830736) (lf 116558434287748) (lf 116558434287748)) (node (lf 8929061900174174208146) (lf 9298113859841822457880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322190992) (lf 9371954907919625748556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724904574675183108148) (lf 104466222268430) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7158066364012550996100) (lf 17114718399) (lf 1071986464424575084) (lf 7158066364012550996100)) (node (lf 1351843) (lf 954863187500105782) (lf 1351843) (lf 1351843)) (node (lf 138551150198956) (lf 9371864810638310735902) (lf 138551150198956) (lf 138551150198956)) (node (lf 1728715) (lf 122608164306980) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3326259) (lf 792726996664057898) (lf 9597722763)) (node (lf 128104984289447) (lf 900799095143366672) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 8265096202707324796972) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 8707493781512778776584) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398541) (lf 3318163) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288653839) (lf 92369177608216) (lf 3288653839) (lf 3288653839)) (node (lf 8707854107422429315212) (lf 12482773050) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 738667308461096972) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671546515) (lf 774708756306296856) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 92363272028188) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 139654889193596) (lf 16443482325) (lf 16443482325)) (node (lf 8523800691) (lf 1071946882005975076) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1613957) (lf 3211529) (lf 792723698129174564) (lf 1613957)) (node (lf 125906229469349) (lf 1008913531397734458) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369008) (lf 98967321215016) (lf 21475369008) (lf 21475369008)) (node (lf 6241755165) (lf 1071979318270083114) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3506491) (lf 103365904629808) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 98965710602256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 7600896326860307644468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 6567779555349635563528) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417976457) (lf 3309929) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416605737) (lf 7822230218754297856024) (lf 35737416605737) (lf 35737416605737)) (node (lf 113813078204559) (lf 139650460008506) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930401964) (lf 8707664920497642422284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10805780617) (lf 116561319460892) (lf 10805780617) (lf 10805780617)) (node (lf 1107989974220161190) (lf 1144014369366392860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 1062972116733624328) (lf 1777863) (lf 1777863)) (node (lf 2007273) (lf 103365502828586) (lf 2007273) (lf 2007273)))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 936838887815708708) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 1008918479804039244) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 113260972589096) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 1099000916571226162) (lf 2089183) (lf 2089183))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 104466222563378) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 8265060158517142978576) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 9298113875234985246772) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 846774595607740424) (lf 1908841) (lf 1908841))) (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (node (lf 92484965266054652776169490) (lf 918817891968090136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388905489) (lf 15033172032) (lf 44535388905489) (lf 44535388905489)) (node (lf 139654017630414) (lf 792721504877281294) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 837756402512576650) (lf 1008913529518686238) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 15033171996) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 122606285078542) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 1071953479075741744) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 130854501482606) (lf 1204357)) (node (lf 88521357598865) (lf 819754099167117364) (lf 88521357598865) (lf 88521357598865)) (node (lf 7010609527555859234970) (lf 102265185058846) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 614427) (lf 14966833312) (lf 614427) (lf 614427))) (node (node (lf 92919001391241) (lf 3162407) (lf 104464745168934) (lf 92919001391241)) (node (lf 57727649128485) (lf 16913031292) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 9371765739143089799212) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 127558315655272) (lf 1925351) (lf 1925351))) (node (node (lf 927828394321764490) (lf 3424597) (lf 114361961513040) (lf 927828394321764490)) (node (lf 130304812884133) (lf 6862900447727854010392) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 112162400469046) (lf 114912724033677) (lf 114912724033677)) (node (lf 7181262891) (lf 765699906978791436) (lf 7181262891) (lf 7181262891))) (node (node (lf 116560313385092) (lf 878300893047848976) (lf 116560313385092) (lf 116560313385092)) (node (lf 64325255864371) (lf 138548666662936) (lf 64325255864371) (lf 64325255864371)) (node (lf 942163) (lf 116562057658446) (lf 942163) (lf 942163)) (node (lf 139104664576213) (lf 8781587005880947834894) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 2089213) (lf 747687701855387684) (lf 4630585349)) (node (lf 1351717) (lf 1008913531129298998) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 9371900839435329765406) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131))) (node (node (lf 10403045515) (lf 3522869) (lf 8707664936990316838954) (lf 10403045515)) (node (lf 128104447385737) (lf 1143993478645252112) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 138550008840236) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 7674485120582419595272) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 3473761) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449436199) (lf 6715389545532692463640) (lf 7449436199) (lf 7449436199)) (node (lf 61028197556239) (lf 109963645616186) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429720636300764741676) (lf 8781397853597086302220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282159239) (lf 10939990040) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 11274616860) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 116009215262728) (lf 729159) (lf 729159)) (node (lf 7986798647) (lf 801732003874881574) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 8707655926492527198244) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 1144016570873266234) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 100066832859176) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 122607358115888) (lf 16980386013) (lf 16980386013))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 1071953475719856176) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 837748699823554576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1663051) (lf 9371783757939645825076) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167))) (node (node (lf 114909770817677) (lf 3244397) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318390276241) (lf 819738699360550936) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191291231262545068174) (lf 1144024264971190336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 1062926485121597452) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080612379) (lf 548892) (lf 2080612379) (lf 2080612379)) (node (lf 9076653868811560468630) (lf 116553870213148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 1004393985764278284) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 1044928582776586282) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13745036271621) (lf 3440925) (lf 936852087592583204) (lf 13745036271621)) (node (lf 1035920284480454790) (lf 1008922877850550356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 9371954888128416448552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 14966833208) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1171471) (lf 3457353) (lf 9002893911361545863218) (lf 1171471)) (node (lf 103915728511147) (lf 116557896908816) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551710733) (lf 138550545711156) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282128667113555558440) (lf 936823494652919816) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1269907) (lf 3441021) (lf 1269907) (lf 1269907)) (node (lf 102816619602099) (lf 1134990677303099416) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858317001) (lf 1144052852273938496) (lf 114912858317001) (lf 114912858317001)) (node (lf 8255332403) (lf 936836692953399310) (lf 8255332403) (lf 8255332403))) (node (node (lf 1279072873654468620) (lf 13087522846) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1414197357163397146) (lf 756691603112132638) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 15101272277) (lf 950356287928270862) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 936846589766008882) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204359) (lf 1720444884832141406) (lf 936856485370658884) (lf 1204359)) (node (lf 88521290481808) (lf 1008905283517022260) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224218816401005428890) (lf 1008893184392560670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810643) (lf 130856850292846) (lf 1810643) (lf 1810643))) (node (node (lf 6198790635083801870468) (lf 3326251) (lf 1098969576328593446) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 17047249022) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 11543248940) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1099000917779185732) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3359063) (lf 1062957276816310340) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 9371657641756916432920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 116560447045686) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 882793497290637324) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910023) (lf 1008913528579162128) (lf 1677910023) (lf 1677910023)) (node (lf 1387172460663054372) (lf 86865713807388) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1990867) (lf 139651802185806) (lf 1990867) (lf 1990867)) (node (lf 16980549813) (lf 801730904363253796) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9002758795676143108132) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 13087719478) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139650796044470) (lf 139648580960286) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510321749) (lf 1004399485067329574) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624500363) (lf 3506487) (lf 936842186350592042) (lf 13624500363)) (node (lf 1044928033423917192) (lf 7527028265980833103888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 7379517383576880857140) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 792721504474628104) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316511015053) (lf 3162467) (lf 97316511015053) (lf 97316511015053)) (node (lf 1360147563826987022) (lf 7600833261072361553944) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 100949364644900102929432590) (lf 113262180548666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 846770197829599244) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1261038683667218440) (lf 1144021517937393688) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11437512781245968695318) (lf 819754091852234780) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 974931) (lf 1004399483054063624) (lf 974931) (lf 974931)) (node (lf 2023607) (lf 882796797167697958) (lf 2023607) (lf 2023607)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 855781796741529636) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 524323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 102265856147496) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 122608298623024) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 112709673787531) (lf 3522881) (lf 1062952877964492848) (lf 112709673787531)) (node (lf 1417261) (lf 918813493921579024) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1144013269854847028) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 846767998537875464) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559497) (lf 3482023) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879645328) (lf 9297978751853001097240) (lf 11879645328) (lf 11879645328)) (node (lf 1712209) (lf 1144026463994478656) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 936852085981970444) (lf 8523735119) (lf 8523735119))) (node (node (lf 3959676955) (lf 878294296917508126) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558569) (lf 13422362652) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 122608164110348) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 801737501433020464) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 79790579942186610048679940) (lf 3359007) (lf 8560226089090658467876) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 1135023665269669972) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 6862999537914772619308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 134154579509304) (lf 15101304993) (lf 15101304993))) (node (node (lf 5301854223) (lf 3391821) (lf 12752224312) (lf 5301854223)) (node (lf 95119232770189) (lf 139647641436176) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 7527109351664846848054) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 936853185225162760) (lf 15638257833) (lf 15638257833))) (node (node (lf 12147957907) (lf 3383707) (lf 12147957907) (lf 12147957907)) (node (lf 133603213615283) (lf 109961363914776) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858284177) (lf 9298167929425630068808) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 846767998940528654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 1144021518340046878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105016045559963) (lf 94568603549726) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272265) (lf 1004417075643023374) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 12751994936) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1335435) (lf 17114816751) (lf 1071971071261786192) (lf 1335435)) (node (lf 303139) (lf 837769597188259894) (lf 303139) (lf 303139)) (node (lf 139100906021037) (lf 109961766567966) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827027) (lf 950357388916310052) (lf 1827027) (lf 1827027))) (node (node (lf 1138699) (lf 3211569) (lf 8560226090190170095654) (lf 1138699)) (node (lf 97318121824421) (lf 83572547584016) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 9371846803936382615596) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 5239505895649074839560) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 3391835) (lf 1062977068025610344) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 7379454317788934766616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 138550679928886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1071944681640542220) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 13087408144) (lf 10268893331) (lf 10268893331)) (node (lf 12148170917) (lf 10603446300) (lf 12148170917) (lf 12148170917)) (node (lf 12544200349672429731908) (lf 138552693194836) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664461525) (lf 882795697656070180) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1155205) (lf 3326211) (lf 846770199440212004) (lf 1155205)) (node (lf 99517413531813) (lf 102265520652346) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196298398) (lf 6862999535715749363752) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241820749) (lf 1044957720237375526) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957888523) (lf 3227961) (lf 1071960076816597034) (lf 24740957888523)) (node (lf 3959791659) (lf 6641602564839673528336) (lf 3959791659) (lf 3959791659)) (node (lf 128107132035209) (lf 100067638165556) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1044923083607834632) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3342691) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477613) (lf 9371720692151699734552) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967751) (lf 123157785346106) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127393965) (lf 846773496364531724) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560988168) (lf 100066497314844) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100617327796375) (lf 12080021532) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 122608298295304) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 1098969579281874982) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3358995) (lf 8707664933691781955620) (lf 11208351879)) (node (lf 6912663591) (lf 139648916504640) (lf 6912663591) (lf 6912663591)) (node (lf 46734412128261) (lf 11274813480) (lf 46734412128261) (lf 46734412128261)) (node (lf 1040479) (lf 116010422566962) (lf 1040479) (lf 1040479))) (node (node (lf 112711552868493) (lf 3227973) (lf 1044939578966605872) (lf 112711552868493)) (node (lf 24741897609229) (lf 1143993478645547024) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 7822347327737772490804) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 792708304966385672) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 3277173) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 30240126951443) (lf 8264979098121896673304) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750412361) (lf 1008922871206674496) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 8781587004781436207116) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671579275) (lf 837759151492251678) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 1135019264605519900) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 1044957718492545036) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 882802294725836848) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 84122371432583) (lf 3490079) (lf 792724797640802342) (lf 84122371432583)) (node (lf 31339370061863) (lf 15033720928) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302198343) (lf 8264952087519248678956) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 122608701374532) (lf 843877) (lf 843877))) (node (node (lf 87420906365063) (lf 3408207) (lf 129754989428792) (lf 87420906365063)) (node (lf 130303739125901) (lf 83567178907672) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 927841584031465526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638012073) (lf 8707800026287440527368) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295441541) (lf 3506559) (lf 14295441541) (lf 14295441541)) (node (lf 133603213598867) (lf 7822347312344609701912) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085556881) (lf 113263388508236) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329300565) (lf 7674638246268285353998) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88521357615247) (lf 954855490918711336) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001394393267) (lf 8264952079822667284510) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564270233) (lf 122606553661476) (lf 14564270233) (lf 14564270233)) (node (lf 1711436585663037532) (lf 129753110380600) (lf 1711436585663037532) (lf 1711436585663037532)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16980549821) (lf 114361827065936) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 810742501865848876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528610995) (lf 100066161770526) (lf 138001528610995) (lf 138001528610995)) (node (lf 778267) (lf 12617777235) (lf 778267) (lf 778267))) (node (node (lf 92918464454789) (lf 3260709) (lf 8781442903887011250214) (lf 92918464454789)) (node (lf 57727112241161) (lf 16912449571) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 7600878308063751618604) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 129757338894444) (lf 1990885) (lf 1990885))) (node (node (lf 711647915559436422) (lf 3244369) (lf 130854635290680) (lf 711647915559436422)) (node (lf 130304812916909) (lf 1143997876691763224) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1144014369366474806) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 8781289767206029213708) (lf 7315742763) (lf 7315742763))) (node (node (lf 116560313385106) (lf 79169333723152) (lf 116560313385106) (lf 116560313385106)) (node (lf 8929061901273685835922) (lf 123155503644696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322158224) (lf 138552156323916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549875) (lf 1062952875682791438) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1089541) (lf 140204578824383) (lf 1099008062188847212) (lf 1089541)) (node (lf 1368227) (lf 954863182198366262) (lf 1368227) (lf 1368227)) (node (lf 1135011022429913260) (lf 8265069173412979130398) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056403) (lf 122608298524708) (lf 2056403) (lf 2056403))) (node (node (lf 10403029131) (lf 3375413) (lf 846773498377797674) (lf 10403029131)) (node (lf 128104447402121) (lf 927820693310242832) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 116559775957036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 720654014831771656) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449485351) (lf 9297915701458217795608) (lf 7449485351) (lf 7449485351)) (node (lf 8707854109071898083468) (lf 1135009369000771642) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 846766899294666764) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 16443220149) (lf 927833887449874460) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 14966816851) (lf 16443416773) (lf 16443416773)) (node (lf 7986896951) (lf 1098968479770247204) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 846773497975144484) (lf 13221798021)) (node (lf 99517413499013) (lf 12482723875) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222979120) (lf 9371756729744811786280) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369885) (lf 950357389721616432) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143932933) (lf 3522875) (lf 104465416257584) (lf 42333143932933)) (node (lf 102815948431499) (lf 9371756716550672252944) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 7822257255745224917044) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 738665109437841416) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605713) (lf 8264952076524132401176) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405532717199) (lf 927851479636181056) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413527748780) (lf 9002812825677532119052) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14563877001) (lf 123158389325852) (lf 14563877001) (lf 14563877001)) (node (lf 1107989974220161174) (lf 102258876825628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 1004380791624548364) (lf 2023641) (lf 2023641)) (node (lf 2007257) (lf 104465014456362) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1122313) (lf 3522841) (lf 1044925280483213348) (lf 1122313)) (node (lf 127005875298439) (lf 13691805772) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 8265096200508301541416) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 14161510456) (lf 1826975) (lf 1826975))) (node (node (lf 918828891648401546) (lf 3375433) (lf 1062952878098710578) (lf 918828891648401546)) (node (lf 59926672416781) (lf 112159850332176) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 123157382692916) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621353597059760200) (lf 7674647250169005228040) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3422773267) (lf 3375485) (lf 3422773267) (lf 3422773267)) (node (lf 92487031319406406334308386) (lf 954846689523925016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395921) (lf 1135030259721961536) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983758) (lf 87970460139534) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 156132597514252) (lf 10603487262) (lf 156132597514252) (lf 156132597514252)) (node (lf 1414162721943142426) (lf 16912449564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288969) (lf 1004392886386851854) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 1098975076840013872) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 134153036365940) (lf 1335429)) (node (lf 123705863954585) (lf 819754092724666420) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224227824150620029098) (lf 9371783745845017919518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007643) (lf 129756533358700) (lf 1007643) (lf 1007643))) (node (node (lf 110511187435657) (lf 3211559) (lf 936839987327336486) (lf 110511187435657)) (node (lf 31338833158153) (lf 17046683683) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 7379535393577343860780) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 129757338910828) (lf 1990887) (lf 1990887))) (node (node (lf 927828394321764486) (lf 3473749) (lf 129755124301932) (lf 927828394321764486)) (node (lf 130303739076749) (lf 711652308303462424) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 7822347328837284118582) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 792721504743063564) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 878301992559493136) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 139648178307096) (lf 64324987412517) (lf 64324987412517)) (node (lf 679955) (lf 9298113889528636407886) (lf 679955) (lf 679955)) (node (lf 139104664576181) (lf 747687708834709540) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483134469) (lf 2089185) (lf 846768000416923684) (lf 2483134469)) (node (lf 29140078370853) (lf 12214255651) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551866527) (lf 123155906297886) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1098994318561935396) (lf 2056347) (lf 2056347))) (node (node (lf 11476787339) (lf 3359031) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 128104984289417) (lf 711647910256951312) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 139649520484396) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 738678308946083848) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605734408) (lf 3490145) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449436175) (lf 6862963498122637312024) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465414) (lf 9371846811632964010042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 6494019602851450667020) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6715326495144419672198) (lf 10201096216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 819749693805658140) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 1004392885984198664) (lf 974937) (lf 974937)) (node (lf 2023667) (lf 91270202982438) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1543626759) (lf 3244301) (lf 9002803831672416895012) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 112161125400640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 9371765736944066543656) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 116011094638640) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017453136398098442) (lf 3440961) (lf 1098975073886732336) (lf 81000834017453136398098442)) (node (lf 1053936882281627786) (lf 102264245534736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 918833285130879028) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 8560027915313891016712) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559501) (lf 3342701) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318323159184) (lf 7379517368183718068248) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297806) (lf 927853678659469376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 1098955282677432332) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1946378259) (lf 1597468) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558581) (lf 123151745286172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 1004396184787566604) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 1062942981286101034) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 22541666230281) (lf 3473693) (lf 1062952877159186468) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 14227767331) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 138549740404776) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 127558314950712) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2080514063) (lf 3490121) (lf 9002947954557074407474) (lf 2080514063)) (node (lf 97318390292621) (lf 123154966773776) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 139650057355316) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059530792) (lf 1044909887320424456) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1466515) (lf 3506557) (lf 1466515) (lf 1466515)) (node (lf 100617462112403) (lf 1143997876692058136) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573325) (lf 112163608428616) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662515) (lf 1071944681774759950) (lf 16443662515) (lf 16443662515))) (node (node (lf 1279072873654468620) (lf 1134996726899245086) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11585104749883086422042) (lf 7822176178857304195102) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 1004399483456716814) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 1044932980823097394) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1335431) (lf 1720444884832075870) (lf 1062957274937262148) (lf 1335431)) (node (lf 123156108132504) (lf 12080144436) (lf 123156108132504) (lf 123156108132504)) (node (lf 9224227823600260169882) (lf 10603724830) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 1004393987374891044) (lf 1810635) (lf 1810635))) (node (node (lf 7379382255801213173892) (lf 3359023) (lf 104466222465062) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 1144052856904466556) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 1071972723750453328) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3424599) (lf 1044949475376562256) (lf 26939175854093)) (node (lf 8707655931444491223180) (lf 6641584554839210524696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 9298113876334496874550) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 936836692819181580) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691192343) (lf 9663963152) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995749) (lf 918821190502694940) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 123159530176596) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 90170691354660) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1122437) (lf 3187075) (lf 6494019616045590200356) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 1135014320695902262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 6641602578033813061672) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321741) (lf 122606687027238) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 3522871) (lf 1098971775351849002) (lf 7453250302387237781643)) (node (lf 1044931881915957384) (lf 7600815242275805528080) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119310502109321) (lf 7527091336166825705524) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 87970057486344) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059469) (lf 3195235) (lf 114908697059469) (lf 114908697059469)) (node (lf 1360147563826954254) (lf 7822194189957278826520) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 100949364644899552838074382) (lf 8265096210403906191418) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590605) (lf 8707628891700623392780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056275853262856) (lf 107212987154460) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512781245968597014) (lf 837768490630152220) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 679959) (lf 1004400582565707784) (lf 679959) (lf 679959)) (node (lf 17114783987) (lf 1044926383753330726) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 3408145) (lf 7231925407792333471780) (lf 11208302727)) (node (lf 1368103) (lf 1335360) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 900812289283194920) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1044957720908464176) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835723) (lf 3547567) (lf 1071960077219250224) (lf 112711552835723)) (node (lf 26941055131685) (lf 927820693310537744) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 109963242962996) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 7674593206973476683784) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844690577) (lf 3178869) (lf 114910844690577) (lf 114910844690577)) (node (lf 97318323159184) (lf 9371765728147973521432) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535523156041) (lf 954876376337989696) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538450182222) (lf 1062952875548573708) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3959644179) (lf 878300893987373086) (lf 3959644179) (lf 3959644179)) (node (lf 35737953558553) (lf 1135017065582231580) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 116011228561420) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 96767761121328) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 79791760533807327459983364) (lf 3408159) (lf 9002947946860493013028) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 1135023667417153620) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 810742495222071340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272225) (lf 134155384815672) (lf 15101272225) (lf 15101272225))) (node (node (lf 81605370651179753903570950) (lf 3457357) (lf 107764756545592) (lf 81605370651179753903570950)) (node (lf 130303739125925) (lf 810731499300290584) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 102266795671606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 1044939576282251272) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295441555) (lf 3408255) (lf 14295441555) (lf 14295441555)) (node (lf 102816619585683) (lf 9371846792941266337816) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573265) (lf 9371954905720602493000) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 846770197963816974) (lf 2007157) (lf 2007157))) (node (node (lf 1288081172555055126) (lf 819747502097350696) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 138001528627387) (lf 810734798640676894) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843417) (lf 1062972117136277518) (lf 1843417) (lf 1843417)) (node (lf 1711436586065756252) (lf 107762877497400) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1597579) (lf 17114816703) (lf 1098992669026058320) (lf 1597579)) (node (lf 319523) (lf 100066497396790) (lf 319523) (lf 319523)) (node (lf 139100905971885) (lf 9371846796239801221150) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827019) (lf 1004400584444756004) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3326257) (lf 8781587019075087368230) (lf 1006739467)) (node (lf 92919941079177) (lf 9371630615761105649680) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 8265060173910305767468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 720652915320127496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398543) (lf 3440987) (lf 1071986466303623276) (lf 44533509398543)) (node (lf 3288686631) (lf 7600815246673852039192) (lf 3288686631) (lf 3288686631)) (node (lf 8117504253868195217548) (lf 139650191573046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 1135014318145765392) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573477) (lf 1134993975837704220) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262711230546) (lf 139652204838996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 936838893184614436) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8707628904894762926116) (lf 11074117765)) (node (lf 95119098552453) (lf 107214866481210) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926222979120) (lf 810740296198815784) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369941) (lf 1004399485335765034) (lf 8389369941) (lf 8389369941))) (node (node (lf 15944059559941) (lf 3277113) (lf 801737494453698608) (lf 15944059559941)) (node (lf 3020251147) (lf 6715389541134645952528) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906121) (lf 9297978767246163886132) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1098966279136378888) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773263) (lf 3178857) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288702993) (lf 6715425574329711493144) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 9298167921729048674362) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413930598604) (lf 7674638245168773726220) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1261056277933662216) (lf 107214597963804) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 105015642742935) (lf 837769590141796380) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 950373879711924232) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 792727003643379754) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 8781451909986754379812) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1134999473396121640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 122607492333618) (lf 778271) (lf 778271))) (node (node (lf 112711552835717) (lf 3260741) (lf 8560226095687728234544) (lf 112711552835717)) (node (lf 59926403964965) (lf 7527172381168909221904) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 9298086853637220974644) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 855780695350837256) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 32439284424723) (lf 102264782405656) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523123217) (lf 14227767360) (lf 44535523123217) (lf 44535523123217)) (node (lf 139654017663206) (lf 738678309348737038) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12550660251) (lf 900827138461597726) (lf 12550660251) (lf 12550660251)) (node (lf 31339638497305) (lf 13825064988) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 1062972117002059788) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 936845490254381104) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 92918464454791) (lf 3522847) (lf 846773498109362214) (lf 92918464454791)) (node (lf 26940786663433) (lf 15033172035) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912860231) (lf 98967589650476) (lf 6912860231) (lf 6912860231)) (node (lf 942183) (lf 122609506680912) (lf 942183) (lf 942183))) (node (node (lf 113809185431687) (lf 3440975) (lf 130854501072952) (lf 113809185431687)) (node (lf 103915728511141) (lf 900803493189877784) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 954863182198341686) (lf 114912724082885) (lf 114912724082885)) (node (lf 1049465172316979368) (lf 8781587002582412951560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295670937) (lf 3539327) (lf 14295670937) (lf 14295670937)) (node (lf 6863008549520194945170) (lf 113259898847256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085524113) (lf 116561923440716) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329300533) (lf 9002812826777043746830) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 105014166282383) (lf 1008898686447255592) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399583387) (lf 98966650126366) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777817) (lf 122606687879206) (lf 1777817) (lf 1777817)) (node (lf 16980598973) (lf 130852622024760) (lf 16980598973) (lf 16980598973)))))))
set_option maxRecDepth 524288 in
private def p39263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146423c4515844a010c1d182548a0b145428286308b4708942d182d523ae47660218250a3af168c2658ee10d863bf41738ea31de247561d1917a8b47168c77848a192c622828e7c1bd1083210443351c7904a10d28dfc62b0a4546862298478a283018c2ee4c798daa1bfa4aec95312b9168e1d1824b23ba3be48a086c31dfa45ec751852109ea168c63c517b844a00fc185824ca283089412785a385e6168a4a7c05d04d922764b2889c91bb1b6c77d45a39db6132c77091870642168c02e8eac8b473b6c2658ee1044a461c191826d0dbe3bfa125c3890b4608948ea894f23c2253c16a85a30d86475c2658efd2282092c35086830712477477c844d044a00c427a872d129a20e446e8463230e166413680150315253e8ec85a3a37e45ec1f28389044a168c77691cf129e3b9a8c9c2252341253e021816f04aa1a1c1c247c7844a464a2d1c5a3238e3b9a2d1ceed071a3c048e08edb1de23bd4120838909963b841128dbf1b82461c150832106463ab477f805d0dbe09c41df83c10b461f1c40387a08f8f36fc6e08695104a1d9c3e385490bb920fe41f894ea3c7258c44651bf84423b6c8e082231dce08848df8edaa3af47048ec517b8712132c770822522f6475c16a824f049a1b0c01f8efd05ce3a8a8ebc38922f608948eb86c3049e0c3477851d7a2f6475c78091d923823b6c8a08efd0d560e248ee8ef923be4786751830b1de1477e05084f5232a0b128eec225008e1b2412951db8d56113401884f508c61e0439751d987120894021824ca2833bf41c482250e021c1c76d91c1228209328ebc389044a1b1c8eac04304a547464a4872c927b1a0441f893ca2f745ec77391d105aa3bb48e7c389044a0e348e78f00a3a345ec7738389099608948e88edb230e0a847768efb071a3bc478080430d8e0954185830d1d463bf405086a30e0e0b14448883712921cb48e9c4e309ea1c6477c51d19dda0e24112838d1de23c0417991cf80861b1c12a45a38b46169c2ee84c5239b115402f85490dba12428bdc38909960894021816f238e09543439127238a45ec77a51a3a3463b6a8e5c8250ebd471e8e391c9a37a3bc2389c73f0e231c443898630a38f47040b78389099608941bf91c5a30e0ee477a51c3835a0f2a8e0c2f31de146fe1c48225237e1a143438ef107f20e1400d82d0a37f0e241128255001600348d183850d2a0b428dec3f11de946d614e8225237609443418685236946ee004800b04da1a3416751b98e2a0b3a8dbc8a112c622e28d9c453008e1b2423a51b188a6011c3648476a33f100c3b2519d82260d4a894c9631121149e36786e8899746c411280430a4e3bf4361825104aa0a741558389073a0ea476b8efb1dce3c0435284cb0fe21d0438787151dfe0cb476d4527a366149a002c223050a0ebc00244cb8ed6088c2658eec8a4f149c751804323620894126829d1dae44a476d919d01c2052c75d519d814a466a894d1b1044a44a42938ea3196f02a416745278e46010c8d882250172149c76d91b304aa09348cf86870d7a1b24363829d1df2148477884f5233a3bb476b8ee7075e46dc65b44cb84e60a741558ed71df60ebc3c18957106e22344508005899600141b451b78f6a0f242e487caa36b09b400982ce8a4f0b8429391b387463bc2293c0b90e46010c8d88eed044a095412686870d7a1b24363829d1df23c0427a8ef10a4231e41c68ee702de449c1c287b507e21f2c2e483ca8a43149c30b8520a3630bfc77851af83fe0852428c92510a146b64af88dca3571dbc1c251a9844a011c3648250a34f257c44251a58e3e02d416851a387f23bc28d0c6c70ede0e140068254a33f010c12a86870d8e3bb4780838d1de23b9c8cec3f902de0e128cdc32b1d5924e641c89390d01466605791978e360b3a8cac72d1122258c4a4519386fe0e04006868704a91d1e32485ed0cf51d163a286850e8d464642a918f92ea21d2087c5c110f2258448b410d821a004c087518d816a18c28c5c0af0e2a0b4a8c4c6df0e1e1d9a476c95511d9461e76b8ee1063e3b6a8c2c6610bea15fc33d51838cc216442f685dca3030a0413a8ecea2ff19842b784d50a994576331915c896b12d425485dca2fb1c6c3b04dd79bae37642ee517b8456100c1c28695059945e620a91778fda1fac34f5175a27e082c8b9c1dd0049132e367825e898b132c2e284c48e33114c2d386c508f11c5e38c87170c6145c62fe81c88de324a4377c96b121519f6378867d0ddd45be0ee80b6a2db19042ce81e922d724344b0886ca2d318ec0f4866b22cf21ac8b2c96b1251458e26784f8a2c3089411382b48b7316fc2dc8814a2bf198c24284d50ada15328aec4850aa1456e24291598cc215cc2a651578fc620428aac7e90ee60e128a9ced11dba0a1477147658e360b4a3b1c7650d1a1d8a8a8c87512ea217a8a7c7bd087145362ff81c8a29720548a4c87d126225f28a3c1d307d5451638f8630920b0ffc05982d0881f236c4b28904881b103c317840ca2871c1c395514180160b3a89fc1a503b6082a89ec759021544ee39887370d3d44e632f81cd225944de39987390d3d44d60ef8204a2670f3c1ad83b4a2630d6c1c9512f8cb2178431a866ca25b066c0fb512b8c6e159c27c40ab814e02ac31851298d321a140218254a24f05bc1c15125843a08da891c03d01c5) (ReplayFast.packedGroup 6 0x111292fc3d7088549761eb8446a4b70d0c21f52598cbe03bc0fd52578b6219b292ac0710941494e3c587990d3d47262c591c8a4a31f4c3fb524f86b64392926c36d0821492e1e983b4a48f1974923524992ea249a8e5c65d2395491e336892712ea472e43a89732395487632e921ca48b24c443881eaa487077407c8202a3cb17942c591e4916f235c45b5241a25e48fe221923d925e48ee49888d2a40f18d4903490ba3e6242a91cc927246f25d44b952358f6a06ac919c36d078d48c60ef8667226a10440d281ab070548be493912ea3a7191c8e9522d8cba1eac40a522b885606ac89a522987ba110a913c65d0cda16bc40a52258bd219b2911c815244325cc4ba921f9196110a90ec6391dc248044b485af12d624a4336521b8f56480290cc4850991485e4b58968a42b197c0ea81f6a42725b4486859ea42324a4897520f922224c44b787f6a41b1fdc8b2912e921b2584486520b8c82481e2c585e10b3e1bc489752018cba1f3c770881523eb25a48f9c96b12ed47962cf81b923c3242c4b58860a3a719743e78ee112d225ac43b8977239707dc2df8814a393167c8dec90d12c221b40f551af8fee19b48b2d16512d1468e1b68428a33f16443cb87170d3d467630787f68f231e1c3c8869ea31b24c443e51878cda16c40fb4f01a2ce07aa77ec96b10d53bee89c8ef988863bd643a8ef192ea232a776c1a30f7a0f1a770c7cf0fed3b6e0e691391daf07ac766c8751d5b25d44344ea3833e44d23a3c6610e8d370623e84a09b7f07741024237806608da46ec4dd22b522760549196911b01e444689631085224638d875e8e33089c37087188b471ecc2d141738d2a1a640b98384910b08a4482918d059d219601e80e8909f24c4432472f91422202385c13501c10eee18891e081d703ac77091c901d608ac1258ef50772467c8c383bb05a63ab476d832f1dfe1b7c13591e905710eee02e83bb057209a2380c71501520bf4168451b913a220a1ddc6db23e503ae77a80eb1b7e1cba075c24b1d9a2374751802f01d63bd41dd821d1b820f9420191a31db608cc0508881110a258c4af8891109e0b1438087070e163bf477f851b09c64674066451b8a361d0a6e0cef107760e6421048dd84560eec77a91c923a63b6c6e08eff11ba0294756832b1dae0ee48c34dc184560eec8e491d31db6370476b832b1d5a04d41a94dc19dea47241dc91c691bb08ac1dd91c923a63b6c46e83bb026a370400480e09b833bd409a91e49b7f0fc477840eb9dea3bb41258ecd04ee0a4476b91cb1df5039e073800b01d531de2fd85dc986f31dc63983d5186d1d5e40484248e5f3bb41258ecd0722466c78043bb9de20bb476d83051d46028416a824b1d9a08741838efd0e0e00bc3578eed07763bec14882371102258c44882c507ca22144af894d0e5e450c3f884228e5f0e6477843bba37a3bc41768edb060a3a8c1258ecd005e0c1c77e87070d5e1d5c16a8eed043a36fc6e08ef507e2472c76b8277046e22144af894d077646bc77c84f50e5d46be8d784e30e5f1cbc3f883990845472e11583b90db60a9413551bd9de208ac3b8816f073246f41c243bb833e0eec21951af8d76114c25a804508e9466e115920691bb0cbc7564757a3363b5c8d7805d11ba1d5c77849518db60a944a748dd9dda08ac1258ecd04e60a4446e826c8eaf0c14751824b1d9a00bc1838efd0d5e0b5410e82371102258c77a92011db60c1c77e870705aa092c766821d060a3a8c0508891058a0f944a8919b1dae46bc02e822b077209a41388435069a1a3c36586df10260e1c77f801b0eae14a408551afa3363b5c8fa92011db63ab41978ef51dfe1b7c8e5519ba4023b6c77a919b235e3aea904c0b10a8a041c02d85dca40f05bc1d091aa9177220c4b288baa3eb47d475183051de147d690391f51df9481e900824b01721c8c18d91bd24023b6c0b7869504560e1c75d8ef507723b5c1958ead235f04fc8d752058f6a480e2fd86fd0f9548061768ef0a3ff02bc16751fd89c603328f0c03d01d2478421451e5a3ca041a8fdc6310156141c07448e1924a23828d1c24b1d9a0b748d151f5860e3bc228dc68323951426284851b0c6147c60b791ed807a060a8e9c0a905954716383872ea3831224012519f84561a3434a8271002a0e1a8c3c22b0026006c138868f070d3b86770822b1dae0c948c383271d5a3bfc77a80af233d3b9e381872a996f027c08b80ca907317bc2ee4837808a169c0c5471980c609ba2d1c6e10bb9132e02287188497132c8e091f5238a3b9c76d8ee11dea0eb41908ead06463bfc2d191fb047e47c41508efb044232dc12591ed1de20f94186830b1dfa3a8c38386a301420b144488893106e20e44a488a30e5a0d9c3b591d31e0147ee7788cb704960e8c63f494392be250a8fad1f123823b6c2658ee1044a47d28fcc70f0e8147de0f181e1004947d619183211dfe3ab436f91f380ba09c28f8d1c10996461a426c965109947be34a875e906b20d400351ed9d7607fc4128438a383132c7708ef51de20fcc8e08cb7044a0b2c05480af1d4605747568117158147ae0f08410a3d31b548e551e78d861d028f2c1ff1d7532de2658ee1044a0b548f286850d863bf417382db1d4632dc76d51e59de20b5428a495b92b6257c4a651e1901e200c05551d792b225944a0447988a6)) (q (ReplayFast.packedGroup 6 0x491e923930d8b6216bc8a553078fb24af297fc1db22e54a0e33384850aea4a0a973c7d925c3197440a52c381b60092960c58b0b390d3e418834ea54f4c4422452a58cbe4b828ddcefd119946e647d88549657191497349a5842646121a7ccab23760d3c2f48b3a869f0d3c64a91bb254a1ed461c91b90c76073432f87e30cda323449389a5165625d420d879506da21d41d581f70086063c12883c90d061b0c1368811002a19440c252a5869e46ec31d81cd0cbe19b4646892725822cb28ddd1bb1955495e32091c8a37746ec2f08c39069e32548dc8c7f02fe329a8ecc7950f2631ea8ddc34f192a30e48dd91b923b231fc20d836d254e493611283aaa3b31ddc3ca8793241631ea8ddc63b039a197c9618c88a37318ec0e6865f230e320a8cbd1d9075520ee0038925107544b621692fe991b18ec643c1cd190b197c9524c8387b6110a63ec40d03c631ce1149196986f064c0dc4b3789b218c255fcabf018632122cfc58b0b3d2cd632f912c82bf023c0b0815f014a21921a7c831069d215e77e88569667191498349119262244242dc8d710b523ee4ba88fa957b1f8c20d924c940f0d2456048af806a03820dfc229237106d60df85b103690d3e5fa8c83083630e464a88af18fa20b4640834f16560f84937434f883618ec59981df0cce067c2ff8ea30416083459a87b50796017461c8abd0692281c1a7826d1ca6168a59ac20d186e4c32599c659187210bc2158c81186e495c639492f8c1e180c0f548af995630e464a83db0cb218ec457842b25d248ac643821b02020d0422488d3126224bc912866f225e19b459a85590aba2cdc2ef8b3323762cc2643c42b0f6a06ac91592e90cce17fc10683c7079608ac61c834f0682253c72585a2915f325461c83db115e20b46438659167a4c14646531183724c3e94b88ce915f30e41ed8667115e3a8c106930d98720d3c1a090c6915f18ec32c8c3907b610bc22188cb11a625d449888af125e19b42d885af261a4bcc646530d8c76196461c83db0886234c498892f0cda16bc466896b10d6488c30781eaa61716c42d783b6a503164494053098186156c0955307818607c2982c1972535320e4168c82a5ff0db477652fb88d616a28ccc7bd23324a12641ccaf192a320c5fa52a78bfe1ed41b6879507564a9c3e551bb8b221e4c32892809907320c97d87e303be104c208822b25d20ddc8dd81ab0f6a0f2a8ddc0af00ba46ec4a7869100494bee6418cab18724bfc61c9305190f321c32e92faa60b199c751820d18720d3c982508184b24202982c34121a1320e6418caaa607232c22353018bca06e2641c42b03be30e464192ff87aa322297ec19f0cce083410181c901f24bda641c65d1872320c64392fb965a4b2e1a092cb2449321e31d865d24ad320e31d865d18724bec97e81ff0682111c46588d312ea24c44578973125e19b433785b10b5e179c2aa88190e924bcc643915d19054bf61a78c3906823f6297dc19f0c76199c32e820d0406040492b8c878cba321c1a08755088e232c4698975126225cc49788190b5e19b292bc7ab0682096422388cb11a625d449888af125e495c1db52f98db61f2a8a9d0850536454a97bc17525a9226e46b889aa5eb0d0422452f384b20eda44cc95511314bc615d84149df3197c77c4ef58326110c77a9214a4f7197c1a180ef24f61112977d21711994bb632381eb24d206e28ccc7e9085a077c8cc92e8a29719748a552238cba488a975c18102f20092974c6670356077c10552e7818607a2972c4d50c614afe0bd8024878b196431c87cf257d0f0e1e185db07894b8e438893112dd452e8a581f6a457199c91552e183ee3bd422352df8a82043296ecef108894b6e2169232a5b3023c8b852d783a64aa296ac08500fa0092458c1d5076a0fac45892d392d6230a968c58b08b6166a967c975115d24564ba89150b814b363db87bb0d3d4b2e91e8446a593183c91648d591ae2352963c97b1203255448052c580e206f2947c65f251d4b0e3368927258325d443a912ca57f205491c866ca333466420952bd86b6451a95dc667085e44d295cc36d07914ade2ca8630a56b1b6c37f52b38f9e48b2958c071036d093e35e824ea3970734756c7cf03d63ab48e552af83d63ab44b952ad83b60092947c7cf251e44b2955c5e70ad219aa912c63b24494aa63ec92a2a30f232c4698975126221d44979186a54f1af40bd8250a547197495152a5a44a064c49981f710ff235c43f52a3924e24bc4ba8931118225cc46983ed102e4a861918444a53f3fcc80783911f314a76325857d0cf522ce4b088b2a53718ec2f4922503724a66495929792c2218a94ac7b30f5e1a7a949c97523954a463ec927d251f4524916528d8b82217c4ba8914a517232c4698975126221d449781f70c0a19b277ccef903ed4886910922c9de33bc44b9526f8cba18ec9375249a49221d2944c7e70fca1a7a943c03d0306006c074523b8b2a1f943ba487d90fa48ec22250d7865e435a942c6650fd210bc415528382021532940c4650b5149fe7f28fbf065a3eaa93ec19b242949ee469918d03f149e635b8740a4ef02e40f652758b2216a2939c931125d49c60b7837ea4df17a491f866ca4db074c0f5526b83d649a677e8860a4cf07340c98ed703ed45468a881b8a4cb064c90a5263835212242ee52618686) (q (ReplayFast.packedGroup 6 0x205a9bfd2c10dde24a4335537d91e625f29bdc16d04054de60d28024a6ef1f3c9705375885e20ca9b9c20303be10d29b8c92f0fed4dbe4b687f6a6db222c46486e8a6d71d249b4c4d50a954d9e23e85348a37449428d834aa6cb133c29853638c1a14c29b0c6a922491bc633586f10b3d4d7e36f8270923720ec48d535d81d6092c1d5535b8d7611d29acc64724a14d5e09c808712a5470e13091c2a6ab02a40745353808e1b2412a5351899e14ba9a7c39d05420f2299fc63b267d4d361b683c2a64f1bf499384c8a69749d40c08474a69313dc30587f8a68f49d49a2c04508e94d0e26a854ca6831c8c29153358bf61bf426393278bae1f2a955c1cd16594a6e30681eaa5171bf426252678f6a1f2a931d299192148363328832a3bf06b48cfc0590bb9461e2379274a3030a247fd517585223f5a8b6c485098545a639187f8a263069c0124ee78f12467a503c65b266925d62f9932692d71ab48ef49658c7248324b1c6472395258632c929a92bf196494549598cbe499a4aac659230d254e33391749297162c8b649478cb245a249dc7ab25e524de32381ea926b0f3c8984931868a281a492c659255508de35a82369247199c93149218d463b9a46bc27f230107e632f81f88ce31964338436984460da21b3c22306cd0dae111836a86cb088c1b242c584420b1222fc44d08bd1186226846088c711342314235843a08d211dc21d047514c632d85308b37162c2cd45a18b161682337c6590cdd07d632f81f483f7197c0fd48178cba205a40dc65d103514de32d85368a6b196c29a452f8cb614ba299c65b0a6508e610e82388467087411948c791ae231a456c8d7115923ce49888f290e324c443848ef926223ba45ec95f117924664b28918923f25944ac48db92ca236a441c965110524764b2894a91ef255447b485992aa216241ec961107921764b5885c91eb25ac47a48a992d622a2472c97511c905a64ba8168918325d4460489792ea225a464c8c9128d238e46488e2890724942414849924a212245fc953117d1a064b18680906b258c41a485392c6214a340c9350d01246e49d8680923324dc34046119246184248bc91f0c2123ce490861091cb246c308485d923a18422e0c9190b8120f648b85c089a723cc269448391ca120a0b4c85d02d1001e41e800684bf1b3c10fc21f04bd07de32f81f6a67f17a4335c6590cd54a062f7864f25014cf60cf82049033197440c52fb8ca24bea94ec661253936fe3338dbea4e308ac9384ea38cce3a8a8ffc22923fd253e113894e913b08a444e518b8452462a8d5c22b2355464e1cf9192a6771b7c8be5155845645523b2c2290ec90956112825484a70894129447788a611da3bac5950ee92416114890484a30894128424d844a0932137c22704dd09c61138270859708a4165467b8cc219ea136c22704d909ae113826a84d3089c13444e188ae1382239c45308e511d622984748a9b198c2a6449188aa1242169c22905a50b3611482cc85a308a416842cf84520b3a2a7c6630a9d152e331854a8aa3198c2a845538cc6154a415c66510550e161158384870f08ac1c3438384560e0a1bfc22b06fd0e061158380a24f08ac893533983464532104c6670411080e3338202a26b199c89a42058cce0812103c667040d4c762fa931ca5d310ac974523b8f6e48ea380c2290e0125461138950a34b08a48d251b585d646d289fc667227d082e333820aa66f121c2ee533583ea18342985333890a15d426451cf8bd2473c897533189aa148a8e7d1cf12654cbe9218024a5f716443ce92faa65b198c24285dca657204c41953298eee1f2a817c287205d4c9e0e4817725a9490e3339242a64b10ac0d583c6a647133405c8522993b1e0464e531d8cc2192c2bc867aa60b19641ec9304a63307340f552cb8c8e49b2640c78119014a8e0e6928ea4d725bc47cc93111f132762c5864719394896488896ea4271f3c32387f6a393073492351af8cb246ba4b4c96b12d21fda64ed2130fed324632c9224991f03e407e802490eb25d443a8b349903191c8e44b3d833e4aea336c6590cd92ce693581b49663083c9154b2f8cc2083c751434f905a0d3a596c65f032607da2d4c64124d9093e112824e869f32541a78c39193a16a42ef85f10bee17ec6478b388b53325464e8c39069e16a498e4b0ba52e06f22d4cb2f19220f541f083db165a2cf464087b525464c4c98c87cb0bce2c2c2c886510b522cc433381ab09692cbe32c8b2f07c24b2a64ecc9d263b20c465544419de2110264ecc95069e30e464e83db192631fc0bf8caf26334a8c2f08ca6a3b3232c2224c818f2a476464085e1254532963f087df0d3d327664a834f1926324698e8cae91d72584475459d8b1649b48b5859c967332646488ca5167201cc1f09318991f323c1f08b2f25462cf2647c659193a2cbc6478073244a4c8694c81b4993b4c7464e531f887e4c3c0de486b92d621ac936486390c625844678442a63b1f6495185af24454c6e8dd843e90cf219c25088d711e132a6499926d10e7235c4394c9d967a32746548073263319040da926924d9327e2f492a292e7155c64f481592ea19744b98814a62f0f5497a52a383a618ec32c87d9254619b2451c95f11454c56436929703694c1e4ba897323e71f6491648c38f564c1c97391f311854c4e31d87d903a6) (ReplayFast.packedGroup 6 0x2c00d8184aa5f002400a818483fb07f40568106975f443c85c82e11ea11bc62f086f0957f2afc5d7552d90b624ca097c0c3025d54ae174903caa532184a93cefd03cd54968b381ecaa471c6c1665521850e40a2860d47924d942b61e882591f5d3d16154824c9e6318ec76d48ab91563cc416f82dd1e893cc682e82e11e4522ae856903905d23cc21c9c393248a22aa851d0a32a42430416b905caa430b6c16f9042aa3f006c0c550a3a15a428c1729038aa3b02ac9db4f39aa3a3c8c16b8f38aa3b0b7416c9042aa373cc485182e32071546601e818aa833191406481ee83e31b7ca0c41e783ce18140f855178a665456300866aaa2718dc3355511820a040c012550f8082543605280e2aa17251437555098d221a5c3b055078d0a1d82a82c2710f761b7c4155471a8e219b2a81c6390cd5540605580e2a7ef4fdc43b54ff90ee030c32293f6a9f753ec93a54fda4ea05bca7dc045030553e630c861b08255196a329138a9ef168c13854f5a27e53cc10589530c5a12342a654f38bb206a42a694f189ba0092a77c5510a9e1764316820aa9db0c947dd53e98eaa11f426793e8991f53646479173a9b2082410381a922e553ae043807f00490c3e01f830ea9d3029408554e78c1a14caa72c5e90cd9538e464888aa8cf066c0e6946703ed53860ef8206a9bf17242ec84c6a9bb519c59a54db891a03fc2a654d983b6069410254d78f02481a9c2c6352709522605f9488a9ab076c31854d38a821612a68c19712c1533e01a80e2a99b1564a65c4cf0a654de60d49378a2a317940e69150a3cb19040cb91e4a2a3066c8a88b3490f311f443c520fa41e167aa64c7e7105552962cf94a50725531e39487f8a3170c4c8c5831ca9835304a6494c7214d532616b82e31e69531e16e8f3ca983411ca60903ca98b0b5c17290baa9870b7c86a54c185b23c9a0d7c16b035d52fe02194bd8d8e0952a5dc19322a22cb243cc07110f152e6301866c8977206491c866a895712ec25585dca96f1b6436b85dca96b18d42cf54a9a952403a187c6c3061e0952a59c101040552c63338665087952be0cb81b8a95b116c9605225a44a3b82a55c00b059d51de31f9476a9533fac1c78f98837f0bf40df54a785921a7a45bc8b712fd529648888aaa947074c32381eca943066ca4fc95f0885527604981a322e14bb61e992eca937229441f872ca933066c92c5497a52e4c02a4ac815124d484643888c4831b3bf49084187831a00340c354938ace030c4a35491a80214d2a3bc1970f0251daa47c6db04e152360058096a917239443453838bc64e0aa44c0c30176521e22f948591c6001aa41c4eb11c952060578024a8ff1f3c64e51e78e2a479a643c641190d51f67808c90a8f74b2ca3cd167192151de1e991e4a8eb0f4c0dc547381520b3aa38d3ab124d51be22b8630a8db03d40fa546b88b2147aa34c6350cd5519e924912ea8cb452440c54638f02494243ad12f03aa21d449352c98e3e02d416748b583aa07e2459c8b5116646344bc92c8957b077c55e546183aa1f64923545f807e0952a2ec70f0d3d1bee37d84670981516e1b694598fd2104227dc60d09f5515e07881f4a8ab238c44554538eb61d6434f54518d8211d2a27c1dd0206080aa26c1cd03ed512e24885dca8931f4c47254478e461164292544590d2463c47d93fda7fa07d2a21c0ef03f151068c781f8918f0fac4638970a87f4c64a1ed1670cd950ee939866ca873012c0035437814a0382a1ac7e9105550ce03381c8a863068c0e4542f890a152aa16c92926e33bf490b9370a85749cc3375429899e2392a13c7af0ee950960208472a84718b4291542188fa4d42a0fc6350bc2158c22d937ea83b03fc0125385a70a167aa0dc4770d82148aa0cc05d04e1505e9ea8810a82b1f8c20d8810a3a31a048e854138e0a2392a08c7230a49503e04681c8a81b072c105540b86f21dd2a04c6f90d3d501e3c887caa80b1b248d054038bb60722a00c90112594ffe0cf81c8a7fb16f429853fb8ab24d429fcc77708b24cd29fbcefd03d14fd606193baa7e7116493a53f1832607349e853ef886208129f6c6d50ec14fae0208474a7534ea44bd53e98a5e4f9e963881aa7cb00dc15c4879832603c40db929710f14f8e05280e4a7c311f4078887911d612929efc8eb09414f763d88832a7b718fc3c0859ea7b306ac3de93d788620f1a9eac62b0a4911ae2f7879708d649d29e9c7bd086220aa9e8c0ef03e94f3e47b886ea79b1bf437c8474a797014c04b53c9812e4f1e00a8182a78b25e40cb883ca787240443d53c1994a18c29dfc7770b3d4ef628e804108ed4eee3228efd11ea4ee60f4860d09f14ede01e80e0a76b47840da53b389ae1a7a9d8c7b906e21dd29d7c60b10354eb630792e0a757463c91b92c9a5922cd29d4c9010a654e9e07781fb22924b829d2c1df04154e8e01b8096a743006c0c14a0788da4a2a47fc0af18e521e643c88ff140d4e3e9c7922ca73f1d5440c45478e2e151c270539d890a15329cdc0f31f194e6626c851ea72f11f429849198dd224644a05395807611ca9c9c6bf0e814e4626b8630a26306b4898538f92fa4e368c681fa9007200c318538b8c7619b40e68927231e07d29c3c091270d4e2691c866ca70f17ec37e9332a70b1bbc494866ca707116c96084f711ee243a9c0c535258e)))) (q (q (ReplayFast.packedGroup 6 0x36d2abfc05704d93a0613582690db6015c6e14e3380ae09a26fcce331bf139f613e8e389b7709cc7288e69052a0a5c6dd8e811c8b015c6f0c6db04d9369e0258078899702bc2654ab9822a012c03a44cb8cc6199c83982b102722ae2024c4cb1bc2012405c8e451b4e0c4c73e957d8cca199c20184389b4f3784abe8c632906369c706557d85e237846e655758cca199c21c8e0ca90755bc70652f9aa7a205a6a4c5e71a91132e26592f91cfb378473d4da78cc619941a68157027e1d8c7488e8b1be614ac63244cbaaea369c2e985d509960f1a6d3c3ad0092391416a83890cc2199c70f9567110e22fc10b81b107c6397a3b6c76b0caf220445083668997199c332843907ca378463183ad2aea391402482d50712195c2e985d507560f24839956f022638946d38df1005e559c04f888111122284428836706ca0334065876d02ce138c32281eb099621a4a418e7caaf719943308805106555d66f08e0aa5f31994333843a9c8b39146f086230c424be46318412a5f339146f092f9073a55b631186210ba619942ea866708220f2421d52f98c4255b472282c9047a092411285d30b8655d43ba92f92aef09b400c869eaaeb174c2e1836d25f209aaab6ce451bc2188c31085d30cca1754333839f082a1044175843b079241cc7208e891ca20ca46f8556b8f9e491a8c4c267079139166f083b91cf538560ba82169bd303d40fc4de388720f1a6f0c41f1baf199433088329b671b143e54db18546015c55ac6df04d90c26330866702a20862024c049083217442e986650baa199c2e18db10612012420c83051caa0ee6332866708710c260248419156a0c2433286670872198c3338e4306420c7c6f983b91c7536c621c8dd6956b0be4184c6650cce10e46ec40498cc6199418480490ec63782024c049061236c4ab68ab51b6637a46f14e05809a087a6f4c71b0cc619943b386cb1c2a02a43b28e4107120b540158233111623246f44dff893a1baa6f4c2fd0ba619942ea86671bd210ec20183c89bd33a3cabd8e8c9bc70c247444dcd8c42199433086132ad620ca6d9c339062a0c4c33186671bd20294088810d00ba04cc6ff831f1c0536c6184804906722ad433186671b9a0c541898de9014a378c0888db300ba0c7c6d84de98cc619946fc91891c0a37ac18f8de89c0b0c847024df99c8a0c846fc4de38cc6199c6f14dcd86120124abb82fd1bc236ac33186650cce46246e683251b8e02bcaba55778612012419c8ab5063a02a4abb557b8d5e1ba2abbc6630cce3a246dd8e411c720c946f8957580a60442184c049061255d419383291be2198c333810d026641cc6ff5575809238cc1844e938d9a1baa719c6630cce0c8c19383291c6637ac1dcc05d014a0442184c04906722ad41898327065237348398dc6809355b455a83890ba2174c33286610baa199c2e18e51061222048f18e9305de375c0248dcd08760ee4368c3ab0f2a20ca024c2ef0cca199c0248dc700a20cc46f08e151bba097c1d6843a80930bbc33186650cce02bc088804908761d8c1d68de10da2087a749ce510cc6199c6318dd91c8655cc748832f2aea37ca631c6650cce318c21d4de3826204326edc26125d50c2610e82d5046e08cc11a802b0d521acc35795771d260c246ed8dab2af2378a749cdc51d363a4cabcc5a72a9555de74c83091bb955d609a810caae7198c332876298c7318c21c556d956a55b46e58e190cc2199c6fe8219029604cc70d83211bcd55c639a869eaadb2ad46e582ef1c3655b48398de71c820ca47164e418cc61994720556d85de198c333956d1bce04340998dfcaadb385c1928e1a9c831c6c7204e158cc6199438d86d50ecd37d60578764956b2ad417a82f31ba937260e6863b03d12ad61d18dd506160c047288dc91c2a55c455a957298c7188c310956c956b08f418586610cce55d455a80dd04312ad6331866118c62ad42c286630cce04346fa55758cc62adc0998df098c705340998df50ab2318aab9c23d0cc231aaab8cdc9022655be3308667043151a62f09468aadb0db420a556b8f2a204270ac3211c29390636f87669c2b0c2c7204e05864a38ca55cc05302112ad6331866115722adc2ac8ab49b9308f46e482f50602380c70283231c2a3814190831f1bca37fcab4c6df129d559e0178232a0e7198c3338ef7815e01740884ecb9d9639bc726828d1c453b2e7658e570522386a765c289052e38a21d9c3b305220a3c77b43b3a0e60a6c76543b1876616fc1d85565838606baab1c02b224955860179124aabf01e4aaec8e31095556e2fc8213253955663aa8816aaaf11f42ae8530aaab1dbc1c1550d806a04c4a8655538e1e1cfaaa8c0550386026aaa7c5f10ca21e4c93a554d820645ba9e0c6532781552e25c86bb007611daaa4c5e70aba19aaaa3c16d015a0092aa2c5e70ce1550e02e9504aa831064a2d553f8b5a16f4335924903ed54f64bd897d120249cc29785ad0cd554ee31d9539a47e19b2a9bcf3d208e0ba486a5535859a0b4c054831caa431be43e547438e2a1b0c17b87429da30b4c1894ecf9da2419c81982831d9d3b467688277051e3b62768ceef04f24242761cec3051a0a0414c8ec09d873b0c149827b1da13b0ea908ec2813700dc04d553382de0e1aa95d5332a563cd416f8f26aa570b84a9555339eae41bc16e90baaa63) (ReplayFast.packedGroup 6 0xf9e1f4860f07cd248637a94088ffb179492b47f58fea180c3fe4769992248e48f946d181261bf415c46578cde49240fc46238c06183c64245d1a46e556223cc87f12fe205a133cdf91c7e396c1978dee82a7372c13340cd873a1042024c6571c1655bc02480cd02a605140a686570da239fc0998df12ae63a2429585d10e5e0bc423c45d18cc631920a9c7690ba21a5c32b81530092188c3108921059e1052490c6571b8639ea3b4c6571cf603340548c628ba3248432b8e7b02a61da4066956f028a04cc2e8803d004917462e886650baa199c03282610875248633086671c291da631186210eaf08ac1148414837f02a40df46d1819a052cab746578ed2054a1b2c0570129099e13383648997111c778881882a71994333843902a511e6765803f04a21b1c6e943b9877211e471482771c7911e614282911c2d0ee671b8e6f04f6388a0a9ce7b019a0e2426581b107460e9c0bf83b91cda389ca41815308f2044c7068145026636f46f9802b124111e635086b50d661abc74a8e9b008211e2265c6610cce085caba443d81520b2a0a9c65702a50bc635e823b807e09420a9ce271caa0a3c11d8dbc819b033421e815309960bc46f78df105ce1b446fb42f18996054c21e82f10ead1b4633286610da11d5e73d86650cc239541738e8f0da3202441942f18092188c31086650cce36ec1d182f08997054c21e80491baa37641d18dba82a736ac06686630cce054c6e68dc682a736ac33186671b9a132c21e80cd1b5e01243ab815289971b446d5415382a6379a21ecdab0cc6199c2658dcd087a03344a444cb887a03342658949929237ca265c4cb12923952265c6630cce132c09c810c8997252426547698836375a265c0490ed230e42e985d507460e6426582b1078e390c0f883231d2110f606686d11be239ec31186210cca199c21e82f1873a0ee420a907305e210ea21ec43d00921cbc61c84cb18c51b46ab780cd0cca198409f8df302a6318cabe86d09b9b04fc086475785d20b746f88df70eae37aa6e5c6db04d537163b5836a9b7737146dd8dcb1c360b9c16c8e2b0eae38626e5c2e905c60b7472c87571c7d37166e88dcb05ca0b5c6ea8ddf0eae373a6ddce2505c63942490cdbb0471054e311862107460e741dc8415236a55b2066cdab02a6252406645c38d7a3712066cdab124201246e680cd044a1b0c6ee85c32ae63a24abd839d232e0a841988e348b87174c2e183a90f953776ab983291d1103366d58e6901da24846ea809f2ade044c02483890cc619843338e251ca200bc17182891872559c4448851019a138c10b808d02ba0ae437e85809b8b0ab46e24dd38ba6170c3e54dc580720942184c2a7061124860a986230c42375c4908dc307721054ab691b5075620146e64dc38cca199c1dc8db586da10ea490c6650cce24820a9cdd91b6a39ec6eb8e55022e55bc02483890cc2199c40482171d1e06c417381530ed236f46e19567005636ee0258dbb1111054e74786610cce085c30f861302a602347458523069e13cc5d84db59b6a55ba6ddc84900e936d66da8e7b1b76370e1d18e269b77054408983890cc2199c0178217036239b46de828f009601d46db95669b7301e46dbc849111136d673d8daf8746375c4048e8f05d2389a6d5ce0b1c1a252633286671bae248620d84388eaf0fcc3ab426784ce370c1458e2884cf0a3413348a38dbe09ba3b4ce551cda0a546de472f8e5e1da470d828f1b691da614a82891b5d1cbe7268e23051636e232bce6d0512389a21ec1392add0d9670d8db50526395a184c6db00ae09ba11dc3091c19012602482730ba619942ea86670476106421c8e6d06ca0bfc71d8e271d020f2a1b2c5d30baa5604ac48397078d08ee11d83391b750bc62e985d507960f24abe8c6284cf0a646d7423bab060b541c485d30baa38e47468c632afa0f2472082671c9a39cc17582f105de388c7388dd30d5e1c0c017823b111620fc39542679d1a318c71c85d50ba655f41e48e410452199c332843905920b1c1f29583009209cc16a83890cae091c12482eb05ee392472d8e5904ce55dc1d4843c84cf0eb434886db04ce009472b816312420d94451894c8caf195c7468c631c7217542e9957d0792390411486670cca10e416482c707ca0eb4ac1804905aa0e24ac083ab1c3e38b41788e2b0f161cbc34886db04ce561c7148037124200944a4816311420d92397c27304da55dc02b86b92b0d195e71c85d50ba63a34631957d079208a4333866508720b2416383e5075a012413982d5071208b4148828f2b020eac17882ef0e5e561c6e28db71b561b6c35c86af005e55dc11d87690cad1cbe02b803704da1a4436d80251d32377473081630d5e00bc1b2872f04753a3671c804904e6174c2ea958d079639b47138e8185220a3c7468e451b7938e6024958d04e639a4712827705220a3c7408e389c7709cc7368e2704ee0a441478e3aab1b39441818dcc9cfb1b7c1354dbb809239446dd8e7d1cd1562e02e8268887b18842e986650cce4ec43ba8375087956261398e551cda09f414a82971c773a0471d5587ab0e0a6c1478e28ab0f370c1488daeab0b00dc04c55838fe2375aac0cecb2b0a560c7268277051e5602ac2cecb04e6386c711827d052a385c7228daeab0709cc13a8289051638dc7228db8ab0309cc7658e351c8a)) (q (ReplayFast.packedGroup 6 0x1112a5dd4bb186e18149ed5645a876234ab21c65301ba1cf4aff5641a76244ec408563f833607eab1ec22b044e0f32b1dc15902c203b42aa8530ac732334b1bcefd125d58d620f90028f1b1e34a055633a31e4852b18c825202110361158229081924b6476892cac5f13549a04e999d324b62b16c7bd085a50d41e6933b082d4bce0cd92f2ac571b0435f9274ac5300f40c24c7d885a163c1b68c7d2869589e3608740ac4b08f41a6831cac47191c394941925c61fe29a1c571268558863468740ac3f35c42ae8d8cac3b066c0fa4e998bb23a62482c7151209586e34c8740ac33477429256178c7e382ab0ac57b08ca147a642c6391909584e11e834d0561584622291bb03d9583e0158238ac1b0c9c40c541ba836147ab05c34315e5582619183ecac0f02341a681c905720ac40d0948ea54b066c95256058afa1d1ab01c68112ad38ee0ea8e3aac030d0c09648f391e62312affc4d50ae2148a97dc8d508892cde5188a35166e530a498c93125f62aeaafec729191157ee06081ecabf3017408355f781ea2f7aafac341175921f643e81f6abe739a41678416a843155ca1055f186862a72af7c5cb0c6157b606e85208bdf11942f791c10102130aaf5c63f24a157a63e992ef0fed39fe325856f1cfe4da2af3d23d2bb92cde8fb8b36abcb0d0c56255e38ade19eaaf0c57f0e8d577e2378df8a7bf4f7c49555dd8c7219b2a20d4411195576e46a8912abb319943de81a3286a575e29e85dcabab13b43fc53498c864d22a22c0f1099e51140f655d3a39a1772ae8c1cd24f5573e19083eca6cb15649b255bd899e56f2244c1a1091157363df9336ab971ef42169434ab93190ca6355c78c864942ae2c71f09c1570e2ad9162ab830d0c09555bf86da36aa935c2bb07d913f693584fcab7b156c29855b1ab6213f2addc5bb26a117d62fa84850ae6130a8e0c455238156e62b29254ab6f213442255b5919e111aad9c725123556c622c87771bf156be2bb8746ab1b08f41a6958cab5b133c4e155ab867a32aa6dac34118d51eee20a8db508251e763dd882a8e731e7439c8810ab5323ec29b55a78aea4572ad2c4cf11f623942d99350ab4705842a08158918f231c92855a184e2122c36f8552ab3f168c13755778d0655da6f9c69b0d2e115c6f94deb8d22115434b84571bd556760529598ab37068c1e5559980a6041aacbd237103150160239404ab2b010c12943ef8442088c1f75533aa660eaaac9c0a5020d56460b7838484d309a413580610b45563e05a82d28913122441c558d80fe09841585589844a08a4189558788060c529adc4b126b5560e29d8630aafb1b0c129557b8e2a1cfaabbc68d0e7d55d638a82d2aadf1ca4657556d8b8e17241e3556781e214c2ab2c0530129553636383010475550627488e4a81f0acca0782b8aa7b1f4c3e78d449d1f1a1c34a873e8cbf197c7475513899e15643aa953d103150762ac951281f703eca0e550b858e104aa78c7230631537e33184851071113e227950aa997459492854c98ab2356aa61ca31146a0092a56c48518c5520e151947580ae0262a2dc6bf2893554ca64873ea81f015c13854098ac62b829f7c2bd07d94f6e94c94e4a73b183c0fc538f83aa49ea977d2ef08894dfe004800b020d4c662fa857324314bee498834718714b6e9e18530a3a7474c7f95249a41e402a91cc7bf0916460a907c6792231474e33c90f8a0e708f41584f4588aa164c2ee4ecb81a603640124ec38342019274dc22b044e0f2270ac1a31c2a072274cc4c909861aec8d04e9580a600d404c49c38b1618f442e49bf9386271401249bd937e26f40124e9190324b1ca654e8f83aa51224edc1a3281d27664ec89db004927be4f789f100493a362ba939c9d1717d42b9867a9d131ca45fa4e818412081c2e4861b0cf539fe2e2867a9cf715dc33d85c50b92153431682029ce718f4a564e718c7651c2737c19728e939b60cd938e92cb1e044b246f18c6a1bc2734c42d2a81398616b94c28b1f10b4a2d44d38c764c620b4c58f02d1120e22884d2889f113c2414e5b839a474a70cc6651c310fa636283e880ab0154ab24e5989ba553272bc0391e89395605782ca9ca306ac9f74abd88562af2726c5e527b508de10e82369c931dc434a868f0ec21dcc4154e438bc218d49bf4e41875252fa71fc5ef25f538f61ba923a9c770fac46292d3231a25dc6ee4e3990fa07e271bc5510a9e1234a7848398b2220e2297c55d08fa14ba2a1c5430ec138d68c7865f0fa648540ea85b711c9151e31880b10a8d38b63de92da9c5732043078c9c9c53077c33387e30ca618c2713c1df04053896106819f0392490c96a4e1b8c6a1784a1f4e198b2611542ff87b10bb9385e87e9121072241ba70ac5c70791383604686fe9c171e049074df98bda192493a4def88ae1a5c22a86910aee37ba6fbc57b1ba137ce3f786309be3070c2ee4def8ebe152a6f5c75f0aa5373e154825091af3b0c6e788d720660a2c76c4de788a611542fe84c69bbf537c8b84ddd83aa37669708dd58b7e07da204c4090c61374ea9a83149b7b1ef46de4dd188a6115404785fd0985373e7618ee3209609e48424dc785560bc26e1c5ff0b2611543da8dbd834617726ddcca9267d36be0d583ca9b571064632c23d0755318e07d84dd0a99252677e9217125e1fea1f4c5a708ed) (q (ReplayFast.packedGroup 6 0x5d663548238aa1f09dc11c550daa1e5434261575783565c1c317820aa95f0f5ca5752c58bd64b12baac537258e5562ba9d37d2ab15d4690881eeae9f014ca74574d833e0724712974b827a4deaba4c68f07094ed69da8e72aa7f4ed472653fd91f6463c0e693fc9cf715dc73d52db81ea07e4a9f92daae8f068410680fd04054e6604785fd0c9e11942bd817d098605dc8e080d527314c0e92c83432605471616f91c4ae8b121c26357438742449aba0c0150036042aabad57506392f6631a86370c762f62b9fc225044e0ac2b9ecdb7046d5cee32286471b05054e0a982688caf073432b573984224612b9bd7152a5b54b409555378fd24b9426a85cd0a461504a1a5175a2ea54dab9ad1e31142381433f8368aabb557422f5733a2ce4b2ab98c96f24e651a2b97c1c900a600dcaa3572d80725cae35e8252901f165c2c8818a9007203c401559581b605821d4c3a92b2955f60258029022a01e26ffc6a30d9e37fa8c5d18b008655f412983190d0a550e05782d2aa0b15849b151818016042a793d1811e4d44062d885bd094943a60ef87e9250a23fc20940cd8746033238ed5052a8606a410541b38bd616f40d984a485a31c741685071a1d241c41c59100ae53249c46083eb06b20f1a40ac7cf039a21f422285bf10295c9e47d92372e0945263e7881722922cb2b92c63f12b15c8e77e92caae4321a4965571f84b20cdaaddd23711f61d54add881aae3b152c2a7848d020d5c6e8229067050240b2a9bcf931f2e0a5c7d05181a30254dc1718f56a3030ba41728f3c9e4f41bc7939536a2eb45d41469180a2eb45d47f057198b46512ab8bc7ab076d5c5631b85670cdd5c4e32d863728515c46267855b01e614cc8dcd1b926115c3e0b68182ae1b16442ca87a0ae17083c0cf93732e055c2637e809326315c1e3de882aae0b14d429985bb275d4a8640b92a107d939ee0808e7b0422185c30d854d0bb2080a265c7550686132a9f3c1fb03f216f42df860d0c1e4f9c29b5703833e083c104570180521a8c27a96ff8936117ab7ec1132df75a146b256f9a5ba4acab7bc19b039a21f297ed2fd03b63892b7ac7811c165bce2d79200ade31c548ff56ef8c7619b2b76d1f725c95bae0d683c6943f287cb74c1a30f6a3a6ab6bc3cf087d4c360ea87d9261a19c2b36d237231e5b5aac7c1fb03f216c4b36551790f6545c48085ad0a694d8e31c866e8c0315849b189270c01461e3cb85f1230d3bd61ee8ef49cf7084473d54b58bc252d2a05c7b9281539ce2f18e729d2b04c474a471f8e3e563aa8ec5912a3925263238948aad718e4ab553e98aae4fa2a79c1a529e54bb60cb92eca4631034918496b844225aab73cee72501589eb13851eadcb135c39054cb8c72532caee56e38f264a02b70c39f2dbf1dbc3d051658c724592b67c1d5246e463c3ec8dd8ad4344bcb37c7552d9d559e332966ea7871b7c448539d83365a8292cd18f273a4962300c0f10ac25b5433886050c0216b40fc93c32acd5b7605795f8a73b03bc9ce56db88f614da97dd2fb12655b669d596caaa970a941aa4db3aa9600ec6d98476adaf07e40fd860f0b7155162b49544adab15843379363124d5b4e37984c1890e1302b68c921056952861e794a092d33be4221860f12d2233240ac81511955b3e4938dd5a31e48dc40b88190c1e3752a5cc8cb11a6257c91b9273297216e2b66c7cf079e488292cd237231e16e492c4f2785ce3c9ab65c9270cdd5b2649082b8ad8f0fc41e556c58d7e1e82b61c377078d5b063f587ed124245dc3d987caad7f115c22985249efb1f3c3fc4f059e0a04847be56bd8b2e16541c156bb8cca1fa4a3785230a3e1b0495b56b987aa111ab5bc0f51a215ad6b018782ad6703d40fd56b18f9e55649c6897d0b6249ccaee538da71a5562b57c5e907ae52829c6c97d01ea4e32b56c7cf102d5aaea008530ad531c5c3af493b87b224eab2cd6591a955a9e490834d05715a7e037969ead4b49cc8c694e50c0a2cb2b51c5e903261eaca3886230c0a452ab50c7ab229550aea15897cad3f0f640de569da4a65482b4dc019003e1154083854ca6c723ec8c780f103f607e42de9362ad33064c0fd56978bd25772b4ac343159556ee2ac95baad2748f433855c181de5702a56c57529595a4626c80b6a8df164ca37568f867a1112b46c62923bd5a2e2458ca4ab2f565c4934d4795a615846a35685ad0a352ab44c5250a4213542c356878ad2157456b4de38346378ab42c56915b15a0e31c8ee0ad0315c4b3fc4d50a9d59f639e8810acf71f4cb3cc6392bba45968b287f8abdf1354af78552acef0d1c64456758ac23442972c66325c959ce375845f2ce3236c4a0534181724d02a17c4d50ada50bab37c4d50eb64adaa8ac87b231e240449395150a614ade34f9177256d59b6302866aa7fb133c07893fcaa2f21ec8c78901124e545ab35c52f1ab550fe31d943ea7bf15749ef9548a87b18eca1e8dc8acd3122c2ee5667a29207d2b32c0450985544e31b9512acc7459c26954038ea2246a2e3c5c72805598605c963aac4b1cf406e841f2c49597e2299274acbb003c0108182acb713ac4e156598aba356ab2bc2df1f89595601586af0471594e9119639ac72110ab28c43b2005593e357823487d301141f4564d86b20f22b25c2e91fc5592619e8b3a98fb1ef463e564792aa) (ReplayFast.packedGroup 6 0x19ec322864d1a3a4bf4603881511760ce405c8161011a5fca078c6c51a3e2f0c11a820f180e073433a90151a1a50948c78dd503f21d2407680f12fd950965e181cd1a061b1468f865d119621a44b3844506720d24b3b8c4d047a509468e86470f9e22ec7be80b9022e1c8c0bf852303f23454266887f0b161842a12cbc302fe1cf420f8d15063a190493b5015846a2f0c1078c070d8a347c32280c311763c5e4188d1c917707340f68869231e48dc393d44d09f716fc9bb42359a062f0c08985f907121b1468f81b10cf61d1c30b864d0c96345468e8d0d0186405468482350ab63444b84915b090a3134a86834906aa3c3a11ac0c30226401c78b8ff909f6039c18287270e520c2c7ef8f9f069208d445d83e2a02b124c22d85651e2e509480a552d8ace59d48af8d0c8d8b1b1468154e7833e0834921974b25a91b165e1882f1a3218eca738cf70d8a1554654cca90cdd539ebfb819f085e4e940768bc3105e346431d86c50aaa19bc4948efd124e23ec3d894350e92150468894e703d51b165e1882f1a3218ecbfa8cf72a5a19bc4948efd178620bc68c863b2fea33dca9697f7033e10bc9d280ed2f5e2b2c362969521a554b6bfb97af1596067c21793a503be28c451a85692cea342408181052a5a159c686552d890a17f433284d5285e44f4410875b265a18542cb92b7004a119c04584c2a1a754b433746c5afee067cbfa8cf7085e4e9407697af1596077c5e1882f1a3218ec33280b9018634343628d1d0f6217fca1a97f90e92249c49488fb242e434c49781eb0ff2183439185331a221524a9b86150bb9434e51885692cea342426a87590eb64cb430a96ba8d8b2b2c5e180c31a1a030464480b90fd210bc0ef8a31146a107439e865322ae46e4208871d2d2a1484a9b86c5059202bc3b7967502164b3434f90d300a650d436a835505d60ad2bfad7f5178620bc68c97f7033e1ec42ff97332ff328c4aee9363225e179c68a8d090b224cb468896750ab25fe45655191a8864644ae05341a6821fe2a22c1cd0186156ca2257f7afee20bc68c57fb857a3f12bfbd7f7180d5fe69cc8d0cafef2f0c31d81cd105a34740f588691dfa463c49497d928995fd64168d1cafe70d0462657f182421122bf7c1b70b3e01c43bb92031a115fb6bc18d10afd75a542244e0b8c7e178c70557e991a2216409585552fcf17dc33d57e58fe21d14afe900aafc74a5cada57e1886a400abefd33518995f76b4a8444afb749444b3896f231e49cc90a97d98b625772b0ac5fb26594be631b855925f117bebeb862d0c3615ecb0a939902da5c3c06a85ef25d55f5e316861b0af611a4beb57d5978618ecbea866cafaf036c28f57d583be33dc6548bc2a82f194c39e9416899317ec26457d38a821d8ab81c19f2e050ea636383a8afa308ac11383c2adff1a9cb7f51b983be1fa421784128a63133c8dc85308f3b09ac73e879caf9f1adc39f57cd8c9e119428e51b7871a46dabe5d6bd224e1dcc31857c9812645c2be3d4c1062632529dac3e100e64ed2990d3210cd95f1691f8c90af8716149408586a54b0734952519da33a07b2be0c38b21e1005e00b801d02155efe26c810aaf7b08ac1148416af7702c40854dbd8cca36f2bdcc1a1233d5ede41185dca06f0b8481b56218d065882b07c4ad00b21242359c6b32c1d560e0d1819f086553161009582a46b07343e792230b7e3be2823c42b24691b5e2fc821313b511de36b94b7096a17c423b4c778dfe1ed463b503d829604d41014e61a07a531473090a6a07b411c83782db20793b3676697b0aea30304ba850e1833e0724712813b26f5418e0ee8202a0a7418c1c6839120a5418e831838f21c1093e155824eaa1700948fb950aaf6b0f3c77d57b3839a3204bd896338b6258cc43457b18c8207aabd7c20d16795eb6329873d28295eae941862526595ea634f91770f160dd4a134dcd83fe37328dbc3e3236e0da2bd3d6710dd95e9617f8e56a753067c1078e2691f31d5407993a9103513ee32380c31efa25bc43888f909f607b2bd1c7b5078d5e860d183c6abc7192caf1579fa67200dc0c547a18d061b6c3d087caaf3b0a946f0579b8fb238eabccc1d519095e5e0e993eeaf2b1f4c9f751478fa6451a97cc755099e4be2bc9c3cf08855e461a0978f8bce5e36b228444a87716bca1d56038f9e18e42f4866d078a249c49489330f521e9491b921711aa205c3fc87f708861d2c35583dd2c061e12bc5c5bb0a6d573e8c788c12b9e22d2bc4c23d12420acabc3c7cf2ee55e169c8869eaf0715bcb3f577b86320e8c18b5703841e17e4bbd9702a4671ed491957818f56594abbfc7d92ee55df6031826caef75cbc102577985760c5abbbc6390bd2591492f48c78fa6231a1d8c25911964b3c1d85775ae4e249aa5cc8cb2972255491b93ad8b5e4eb2bb9c3d724414c3698696cf124d5a4e1ee85e92d26110abb8cdd523b15dbe90b8f7ca7bf179c23e93de81bf035c06f8024ab0b015c25e9584aedb20943b1576b8db6253abb4c6bb08ed5d9e277849908bd5d96295856aaec7053c0735761834617f4ae6575f8e0e0b1238cc6db04df1c6413780610bb94dce9b9843aa9db5d7c7f294ed1edd5d7ebaf832906623eaabafcf65064e3d82baec0e1014e080abadc0130016026204ac013001602521b4c76b06d15cf6016973d00f1))))) (q (q (q (ReplayFast.packedGroup 6 0x36acb6083750c622cdc26b805300ba5b42339cacb009e2d4c03881b5252e233cbf540f18eee03c43398acb11ce33dc6fc804508b217b4478886910da237491b88eb1a2237046868f55106234743e9882f1a3e205c9bb87490f4615449ad87ca9b835e0c41788310e92347cb568d1c91e32f0c9658f1691cf37e422c86491786013c5a98acb146228d40ef917f03ce24bc0618d0d250237046848d110bd601c42af847d0942239c47488f1246e2104a1e81b7274a16fc2178d1f0eaa206a8bfcd031dfa2334bee4f55809e2d4c23d84851a1217acadc4dc18c921644aef978325ca45fc36e917691bb21bc47b886d11d6013c5a98bc30df634349408d090bd601c42af8dc08df7191406195c28ce703c45658d150df620bc3258d0d0c2e2f0c06181e710da24347398d0922b634442ad867327351bee0788d151a06013c5a985e5178619043bb8acb105e20c468f8d1d0f0232f437d8cf70b5221a44368efd246e4a5c48688cd26ee110c3d185bf2ad51bee565882f1a3e20c468e87cf1786013c5a985e50c821bec68680c303ce21b4439890d12e24b0473987f908b2342427795fd08322374688965107c231349cd92030cf2176c71348dd8ae623742fa94cf1ea91bee0ef882f0cce1bec688978322fe1b742e596a88df720bc68f88311a3a1f3c2fb96bb0df6174622185d111951bee0ef8667009e2d4c5188a3507c231349cd855f1a12480c2e685d70f661ebc37d869f2d824e429cdc5291a3e1d8c3aa939aad77013c5a985e50aaa19e42bc8e271a12063c03881b70eaa03ccb93885eaca3013c5a9886910da23ec94b93010b7a1d549a8548b8cba19042c581d30b521f64a45556b87c25fbc626552d80ce01c403797df1a1103c60788d02a87b063c2e48bc3009e2d4c93a8459036e4fd403892fb9a1a4a0468452358c56104c05a92eaa43f194431846c5893e3422078cd1915964bec5e1804f16a618ec2f4943d0cd5013e36280f1009e20ca905c1cd2ad5013e02780f11a3a340c3628d1f1786084c1078acb022e301a027c04f24163452027c6c51a3e03c468e87cf1786191c0278cbd193a1e04b79520b9a061b1468f80f11a3a2f0c0278cbd0e8e1554a968cf72ca248d4603920b27522b2c90f86c51a3e23ec91b9292aca319242fc80f11a3a013c65e8d030d8a347c5e183db189a59446038e5b022e1ddc5658df92ab64614046804508ea171ca90565197861b1468f8d03009e32f40788d1d2a5a33dc3a385f9146228d4905974d159554b6b909723118223348a38443071a4b2c76bd2e32425045e32381cd102a22ec08b8ed703f1482e08987470c921b1468f80f11a3a1f3c6818bc3275203b4b4a844511965fa491b80c32ab234342b78d1081e3500c5e180f1159618ec9058d152a5a2494b8a8d092dc63432a96cd0301e250f6499943391aa5f72905cbc30c7603c456585e1225e482c49487771dfa1bbc93681e7258233dc05c80c1018611646448d0d244f1074a0b40f1978620c468c863b01e2083460381cd204b134c4348efd231e24a40fb85b10cd903c65e18d03106234643628d1f0c7617fc0278cbd01e2301ca5c844307b6313404684d3039221a40c78f1da31e5132078cbc3106234643628d1f0c7603c467b8ea383a61f640f5823590d23bf491b8929244d03c60cf8d030d8a347c0ef95371d4604043b18d110eaa403420e880907e632248128fd1067a0b847f2903d1e39013e07886c5009e34645188a352866347411a8c07086a5c0aa19c04f280720c468c423597861b144b18d1e81e3340c0789695178608d460381cd009e34643628d1f2ab6084c68688311a3a1f3cb118c890832594295fc7231ef908d6078804f1a3217e46818a31146a4bf4b4a40f182ea013c68c8a31146a03c41098235180e067c9d4924301fa4afa11acd030d8a347c5e188151e2d03c60788d030d8a347c5e18acb2806301c40a8d1d01de2f0c0e6855503f221ec42c812b0182030c64482351a19500e5658175009e34642fc80f10aaa1b1468f819f041e4ea4076943328063442a19ca31146a50960818105257d500e3aa972710aa50cc096404f81e2155468186c51a3e2f0c31d866f124e24cc47d923711aa013c076966d180e5f74949c0ed020234443aa9704809f54b45659293009e33da949c6c51a3e2f0c31d80f10aaa19bc4938a31146a5b3ca12404f82fe3454a968acb0d8a347c5e1863b01e2155433789290dde249c8c78a33145e54dc60381cd2cda4a4c0fb8dd5009e1f5c3ea81990bc218ec905943d258200c404f86b1280554de0cf820d1c4d54b66818bc30c7603c42aa866f1266235408997dc866b19a441942358f2a5eb2078c6c51a3e2f0c5188a3501e2346431d823515960cd460396d51a2205d40bf8d15225e249cb368dd501da1d240bd8e36a5f754b42b48d08866b54dc11a8acb1a0603c468c969525f615a42b38d091a1a54b4a1780ed23b21d243628d1f0bfe225c91b8335102e206415d87cd0fb21f3c3d18cf71a3a077c20d87950ca6104c3e594150e6247a297dcd03046a5a545e180f11a3218ec97d866eaa6f08d45658bc301e234643628d1f0c763444b3a866f124e1d540799726846b28c451a8235284b301c80ac5ff25f908d65e180f11a3205fc70d8d1481e3340c3628d1f178628c451a85f901e22b2caad82131a1a) (ReplayFast.packedGroup 6 0x24dc0f3892f039e07442f887f70ff21ddc3bf877b250249d468484590aba11f429793df093e1c0c03580290d9a246a78bc04f16a632445e14dc18366135426c862d009e2d4c68c85e917863c5c6e08c069e2f013c5a98bc31a3234742f495dd12523bf40038a31146a390c965937519ed390e0c092eb26f203f41054dc183265adc9c54acb83be18c2488c6310fd220ca0d9cd1d009e2d4c5e18d190b22191c00381b30aaa15c42bd933f1b7634446848927125233dc47d8efd126e134c0e5860d180e14bc33386310fd223be3aa8d1e8367013c5a98bc31a3217a432395dd12523bf490b81e7125e4d0205dc6410b3d001e4778cbd017634645e180070c8e3c5a003c8ef197a02ec68c8d03000e06cc4188d1d0fee50cc4b841b391de32f405d8d19106220bc68e87cf1a3d02ee05d80071786013c5a98acb0c7617a464889290dde167c68a879b036523c6486860f26dd23be05d8bc3009e2d4c5658d0311bb0f7446e81e710da3bf494b88cd036a049c22448dd824a048c427c449261e06d205dcd0311ba001c5e1804f16a62b2c41885f7105e347468f8647242625bc4b88871109e23bc48888d511e232f40f381eb24da02fc06080c30176073c67b8c891a1a10643258dc1036a0f84626823d1c8634242f5859f036e34542de879b27e61282721c4930af21bf483691172eb2538c33e4dc1991232f40278b53146628bc038806f00d2342462688350af208f4440823320d936b698a81e6966f17c493a48dd800e013c5a98bc31a3218ec2f4933f12521bbc2cf8d15242e3bf45658d03166e32f446e8dad19ee074c0f680c11912107c9288d1c9b5b2f0c31d80071596106420d8c891a3a03048ce4b37809e2d4c5e1933f12662354495929712523bf4478c1e707ba5fc40da48dd809e086c003879b201d17d601a80970026038a27cd18f27e1001e5e1804f16a62b2c0038c07032607344788b3709f2346431d933f124e24a48c78efd03ea04540f644f99596013c5a98b3700e2342403388f1000e301c3bb84f91a1a085498e44f9978607340278b53018613e468a85e5129613ec22c88690bea4ff468844f99786030c32281cd009e2d4c0c98df908b24fd4595887710de23740fa88f71a2203b427c84cd22b52cde4788bc3000e301c0e6804f16a6064c3bb8acb166e34546d68d0d0c8a030c6e08df908b24fd4595887711d2218443788dd03ea06dc47b8d1101da17ac27c8f551a1213348ac4dc195962f0c6d68d0d018619144788007180e07340278b531a32549499f4dad9596001c60388f1166e34540278b5303261ddc9408d090bd606dc5658007180e2f0c0e6804f16a6064c42f918f27a12cde5e181cd009e2d4c0c986410bca06dc42f8861252e463c77e86ef1256515c27d8b2b25824cfc68880b91a1a116468c84d50c9615bc28f48f19786001c60381cd009e2d4c0c98777159623c459b8d150bca06dc42f8861231e3bf40fa811909f52cde5658777000e155402781b31a3217b432482150cf523c65e181cd009e2d4c0c980710246047468481f510ee3bf427d8d1525022cac68644fb8c8207a2003c7771596013c5a984fb0aaa001c033807100de342462685fb264d215e37e84c881e3190477e86ef03d24b040e781d10d62521a003cd0309f615540278b53000e34542f28bc30c821ddc56580f11a3a215c68c85692bba3424990892907c223c46268d1f128f1ec49014857809e2d4c2f2882f1a3e23c44308857036d23c65e1804f16a617943208efd0dde485c0f392c11efa02e406184590e46148468648578b7e25dc9bb40f1809e2d4c0038d15178619040788cf724da3bf4494883119223462078c4fb009e03c456588311a32086c2b396751a1a040c08284d51c52165c6d68037298513ee0038d1511e2346427d8cbd0f023c5a27dcacb01e2001c68a88f11a32251c68180ed0eee20c468e885709f633dc20c8b3689f7013c5a985e517861904936886910da48dc94b882f036e13ec68f485797863224b3b80c1025a215c0f34b37906234740278b5323a60f846268b3700a637049d18037263a061468697e502de36aa6e0c1ff0cf2443259bd35d0cf23ae24a3cacb11e234640038d150eee013c5a9806f189a01c468480670bca2f0c32086fd24062cdc2eb845909924b042bc89131a1a21cc59948f1809e2d4c0038d150bca2f0c32080f101da2b2c5198a2f28d2390c49489330d623bf442d88f1128e340cb00807100d252240e781ea966f013ca968b52928f04a44a3806d00e201a40e781d1290d23c65e18acb000e3454a3489290ce73bf4599400781e203b43bb8bc3009e2d4c56586731a3217a40d9933f125624cc68188eb252e216cb4a80070256030c68641b38ad2159c97d40078b321ddc5e1804f16a628cc51784e3250234240388129036a06dc05f80bb0b7a06440ca81b3000e128435288e308c519ce3bb8df908b203c45e1804f16a62b2c5188a350ce6079c77e88dd119a3444081810525d632f468183dd2fd519ce3bb8df908b203c45e1804f16a62b2c5188a35018634349408d0900e219cc43688dd252e34440da8103020a4bac65e88e787ba340a339c67311e233da339cd031596199c32487771bf2077c0278b531786030c68692811a12577c0608c89008a17b42c880f1146228d433983dd07c232f46268179047a)) (q (ReplayFast.packedGroup 6 0x405c7ce53159f2e0b7c7e152fb85aa3902971c84b11921baa8bfd17f1e25383e7e982df204d380670082df1c1d405e80b82df1f9140867e682df20414ab6b2b900aa53716643c24dcf8072373a949c02909e25bfa941cae701922aa2931c3fb02e52b7e278812315bd46767e282dd1f313ee616a851507461a8436182d5049e00a4021824d04e60a7491a82e12042405c8ce8fb90d9e01343768941128a236c424845f018a01e291acfcf1f9a3f247d4970109361b3cbd351d985aa0d4a8ced0210936405a8bfd00b05c23f128b1c2d50e8945668a8914b22b23efa8add6710cf9456678782dd1f263f6416a86c30a29454616a80e6a2970b5478b80e71c8541b61d294bc9e2f3c5c17382e11f7d3c5e7e782d91fc5390e7878f1b05b63c326eec08d229937261a496b89b830f744b04d1f842248aa68ed2e3259516de2db85b5229534664bb88770fb2377268ac1d32e513446a2a823684f33eac7c982791d69343623e8a2e9a13017408544e589ca13b409547f58fea39ca681c7232ef133de728862f27a532f610d8219033e4e9264ec3d722a131363208958825301c42af8128980f4de42ee4bc3ad9e47625a9c1d510f928ce23e84cf2cc2458a29ac47d0abe14d2518d30b0b3d28be3aa938092231d543ec881691df5dd4a3448e78c165e2a362d5e7088916ce0e6887d088a16fc46588cd246e3bf449792e089ef1f7c9d841b98c8e531a0c8d5490eaa249c47d9237275e14ba040c06b2806013c5a98bc31a06064467b88e71a3e323460381df010232f405ec3dd24dd020603580bd1a2a064467b954f08b206042f8879f0ca250543918d030092013c5a98bc3192224ac94b892911ea1f8c2c885e90c76001c5188a350c6214142668d0d28a213dc2ac8d11270e137462692eb07c202040dc9333031e1f0c25a4191809e2d4c5e180f18c76430205ec04f16a62f0c931804f16a62f0c05e892b192102f60278b530bd22f0c31d8007121a4b0422c80bd1a2203c40db806703223424261c4850aea07a62fd84c283232f0c31d804f16a617a4960845900d6001c5188a351ce61264686933f0ca615c426a892929b6147c77e80b901b603540f48dc9004a074c60385971c5233da078c663178618ec0278b530bd24b0422c806b000e28c451a8193180e04040788d091ce63434329857109aa153c2a694db0a3e147436e85cb01b6035439b8ca5255a18c2078c007009e2d4c0c98c07020216fc0c785e9178615d48ae97d50e92082c0788d1f105217ecbd540f1ab2e324205ecd030d8a34245e1863b009e2d4c2f4890d25821164a5a8777017a4c040db83e100ce5f7a05ec04f16a62f0c64889291dfa18ec2f4890d258202f401881e6817b013c5a98195032224a448694b5178618ec2f492c108b23424358806b000e28cc51785b31a1a03c422f857b0172236429088350e7a02f464448e7905a01aa2d9c92711f616f42d993fa8d8b2f0c31d804f16a6157499f89291dfa4a6c0278b531786157499f892711f614bc2d9c06b105a23ba035c007009e2d4c5e18a33145e3474323806b1a2a17942d98d190d8a1df43bc95dd124e24a449588fb1dfa1bbc90b9297125e07ac0f392c10ff218340e781d1017200c422c872309ea343429085710af63444684852f2aae1c0c47387531235239e0258195036d1b160358d15009e2d4c2f285b3270a34622d9cd1d00d634542d9864b1a1a1b144178d1f0f9e013c5a985e51786191c0038959193a301c65e8e7b1a22133ca458cf70ec61d54aac900d12ee106477e92171eaa32223fac90911f65082362c6750b67347400386c5178634740038d03009e2d4c0358d150bca38ac65e85f70c8e20bc8c2867b253a347c68485550aee34349da8d111ce6116c2678c4d121e244c486948b270623dc439896d19ee57f411e891080d701ac68e80070b661b161088c071786191c027895916a516ce03585ed1a3a001c3a3882f2bc24a742aa85771a3e34246868d110f9e11f43aa9559258e4d420d9c86f10e623dc4b887f90fea182cad8406b9a3a3464035804f16a617a4aee892b11d624a490b8efd124e193c686861b0cb216644738dc11a3e3c5c6038bc30c9e34342f8879b1eaa32243d887cb0b6610bc0d945b38dca193c68686190c2e2f0c3238007146228d441587491c8633dc0e987d329461fe427984f509da56944728d110b664a0c3624f55a832183cae44e438c361064a7c82c71c853c5e0278b53191a2f0a6e0cd03009e2d4c5198a2f2c05239e0278b53178617a4aee8929242e3bf4493923711f6191c0038cbd28f6079c49784d30ff233dc60384f31b823c5c68f92930416063c47389609e2f001c0278b5317861ec49428d030e920f744b0818f0b7a082c9a881011a21244632393490e4657f420c834d063a02e49dc406b809e2d4c5e18d191a3a17a4aee89291dfa01ac0d9d2cb19ed01ae0278b531786346468e85e92bba24a477e806b09a6301a035cd191a3a01ac2c8866703be24442cc8dc103be001c5188a350c5606cc7218013016a48d41cc84169b83013c5a98a33145e10bc68196031a3d06ce0278b53178617a4aee8929242e3bf46868647197a079c49787f909e6013c5a996931a0501ae0278b531a3217a45e18d1d0c8e28cc51781b3099a13546888dc1197a3c5c4938929125623ec77e921711d6) (q (ReplayFast.packedGroup 6 0x62c0c185f3039104ae07286cf0cfe01d404a82e1000a0b5415f82f102560a747d78f0b007e41b47de80a707120e34a2f8fad0d0e05bc893818b030617cca18412b800a025416d82e100ea039409586cf05e2012c051867f04e61ab411082d51e124c540b4845f2ece08c627197631f3d05a622688d911c620d4425816300f606c401e818307120e9c0538fa682571b3436782730d5a04ac17881691e123d7c7c78fa5026a0174a7485411f3e456cbb341698d9e0b5414e8f0b02d23d82095c6cf0cfe0b547c98f0f1eca08b47d58225007e029402e824f20da3f5c7f380a707120e34a2f8fd50d1205bc01240e584e601d4356809505c20b6c00282d5046203947c98f0f045a00fc12786ed12820e8c25f40e5846204ac13986ad012a0b8416a8363053a3c2c7b086ed007e029409a894101ca236c4434363800a08c413986ad012a0b84b398f091ebe029416a84e310c908c613986ad012a0b8400282d5065608c44a0894511b6212422f84e306c60bc402580790226113c14e80e71e11113e0738f0a86c709cc04a82db000a3e4c7d59159053e044c6d38eb4846309cc11842f1857e3ac414e8eae857f0a8c1548f8e845b0b547c98f0f1eca00e4116412b84e61ab404a82e10e0e0b6c110800505aa0afc195832d0256093c375894111b6117c27184ef05e2456478781491fbd0bc61548f091ebe00d40a393e2849f0b547578eb51d3e3a9c0b4c03f0e1504ae356844d009a08c449f8941128a478c340883511b62124702858d2ece5bfc230807b00f2065c1b187a709d21794095885510b223ec0b485330c0e113c2e042318d5a1bb203ac6ad012a0b6c002872305aa3e648bf8fd9007e01d413982a905560a7475c90091f6200b424d86cf06563da4052813501ca138cbd396fe80eb1c8c0028f9922fe025416d8fd92a9a403c16a803f05e240241268389073a3fcc7f582310926126c03a8eb884631dac16d8fd9014e3ae40a38354814f1ab4016829b22b6117c394878323ae19f204ac0051f220b542578fc504e6029c7e486ad012a124c0028f910e460b541d18231049e5e9414e8fcd1d663ea436792350dda3c344a0803f097d08c60028f91014e3f24356809509260e8c139872305aa3c5c721803f20da517c35e8fcd0cfa250446d82311d660244049914b2502061a053c0051f220b540534095800a3e4416a80951f92029e36485151f89025605380051f2212dc1558fcd053a3ea436780950d4609cc7e28eb30936116416a83a300863ee43768f0d128212fe46d8230897b010c12844b7800a3e4416a84af808609341d18fc4847301343678287043d029e0028f910e460b5478b8e43007e3f1405382d5000a3e443918f171c8600fc7e2906d1fa61aac04a8eb304e614541d186bd0d923f347e4849b22b608c6016849b08c25bfc2cc84e30316070e00d8864812b00147c8872305aa00e404a8f171f7e390c7e281c3053e3ea41928f63045b04c4a1b41c385aa00e4053c3a3049902560028f9105aa00e43918e57055201d41d1917e80eb051c7e5400585ca0b7c7df82e91e1a01d47598147006a380c3918e01255a08b416a9315104e0e2404a8003006608c480b83a70732039c0708e0f1f82004c00d876b014e408411c8493250212dc33e8185127e06c40e1809323c622848db8005075a567c7d4423980265d6c04b82a303623ea41d791b6814f0abc25c975a812b209c1c4822d262a0b9416f8fbf05d23c3403a8eb3028e00d470186af0e46380495682d50732039c07084d9014e08e47e682af2eb6025425c84bf097a12bc7e381c30bba147447086190ca62224a878fa906120f0420b842484731c8c956882705be0e9c70783991f821dac1748f0d00ea3acc01a82d505ca3efc0a380e1071208b498a86af052208e4440888b23c6228446480051f520a8c33e84932eb53f2ebad80e09f8f0b7c03a8eb30d5e08b43918493097212f49938fcb09de117a443c4e308bd209e17282df1f7e0ba478680751d66051c01a8e030e46380495682d501ce0384a1b801b014e062c0c1864f0be6070c0558203104e143493a88010851209e16f82e91e1a01d4759803505aa0b947df81470e464ab40708e011c06039c32780ab286e3d8c26c97cd2eb60a8c7d483311fa23f1c1fb8827087101d616f82e91e1a0b947df86af0e4608b416a8067005601d49939315051e45c401e92b51f965d9c24c88e1110e222407380e10472006c26c8391031614742d28fd2a56b00f40a780e701c2138c288801b0316060c2cc85f308c6072493a88e103462224aaa823907163f028b8c22d262a0a3c3918075264e00ac16f82e91e1a0b947df86af05aa0e24b2a888911c25d9c7e5814f06a540f615292b4910f044c09a814f1ec63f2c025955f2ecd01d616a8723255a0b9416f82e91e1a4d2403a80410056019c7df86af26ba08e4440888712ba40f47e983a722e140f645081b126820e647e0876b267e16640c2801b02c605b40b580e106d20dac81e83ad07ca10cc7e353418362061c0c1859902de3f0499fc76b0f0901d616f82e91e1a0104015806705ca3efc357872305aa4d049ae82391112212499f8074a6bb0e248b88e0f07223f0a8b8c0410b4e0fa40c58187033a45c29a4c28f1f854d06089804101ce50dc2868f63023a3f2a99fc04b1ec61c2e052870aa64f) (ReplayFast.packedGroup 6 0x17dc7a242ad855a5cb27c8c7b51ed7199c0d58f449ed30734a7f944c9ecb189c31085dc9b7718ec6dd4f5f8ca249d264cc19319313cee1c886b29e6750b46484f258d8e5b8278cc1ff2b313c5e31c973128c53c560c5800923013c3679d8f2505ae3cca785d5dd0b5e4dda75ed24d232d3aeea5b87ca9d730ac4a4782b89d67194c9724eb1833e3772753c97b120250823c7c277219513de3c784f69d3f5b3c434926c9caf20c46564e43817638e696086b12d6934360798d0c9c2b1f646514857a5d2077cae587e910ad383e0cb835b249524ee49d97149c0b030cb8a916703cd380e3d595129c0337549174dff808a4d6a6fec0ef271532862228c9bacda322e1948dd49913073471c4c7f8cda16c490a48b3833622ccb8b4abf8c9658ba498c5650186464242bd19911fe468c20b415f993631fc64a8dff19122ecc0af8831039a4c7465688150c8e4a3c45d8abf293a24c20afcbb31912325498e89a50afe057c047864d0672205499c8c8b2f020f5496c8c390bb2215a644cbb3263a37f40738ac1194232540618bf51912067cbe44dfd822637f45fa4dff905e32ba6fecac11bf7067c96c4c7f98fe326a6e7c7ab1031328e96e881698ff31fc5d94c8986ae24c47874c7f967631fc5fa931d194219144ac8b3a98ff20c46568c95263a32846e795e11cf620bc6538ca3195e179471584cf2f0e522c63f8c89208e324a6e7cc95106232b465080e71582030c789882f0852109465790472f0e01aa6e3d37d25cd37163d593e89b4f0f7461b4cb58bd64ac264cc5eb00e24f8264bd1412e3125ce1eb91e492bb07343fe493f8b2e535249dd167165523860e694ff2271237e8a2841691b30a9c72248b1a12a40b41c79088897f18fc25f488b8ede5d0a443c6190e41209e7db82911f1d1e9e3d390c9211e09d483247a78f4e412413e90308f4f09dc14490828dd749a40db46e7832e24ea33fcedd1da609d4763467da59e44ca303c0372791171e05291228b8716a493493008b8300b4b7f458dafc64b1228bd091051a41f228ac00b02c205642a08110897f178c2cf44b7a0fe3de419590a6895f0114239444f832e5a7a1dec64712b10d8e00f802303ca51ba178d441087d0afe3229444857b030ca9492c4849f1eac0cd87d906b622c2118cefd0b51028e051855d12e5028e64c8559192d02561a180778eaa5c42013c6a7092e117cb3886e6800b0804056971d0219000e16a800500ee3e6400184290006001404a82e100ee3c240138f9d1f320b546fe8dfb08421f8c051880b008301048fd40a387ea3e6a001c005012a0b8403b8f09004e3e7416d8f931f320b5403a8f9f0146044c0a381351d5e3d7c15e800281c31aec9f5400380960e9c7d3823100060cac0708f8e80070e2400183991b8a3e52072c49d053619f2070c0e101ca08b403c8fa11096232433e4231914a23241958f8f01c20394116867d1f4108b6152835081cb124c24e8fa10d7640f2070c27306a1028e002809505c201dc78480271f3a01047cc8dfd1bf60b5407380e10a2e02ac05187ff0849028e1fb8f9a80ef009c04a807701460b5416d8fdd05c23c5401f83a30e1645ec7b5829d06563ed2051c07705aa1b2428a4077804e025416d872305aa45fc8028fd91fe61b248d48dcf28be09cc155829d1d7240247d886cf009a01d48038dff127e478c10f83af073a3faa03ac14f0a1a039a013c027000a08b47d0809505c23c2416d8f9301ca01d416a823107320e9c7d3838905aa0b6c7c982e11e1200f43858f5f0096028c7ca876b00ee0d5c152832b1f1d01de01e802d0d5a044c0a78f9f09325d9c46f88e312ba212c03b81b125360612118c03d0e163d7c02580a31bfa00b43568459049e06c40c585990be608c4471884b0852194493a88012a3a044c0a7807709323e7a118c02d0d5a5d9c1188462814700b4356844d0442006c0b180e1026a053c7af8f9f0146012ca429766849f00f4016844d0442061c94381830b32138c00d816308c6038447181351ebe028ca1c422d81ca00b4033802700ea1ab404a82e105b60b541168fe11e323fec01f906d204614541d1868722f609cc14e8fb7049e3fbc1c683af057e061c94381830b32138c0b184632e6a236215fcfb71ff63fbc1d79023071a019c22c8ddf1c2a32d424c901b029e039c0708511003604ac0c5424f82de449cac8818307e2171cacd422d80ea05a616a86bd0a2903960138075012a0b8416d82d501ca05a475a8e9f1b8e3af20b4c2d50b863f841d197a481cb00147578005004e3e8416a809505b63e4c1708f09055e051c1ab402780ea116404a82e105b6001416a80270926126c24b81691f263c2475780e5007a0384a1b975b1ebe0cac1784169808639041d181691e1e3ad47ef814901ce038428880130036025c0c581c724e905a61d18e4100865e9474f8ebb01ca039c07085110036062c0c1812b8be649d2072c147029e3aea013c075012a0b8416d8005004e03947c991d51e1d039601380a785aa0d42013c09505c2001416a80a7004e00b407282f102563c247578147286e0cac7af412b81ca0bc417082db05520cac12740e585c20b6c7c98eb5053e08b41958faa814f01d404a82e105b6001416a80e50cfe1b3c0958f931e1e3eac01f829f20da3f5c75a8fe7014e0e241c6945f1faa1a1c0b79127077a)))) (q (q (ReplayFast.packedGroup 6 0xee422289fa87731a4434486ff077126d653489bd1f16273c6fd8927231e26d43aa8dd4936b379c4da45b7939e3e2c4de8fc10b6e073451d94dd136d16de04081cd1ce25a8ca6e85e7136237dc2db4fc19f1626f453496b115293e2e7b189ec937b3d8c4de89ec94c3114c00880230be2193c7e09274937b19a42258a692a12572c07a89bd139e15746468a611bee26c24dec0110046007c00c86570cde26f4493918f2c7d3d8e34b86911c821ec43b092849c8319a422b85931c5220ca6fdcc91136137ce91b92b29bcf064c0e6946c9ba30f5cbe24d1d8eaa3e2a642c63b03d52d4e3bb8a2094f347d43fc479f8ca2114c00880230f3d298e7b08f63065a3dba52fc561133928de1068dfa944334749ac4a1b91aa49824fad4790b511e7e93a879f030527c60388b3893df1f4c68a49e58b2611542f98dbc93c70844b0249df9c8237e24ebc4312ead27463cd9280938b11f42ae9514937f249ca0e48ef8aba23ba4ddd05320e1260ea1591f29223024c37e8de68897112c4e386470c8213422dbc45314be553c531444b8c722742027c04f14b50d8e108929c809f013c48881e590622a32027c44b1362244402789ed14d20d8c3308dc307ca0044011801f003207944de8647105e1f4c3f8866103aa0f9432d85931be628ec32585b7099e28821b1c911009e27b4534836307ca008c00f81e50fe219841f2859314ce192c4c143638fa6075432d84cf06c6270c43b8b348fdf20bc54a43638fe219841f286970d3620bc3f78a730c920d8a488c9111501013e488844b1362013c54049b38f02486a027c9cf1f56199c6e18a9510622a3402789a78c8e27149594983905e37ca4c0c20d1d61256e3258524922326044f68a691302269c4ad84531366244470c818f242a463c493912f1376260caa78a72937718ec4df49b394d226044d3895b13a25182488c1d50cd20f94229869b00462a5caa789111b861ed402483851bc5256e3e98639137626cc0ea924712aa256c22185b10336577451d89271252370c460921700920fac928838d143526ce4dd87d30bfe114c0088023003e00644d989f5124e487491b877723e627646e18613009249d44eb896513c526ee70c818f12b627b24d9c6392a9219bca8289df0aaa37444c5495b8c721f4c0ea8ef9242a2d4c43b918f25a6485c49383eb07da1fe4928912f0cde1dac1c6870705b61aac2ac878512b61cb24d3c44b1361260622589811f5626c24d1c5592e26249c9b149818896260431c89b3136a268c0e989bb134e47cc4e2c86b12ed26ee7c885df255257724d9c7d30cce17fc0cf8f451366249c49492371dfa3f348f989bb13a526ce2ff8667033e3d146e187d3225e271443488c1246e3f348f98a7902fe26cc95e8a1a938b199c6e189b3137718e493649b38022008c00f801913a627144de817f2d9a26ea4c0c6670896260454b89b31b8628dc8f9897d24e6260c4e8c63b0c6a26fa4c1ca692a92298c33785550ac237445794981889626c42ff8667033e3d143d18dc308a6553c4c08a3b14521f64a4a912e9303114caa78a73225e249c91b91f31529112e4f8844b14d116de68c85b710b924465428a7929ba28ea225c1b10896273c6268c8d122213447e38a72922331340d88c8512c63f1c53c444b9306112c4e889bf13a624444be88311fc1112e4c08983089626dc3ec8fcb193e13424dbc45314f2553c54b44d188a63f7a225c44b0bca16a44368efd252e24a4a578c91136e1f6426849b7950a28ec0d58f9c89a3196c2d488690c82162c0e988e509a23bf4466886d121a48dc46085e5102e0fbc97084430e9e1e944f049819306114c22580110046007c00c8981136e27d44f781d30fb2553c4f185e50c821ff42d4948b10d221b477e84d1118248dc48688cd07d6205c221876b0e9e27861ee8e42930706c44f08983136e5c8c4f189291f8e32444f249838fa6112c3338fcb1f9206ac7dc8a6d1306580c53c4fc98022008c00f80191f92191c7eb97872eee2a127e5c1b10bee3f1c7c88a792ee628a24f0c7d30022008c00f801913c226dc4e98fcb0bee3e44bb989bc9f971f4c7f0897d2ab127863e98fbf0c7e17942c5869b07ca1a5c3f887ef0cb6074c2d4886910da3bf491b88e5252e24a426794af192227847e5955915093f2e3e98fcb1f9b1e8c3da92e114753f2e2fb8f6b010127864eb89e113ca0124325836293e33f2c7e689b7105a27c4b918929192220bc4f24fcd88a63f344178fdd137e32347efca832a9e29b24dfc4530022008c00f8019137e553c4e84fdda4ca463c4938c4d1fbd3f364178c8583aa321493288771dfa4b2c4e34fcb9f9a20bc7e58fdd0b523bf4494912f105a2a0a7e5cfcb105e3f347f088c50c7e1ec44e78fd7035610c41e38359228d3f8693988710b523f7e89789c69f973f340cb83d70b8620bc7e58fcd032e0f5c2e18fdd905a27427e6ca73105e1ec42f88f6b0cca3d140c785f108a6553c0d880110046060c3cd92750c663f5c1eb8fcd150625844e84fd78022008c00f8019145a43044de4fcdaeee0f5c4e3926d2376110a7e5d777138d3f264e3977713793f1e2298011004637e47e0c79b03053e763da8f9c9f4b1f8c7d24fbf8bca585a7dcc5f10f6a3d127dbc5e92bba24cc46a92289f6b1ec4a8492849f57067c70c4fa58cce077ca374f9d8cc2) (q (ReplayFast.packedGroup 6 0xf2226ec13f03fe08646e686631e3218c4056c0ad09ba041a4fdc13f03fe373421c8db704323bbc2e589fa9ddf07fc09f8dcd26fe254400e8db704323bbc21c84330cc60854ac185f9079217740b7805f073245540fe818b0c9218c26dbc1ff087204fc6e6862509ba041c10c80ad80b6017c33b86632f6d0076786813f03fe0d54155835326fe37346db80a5015e02b4058831b0d6e3c2400e86271e321eec4074db7827e07fc10a81c11e1a08644a88f3b1b6e173478c92b9087536de0ff813f020e017c10a82190bf237343318def0bb901ee6db807a9e77041c02f801526fe062c6f791829e3318942e5813f03fe08644fd8dcc9e1b04fc0ff8219105e10e24fdc8250cf2152a00ec2190cc63c3439a856f0c9627ec2a5971d0c62207c245801d256e10e2786c2190cc619d431887130fc61f7421c4f098e1e47a2777d14f086537be3da87b1087510262058408920f37bc24c91ad120e5d92771c16f03093b761a18aee9db345943384eb19e1a3ac482282d920753ac617182dd21493a060ef945888c3126c2304d09814a04dc2a08d089ce310bc8744ab980522ae2720c6471ef937ee0578f188d2317ac348424f879e093a6fbc5e5258137be356976692d71abc8e246b585c225aa019c6b5006537ae17b91e69bcb0a3c79d4d1d8e1e49e254bc1312b3902ee2f280ba950b18ecb9d49fb88ae27ea3c6c7eb0f192a0e6f5800694e737bc003490585f6241205ac0b52b8929a63279186867f0d0c19f8c9494cf1d64ab34a658ca6590252fc9db2c0d11362269488948b1fa4b164a3b885a576251ac65b2b4928b633195ee940717a4a5d496b8e0e25aa4fdd69b000d27662f48c368f1b1ee43c644638746010c0c1418982de0e640c440338066118a4eac81b258e14d24e9d4b104e201848a049c7854e55fa4e0c5672e6d26fe0e695fa937b075431c9646936b05f464749b3806a50da4d4c7eb281526863579124933f2094be94993a4c61c5a143d067050e40b24c7d4770101263617282e71e1109e613c867f131a3e3a33fc27f04fa19fa140c98f132641241409074932709ec13a90de931f4274841828d206126361448fae8f1f1e3c4c69153052e0a5476c498d8f1e3b4c83e829921211e3e3c7898d04fe0a04777498d8f1e3b7414390ca8f1f09f414282831dc5145e28b878f2e3609f4142904a8a2f263428b8289052242124c6d02d20520a5c819478f84ea09ec3c7498b8cce18c42e7820493131564575491192223eec1918fa892230c9c18f8fd090f30a5c37445dba576176c94247ef842215f474045d78bae13223aec18b004a06844ba46978c763cca348c55f10f119ae267855925b5195e31d80f50cad099e7938c3883cb19447d2406b997a5382008c42d0fd20db434b801f2be5001e00389ed00d626240f28989002229a43e78f9d009f063c9c640118022008c00f8019009e530a084c1cd03f1025631f89b2809f29a407a8989009e20bc00c8691003e001c0888a690d2e1d9c21d8d1d13a5013e53480f5227221fc4bf804f256601ae54a882f1311013e4c48007009e20bc00f8019022229a434b86910ece10ec68e8a96809f20c44c440078212013c53484570b26199c1338a5b000e29144ca806b13523eac6e18a85145a271c0df8a831c52025453241bfa566286c4bf406b8212099c003804f148a296c0df8a2d00d65e1c7da8a84878b000c7f1406b8362004401184d10b320612003ca5b04ce013c03587ef041e26c42fb8f91000e3f1c1eb8197149629cc980885f246e4acc1e28a8c87730ee4224464d87ae5f8ca5743c58c9a3e92035ca5b04ce1fbc0278a4b0bee3e441e28831151a20c403597871361099e52d8a690d2e1a441338813122226243ae85f71f221d5451a8011004619ac7e381848cd73ac433583d5140519ae00c86910bee3e441388eb10cd6280a4c4c10915012446084821115010d8e2fb83628773525c4674109877204241334689a52e52ba335c2592125099e1338fb5152904260848a6714d218063aa86012a25184eb9396ca8c03156431b85af0b7619aca0093508773042453383b914d2156431b89ed009e292c3378927231e5424ae580f52c7e02021dcca690ab227b41dc8a948b6f179ca1088fb137d0f160cf801f0032184a1dcc0f50eaa545c9f341bf8cce48ac6e1821a821304240df83b9131629a422983c5133e553c57685b72d4226822dbc1bf078a20b44cf43c5837e0ee44c58a690c7203d44c48a5f0cad0ee613381bf1326115c2c98e29077226142f4899f2bba24a449586ef252e0f14a57898e878b199c0d58fb915da411c726898c8773267c3338fab1b8626844c9898f0f565b341e2898d0bc205fc5764109837e19a41dc85b7043200640df801f0b6e042453485610cd20044011869101e637947b68dc304e23d8430089d904b2275448885868c03180453445b78b6e099a309c10b1c4d16de7d58e40889738a419a43b994c200440118184837f06fc133c04f149506fe3348a69137a112c7c589b51bee06fc4e989c12cde55220dfc5b70f6a19a47b189bd08963e2c4da85ff1b860ee434886970ece007c00c81110c26114c22b86890a3e14740df82668d1319a422585552cc619ba1dcc613034637dc229845706720ee44ed81570296147a1dcc1cd00221a44344801904da0f241b6895504a6) (ReplayFast.packedGroup 6 0x42547fd82771f41425613d82851f2d3eee7dd83c29fa34d34ae5836d1f771b7c1354f6f8f7a06ac1e58cf72ad20822531cf6f0662298a7b7cfd11f760cac7b750938b4655fa848c7ab0f9e066c9d35075a01e41d48cd929ea0eb41d4807cff31fd60e2c1c6900f07523e62844c68f23dd42163f190838ca659f2180c62d0c360c04b0c507f817225bc43881e683c318b40f088370a4909ae135826d0f7a5baa7f6cf9f1ff20e2c7f65075808656443438252a0e343d483590710722466c8895071a1ea41ac1c590e4918f074c463506d86ea1dd259bc64f166d419e2bd873d0a4128be39e86532d1122ee0798a2e8e4f1aac8e84705a6ee1e943d485b50f9e197432381cd1cb6205439388bb10ee485c42e8e410e0a1aac17384ed23a1414e0c692caa09f4af47949792a09b191c76d504b8a9615343a480ed2cce206a78ad7411e291f463e894130ff141262f89266a08b1fa420b42dd815a413485482dd1e8140fe64b83c8859b0b3c96482cd03c618c2819d033207e430c1c5904ea07f0e441c69042a067433c822838f217d40c60ea8955088540b62e68717252940a63239370a0474d146fc5021af6245ac7394e81885e3a0280dc0af0215405e35482932249401e6b9845b1b2d1e1e3c387749fdf194c2914fe1826a53a27efc0031e363f3c16e8fa29faf193c9724fc18be217727dac64f26613db6a7d818699130c5c6444f1d8bda53ea78cd437001253a25ddc8690b623c7240fc009278d10ceb748a2a87033c643f287dd0fd2108c219881f17760eb41ad838121c92eee40f8bbb0f621fa43f28fb5010133162f394ca886710cc6684bbb88662dac4178cc517763c64219947b1ac93d8e13183ca91e7133c47992bc9ec3002c9d04f1fae8e4cba6d6c0711b593c6621987e91a4933162198bd0997311dc37f4bf980e6473a5ddc4330fba35a25dbc6bb0d7249d259fc00d013118be31d892488673d8c3ee8ced167e3f043f487dd084618bc21990030fd23d8c3ee84231f822cfc417862f08661f9c40e8f1921a2444431582191eda055c09f88cb221a153c7c2918f0a56331465c927d17f118be3f4881d0fce18bc3138665033e207c888820b1e3e425c02e8f6104e12cfe3f48f63105e2cfc5db87dd08462eec57b86471eda21ac4664bbb8fd23d8c4178b3f176e5ddc1eb8bbb03a63f7c2214b3f8fd23d8c7e0882f0fba108c65d8bb5167e3f5c6484fdf9f5223325dbcbb7168237446644fd7a47a3db67b684449f831f743f48423103e400c417881f103a3f047eb4fdd85460d527ebc7dd0fd2108c3f382170436275c09f8f1921a1274e2d189d29f9b17c40c34f638fd21f94ac887dd0fd2108c7e687b1103e3d8c87283cf071641ac021818302d60f1c0404fcd903e1ec43f287e91f6a43d47e5c3cf01013f269659211228d3f063f487e50f7a3ed60d19591078d08160cf820f04093ea63238f8b9dfa07aa7b6c7e70fd2207440f8f19a2220c8c1948f189ec7207c87a4f618bfe168a79dc3db0692431279bd6270e89383e73785af1c1d3ca646088ca9e3f0cc41968f199f0a550c85c4e458ade13549de93309bdf325c1e54dcd8fb2110c911943b11a536de0ff814104311ab6356870309ea1cb2690d5210d3d32261598517187121e636686a510f130b614f957e984b09f41d78c4898471b1c3e54c1f82aa052418b45938daa16542c986b728b92ec6387876095d3012c08d807895bf19e42c4490785463912406c03d101d15ae4068f1888e718942c88615283611ca207c45f081e15aa31ec11d09de241a170d0d51e7a0b8485340ad815a0b8c17382d9207d02b600c8f2905ae3cda00cc2db05ca3c7a002c1ff027e001421d83ad23b207fc002843907ca006431e401da3660ea493a401983fe001421d813f042a0d540d18dcd043248e42c88439003a19d42fc80190cc607148b08def015a1f2c79d879722ed24c61c897c08c7b07fc09f801d042a08642fc863d104737bc3e5463d83fe04fc10c883103fe04fc6e6801d042a086433c8f61000a208c3bb833901da2ba45f48be10c7a2f4c27189310c7b18f45d88adf17a92ec6484918f246e4ddc2df81fb17392ba63228ae91ad6322460f8c2d088a576c56f4ae98c8a2ba46a58bb115be357a5d8c909231e042460b4ae995d24bbc9094ae989c624c2411c1ff027e4dfc6e6801d042a086433c8f610eee001433a833901da2ec41a983551b6e0294058941b15d2308c6448c24800b04fc0ff82190cf219d410a85f91b9a208c0568004984733ec690842d1aa92ba66a88f63184657445744f639cb630825d8cdcd03fe04fc9bf82190cea19e400e82151ec22ec409f8f6306a92ec63858bb109aa506a7b1c13f03fe00746db81ff027e373400e8215043219e47b0867526fe0294058941b17b536de6db937f2b3257e415a823d03153d864fd83549e771774318805f03f902b633186252411001609f8825000a02b278cc6bf2e1902b66e6881f09ba209409f81ff0cf2152c31280ac8ebf1a0c342875e9e1b0294afc4f098ad235ba00cc019003e041a56fc5e325a127ee2fe8093243124c65f38d8718662bcc6bc81cd1261151624c8ade89bb198c2e585450c6100764a881ff027e00744fd83f107ee0fd410c867509b93bbe6a5856515b136de00a801b020d137609f81ff042a137421d81a31bde))) (q (ReplayFast.packedGroup 6 0xf140408ca71abe45140018bef033e0f941069037210a31ee1f284212ff631ea001c0811f960f94334820d033e10d481b9003106620244c0901300060d3a653c3c501023cf47338d5f228a3fbc8628bef95da20b46538beea18b3cf47338ce3210b08340cf85ff1c32260480a93ff0d161a4c113822513fa420670682769fdf02048a283e51fde3f2e5768d9f0fb23f2a7f7c6691066083421a963519c50d1e06083472c213f2e0e9863b245a260c11a897f03da23548a04f3d98560f1431d8e6b89a631fe4348efd231e24a463f4c399dfa2334930461f8f6a5ba42ff80dd0346194c39e96432d7e30e42bd90671fde189430f84d72b9a12d4a034c398c76587c6544a778d3200923d3c7a7187129d653a8a77202938360478e0c9a2b249c91b87d925c21e8c68a474f8e9e1c0c3934e67878a399c7358b831922249c8c792650f7a30ac0d584311a2a1f4c4168d9c9cd72e0c6cf8c9f1abd0da635587d303a65e548a383ed06d20b0ca4d4e67810245645c14e4baf2a3ca4b4743c5878a2f8265eca1b1265300e106922a878b0f1469c498d88621ef48e1819f02f6254a1e2d1531afe40941e247918ac236321e2c3c50f22411c61547918f221ed42ff81a30c7619a4615922b25d210ac9928f91041a0f2c1bb837915da1e84419898d2b96367460187b52dd217fc4948f152052514c3bb95208f23357c61587e30ca61ed4b7485ff0346199c7d281df24564ba4215820d07962bb426e83430bba394c3f1835306aa1074842826308260b243c84bfb8eee132e20e9084878b0f146af833509962bb45fd8aed194f0d0c31d84451b3a234c9398c03aa8a19bca828d710aaa27ee6c686fd13f52fee0408bef8c7628a463444cbaf5e30aa1e2c4cb0cd2194c3f1841b0f2a01248c391571abe0f148d18aed06a6329c1a380c11fb2393c79e821903be14221e2c7950ca6106c8ab918700921f8c1a78351067a393c7ec83c515da086406081df0a123cf21e2c41b218a0f1451283d517dd28a612c83d51c963722512ca29144a405460144cb8996357c5fd8e672346338c3d885ff01022bb43328669079e49846158d9d11a6067c59e842f250a49cc65e8e6b2a0a17742a48d8c9ccf338c0408d9d2d9a367a5fdc3350fd22fec0ef97af085e1c745768355010231a41a1908097f718ec6018bfb17de0f3cbc982591c97232c46992cf24e64c2c33644cb905a46646af84cb06a62bb43f1865319c6367c31d8ca718560d1c0ef8fcb1c96399c97291a98eaa36328cccd5f099620b48d18351069e0cf41e28c0317f610ec1e790c6878b067c10691351fb20fcc40483c49ccf112446588d3246e49cc33685af1031132e3f18653083a20b48cc8aed19c6367c61581df01021eac1e784cb1cce4b946c6519999c646648d1c9811855466663483db1fe608346154c238d7a308a899d1330092370a8cbc63b23233b6c04051878f2a4212812c1cd0c7640924c6c98d04d9460667197b50101434e06090d2a2f73bf490b81ed0ff202e4a785153a2a62f8279ac7e30ca60db420d8795282a5eb453283ab0e6e3cd28a9d1531a7114de64889291dfa249c47d863b07ba258429b81eaa2a7454c8b59171a08e061a29bc60d0b7a14dc6c6516b97063244493918f255630aa8b3c7cf0eaa328c40b921d068225f43bb8b2124e64814aa48b72a2c3463ca215153a2a645845c151658f6220aa8b0c08122b22f8cbbb8bcca2b7035496151599ba2357a8aac5d92749454e5f08b830102454c4168d9ea2a744446af514f8bd2110cbb986032c8945161e7953b088616c42d7867d119545060928444a2671ed42ff81a30fc60db420d879507920eac3e586db02f61af49a797a904a21ccc16488110c361eea892d6c32f3d444e3e7922907ba233c91192970b5e30da817d22d07ae1102585c34907c201bc2229223119e16fc2d78b0a9da71c9c7be4ec984f63b4a133cc3904ce0c74b15957a84cf1d1413340b5816a102221ec43d1e4d0f061df83c1192d39fe02193e494f31f3c53c922c9a23192c97244dd80be172c31884dd2f75311e3258e7f2f7e18c2019cd1100652b2e333838306fe5af43b98aca987353041898c38987f40bc7644bd9a1620cb487f4ba197b219b258bcc4718762c5c61f8ba1188644461eb926e963344441ee83cf1631444662483d3163528361ed83d5141943960e19518a0873c8c82182e720b93ce679c951a9d633ac4819838b071a4392874c009002603a285ed0bd06523dda83dc7e308293f8e30b861b016d152e22a84570a96001a1b9c37323d50086a558250801f003c01081849f9f196cad64f358f7e3af41218263030a069c1e442e185c23cd47e782d91ead3f3e85d8f3585ce0b6c79a4f93864a41ea787c591243d0dee34e87b9004a0dec3ba4df1801e00840c541c7838e203c6f849b3802a2636004818a85c7000c4c682e31fc526360018fce85c70b5c7d142dd85ba26347d182e31e350b767c9964b1e1d00d601a89b32eb902b605682dca06f0b2c72a80b38166080a797d353297e3d7a16ec2dd1e433c8417490369e433c8416f8f2ea1cb3cac16c9040a1bf168ca5b8516a19f5b3c43450cb8016547a864c0a910c938761c68e1ca153071484ec0370305093601c824ca12b0ce4093811b1e093e868148928904f1b6cabf933884ef09dc4138fae84ef) (q (ReplayFast.packedGroup 6 0x368471587810bc640a46b988cd08920f3c1ed808118d63bb490283770dfa024c78a88370a92131a29acaef0c8214d4ae88c2e8a6b3b7429a842f1a7a20b429e8da08a6b23f476e882d1b4214d41aa8353033234f429ec4452e4623320ccc19f0bfe1ec43328419033239e42ee453591fa02040cf8edd105a36845778a7d150217fc3d88665218e434472983d50bba31ac0cc8d3d084a08f429a882b0fce1f94af48921265114d604090c707aa31ac3a486dd281e1bf46b991cd0a6a3dec8ea8d91023214f486d41998f62077c3f4928500d61c748e680930331383661c926c942b0f541e78c4291fb067c2ff87b10cca10c41e58edd11fa26364c693d313ae189c2d1894e931b10c40cf86df2ad209b410580630c5236f247ec7b1033e10c41e596e91f5617fc13188fd27a61f9cb4e928891fb5ba47d5898d08623bb40cf912d23361ec41e58eed0bfe1f2c902954b073247347278dbc833310bc3f481df2f7a1ec49428fab019a0ad415887c50daa1be41a98e3d0d3e106438d91b882cb069c0b28199105a23f450a4ca78cda249c499918f11aa44e4bc98bfe942b1784320866d2cc614524ffc5e128ce145247ec981105a5ebc10684231f96020433ed0751fe60da61ea8c448333069c416819906d216c62ff8981041a3eac97e93ff0d161a4c1138225210228021b4c5e10c8219b44948efd09a61784320866d12523bf461992cb1819066641687b10cca5ebc89680810bc217fc32085990cda249c4948933231e3bf4377921711aa44e46199317088a2fcc19c833d011a2fd4839823d05723ae437e80090342018c60e97690bba24bc0f38e730c2a18943fc80b9282230820b2c1a702ca339c41685b11a7a29f454086411b425ecc3c08c2f1302329c635808107b619f20b2c1a70b6217fc4168a8114fa4bf46178d3d1b421f4c1c481d30c8227fc0b288cb119a463c4608e351dfa485ca2681ed2bd61fe40cc84ed06d105960d88641088a110c1a0926d11fa3f2443491b7231e0594a2645b1af5e30bc0e68a1519ce5ec4434918f105a51346d085b11c552856bd78c2f0c8244b48c849ffa09a36824fcd72310ed24d610689810bfe4bf49ff868b0d26089c1128e0d04ee49b44fc48a78c52080a33ec35b126a529445385b10b5e19f2481c61b040523f60e6864103d658cc92b489b8bfe26041068fab20ea3f6450a90e08b8717fc4c0820d1f564bf451b868b0d26089c11289ff0dfe09da0d3c82f034d14d6079853511fa240c96988d51136451c21f83af066d069e2e181a7170e1784320866d12662354af88444a46b10641a951ebaf6246ecb6b45c3834e170c41691eb1922321c4998a1b156147ae8f58c2e8b87086c32092350b8639440e581eb1dfa23344948c911dba111291cc10b00ba0f2a2e1c081032e0f5c2e189611a7948d610d842f245644d40c785e501020f5ca578961252e3b74ada41a7905e069a90ec6950ec13b663798760834f069c320921d246a178433689291dfa3b649368b5e9db33b64040921d136226b42f086410cda24cc46a81df0fd210bc4168b8d1c562d2438e9317164a111419c9649083208f474091b905660dd41648920a46b069c90e8b86a45f0404b40521d8bca3b644318080a00f04049a14ed98f6219040d58431105a3b64803921d0bc219b45c689ef16bd48a67949146a43b3b645c350078b3245c276cc431105a1ec42cc8ed922e2401c9148c91243a24a41188d42a45306ac6d08d3d078e487e1ac8fc8a43b190464889290dde37dc22c92171dfa10c40d5892f190a079c3fc81cb01721c8c728820b242b0504290521184865b22803cd8113ea34c232ac6df0795151e32a85469db3179441686410b3245c48038c9112523bf437785a91bee350c76c84f103cd401e2f2882d0c8216646d08d3d144216a42ce87771dfa401c466920518d648261f08442834f20b40d351fb9cde4c3cbc941a7905e069c5898e1b170d069e4178c4d034e30bc8f7cdd10101069e62685e5034e14566198e2b17fd069e10b8c4d0b3230bc648920712521ddc77e85a9181a1ec421695cb24664d347e885c9034e06b490295210f960a9c81e81e7030a02e428a51ebae4a3682690d25313523482431c3d710c652ba76cc92f03ce13d476c51e7a89e041401251e5864e22ca8ebc0f30a69019607e8064a3ab074cb0851d183a607b28e7c42f00d514de648892711f6533429b8cdca38b1c8c99151a99a265e1c6cd51a389ba17728ccd7d723ed461e26d87208f731ee41e34d718ac635c28acc1a10391433e86794a2a2a708f452f47678ab2365a243c4870ecd13e627c8868a28346a46cf50c58186528c43493070101270606189c08c5718ac31684109eab485c77e8f54a10b0dbca75501383a65062807c24505713cf632381d32ea25e52733c8c12f2d1e469518080878b0fb419188168597573c4934003878a35fc7338f3d00060b2c3c88fcb15da357c2188eed06b2074c6ce92610fa63fbe79483ea9f9710c40cf87bd2c7a0834653820918f70404003479185960cd230fc6672dd2370c80a42cb905a357c30f8791041a0f940cf92430596199c2ff96e91b8640544c08e25084231ec0b7900e8c3f187c3c8caed03a618ec6cf87d925520d0c651862f0cde1d246b8942f0f21329e218820d191e021499c4bef824a19ba001cf3d1cce) (ReplayFast.packedGroup 6 0x2284384836b02ce245a41dc65d0b16065c2f287ab215a217c48a83d7259e5c5c3698973076a1dac43086ef246e19048c891b724591ff694a87ca8feb0da40b280810b3a2e3c57a90ad07ae4a5c467925a8e1b192c18d85250a4615e48d8459daf0e57c4b7c41958ffa23c405d40bf87c201bc4274069908221cc0f581e703a2073c05f883b032a01a40db4437a25e24a437785e11c72481a1dccc35171e321c6d1436982ca19042cc83b90b3a47841b484370e1a36946198e9f1a8510de10987f5086e23cc7fa8c6f14630f5404048f3842617fc80182130846454c21247f5aab619042c58e7b0fea369432e8d4319da361c6c9808103a61f64479490b8bfe4ffc0428df1086a323a386c2130cc21c323fac2132ab629cc80a822714625c2a386ce7b13c10da62ce91e107720594320870d0f9e0da40e9900524d90da61b482132ab61fd40d192d9181a291c5248d311a5a1c144858e728feb1e44606470d82ca0ee42ce91e106d2084caad86410e1a068c96c91248e1b05941dc859d23c20da476d8c3486d3084c53986610c82166473d898113c21c343e78081256648844bb87f506d129363e789810102315449ac3d524411fd677e89348e1b166433082131cf6278453987f50e1927860cf85ff0f6a187cbcf8a370b2e05bc81f47f58fa62a440409015209e33ba386c981149a405421190751999167684391e1077216745c683b923c2421c2ce87f503a616a43ec948b0ffa21a44368efd08a2230491b890d119a0fb41f583ef0e1a1dac2f2864125c2110c3d489e08feb0ee48f090871a8616760b285f70f9e16745af81d30fea258c58947f59cf608445bf929d16f21f46aac8fcf12ed16763e7865d0c82162c2f2859f0ef21fd40e985a9291616744348efd10e63f2422888c1246e23344b8822307da4ddc2228e410fa20b6c3d484e90e4d1fd632085e50b3e1ddc4ac97870bee02046068e7b042234d494e87630eaa34c43fa8fff1a5a0f849028c54a10f05946d291e10bee0ee40b286410b1635145c7953d03a631342d485e5186a21a4439859d1cf608444b88d95253a1fe432d95411b1140862be95eca00b21a477e8f65918248dc46692a09e5b35146d189f5171d3a562ff929d14e639ecb8589810ec6562c51880811b0e31bc6c9825906821d5484d908708520c1418381431e5a4284279909e993b3bc46414c898c821e04b79947e946326042ff9015146e4ffc3458693044a08a434c813b1d2a1cfc37f80ad1911145646588cd259e1bbc51843b9a3c2327468f83b90a2a068caad821325b230cc0e68d87204235e26d9d1f703460db40ba83c9004a55fc16386e11eca105228ac3b90a2a31345c64515a3c2327468f8c330773478464e8d1f0f6a17dc0b286410b320ee40d1955b0426072496c8db3237a472c60e8c210bc6116c55f8515200a10645fa51bd8c82449661a8d891af607348de8e72a1af068c3da923322490ee664e91e10c82435c1dc81cd2e4a26bc4d5921da55e1c121dcc7cf1a3e190458985e50a2a0db455f8bf50b3e1ddc6d58bf307c20d041dc85bf2445167e912859e957f1f3c19e8ca3088a1d544668c291dfa485c7aa857703ce390461080b9157d435e8f08c9d1a3e05945c78e89989a30d2087c7ab0cba44e40cd810e993b02048f08c9d0426556c0b28e891b4a17dc8c890d7039a4eac46588691b0e33b4a0c9317195a454c63750d794e62a24619901519d932760b28e891b4a02048f087ab171a32748568c3310be39ec91b939f1b2542b62f294ae9d1347840b28641215a1e44500c7cf0bee0204b6692b32442435c4bb83d52ab6084c90b8f7d14022fcc5ff8c2122a63a22500c21314e617dcb85898127fe03e46228a0125ed435e3e796cd2f0e4acc90d922112ee25fc3bb83d5242e23547be84450e460ce4b248b1316922c941088419047a36acac39002a15b05948568edb8102190476d50ad8102435c1098a73186a2a44b858981202a562c63890ad19dd435e04090d7171d47860b28832a36f1f5c7215191879e5e02839c78120513fbe7f78444821303b4084473b8e7655c259ec20f1679099611e834d011a41cc75c8265226e49dc18e51618dde39ca86dc56f2661435e2f28862a16b06ac7165085ac7a0f1c84282b8a14f190498091e11bed423e0a8813b29c1420620e82c9226e0c627c1d13f07053dee1528daf8f7a10c46d74f79883246e2766cf7921ae429a727c133062d37a621781df082d2eee7c1908f065642d2059c7651bea02ca4ffc5030a2218c24e2c89d1e4d14d607a89c51bd105964178164834f0734bd88bbb24ad0666347921c82cb069c0b285351d9a20b44ff81990bc2145484081cd09a6458443449ff833208642cc8e4f010220b44ff4ecd82ca069c29a81990bc219047bd8ecd210319045588fd99cd62b3a7bdc82d0bc2190489680812f1a582caee8927231e44e41a18ab0833306642f08641105a19b449988d5088a582c71595e486d30f3c1b441998bc219040cc8ecd997a19b20ccc82d0bc2190457995dd125224cc77e88d50332394e9368ace833310bc8238081262e2aec2228199067a2b02727d79f085a0ddc776498d833e19944c683ca8a6b05940d38aef0a6a30bc706c1cd11fb3b34a21453595de190429a853d9c1a34f229acedd0a6a339c2ff87b10b3210bc416928500d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3604a0c8cab0ea6099457742498f2a01242ff8a7d150219042d4819f202a0d0c3a68abd0f6a13dc69e87cb03a60d1cb088cab0186107c1248d808e9b16a41dc80810f561d3469e8783a4c23bc4973474d877216a41a180810f2a190422288cb119a48dc77e922d0c1e57ec595874c894719045c384a312b230ba251c599030e059403483b9170e29ec53f87f11076020455e8d3d03a61f6425143b98f060ee46778da3115a17845488a950c8216648979207125224cc3bb8efd0dde235493681e72582351405c84592f2602044548af51c0a030446848ad877222b467748d1995e489c6c448ad971e0f749208da28773368c5488641115a30d40e683b9225e537449480811dfa44cc45cd26d1a8922b66d18a91152a22b480a8af506861784320978c915b368c5c78dd101022af479648a9833e199c2ff820d1c4a27840ed94b288830f3c22048a591ce205a420c8412a6d22863da97a0908331ec80a4815add244ca3fdc7ab28c91cde3078b2a84931e54841873d0c4e1f84a5b89210d3e0d541248dd28e630e543ca8653282a1cdc89d8731252a1bd43e547f582ce0f223e6c795001e13dc1b4958d069a08f41b78ee31d96021c908873306391e1e0438eb88f07368c70d8c348ea730bc655819b2f5a3da46c0474d9b025eb465547098c8249b460646d3918602022d4caef150229f480a459f9362292c64f8a808a2b31546358c9f1649137e0e987d91fdd12fe9368c0e88cf0d6471d4451834201f40e443958fc61ebc1ba878686d3107c632423187ae453a034c36900d20e546a1960b088a08c4466444d8f6a378a1f7c8c319d90e5603491e106d20594320858b2a7a119c0e984510cba0e541a383ef06860e561b4816523c201a423384510bee113425f8341102a1114b7c8ab1119a02041078394897f05941b491e100d211442338c89158a113455d84bf12c62ac225fc99d133254f42fb819f041e5c0c0bd81c902ea10d40418395004a25dca27955915d5114657a845108cf17dc226953d1a8a2b3c1a195d1194611146068755119a083c69a8efd2bc62ccc698444daa7a113423381d3094740142d4446795ea114661c85a8889b54f46a28acf148e29245af8343032a328c22287790ea21d2c4668efd242e079c72080c101861c9a1f7ce15088a5844af488cb119a030c3bc88c1246e239490b83ef26ee11443848e410f521c9a21dc92f24590e5699c81a30f6a4b4c90b914724260d643bb836b87921f2c153882686cf229cbdc412da0c60092087c555025901de39d8076817f23ac88040778a42148c23393b280db23ac2514069a3c20da40b2806900da3694579807719da02fc7068c32817f2cc4058d191010101de579864100ee30cc0e6960b288603bc43b887b1dfa2264afd8cad083202c46378355021e020421d80be821f17dc33087b503460db41e4825702ce0ccc313862925e102c63208af300ee30cc0e68da5288621dc77e95fb195a21ec44c80ef2c1617dc08780b10101043e0ba8a89151a1ed40d1836d165605ec1e48dab1b0e095c13182610f321e2c19b83331a421cec8bb80250e920aec26f872081630734a21887f12fe21ec42c858b0f564e7ca328d930e925c246bc85e3021e11ec0588d8701861594ae0407782ea2bcc5448a8d1b4a17dc33081df208e4ea40cf820f0102582c07693ff02f61eac02991e71b261d8c03b87551c26361c98e8c471af21f344ea41bf8c96391208bd3bf1b5502c62b7936880db01a48f0836902ca02c403681bf06ce045c6448bfe86cf2cc40408c892bca5be20dfc16506d2478403480b12ba205941b491e100d202c403681cf037e02040d187b506da0f241c487cf03620f942fb866113d6279c1a18ca3088a1d443a588cb119a48dc90b92e124261e943bb877d0f961a0449e954b0db622e44528367217e391c1f185dd04e65df20e7d047034f06fc040406d816201b46778781039e069c61a41cf8f022a3c3208b3101020d0cb6b91eb079e23340e785151dfa22a4377894904b6079c1ca84bf0b421abc226406d816201b4ae88c3480db05d45488a95151e2a4c05893a9033e083c076817b0686479c6ca876300da1d4c3a68641088a23344688efd242e40a442c892f03ce1fe43bc930901821c9a058caf501622b143c080951cb602045988ab081632bd44cb899b01622ac40e6870512ee3bf4bd840b182ea26744cc8af50bee190482393a9033e083c04093ff02f64acc029802523ce25dc05280b115d61d8c37792170eaa3904391836b15c2024c55d835507aa0d04866436b8bc639cc9608ae708b2256a0b3c5dd0b465df205fc3d5218d01b67f29235201901a61b481650b32059c0348b8d030e19048238959186501a6034806d017e32245a440bfa08e2c4caf8881480db1f3c320859912b23efc03681870c8217942cf877712b2411c1b68343088a02fc4668bf31dfa36ac0f380c117e901b65589047158901a63208b8f15ea2a4c54785e506d633bc3c08e4d07ba3204489890d2a7e183c456887300d225b4037806d072a079c44487fb018226821b5d0471d110656320819482cf0f941b481650b161fd46d28b8d15162a1c040865d0bca1eac856819707ae25cc42f8861252e429c9679237122a1bbc46786b1076a5c5c36981672c165b5a0b3c76b0bca1974320858b1c861e0c3eb89571036) (ReplayFast.packedGroup 6 0x30f244dc9812f5e36d444d48ad9f965ebc001890b1a6e02042e187d30e13413c670402789c6003c0138709115a239cb71882d171623bc5b048ad905a368c31d8c9112523bf445c47098ca6138c333882d03be1f8c7d288a50b221e4caa796e30be229a471492e50a0a135ca0a94fb2cba00540b592950bba3aec24844718c76324433685e716ed009e238883309c6199c3d888ad0b2217c45308a69004e2e1c49a8381129206ac218963d2e0e17744ad8789127a514c384495b8c9e4a04a7d91cd227d252648987770f1224f44a48b55169633145a7494996be45145a4493d8c9e29a453085f10b22119448b965d0d3e17bc9c849358f36244e940890396be23be31d926d1dfa24a433686cb8bce2dd2013c4e3115a193c53085f10f62240c01386cb03b653ec8d58dd112260202365c3810c9e16443d8866725ca18c426b86cb23dd009e27188ad14c2240c32785f10f62009c0ee81db29f646ac477891383564f5a477c62d0846193cb8785a7010200f4beb804311de149419c95ab0e6b1cd4768402789c622b453089030702193c2c887b10cce4b9431884d7004e1b2e0d584312e0e19543b040278cce138c456864f0b22298448183810c62135c38f842314d217c4b2e808107ae244c3c485a70d3e1b2c48b88ef067236d4ad5892101ba0c642808f4921f243dc87d8031004d245e2bd96d29227193c2c886310e3e2cdc94085050a0e23bc19c83192b55240e3278a690be216443d8879b166e4a0448181cb03ba244c48b863b28f9245e0bc81810be21644333808111de29f419c8db52b564de4975823d29d6177403182b09227164433381ab086258f46d792eb04c2059a481c7b10cce240c8f787b1010223bc19c8db52b5603743e586f514fa4a2431885050e3e5dea481c667035610c46d7820b0202325a477c64d0bd635ca456c00f11a11e3e6e88cc08e13325c6d7447188e220ca263c7110e8111c60ef84e30cce003c3d8842f0fd24a14bde88ef000e1c2447385910be2193c456871711e21d8434786d50dbe1b742ee81ab26f200dc238804324ea131c3bb888b2d4e3a046f482ed0f1e2c8c5938b1d163e18e47d0954891cf000c5c04709885e23bc271800f11ce1c242f888d08e13240c384490b80063662481c42f11de001c0ef87e92f7a1ec494286671cd206ac522837722e2193ca7d86551dcd1c2638488f181ba03e426c82c722dd1c26478842f11de001c0ef87e92f7a1ec4942866711e6164432787090e2e17a43b086d50dba17749bc803708e2131c6b948f389c62342478c7e903be138c33385eb11a21644327863109b21c263d886670b224a1421788ef03be193c38b87610dba17740d281a9031e1b5434787e90e3a001cbde9379006e11c4021927525d65554b538e811bd20bb446b870912c20f5c1ee8c3a8e131c246da92a691df04048aa900691cf138c00788ad11a3000c6cb48ad8f624a143f481df0cce164432786310e2e4b243b091b91bd21b54214839b0be21f2a452c0031b35147622c851c9077240c33d47d78b7e32d23ead217257d196e32d94288a3b133428e47cd85920b1c34f80250f7e46223a9c0c32c211d360b383ca8e870ca42224709942a312c1ed8cba8a7b08342ff93ff1be202140c580230a79167e0e992d324d645ea29ec8a91215145665e912e86cf067c333944f23ce0d9c01244a3a5ba4e7a1dcc75511dd0cce3e7893484934c6c93641f999be1d54452939e80d30f5c1ea8b28801f01a4418800e82cb468c974400f83f244bc4948efd0666003c70d8708801f003c19981f900d2059432085e1194e0204b7485ff2f1a0ce41a0833d0f6a44bc4948efd240e079c2698777017227b45f98bf50f9626a449086f521010596199800f03f2059403483b9225e1fc43208389094602040d18815087234546068a47149247241248e00894701a41c4833303f205941dc912f124e48dc2f087f10c821eaca38922d103227ac4f382488667003c0fc816500d20ee489785990cce067c19980810f6a5ba46e188a9094610dc215932507960de41bb912f126623542f086410b325e34930833906820cf455d8ac104c6107489b95190316010c18e44a38b325ba43338dc3115244bc55e84379266235493092d7159d0cce0348165077207e48978927246e48b4b1b8928801f16640c3816500d207e41998081077210dc2cc80690f2a0ccc040800f02ca07e42518217225e24a43778efd0bc219043f1841b06da0eac02192c1030a008c0b68f350f761d0c0f384d3201613d461044a3877216640c38abd086f44bc49988d512523bf42f086410b325e349308341067a167c28a8437083e1f3472944378c8249b4649433383f2059403483b9225e24ac94b8927246e1fc432087ab215a46449168819135e26ac124c7d70faa1d4421b41f982ca01a41dc84a3049230bc0e697b110d2463c0fc8c8b0b65092653e8a810c821664132824911522bbc29e8a8114fa22a457787b5033e077c21592e9079603b412b84450fc6232c46688971dfa0ccc0f382bb0182104c20e8caa849302041248ce723220ee22d4c1012a6d099676e89811b69092653e83b90c82092461782650f6a44cc233c1a3087234f41e387d908cd0996617808104ca4a4469e4265872a106c61780812272463c46588771dfa07343ca85ff14fa2a0498b8c6b0e62)) (q (ReplayFast.packedGroup 6 0x28c5368a6b170234dc80a87d90e1102f61eb97c501465dfc69b40a391e635fc05e80a305820cdc60192e9020218045be433796a216a43008d0e8583344c6018b808147028c0d88186817b02f43d588f31afe0b045c185a92a263632160cb81130216a4a9b8c671b1603b498b834104b21d544658897066d028e05182c106672af404042c181461f8c0ef841b0eae21045c180bda222365a051c8f31afe19140518333017a0b0468b8c0317090b061608c0325d22e04080916716f90b063e78d1316a216a497c8d0e817b0b046cc80bd19c90b063e7858125d204041608c91124e56ecbe283dd19b90b069748101058233822c0ca231a26289cb014333814623cc6bf8581066636645c285a91c06363a199c3332d9a31044c08b44814707cc82380a31446289468b8d13144e580c5a840a38b02028c53a8b84814723cc6bf864510261f3c05192b3046a25dc4be921724e61fe433784f303cd16c65be8b21270e2dca2c0d78722223662160c3dd0ba2362a051ca6b14da405482391a91701009e01380a3106239ec108882f0582362432285810b62108c7038da51a8a074cb9087d30cb636522d8c027014620bc160858104221924af08e7b000e17dc3cd934b0d162edc0c08c8f24ce10d22c0c2112bc2347c2c080810b622e3c33385f7106219240ef85b704221d1caf085911cf6001c0cf8981165e4ea4ba3924302fa007405a813702860b7418b8177141200922dbc5912c561c4a2d8cd7b19de17ac8fd45819a3e0844af0817f01022e3c29bc8630bd635ea160c00f014607464178d9e8147009c00780a303a21fc44db8da31b3e16442f886512a9e0114160819f130208340bb924309c222b445c44e1833e0834921866703be1f8c2d497470c6229dc27042c185821246aa780450f2617c42c8866709221ed40d587cb296e12d435d93cd0dfd12464358b8e85831e4c32885f1072a53f4248853705822d5a29bcdd1171d0e563f181df08361d5c1ca44918f6a4c921cac6670ca2077c2c8954f008a1e4c2f88395282a5144388962b252a1a7c37987ca876b5ba46e1897486c3110ca9d88cd11aa16ac77e92170c225754a51435f90d649b45b0435da80219ba160c78f07ba5f1212dc92908e107460518832818f34cc0788b7a814720b40138a850f6214dc2f880a3018e0e040e88fcb035610c4b83874904b60d741af8b5f171a074cb9982c10cda2dfc2f394df16e90d7e33385910356177423d8c91124e23ec9fd835f01e2350a1afcc9112523bf40d589ef1a6a24dc080940c86bb2de40788d3084b72e1c2118ce707ba43d20e8c0a3004e14dc063842303a2096c040825d1302083433e425b884617c42c88667170e260410682691f62020412c8c6a83a32a1412d91ef03a109765a48081228a2d7a12dcd811ba203c467a40c78be216443d886670f36031c0d584311f7258f42ee8daf078e1f2c370806302ce0dc44a386f925121244a299706818f05fc54287b1018e096c12e8b5f171a1f4c1ae88cd11a63bf490b927323a21fe4279866e86bb02043cd9317164a480c48142c18fa615644d1866f0b56249cbc688c12c1228d212ec5b116f1096e2e18b86818f47bc1c48a85001e36040408d3d1b4229fc53d83d7032e110c0e987d31196233496788c11dfa485c8a383ed23a2571c3fc835f06c20b0416180c70d561e144ab88350d02096c3d683b6814714dc0138a852f5e028c1ae825d170e25245a48081079e5e4c46588d3259e49cc336866f0bce4c2c2ac8b7504b22dfc9c38b2486bb1fa40ef842f2f7a1ec494285f10b22199c0d5922b25d2215c32a85dd01f2040409f81330ec245f48e68a450e1e0c5c1bb91c1047e059c6d7425da3de2a146c081d18102339c6d08a7f14f60f5c0cb979310c6232c46688cf0b5e4b3c77e921720524a5c1da930b126e079c497877f0ef606d41ae804d04ba074406395b30ff10d162a6800681471ec494287e903be10bcbde97af0be242d43cd80a30e3a24d44a485b701022c945c682590b020d122dbce3d0e921ec4a90920313622dd4a2985b716fd2526bd78b78926b42d48f7434596762c947aa8345119a28c422440a38f3617c4bd78da1170e1ec42179285216a1fa40ef8d812f7a028c04088ef9b6a42d44778449119a3d543f4842f03be1c746358cab04b2160620c9096814738f43d889472a42512404083d71502514c87a91050b02364420c87290146440a477c3d707c2312a29bc027001e14dc4778d97126a3f2c5c180f11a7124d62118667010224d42ff8981041a38241348fb112924514671494984b2314a477c00f0a6e1ec448585b111de06ac21883c706b22e0c6488927118236748a38d3891df16c447749359ba22e0a485c00f1b2d14de6bf87b12f5e4a143a4890b1b2e24d497480ed020214dc5c149359b2e5ebc477490baf5e42d46cb88efa3de2e0a013c363004d22b6b74897491372d4c940486b8c7632446e8892910d633e2034c63b00d253445bb97911651009e271800f004e17fc4c0820d11361fc441688a5136e16440be8177115a22e4b748e249173199c21a8269191e3ecc51c8259140922b60cf820d2486077cba38a910049226e419820d1302067c2ff84e30cce1ec4bd78fcb115a16440bf816708463ec444d863b20ea22e4938926d1fd63bf44668081075e110a45cccb104b2) (q (ReplayFast.packedGroup 6 0x30c89593cf03cd01a6034819f110a225c32881e50fc620b445685f10b22077c3338a911b1229a426e84e10bb922b631d819f1c4e071493088cd11a63bf493981e70cde049408c81231d563aa420e8352912f20b457a4885905a368a0b2c7b502c901a6aa780450cce16443f181df0ca218c41ca81e5105a17c410d965d1ec2060c9159379002a389c08584dd09b617743d987c3252a09c471f86c904ee4f2c15a8c6d00d2313a1f7c05f0a92406a0fcc00f004e07e41f7486ba96e1dfa420c5a30efd0fbe05183ef10651dfe2c88a690c9e14c68bb978487df17c42c886670f62473c94280ed0e920fbc2988081035617742a48e0510d514c61f787b1250a1d243f481df085e5ef48e780ed0be216443338531033e3eac2ee847b0a92473436e86e10efe2b9a298c21b245602021f7c7b1250a1d248e785f10b22199c1f78081035648ac2ee821b0a922bbc6c882652e210fbe3d892850fd2077c21797bd239e17c42c8866707de067c7d585dd239a1b743708d8087df473c10d83ef2456342a270c7b3252a45dc9c841f9801e009c05184e103f2368c7028af483f317c42c880270cce1ec48e7928501da1d242988841033e17742a481f910d71914575835d8ab20d74a66484189c6473c3d8928529a6086c3d685672c611eb66e88a9c8a631ec401391cf01da4a142f885910cce1eb40cf85dd08f615245778d910ab63b7429847ad804e138c8e787b1250a534c10d8aef170e36841eb8ff911ba15946738d730f36480c47744e181461384419478f8c1a3ea23abd2e50fda45dc94a966889c317c42c881df0cce1ec48e7842f0fd24a1407697bd0e9213843ab819f1f56177423d85490dba47343708d810eff361c6be95050ac252423abd1cf04360fbc6c08dd116f10fbe21791350352077c3f497bd0f624a1453083ee89c31ec4942842f03be1fa4bde91cf0be2164433384e1033e3eac2ee86dd239a2b9c370c64f2dcd138621781df0fd25ef43d89285239e086c89a81a909c237444c283ef1535138621791350352077c3f497bd0f624a14572899507df29a4327898b14ce5efa0fcc343138102c665e971481472bb44798d7f1c0a365a013c667001e009c05185f7106208441b180b109c207e41f780810f6a06ac3709243076a2e321f7c8310eae2e346a1817f07dd1d5e1d692b312ee5c8c5268b5e83f3003c01380a301620d8c1088e7b106207e2270c0b106c6084441885f709c2578432480bd01021ed438486e10e9b16ac1ee8cec8e131e6c9a58bb724cd1b863338e7b042257842c881ab192e1f3c3708d351a620b0469646e1ae422304b26914689c3084473d81f9902635fc3b191411c223674322865d0f9e34e46c681d3099e5d4a058c2111062204c0f98d1f016207e474a8b8c83f3204c3238a008163347c29e40a3804e199c00780a303f202c4995954f08a6011427087090e9a18ec3008757033e2604106817724860ed450e86e1004a5d1c22191bb0c3d1d5e3a6860101622d7a3a6c7092a9e114c05888130cce2e1c0cf820d24860ed4515874c8e131384aa784530162204c1d687090c0246445a08a11041a1d3621a89b48e13138405887ab0e12260450a96528e132d744618b4689c302c41a784e10c0318ec75144e182fe2d7a21dc8cb119a48dc77e843a869f05fc5c340b1a65602c41ca954f008a199c2c881df0fc6194431881e5033e2604106974702ee477492184e1004a141428382290eae3f7c20e834e81634cac1ca81df0cce180421580b116911b864ba8a0d13ed19f6b668b488b730cf4bc741f9801e009c0fc81b1014617c42dc863b192224a477e932b0f3e49b42e8856324de0f74665461f839607aa2dcc0a3265616e42e1c5ab07ba339a2dcc1b10be21e7c29e8563aa9e1e4c32885f10b22199c3da81ab09ee499ca5b8e9b0d7612d4652869f0dfe4d2c53284d707324f041e481dd1bb507e600780270ac6077c0d880a30cce08c42e181f90c0210ac04041f98b8632444948efd124e48dc47d80a30cce16e40d5842b25d203b4080867d0c3e07e233ec7b50be216446488929242e5a0c3bb874d0c571ed42f88591240a37ba2dcc5c3046232444948efd0b7232fc30fc3dd125e0cda2dccc91124e48dc3e7861f0b72370230fc231141e282cb01439583ca106c1ca45d1846202022e1c231208e02022b1c00f004e158c05185d10b8518062f885910fc619443c9863129fa18ac20b88df083a22122e8d2e9245604e407e80f9020205042d587b5035610acb1e86671f7217c42c883dd07c24c941e58c4306ee325c50380248b8702f465d85b187ba16aeb1c83368ac7158c01343958f36077c2c886670fc60e54328954f0a0a455a2b1d0470a7b02f404042358f9e0cda05ec7ab07ae594a051c0a3017a02042b182350b56170c3ec81d30006138c31d88131b9a14f45a283db25524be45d085e70b61170e5208a4311522d6a2d5ca6d14d622a45c042358ac6028c05e80810cba187c5ad88e71702074c3ec84e30c8a08d48e892a9174219bc2d585af09ce371a2c0c93311aa110c1ee92d7198d158e6cb80a3193e34e219bd223088616fc2d7931085831d547539558817b028c05e82c1075a204c21a80030c761eac19b85ff033e2604106820929b20404b29800707aa27f4712433796b6260c6e685630ab20f542d842c1817a) (ReplayFast.packedGroup 6 0x83c3a38649133e1644598819f0bee199c0e897c90ae60d0c1348355016a49fa0e8d3a9165e083c3a38649133e067c2c88b310cce160ca6281050a7e102c1fb91831f8a40343d9832d04e23ec20dad3a9165e083c3a38649133e067c2c881df0bee199c534931d2bc6001c00b84e10bba04be64b805f09ba406c1fb8fb11f8a0cb480640b1905e2e3c0e8812f016220bc6d281df105e199c0fc81b519de0f741a78d890102030c3da81ab25d2079c41c94df01da21a423d8d9511f656f21a7cd891af6030c6d641b58cce20bc0ef81f90c923f1c2fb82650b2229a41a7864703be199c0408a911af633bc0d592e900e223743ab80ed036a2ce46ca885f0c1a23ec9cb434f83be199c1ee8cc114321ed40d582bd88561d5c6f741f987ae07e415e8d890186079c434886d1dfa23ec94b88cd036a52bc2248dc900ce046c2d68c712b7a1bf498c8d94857b065c1eb8d89057a35ea0fccfc703f20996b2e80c683f3065c0fc87772052218465a8d7a83f329a40cb83d70c923f1c2c885f71bf23c74b2e845902d613842ee847b1af633bc03885eb258a2374433412fa08e02c44178b8f010236941eb8647025e362406181e710da3bf40d99297119a55bc0da84490832049c8e9412f8f364a0429b40c78bee15e423292810f121f14260877e816320bc57a4069804e003c03480c703f2099409780b10c022b3caa787930b22067c2ff8667069e1ed43e584b51a5a10dc317434f9c0a05fc1a7860119ea5b8c6798cbd0c5d0d3e3009191199502c613280b115d904be1328667043604bc2c885f10ca21e4caa7879f008a18041a794fd29f63d84b2e970f002a05ac101835f0f6a177408584dd09161f8465282d314d258ac36487ff01c652a4a95831b18e90d7e1af86010ba22d2a1afc601232237445a0434f8be21e7c2b180810c0210fa097c2650c762bb400180c32e2a24a477e91d116b6160431d800301865c544948efd23a22d6c499885b0ace1e548888081068604bc037807118a6481469542658fe2199c268834f04ca067c6cb8d3d0fb2074c0be954f0f2619442c884330bfe02043da85dd0f9612a436c8edd176e137c70a8445194a11d41ac874911961dd489d88c10d3e0fb415d96e484cb09942e18b86869f09941a788c319cd0d3e8c88cc884cb09940bf8d9684cb1fc426882651b2e158c040426584ca02f41a742659a6e5dfc5c0425b8c8e074c1a383430f064984af48e152c221ea43d288cd0e96030c393976e818f01a4013800f03f21f8c12d85ff033e031c13285910ca202040b2c1df0cce0592132caed0162365a063c0c7072a4644af2843b0889096e10d922b0102086c91587e303be204c33380c70b2217c40f286510f26553c1ca86312cba3d8402294fb26f2005471391910216137426d85dd252a1ecc3e18e3f0d9209c404b8277056a2c5a063caed018e365a0fcd32b00d105ce8d98316816302c400140c780065c544939237245a183c49d40a38eee07e49094069804e199c00780690146099441680c7033e221412d863b2a9e116457a817306be49b477e8929124a3624b718d7a86bf553c22c87930be2164467c8d330f6a5b8c2ee87cb1a5e11ec37285e70ad218bc496849e84b705fc31d954f08b2096c0b98d4524da451477e8cdb12525b8c4928cd884b72b448a28ac6818f1d4c3d6821b105a553c022845908a61e4c32885f10b22199c12d87b50356158c2ee94fb2cba5c3c0b98203018e1374ba08a692d15096e31d882d06be124477e96e304b51eb631d882d15a2430454f4753905a35045c58af10436553c02284530f2619442f885910cce1d4c68d87b50356158c2ee94fb2e1e33ac10183dd2e820d0c242884f00e235da3a9c1d310c6497c2f588cd1aee3bf4b718b2b1b090996576882d114a366c69d81d3127507e650d897082e7030cb8a893b1252183447a912a814701a40fc8833004e028c3a982650f5a22b40e987b102fe0e047d585f1010210c4776970706b236bc4c6826102e624ec93088cb1182451c6c348ad8f6205fc1c085f11f5602042188eed2e0e36bc4c6826102e6381469847ad959e02042188eed06b23f2457947538f6209940cf817f0ea605fc31d87ad228a579467695e92f1a28a43bb85e7188a480c66b47ad8c760d0c6658d432f265e3446985e724e634b4a8294df1a691d4e56791451589099645c8265010115262f4978c84cb22e412ec2651ba20972132c7ad087e18ec6e8826506862de406191d4887f37445af42658f36374448940a3804e22b421f88e70f62067c0bf83810be2164433385dd1f56099469e81d3010210c4776970706b236bc031817301462a143a98d8282e717c42c88667033e177436e963d02fe193c0b987610a9205f44a9417382e61c5a473c8b9010110fe21f817f04ca239c69f8ce92dae232c46688c11dfa24bc95e48e782fe34f43e98ce72dae3ca495e443f915a009c76e88e71a7e2e240e983d7032e10fc46588cd119e4b3c77e92971656383c9628d8319d227446ba48e78c8e34f45c383d7049122e62f885910cce1ec40d585dd0862086c67b82091b7e152491c48ad804e2bba0fcc069001e009c57681f91215225e91f971483f3000c061863b2e2a24a477e91d11a71028e914926080d3009c00780a303f2221433385910fc6077c3288631099a553c22c889700d2)))) (q (q (ReplayFast.packedGroup 6 0x4ce4bdc81f884bb323454e41d1985630cc2f885910cca1ed410c8ab104ba4ce4bdc81f903a2303212ec40b0c7610b45898f331c0a1ddc1b08c2083f305f43328dc32dd2068c3da842d2b9647dc776865506f21022036c06d15d9073e0fc80a32ba22bba034c00f004e028c034825d039e0d3cae880812f6a2b121a7c43b010230bc5588c330c760e045ff83cf13d227b48a28c0d0f6219942c89793194e225c46985e7184249cc60e864f2a0a12240be96ed1851097612e834f0102127c31d81cd227221dc77e81ed231e249c5f796f6893f5ed46468a98869f088c12ec271185d01b649d800280d34cac01380a3001e01a40bf8aed010230ac47088d080d3003c12e883300d201b4111406980d22e0a12ec0270146003c61581f9186a0d3c12e808089231c84b728617268d10fe00386631f71101e0c983dd1df10d7e39480c92c4606e430684fc8493179ca1f40a3804e028c0088407049240941af883288772ffc61a8c33086f5b34040435f8c762ffc4f68c3313d210ec0408433084630340e997331c9619b45fa85e7086e30745f9939907b60d7c610443b93d22ffc31d83cf194e5e4c2f388cb11a63074967927327324c2c3378c2104b215645f99387185109264198011080e028c0138c2f039a339c6d08a7d15025ed432380810866108c69e8e4b195610dc6358db507b6092221bc7d30c8e0d342cf8a211f9223341c68442886717c42c88dbd03461ec4332842d2b960f1c1e5865506f2018c0be91f7081310242d28ee6881317c43d883cb0b2219940b3952128a618aa203c8330022009c051840708120fdc0e6863b070219946468b49136226b4bda80812b9610cc3c4879728a62dfc335865716f2157449e8b74886732345a497b50102572c21689ad1362073431d87b10be226a41b08b790cd625545bf8c8328a654845924409880e30cc204840b981a03c458944098c76085c5ff8b1307ba37042f48c911ba24c842de8927125224cc040806711f63bf446a95cb126e079c224860d01720ce4b1d95a31851101e6d08647185e25645c343618be2193ca7d94fd02d65e8a008c0a302fe00421afc7d303a618ec32c836080230044419425baf0e30d2008c0a3004e096c1af801107ef18ec6468e6b16bd0046036879b1c7a1ec42f8801080db1e6c036808122723bec8c783d5124e2c94b7789470d950d7e1a78c3316263244494972318190d3e3d8879b0be238f4138801186da10b471695cb07865f440d686df04d654840c080110c36597c8fb4011ab9610b41b687e90022105ca29917c84e347bc589425b8146009c0fc817f042e20cc6d0825b170e34f44fc926484b71e6c1c485f107ca088c1d6926706da10b4ae583c31f7609ccadf82a7054a0a84ad58eb51f363f9c7ea876d0d65088e5c3806980d202020fcc027185d057e32381cd2439028e00780a3004e242c0af8d9d039e07e4001863b1856482c6cf842d1dda435c1bb81c50316134c0228efd125219bc2aa85591ae2363424281e883f330ac6718b83032637020e7d1811855069eb6797208147003c01380a31216057e6158d9d1a7202c631d8c7f2595028e419800f004e028c6cb912d22d5028e61591971b2d01b6b57808080d30f5c77d402780d220c40348027001e028c036820f016205fc41784232fc204be107819f02fa1d1c0bf85910bee199c3da8f9d2dd24ce48c1817706ce12b464b960f2e920f22058c0b11b3901b6007802700d2028c097806d105e057cb0581a71f8e2e346a1874d0f6a06ac8c186490b2217dc333879b1bf2499c74d818102f22edc25494b709be385438486ff06b21d241e48261192e00940819782834f20bc6d2415f971a14f46d2406d80d204bc0078027105e028c0e7815f03a2073c0d38b5f00da16c4665406d8f6a06ac8c1847b0bee1e6c6fc926708b21b942548d2d24c201c42f5806d119d069e0e8882f1a89057e0d38d4502be2e3a0e8cc392595073e4178af50f9e2b3c0dac1d32e463d94b90415fae46233492f8080825f003c6ce800f004e01a4058c0a3105e2bb46cf8d3914e229bc12d40a38bee199c41781df016206d42c886490146067c1078b2f275205f43a3817f02be04bc081853b0a7e578c74594c501c610248c185b707ee45fc3e08e571bf246cc18d412f8e8e5f4c097415f82fe1924417820f0e8e4ea4be98b2f033e05f42c881df07ca17dc33386470f9e04bc081853b0a7e578ca6280e30812460c2db840707ee45fc3d187c31fd63c4c806900b1f8a4804911900904461aac38180a1058a1dac1c686cd1126285c49c412f8c9205f42c88007002e04bc249846b2f92031c389835504a602d48a5815f062a0c5c1fb9500825f005c00387470c9216442fb858314d213840979182814706d405880a303a23f1c32485910bee199c0fc81ce84cb3f1c13241d1a08e073e29e8b8c814702c40da8fc70c9216442fb8667039e028c0e881f98f6a06ac215963d03f107460e7867d0101028e05881b5039e074432485f704e206ac21597a3014653f2138c0b12f0e02020e8c1cf03a21ed40d5842b2c7a3f1c32485910bee199c0fcc1652f4653f43cb91770b460f2a0e8c1cf01025e1cb668a98839f411c2ce8080836b06d40588d9d16622bb40e780812d9a338a0dac0b11b3a2e0cbc39171010102c641780b11b3e2bd40da93a9165e) (q (ReplayFast.packedGroup 6 0x3344040800f15b2160400780111ad2003c959897720e6357a008c00f1ad2083c3a38555033e05f43d593a903be003c32387cf256625dc90b86730f1e3b8447c87770022353c5278a5102ee479a2c0c00f1ad515ce0078b6a8ac71efc7b14557a262537a292c64f0a49099e26a857129b6099a08bc36d022d154e00381011505150e073864f2a3914fe333845508ae001c7a281010aa620a410442c38fb60b0c1f6453da38606ac84282b926ae490a29bc6410c8a35fa27fc45908ed104ea53841289fb08344da44df8a9638da26ec7992a4104be598812e89b710c47b744d381ba419a00cc0191e411346016863c80330b9c00c44c1826650da230c6a708c112fe3f48de889530be486444a38056405a24fc7eb20d9122609c8dfa88ef19046fb447182864b7a233c557146510ee21588568367190c0d9440b8d1e1e82204c68308ed101eb9f96c8854f0a9cac24405841a5d321ddc80d07750fde2af8c98878b191c4df43938cc24c74af18c96869f0e9c940434783421772178c7170a8509c69a989de84c303cc1304267a2b60572130c755068649842518ca3119616ec30595a8845f0db499241b58eaa475a0a4c6630f7e59a205ec5610eaa184a013c5e72bb9005eaf081cf2ab6192441787470b2220c42fb86610f6a068c99c89db04e2460c3fa814902aa00741e5960f0872437c1f88266802337e422987470c9216442fb866114d2578c27f80170c62138475d9176801f00442fb8661004e003c2c880bd0f6a06d40e6826102fe068c11787770f2620bc1a38e5b19da0d3c63787f502ce0f6c1a083cb05e210e420183f121620cac845434f8f261ddc72d81cd0dae49ec57943478cc220bc3c98777034605fc0da81cd0f6a16442fb8da519de191c1a38c710fea0f6c1ac8392868f073436b927b15e909c632485910cc226940e78c96845f02f43da800f002209840d1918302fe19242c885f70cc2009c6fc882f0f9605f40bb8bb7095252dc23a86ff2ab608bc6f183850ee610e484491c30c565e0caf181fd1a2109860138011001e02f40da82610eee1e6c3c98271105e0d3a138c1cd1cb60d1c5c64261836a20bc418834f04c22e3413881cd0b66101c1a0833d19da31bcadf8e56869f2e3c1de8da4868f101c6764271a55621fc4bf887725a63bf40e68d430b6624bc1e24261839a191c0f5895910d226ac4d792370e09088e4d48df9008a1ed42fb866104461f2a12dc5d918c5088e37a8223279906b60d68261079106d612d81b502fe2ffc1388777105e30d4909897111aa49846418ab10dae2fca138c1b503461ed432485910bee19846fc882f0f9605f45db94b7096a11d437f822f1bc6487c60641b5836a096e4188c32836b2c4c0da879b17fe0f7441785ab186906d6589882f186a1f3c2d583e107ba2fcc5ff825b036a303212dcdf9008a17dc3da87cb279a1bd432389ed13d219844d495bf0efe2fd40e58347157e2ac2117cdc32dd2068c3da89a90efe47dc8e18261080a0f220e8c647118d057e8bb88df0d3d02f6008800f004e02f40bf81d1010208bc418815e845f020489c887f12fe05fc959882f2f6a33ba111d1f70efd07460bf882f106210ea0e7c2132b5d057ebda8cec817b02f4008882f106202048268b8d1b4a1fec1eb91e5254902f600888310022009c4178c330102096c589400f802220c40078d9d001e00440138c2b105e29c4537815f1b3d00460088027001e02f40e781d1044640942f886510f261ed413887cb176e068c31d882d2a9e01142c88c3517fe1804606825d1e5e2fd41a78bf307b608bc7118361896a32e21a7c6fd0b723072138d025105a30d458985b117fd088e05e81d1105a1ed461782231b4616cc23395ab04bb17c432887930f6a1f2c5db96e92a9e114c3c6841d0996455c9a286f3226d088e61781cd170e101c67341d1985607346cb863b105a367ca5c844503d6326c43441cf804e004400780bd039e465c0e841f981f6569a0e8c1d1010246445ff41d1905a30d20e7c82d039e0204bda8ce6839f30145fe9191186102f60248795017a073c3da882d03a216442f886512a9e05fc933879f176e06040fc822307ee18ec12e860117d62c341f085e926422584039818f096a302a12ec63b162a430460742238f2a106c1b682231d7907e60c085f10f2a499c3288bb702fe1e7caa784f70c7648149e686f504ba07e40e6827128c232345af42718c763c0423841f98be21e7c2c8863b009207e43008b0d13ba324434f892909ae3bf430f93c084bb1e5420d836d249a1cc20fcc63b08e227cc49487311dfa12fa0e8c0bd039e20b431d81d1185620546cf94611a7107468b580bc839f02f40e7919702fe09c20e7c0bd0c76073c61581cd12aa020498b8c68839f02f441680030c7630ac6468b830102367cb6c85550ece27ec6b840bd8fe2134405e882d1b2e05fc0e781f903a1088e3ca836d282a132c1d5873328a2089437997a883f307340bf81f91b6a16ca0fccb8b18da064c1f08ef883a330c45888bf107c216aa0e7cc2f0f2a17c49338651176e1bd4aa78181279a073c6d195ab0b65073e20f8369210608ac65240bd905a365c05e817f044502f60bf8c05186202f458840a38c060cda034c06f1d6d004603480270146003c00881cf106608640e881cd00da574431d8fd90be2164433287b504ba) (ReplayFast.packedGroup 6 0x3145ed462d86862f42308caa917aa01c4581460b9a02096462d45b18bca369a2cfc54122f916762fd892286af0b541ab45838c863df229bcbb317b61ca45f3451d8d0e1a543a044c7801e19143238d52857b084c047857f1d310a9e2c584770a3a1842138c64b0cf61ed493382a7079106ce2c5864710d221b443988e5121a25c42668477288e1fe2084c197089e06dc65a8c6100ce4cd46a64017801e00444188d648023005c00881d1106616c400781090b0635a2084c2d50362003c084866b0e8a4a1c7ab80c91aa1042608482bd03620b543248661001e29a42be858104e206cc6b442718bda0b54138864929fa26ea0d9c777036641fc90942bd85aa09c40d882151ec24edc16a8f991e260ba48ce900b0e2a4e4c94f4109898e0b5400785810c5a003c0848d69057a16720d9c5910eee169c29b81b30a41131e0d884c7030d160e007859f1abd131e2c0860b098e160a305c581001e305c3c8860a898f16040d882d5001e131c316c9e31cf619ac3a285c30ec6447a263c1df05aa09c432485910cc2042453484c71ec24edc339461f8b4a1c42304c7cf1f7d14de76b893682cb17dc0d58d1f02c9074600881d105aa20c421441edab02059a0e1c62d078906ce0e584c6802f005c0e840e9a3ea06e200bc581002203a44188016816b030431681ec802f0b540078429016a04243a2866b002e061c10981b319a6333c95180c919663d5c0e1979e83670b542148109001e18240d9868f1aa506ce29b81cd0f9e1fe453c896f10e206ca304c2130dae4ce4bcf90fd049a05bc837838b21cd06ce007941919f5005e00781f305aa10a4084866b0e8a3a0c0d981cf002e35a40e6800f0c8e1f3c3fc8a7912ce33f432d8cfa836707340078b6d16ca03240d9941882130b54007861e816b003c05a955b16d502d60e6800f0ae6042405a8ac30c122b6a05ac1cd001e02d447e8d60872705bca8c41098b46003c1c981a702123492074c581002215cc41880e9001e305c16a8429001e18bcaad87450cd619f4347c0c921ca3d5a33ec00f1aa118be16a8429001e18bc30fc0e70c3e1d147ab866b9ad21ca46a8462f85aa10a4107819f0bee003caf186570cd6030499c80350c5d03a6418800f182e0b542148271033e083c097817d0e8e19f4aad898124861d1407483511e4d19f616a84290cd615bc3a280e70ce70d4c793466b85aa10a432b80c10b06003c9d48f190c5d195e0078ad88c5f170c317461f801e187a317c7631eb1187e06080c915a906ce39481b2857f5cbc104401180220afc0e8800f10620ef46b4460b801e182c4188d04857f0afc0e8460b839a4e749d58869125d0afe4188011001e187c2c085731ad2073415f80b48c13182c57640b5801e357c05a8608857f18bc0f98017001e0afc56c40178426005a15fc7b50346191c0e682bf0c7a537c32b8777242649144b746578c9217dc8118bb70f9518f60078d5a857f003c15f8d508c5f04240078137834e3492084c6611b865ba432381cd001e04dc7c587490b8621dc08497828c5b4964434462b87ea0fec1e3461f87261602305c7810c133b5cbd846018c960c1c18290da8727003c3c88d6880230e4c00845d19a4a352c6a88d5b0fb24fa22e1c7551ab5104e8bb84128b73002411f878684cb164442040118022099441945b39be621a2132c00f182e003c1328cd08b63003c668426584ca168c2c087cf1f7e16ae0078d5e84cb09942d1c00f1ad109962c082650b461674324800f0b565ce456c45ab8f9e003c56c8d511a9639ec1608d5a8b4706ac3da91830f9e0af42d140eb81d65e8a2d1c11308f6191c0078d510ce6030c47481e710de21cc47b89710fee1ddc6fc84592b86356c2428d4b1dde17ac92a42bd835606c47e385910bee19840078a57057a226cae692811a4a1e240ef877e857b003c52b81130c8e06c47e386490bee352c03882bd084634940e98a2116721ddc1c694fd0c0e3b92132c5810f9e09942ce800f01022b646a88e7b042257846ad8dc51a95167600789e315b109962c08265001e02046a8867312ee4aca132c5810f9e197433081b1001e296452a85830102077c0cb87ab04ca352c2f58cb525da217c2ce8609246e24546ad881b08f615bc9b5459f8bca38aa15eca690f6a06ac32485910bee19840ef82bc8b3b191c42f8861246e485c814867310361fe43bd874e802300441c9c83103a108163aa855b01e63a42008c00f00223252071c00f1929004600880e303a3003c6b240e3840a15cc0e8800f01c62fda0e8c1a30bf21984007842301c6302460c84391cf25e8c3da8359079641c40e8816705424ca2071c20f0846068c2fc8661001e1ed46e196e9025e4ce4454979f006e432c2cb816f07921fd42058393054630b407195752f8d08162b98b3102e7003c60b41378f6a1f3c32381a30bf219842c8881712ee3bf490b8ee10eee26a430f886b0f9500464198011001e04dc0b98c011812306c4618bf682e7108c21a800f040a186c31681db159605cc2c1c00f19a2003c3698d2482e710d466a8d07249e34a209bc00f16b22d0c5a688c316dd02d666887811abd00460078c17001e15cc0088d6919a2083c73d93a9165e160404087cf0c8e003c9598977242e41cc3fc8ee10e461ddc6af85f9253a19842c886490e8e04acaf080b5028604dc0b94011801e))) (q (ReplayFast.packedGroup 6 0x2f4425587f106c6249456c8b6b054e325421280c1208e02040cb892f1abe0d3ca938d4b10c24b12497d52926010a9e323864b083234940e9892f1abe07ac59c886d10e606cc038890d0622352c2bc82a6925f0d3c4f88d4a9247248c0f544ab895601a45e8875780d220bc09b8d508ba31f3c0e680c32c46433c272cc950832349209bcd6b0f9e0734b118c95083204da255c06917a2305c27280e99cf601a44178d511ad61f3c25580810f5616d420c85c3192a03a440d45b58f9e12ac04087ab1cf6356c6a882111a4a074c8f989771f9e16acaf085d0895739ec6ad8d510422347c0d58d250956074c3e88d5e89cb01a45e887f100d220bc60b8d5115b235ac06184e5218a349420c8c950e8a039c3948f4c89cb1f3c0618647208e34940e994a308cf21a4437887310b225c42c192371182197497383ed102e16d4191832f09ca23921e3d38f179106f61cc83c680d324dc007882f00d206f42338be888d311a40f4446788ce556c1b186c1801e2ef45818601a2262e72233ca730f9e17dc94e83632ab61fc40078b03173a255c20c8441801e2eccaad8b030326272c2be864b0cc20cf49c6977110fa2f7c3a481cb0d8204ccbc141bd905e003c5f489370fe206f42118069001e2ef439889490f9e10dc0ef800f139e272c32585f7105e198459881ab16063efc5f0859114d21d5c49741bd80d220bc49b87f1001e2fa439887cf129217dc007892516065dcc0409047084a1cc400786f304c2328c5ef87492bc61804a1797830c2207fc76f4069905e24dc3f88069037a108c0078be9177a2f6c3e7864312b62e748898b0304264ce40408095245a110490d8be112ee25ec19c8777039e578447a89011bf22f7c5ea845908cd256e3e7800f1cf608449158bdf010202546e28be12bc22f520dec5f7001e2fa45ed87cf037a2c0c109943102fe02045f0817b245a0af44bb916117a906f60078be90f9e2f6c0de8b9d12ae10644858bb292af1f3c007883b92262f220dec00f17d21f3c5ed87f11cf603ac04083d7256625dc90b85830a6e10645ef8be9086a1d8c3aa910681d739ec5ef84cf04222fa42fb86610f6a06ac3aa9559058225ec5ea8901230a15fc30a883b0bba03b4b6d4069905e003c5f4873100d22c0c492894880d324dc417800f17d21f3c3988bdb01d617dc3f89773010225548238425179201a433a868117c21794930806f8f6a06c4398800f119623344679237242e23ac94b93772b8e16fc2dd877724ce1b9403783e1175a48145ea86110aca1292037c00f258a06f45ea806f24062eb2340c1ab0f6a17dc33085910e121e6c1cc92030fe901a600787310f9e5dcc0409047179206ac3da81b117b6190c4e489cd09562f8403486f324c2328caf488cd0ea21d2c3bb877d0ef2485c34085831102255a034c3e100d1255e16a8389175a593c11e92030c223aba255c7b50bee19842c886490e121e6c3a384ab24cd2556398800f129323745ce493d8de61112075c9370fe2108c417800f17d22ef4398893b173a03ac5818b3101020596379844081d724dc3f88423001e2ef45ed873112762e744178be90f9e273c4e585f70cc206c41ee8fbf24422f8404085910c9248ac0d5867901d65734235917702c903ae21581ab0e62003c5ea86110aca03aa49dc82f001e23745f4444188824aca481c63f120524e646e8730926f20c449ac00f17cd1b0626a93310a3e1474b108f370d8214c438785cb26d124be007873117d209845ef492d90da21cc486897122d20a9a492c20f11cd248e4368873121a0a9a05ac0b51929244e0ea8bc31a32452496996089217572419e92ee92071f3cb7a48fd8cba1eac9e292b291f33b4c77048f78c8635fa479c11f024a3a72477c1231e05239e2fc93fe91bb49644659260918f15442a785c50c2e19ea45cc8b91e0e048c7c644a3893a36e425148b9823a04547ae48ad801e2f52452c68f15dd11860168460897344fc10b445782625d3a1bfc17106fd11560d2937a868b115422b834488e7004ca464409897200ec37f84732aa2102244dc3e90a3d225e150889690ff04cc43f48978d7a1e7e3cf8dca910b018475c47118e223b3243fc05d03fe564a438c1ff2db912f635e82a109791e7e36d8de100c61e7a435c03900ae0d94bb0809890cf143488a486385aa0b3a42dc13f2015215e0ab900a909f052c80547318cae2aa225bc731096d016602c874c8e2b013438a4799a5921d8c44888ff0f3121062f885fb236120a630c91be902b18649ea47db801e2c0a3dfc67d17b51eb630d94228f5331740078bac8f4b35943d0c00f17c9121e2fd84c92432121a3cfc06118ed1e6636e854c8f230cac85d478f80ba3f823c6cf85212e0cac85c47878d520a4c9b684a28f0716447e047738e364fb200ec5ed00391db6242950c8ecf57d45e847538daa22423a7d1b31f6a46c23a6c667180d1d069bc820a8e631cc47bb831f1ee91cc61908f92806713bc019472185661b7ca07436580720d92068d1310791033e067800101a11c5601480788e2735446af8d4b283e3592388d0bd06460c847c444898912402a382c4930932038488a46f38c5a2aa2010c2eb0e36008236cc71b05de51ca369c6d5138d0bd617a889c8d9707fc54b465b8cb61ace2b38f088d1f26245734673a5c655f232dd40915cd191636093ea8c5f) (q (ReplayFast.packedGroup 6 0x5dcc04081ab0f6a411c9748bbd00a618245f085910c0e3d84996810a80df00d402c800f105e2fa44188be70f9e0064581806900ce01bc108836317b603ac04083d7032e4acc4bc9297012a2f84af08bd50bd606ea04ac3d7032e4acc4bc92970bca06ea037c059001e20bc5f48bc91062109416a8423006a2f9c3e785f700322c0c4e489cd00d21cc4bb9808107b22f8431f85e50de6498465195e9119a01bc3a8874b0ef2485c47c403580b2003c4178be910622f9c2fb801916062e743608035083225540078bb317ce1f3c4e7890b17b6110494e4035801e2f9c3e7883a803301640078019003b20c45f340198032016400789cf139601a44178be902fe2ef400e8b9d041e04bc3a3808129ce059200ec059001e00640bf8bbd0fe2108c214882f17d219242fc8069006e16444e789cb0cc25b3404081a302ee1ed431597b9004a0b1c49c808d011e556c109801d0b6e307c3a3401980b2003c5f0863f139e272c034882f17d2025c107819f01922cbc59883f301024acc04a8977177a485c20c90151efa0e8c5d9803506a60062064c059001e1fc44e789cb00d2108cb818399074e074421a409780b2003c4178be917c21fc40348b9d012e2f6c0648129155202340478213175a2f549ca845b032a240c5de41958bf2003c20c82a70a6e1d141b58080825324ec02c40c980b220bc0078bc9173a2fa494880b5af3602041ac844c812f0164007882f17d22e74aad893880b3248c5e881e716d619a441780170c8e02d46b581950f9e01646a880971abe19246fc868108b202041af89a709c9025e6a880b500d2019c2f28129208e10640408c95032e032404b41298b1635443e7865d0c8e02d469285b503a64b2c56c886910e6030c4728971129613a47be405994b6295c05a806906c604a46af83d900b202044d38d24825302d41b18ad900d2019c09490470832020464a81970182025a094c58b0c961f3c32e86470fe201a403384251a4a074c18881c3259606cc2bc856f0b7e21a443780b91a96356c91b88e510b204a4296881a83cf20bc1388669002e02d40348a5714b635ac6a8901515b20e641d380c303a2079c2d9808084e302d410785f90c96556c98e95e32fce2b646b58d4b1ab615543e78d0c826f526404040b58cd220bc5e88017016a01a413883f7105e019c3308a57182e296c6b581cd026e064c2fb87b51aa20ef40ca87cb0afa4a746af8df92bbe05142c881a70812477c1118d24816b09c41fb882f00d22dac2fc8213016a0a9c21c43f7905e119a138c27103620854417846715b2305c09b85f70f6a06546a887cb263a578c3728d4b07ee356a138c82f08ce2b6460b8b6b1ad617441388d5088cf305c04092a31ad50f6632485f70cc20f64340834f08e5025e2f286eb03cd016632485f7006e16440ef866114d2031c270847300b2025a1ecc7b503563a6c7c8859123be4baa1eaccfb07b231621e2c5e5036d0ef62f286eb2f6107460cf85f903a10dae1ea910884e301a40e281a30bf201a41cc83a704e10a9e3da81a306da0e9c1b541d18f6a0f2446c926682e72abc0078aa0816b1ed405a40e995a6003c55240b5834606f2034c06917a220c405a40d7a2b6148205ac0b501d2084406b80691ad20ef460b40e9906201a46b480b501ae05cc2fb929d0cd220bc074801682e720c42fb929d098e01a44ac8c1681af02d403480d70422239c5b540d7816a01a406b821316d5035e05a883100d235a441785f7253a19a400b875702e502d60348bd100d22b64334882f002e20c403480d70832325406080b501ce1d143358f1b1d4a19e47ad812706a63d0205ac1d100d219a4417801701ae106464a80c1016a077c82389250bee20c415386610c96296c52b8d6901020f6462e8467032a480c1e280711a9506563bb879b032a357a233c1df0b9a1ebc2708685048a0d4c20343c594ae296c26e87cb093e1bd43bf85310b2e58a46d441d180d2074405a40d7905e20c405a8069084a0f142558d691a4a35aca9e864703a6035c6a884671655035e034882f1ad619740e988311ad206ac3da8e9b0bee3e4433480170cc2192c25286790622357c2c883992e421e0c1a7818102f206f41e488c100c600941e080d724d63962252c64b1ad217dcbf3931d2bc62d4c2aa8d4b1ab6499c2f5807108fa1b94252972311d113e6a358476895724940348b6a878b20bc41880691ad234946b589a7010107464928b6a816b01a45e881d100d22f4405a8069124502d60348ad900d2305c05a80690956106464a84f9078912ae034882f1a4a069c6b541c38bca1bac96540b592ae085403481c3016a20c456d41c380d22b644ab82150cea19e4034882f1ad6305c2e884ab03863252255c41902fe12ac3da81a3087206f2255c9631812304c6088c010b1612aa4abc83100d2255c56d80b516d9255e41780690bee35ac60b8b6b039a4a3ca188080926f1f6416042a780d22f4415381d18cd220bc0e8492fa63a352a2abd4ad0aad0a9e03482a7124720c46b440b5906201a44178d6d17a6249460c81cd02fe358432080b50832349cb67886903d502d65e981cd016921862be959489571f3c32e864703a647cc4bb8efd242e2174a5191c51ef90c460e986472596248c18881b2854f01a45e882a7182e0734034882f1ad6191c75642a780d220bc6b587cf0cba) (ReplayFast.packedGroup 6 0x1382248c6850921031e33080c689b71ecc32a44c780fe4d5a0f0c61b03c112aea5889d2893f08348704473813a2992219c09d0f75107eb7484328837006438643b583460ed2205d6e91151071e01b81c687831fb446f43a7904e372a1ccc5d320590dee3d9840a86bb18dc1ae434f8be21c22188c69b06f50c06181830084af095c33f4231893e24843e5422d8fae4b9a04ec019013a1e920dec5e10bd22c0204ec1bd013a05fc188841f001e131c2558444837b11cc04e841f0622131c024800f0836006422284ab073208c416e81bd042e10e47ed822d078508c60078445119648dc1d3834f15f608c45df43a7801e2c1c5e285e90c990d3e8f98080837b02741cc85f12a9e164420f841b003206ac3da843f05ba0d3c0de87ff096a086c2a183c90fea06b481b83c11cb20e9a1a7c09d0ca216443da954f0be20d3c16e84b50e11131e007833d176512ae4699273225e2f821a7c09d0ca61ed474d85910be20d3c1cc8179037a20241e4848307810c461888bd0883305fc6af4311813a106c6928311013a10640bf841f192a35446af818d20250c4620c817f09c6000c0c68310892b162c23b8915092a06da20cc419013a20b40e9863b28fa2dba20cc09d083e325420d8d2507ce1f6420c44a594b6295c80a448389aa15c4aff94db22b511ce416809c88cf0fdcb47444da71247ca096c19f02ea04b215fc19f057e4cf2220ca3d147e4052153c9bd03aa1f4c153442585aa109220ccc911cce249a204cc15001e2e6a1fbc8cb2972463c91b86050c0637621f3c7db16d50e9e3da8e9b087e4baa1d1d46117390e6eb9995dc813b0274058c0191065027604e80b106b300643d042c382ae1eb4105409d86b202c404e80950c72003c5d9833d2f1a17840f3c17f17c10276058835903ce0254332839b1b8610640078bc9072e05fcb7483ad0c7206c4007838903aa26f481883390de61d9c5f08273047a5634368817b0bc244bc1f1817517aa009449388bd283e14d404e88c11c6a0b0c241439b8832003c1cb8bc9001e02040bf887517c10e5e0078b9c86b302540588359001e18e45818bb3067a15221acc0b103ce025420c800f16062e74bcc8bc883cf079c05880950c7205fc7d5800f072e1bcc1ac43979302405410689b90746089c112827686b35e342f08be083cf02c40f38425216a0b8c49a41e781620d640078397160a2aac2f481e6872f006410d87b1001e199431c82e3086206ac9ec8cf709b63944104839b128e473431485dd0de6177cbc64359883202c40078bc9016224d405883a70c72003c1ac87db0bd21d9cbc64359a7b20e5c1b7835908625f443e98639001e0d34ac687db0bd2577449389291182485c4e783e70ff23b2c68143a781620b8e3ed82cbaeee0202153c2cb225d02c600c8d651ad202c417182a702fe44b41fb902517a10b8e17180b1054e305c5e881cd074d0fde6048b9520a6304a1ecc5e11a910ef612c8c00874f05fc81283a729ba2f321d3cc01204a2f02153c2a7074e02c415387b1033e0e646928419250a4e9447f84be874f10bc69243a5845608a425f8a3c854f00646b280b11f5635a40bf82a720a62f421d1d015146e1a2c34986fe854f00646ae8bcd14a6074c80a806c816300640588d64845f18e48d740b1854e08bc0588d25085a3f421b5d0471a490d7e2c885f102cd0a9e00c82a71ac90b8e00c8d64854f2dac5e880b118ba4c14040427199e24c14628422f96d603c45e840b18032359411782a704e202c45b582dd0f7a0b8c1b68419085a55b464a87cb0eee2f446489207125235847aa800285c7348c5e38c8718110b763cd904881630dac5b68afd01622c3a117c2a70f7a08bc6928271054e4f641cd92670be2177c5b582dd17a627d46b042ddabba24a477e831117a109c600c8d6506be0a9c00c821704e20db420c842d2b96325468e83c3054a0a84171889d05b909c61af86fd07462d645b6827115f90e8e692836b8bd20dacaee89271252463cb91926517290dae5e9806f991a01ba1afc2a727b20dc46d782a108625f440d585631ef61ef411786650dfa1be43e48f6b251224849e9870f0eb21c6c64b86291ca2082c00c84251c9e086a153c019054e3592188c1d319090a9e6b48b6b0bd20a9c2128311074a0d4caee8927231e0d7a1a9c7e90f6210bc0ef92850f8a1c7439082b5211e0d4a188c2a7084a17a4aee8927231e0c441afcbd1010244e460b43118bd257744948efd124e23ec3d892031c7a1fa400c842f03be4a1438e97bd0e920c4437c8bd11a96296c64294530c1a59aa188c7cb0b9244d49d2821b027e04e415b42a797a2106431d82a716da430469342a788323494153947b20a62d9a153c4191a4a1ec43cd920304e35ccc64895dd0bce2d8a0f3c00f24c20d0c469978d24e618d431b954517c62f741a78bd683a3162c31f885c837733f40798ac8817f1b9405f41b397ce2c0c4c78bbc832b4ba47c141658f562b22075c0eb15ee0f3c57c412991aa1d0cb4c40c98c860322075c3d707ba2ed2064c45b0bc61e04912859a812f1ed40d183c8812b24d46b4406f9832003c5cf40698c7e23da02ccd5523e633ea01ac7d907d9006600c8059001e01a44178be910622f9c3e7803500de02541b18d1f17b602044ad92b3177a25dc20c92172b922eca04ac00f10622f9c3e785f71606))))) (q (q (q (ReplayFast.packedGroup 6 0x170c80e954f08b201140bb81c527ea3bfc02f80bd1a9d017e26c8a690a0e009427088b900be1e0a0b2c669020a044c2c3800f00b20da440980f1033e199c3b185c31d2e17fc0b287b5085637ba0b2c00f07b2041408980590c7605941da81ba82cb003c2e1863b0cde249cb938d5a820b0da4078800f020a16a456c4105801e295c03680f102fa001c1b481df001e05dc0f58ad88207204c19a406d9026003c52b806c81d317cc7af8459277501b61b480e900d903ce2ff819f25d21ed421583cb020a481c3bb92031bc21f2a045c4850ca615b48af92e5020a040c2cb8025011611a2074c0f10b52195a036c65700da0da4078800f049a54dc07680f31ab603a40408e031aa103a62f080f11302093419a863b001e1d5404087ab103225dc4bd86ef11324b0422c84d3192a0b3c62e406d86d201b431d800f219626cc1dc80e915ae042c0c892e902c90ee61b480f1049a54dc07680f3001e352c1ec863b077233f41dac7ab2cb2170c25d436980460d4a0f5c19f041a3c7a036c0f1001e01b456c40f381e22bb460180f283b7199c6e192e902ee0414081817d004903ce0078cff0006380c6ab40bd81e602f20c6cd5f19a2535c6b4406d8bfe154c97e4059ad0e351a011c02303a603c40cf863b001e01643d881db0cae01b40f594df1dfa24a433785611ab5016601181d30c76003c19a836903b60634b71805903d50da619a80f10bfe074c0cf86670f6a076c03682bf8b221e4caa784b50f9501664348efd246e24a415f971500b106360e9806d8c7607ac0c6806c857f2b748f98ac883b718ec00796851951008e0ed882d03b60f94078800f0046089434e8a5d2dd2287c4618a130f2a16d2011c1db01e20f9400784a5049a17fc10693ff010a008c21a82be8047008c229954f031509360cf820d2486199c1da8dc30815076e0078a5701e2067c106866910663f2c6ee85ff06a214fc1f29015084603c4106819f001e28dc9ff8e25080a127c0ed8203020204c4b2c918b1caa09321b0c009002a13921a8c6672b16229c134424d884e09343d341098f664cda078c1090cd203c410d922b06a10b16383919505890cee2c88fd684e30d7c1e540f181e2042608485730bd23244495929704e103c61a892e9020248ac09f813303be0424078838127a610c40d587bd2c7a20b4522843b06ee136c3b0917d0e1e46e423183168667156451a40f18ae617a40848c9112564a5c0788271801e33447378080848b194c80385cb25c903c62b98c91124e23ec31d800f066a35ac0788d2525d203b408085c31ab653343098d512cb25b8c0c3810986c220b412283610ae609c41998abd192224a477e8927246e003c1ca879509960cec6af81090f564b846a8873715b10426007810915b90cee0078ac91c0a33ea199c24504e20d8455e85731922249c91b92cf0cd2003c1ca879509960ccc19d87ab0dce206462e85c3270e1c4a1b0c271048a027419a91b9058e1fa40ef83e5001e0e942b986670cd20da410d91cf0bb64aec02d901b07de063c2e7854107aa0d8452d92ea87ab3244495929712521bbc2f4800f08ee06dc22c806703d25a14b18436984e209142b98335216a1fa40ef842f0e3a02040cb8c9112564a5c2f49305036e019cb09800f18b90d86334854709c6000a084cc9112564a5c49486ef0bd2003c90384770eee1164084433b832e324449592970bd2003c98281b718c2019c11e834d2a5e3ae2122c27106760d842b9824506a7003c69242458f2a027400783532a9e17c4416818108a60f5452e8d07260a318411e8369048a16d43b890830d0e480c23a43d58ed202021a9c795013a10fc41681d3192224ac94b89290dde3bf449392370bd2003c1a98d0709f611dc0cb9305036e02e422c8c6100ce505c99a8059283e35321b0c33b0cce003c0d5836108de34921b0c7b50b22553c16e83d503021aec1b0446f84e220b42b98795013a003c6b5843f801e357c3ec8c9112521bbc77e81d30c761964007858b09f611dc42e80b908b213aca0b8d5086a7003c67f87691ac50cee0078d250ae651ec2d142cf86765c7a122c7950fbe1f842da8921048a1ff2138c351059e20b41ca8795208e09c432c800f0ae617a46488927125224ac37792971ad602046af81970f5611dc0db849508b2019c99a8d4a859f0d44138800f066a411c1f2809d085e3a048dc87b11ce24a141d293a50e361724167801f04621e6c792835287ab1e5490287b51d361944aa7843f05ba0d3c23786f5194a11ca138c35104e220b42b98abd001e324449392cf1ad63174373808086a315cc00785d084e315cc1a88669106610bc218827086a3003c6b48573001e19a404e8c9506a217a4aee892910663d542e983d504e21ec473891cf0f624a1473891b90e364e9444e82cf0bb2002c803917d0d0658841288f2687ab325433583d50e8a43f2138c00f01e209c22e9c1ab001e48cc2e8c0f11a490dc61b887b8883f279420f45cd813a264a2dac09d2a6516ce00c92488b3700649074345868a53ca2c7c34529e90eee04e83ba81d7003c075456b8bf6245a173c2e70d59095e19c82568a93027463e4365853e0d922a1c09d0b1d0eae04e83aa884f02742134429813a10a2210c09d0841108e04e84228a6f14643224535813a15aa298c09d101914b611487cc89cb1d740c144e18b9a) (ReplayFast.packedGroup 6 0x4f7425285f10b2210a418683070846027422580190f961e242d288330a0a0e0439d850f07ea10b4412842f0c624b9426c826905720acc02a826484d3164404e801904d21b8c24781110ae60d1c0bb855e8ae700640be855f842e53b2287c09d070220ac36f851705661ea21e1c3c304c63eea282c66528b60fd42db410584e604121a3c4a50896060c012848f068d062e252855f0daa1c3c0c5844b0d6e422434f418b894a157c36a809d08961adc387869f2aa6108c8bb95730b2610a418683070f8a26a491d83fb02de1f242828b371366062c01b850e8adb15b45d283d1178115b61ed83cf1745143eab985050daa1adc0cc8eb925ca1bfc287916c8abf1f142af8423003220cc3f587b724760fc4415455f894a10a418682fb060e108c04e844b003215b4893855f0e761b6c3e290330b0220cc33284bf0f921bd4a5b80550f52095c4588289052a3b02001c00f0006386c5f6455f8d6e00642af88330f6251222afc6b70e7e02742b69127084610a418682fb060e0fd405886650ae640cc2af85a307160e44857832321e5168e2d1905f064640e22d1c38d20820c8c83c455fa066157c81d832320d1157e81985a3071e157c19190e28b4740cc85b8323221516062bd8e211cea0e3c72e457b8af63874717457b87160e447314573813a14d430f96c48adb108c00c95cb106515ae2ff87ca8acf53649158383097d15962b28f4f071e3d0a2b2c38b07223d1a2b0c55f216e0e2c857455f87220e3c8554553854a1e7a2a5c52d1fd9151e82c9077071a419229fceb11e71030694180c10c5d14b629688a50ab615846c0452d9b221a3c2b38d7c8a4f00dcb3244358f621ed421a43cd8bd20f74a9c422ba25e4a642d842278f7a089c115843103560f3227dc229044a5624a6080e2862b0c5473080e289d71a244bc44e5919e4a5c4659237231e2cb49d68c3689c31a0ca8344cb89963342269c8cb11a6463c93997d903f5132e0078bbc89231c5c24844bb894a08a4a40448d891a03fc7614361894a004c1b044a7973a280c58140e789c60314394874501ce3d5a170c2e106330c6407144a594b6003c4e7449f9f5e3eb41c58f8e85fb0bf49aa431b863654ac07144958c725f6a1dbc5e10c6a19b449988d5124e48dc96783b688f30f845fc4445a2be50bc076874908f25a620f4c445119e23ac70a87510e961c9c48c81e888df1f3c1eb88b3064a39b201ac1d51a322f0c8a492d3064600d2071c0e317650ede0cb87ab07ae4974b0683b688d332844934465997a5512100c20d03d60804647445d850a149a229c6510e71112e52b800f139511062af8bd4887f08a4a53443d883a14b483d412b8ca2201439e8475025510ae5f6800f1721109e0ab8ade8827008c00b4411871e3e5a1d3c1a30bfe1ed445083cb23360e9c933440b887a3982202c9c51cc10fbe2c8864f25ca17343b043d982de118a1eac5e90bce2bfa1dcd6252c862e9a03bc0dd0c9e01da1dac64f02550e963778efd09f6596c23b43a1839a4fdc955437b8f1226a2082c1050a2d0dce232856a86d31cd418e41f9839a5872003c1f9000e15d42a543538302155a167c2cf0cb62bba19fc6270c4252dc65242cf8d6635cc2b28d8085930acc1bd940e84e345dc8fb802508220df42094083810645620f4c45b0aca129a084c5fb021107966d795cb2ad24ba20ddc92703232fa492c8b9c831b09645c94165a7b627620a9c6e7116e4aca082ce3302a5007e00f80130016006c07941038f6a09c2079c40d2a1503c6189831d05921cfa074c5e9032637f203bc465250215ac2bd878900ed02f600a8b3e811702741b9405f80ce07a202cc45d2581008e1b481df00be044c078819f0046199c334800f0116016470c87b1239e0e949428783239a1b743708e051aa1022e1b4805f0226008c0788669001e016441691cf074a06343d89285033e386404e81751d0246e4a1285ff22fa1b541d087ca80b301642c0406d8676123497f405f80b2008c078800f00be0d4c0ef806d2a9e0794416804502ee29740f58adc80db03c40118353001e0cd4bd78ad880bf0164007805f105a35aa02fc0f10bfe067c0118669001e017c19a8e190f625ebc8e783a5250a01b45768adb29ae2b0c04e81751d0246e473882c902f60e84a888ed90f9501b600783d90cd203c4011805f0bfe067c333863b106638643d897af239e0e949428aed15b62b4cb4280ed0e9247343368e2b0bba249c561859711f64d9ca128ad680bf17fc0cf800f147e2b34211820d081611044c0835119e2330c62883d104b2422a02cc05f00b2003c082810300da5b8c6a8406d81e25c542b380c301d224a202fc5ab011601b48978927246e178402f805906d203c4a4980f30c1e48b4040408b8cfa01641b481df01e2003c2718003225e249c91b81030fc6194c7d2805f285e1d240458dcf143d017e31d806d017a18f202cc1051c0a017c1b4805902ca19f2074c79301d105962c8881309aa112a02fc05f02ca003c2d5941f1aa105960078d4a80bf003c082805906d2040c32987e303be059427180030c760f6402f8a2d25d21d2425d87ab0101017e076805f09961ddc37841658cd25bf202fc63b001e325419f90d280b30414089800f00b219a42c3816514ae0da40ef81030fc6199c78786510c7619bc4948007102603c40cf800f0ec6)) (q (ReplayFast.packedGroup 6 0x112c0bd8d6b17a235443e7801102fe05d43048d5f08a2305c0e880810f6a4ce436b8085011e352c739890d12da06e4071865908720e9a0e8c1cd1ad61f3c32e955b1aa2084c3d5819b256625dc4be92171f9e07448c681b91ab613340fc80e30aee412c07685fb2fce056c24588c70c36157c44880b682f7003c5f4800710620254aad800f17b6190c3e7844b042617dc00c817f02ea18245f08451173a162c0bd82bd004a2f54257845b0bc639cc484890f121a48dc476896d25664b84ae480810f4616ec07193390dae034c32c80671792128432f84e71ea5073e3e7846f205d06ee06e80e2836b35ac0078be882fb4acc040412ba76e14c4865864f0155032616d82d905ae443c7a8830f20d5001e265810b000e19a4418882f012a00445e88be9025610dc5e88be90bfe068c49c8213253a073c96c8bdb17c203245ea412b97a22fa404a801909962f7cb6680810ec623743aa8aa921fe1b5c1ed87a8800f042c003882d004e40943d240b5a87e1e92013c7a5012a18e42658bd1016a2f840958081083e2f240ea849520621f4c3bb838d07b60fac5d688c5128e49cc0138bd482572f4431c87b103360f3ca508969088616bc2f3877711962f54967920325e61ea205ac7a529ae132a003c7a5021620cc0da80e30376001c5e88be907ee02d40958be108d244ba05acbd117d2132c0f98bc9049e02d2095c7930ca205f40858bd107ee132c22587e3083a09748ab8453010204ac39983cf0c5e111c9018766800f112c085800f0c7635aca308d250fc6107470d8d5f04ba05f40bb86510f26114c040881121065b643fd812b1aa21d2400394c8837706d407187a50e6206ec00781cd0c7635aca308d2503de357c2f09493240e2fec6a841ef883a1f8c12e87930102420c47087be837707cc5e881bb0d0906d63d2902517a2119c5f4410b803e042c0da8c1703b7008c3d241b58216007c0ed81ef036a2cf469241b5841e067c33488311ad6295c04a8d251662389c04087ab26ee25ec480801102ea182449280370e6219e46ad8205036a24bc6a841ef803e305a0edc10b003e305c4178669002e074c2fc883102fe05d46b58a57012a24942878d5f006e19743ec86470e62162c79e80e303b625dc77e92d3242e21740f783ed0ff2133405c80c305761c8c20d8d5083b7295c10785f926ee205c3d183670b85042e5e8801f801e10d45f48b9d003e0d6c398800f105e05fc5f2851517c1007e416835b0e6202540cf800f099611045d6882f0de60ec41e78081086236bc00f842321a20a74838401f833e10c42b187b123860e049e98eed17ca132c04a86651396473c21d801f03b6535c5f0401f81da077c3a48bdf02160d7400f8bdb07de3c52220c82d09960d6c3988095033e0d241ed83b1801e20bc3d88be50892234c93995052a8a44bc5ef8bd529be2f821adc19f001e3f2c10697af01022f2422084cb079e0d6c6ee87a90762320a220c9cb0c1110d6347800f13962e740cf812d15523774304824d0f52132c0408c9d03931eac00791f3273e2f242d48bde825b204c0898689106617fc04a80190f9e11043d48355025a3cec265412d801e044c0cf89cb102605d40e4862102f610d404c812d263a19e45ed8bdf0ab608142dd88ba886b067c33380532752080c9b984352d19110600780950f9e067c4e588132f9245340418bd501121a4c0ba812d0cf22f7c2208d0c8d27067c8a68089001e5f245ea80830032025433384cb101e382c5f0812f0e8e05dc040970b29ee12ec1e797d317b2422a344c113001e20c43448be48d1f204c0078b9d041e08345f288330d131cc465e8685801e44bcb8a954517c22f6cb718bd48d03051c45740db81b616da2b0c561207241041c6903a8cff207c04d467d8e360fd2252c7b50be60f2a100c4a504010cfe252833e86a712941a9443f894a10fa03bc4a500ed10f6252843c84e31294138406d894a01b20f5c4a503d5037e25280de8cf31294a8840f3894a03ca096c4a5025908c62528230890712942414557894a155a068c4a501a119be252874c8cb712943a04265894a099229ec4a50a79099e252826684471294111415f894a057a1b3c4a506cd19662528db28cab129439d40c7894a031a326c4a50efd191625291988c7b12948ad44c7894a131a317c4a525290e66252839889fb129427e462b894a53aa07dc4a501f5188625297028bdf12942f7461f894a539a309c4a526f1182625290148c0f1294bc44603894a5b02203c4a5080d11ce25284728bf7129476545f3894a44c22efc4a51241176e25293c08ba71294aa345d1894a47da2dbc4a5191d168e25291728b271294a294573894a494a2afc4a525a914d625292cc8a2f1294944450f894a4bf2282c4a522ed13662528952891f12948bc43f5894a1a7a012c4a500490f46345961a81af129406b4347904a1d7a183c183030e01147af42fb9012000a134cb1907a20f6c1ef8b4c831730440078b96820b59646b240b18f6250d2001c09d04d2061c2ff801927ba129404e8269030e26cc0c58429061a0bec18384230896006405883810f961ddc29a86bf2d8a5b7c74784bf09c6041441590451dda47dc01b82b91146145c0018ba9240e2eaa082c423013a006421682c9020a000c2b68ba9174a49045d540038032003c0018c5a84d30064906818b0032) (q (ReplayFast.packedGroup 6 0x19242f681130896013c0978b0307ba0f845de8bad0f360b740bc81810de649d49e6826119462f7c3a486792f05013e00781b51792044c5ce86f3178500763d2800f009e017c00e412b85aa04aa1a9c2d50d010d3616a91f886930b541e8433785aa102a071c5b901c50c7621f80e2862f0ee4071407780ee038a189c36901c50c3e21e80e2861b0b54202427184e2038a185d02101c5037e06f80e281e703cc071430585aa5882181c2d50f310c0616a84bc84770b5411d42ff85aa147217cc2d5276d045e08b80e285ef23c407142f38caa038a177d5bf01c50bb67bc80e285d70b5487442d98602038a166c2d505990b4651780e2858f0b5493c42c185aa130215ec2d51e6d097616a96f084b70b5468e425585aa1c2a03ac2d500e9010616a804084a30b549a9424f8c0e038a123c2d51ce1090616a82d0847f0b54964423d94be038a111c2d50a91084e2fd80e2841f0b54a91420585aa23fa101c2d518e507e616a91fe83df0b5443241e985aa22720ecc2d52349075e16a919283a70b543e341d1861a038a0e7c30301c5070e11f80e2837f091c07141b985aa09520dbc2ff01c5069e18580e283231074071417b85f2038a0a9c30501c5052617b80e2825b0bcc071412985d6038a087c2ef01c503c617680e281cf08f407140dd85aa094206cc31d01c5034e18b80e281a3090407140bf8626038a05dc2d50851024616a8420811f0d34071408581b2038a038c2c701c5017e0078035036a1f3c02f83e71f7e132c0388bc900ce02040e7808f1739019e033800f0c96044c8238b9d042a0644077931d2fce2154308810e80e300d43e78fbf099618fc00781132ee62c2c0408bad0bee1ed426e86f304c2498470a8bdf119a1d24a1787d5037d017e0da88dd086901663d2804f006a005c5e88069002201640da809517a2258c0854059836a02543e78bd10c82192c32e83e700b2017c69281d3125a4b2a02fc1130c9606d404a83e700b25f9c10a8bd10cba411c04087ab032e4acc2f2858b12ee25e43779297107a11dc65a81b708f6116402f8d4a80b317945e8858b0aaa15bc2bc8d5b1a961a4423e8c1700b202041b5807114424b2c0e1877710da17dc05f926680d320c43d2404f8f4a013c418809480cf003c316404f806a1e9400b81b5003201a40428067001e2e745ed804f07ce083c096404f809e0b5400789cd13921f3c08981b10bca3efc265808f17925dcc5858081175a1bcc93095e9119a1ddc3be8779242e48142c18bd50c2207a2047c00f0226411c04086f3205d019e3f88017036a2f440088c1700ce042c5b5406797a2354406185e5011e34948238081032e024442f8909196a113c1e280bb08ee352c3d4806727f102465e88d51018617940478d25208e37cc040408f8f9e162c32e81d32946252c434887311ca25c42748582810b01a401a87a5002e06d40428bd11aa2073492c8869165502160da87cf001e2f6c04284cb000e3efc1f340858032013c0da909101021ed400785f703e6044c33080850f520d245e18bc906da0d54077930307c20f9c0d183c90fea189c3148ded2dba1052027c7f1009d021600783c7001e07cc0da87cf2b7e06443bb88551212259c3f985a109ea13bcae040598cba1eac0cb928d1969013e08980e701c500d62d58be0802f1e94398808507ce005c0078be9106202543e7803509963efc5f086490c0239ec1b1973917be2f6c5ea8dc50102347c49b8bc8806b003c5f4873107ce00d40278059173a084473d922b17be1d8c04083d70eaa3ffa02cc831012a17dc00c819300b2023c0e78080811f003c5ed80950f9e112c9c68bdf011e242c071408f8f6a13741b681ad047a0d34adf80f10f16036406985fb0ba217cc2cb8149087e123a02cc7a907c2139497a404f801e2fa4418809506c62e740278dd52292259c3028058809f003c1b18b9d10620254027860500b2259c4b8918f025101663e7977301020db43da8193001e112c2fb8f7d0fee1c8c3bb83ab18460cdc1f0938d175a2f7c0d69205044606fa027c831012a1f3cbb98081001e0d8c5ce81930afa192c77c887d07c22eb49c6833d17be038c22284d52b7e037444d403587ce20c404a87cf001e2f2401a8bdb06c6016201ac3e7106202540078bc90f9e013c01a973900b3244c5ce4035906202543e7800f139a27242fb86610c2a186c3248be1006a2e741088e7b17be133c02c80810f6a06ac2ee820308f603b43aa975480b3133c2f2858b0c861f3c32e92b3243623f44bb877d0ef211fc24086ef242e270c2c181d703b21c9402c891a809f003c5ea8831012a1f3c01a8b9d1cf60b045ef4017810a0f9c3d28d6b17a2005c4918bd1009e02049518c17011e0d8c6a8408f97a24a8c60b8e7b1ab608443e781531b8a4acc3d48d4b12ee57842bf80910dde357c27f928a809f1f3c22586610f6a023c6af85910c920b743cd8df901a20d3cb9c8353096a305c0278d5a81a3023c6af81810f360b742c887b50f9e2f44225866106c615f460b81a7032634941b683ab112e4e341e480d104b6356a047cbd10bee05ec1088c17011e3544325857d0326191c3e7938d25560e846ad88770172135437784f882f71f3c5e8929d1aa2023c60b8e7b2456356c69281d30fa1023e5e887cf0cba07341d28877255502163d285f7003220c4109955b012a) (ReplayFast.packedGroup 6 0x43d2061c00d018602ea032c205041e08fc9d280fb0b9e3a0471480ba80930044412881d001a012438d8863041e07740664049813a0044412800d044a013c07580f9048616dc0b3870f00d201243b086d50dba1b7c032913f027e0ada0b3c2250022209404e80f9048616dc0068baf0296052688790b905b6434207cc00d0022209402780eb044a029c07c80c705c244fc11d826709c103e6008882d00d103ae11280390c2616dc2638151028a037436182e080cb184c0328024801b00440dd800d0252073c0db80eb037e2094112804f0c26031c16185b6809f03e402740eb8022003404781cf0376477416c852102ae050c4128206801b0044412800d0386028c011822501d62f7c2b881010b1d03ae112800d038616dc10680ef0022039c05180230a5203ac0338149218e3e04192908d26760c8485941498146008c00680e7044a070c2db820d002203bc29480eb00ce09cc0dd811309c604e40a081f11e963bac881908d019e1574097d5b70e2903ae0cc81bb03561ef42b193d9238645f417984d9063203e421183770049022e0d98be080cf03ac57e8bb907a62f02006c0ef03760044112806703be10bc17b808b025e14842b88199029204b4740800d01f606fc32d41498ae2066421782ed097e159c0a080fa825f07440a491b8811710bc3f481df044a011c8ee865b01160bb407e84ba80cf028c0118bd1012a08940518023084606ec09783190e360b4c0ee800b003607ac03387670d8904be0f9810b0e46028c112812f00462f22097c02300ce59ec04a406780ce0f52051c0a300321e9207dd2e9274a44fc2ec8383200e0662077c82d0021030e4048011104a01240cc8653013a0e04333809104a2077c061913f25d24e941c185cf097e036e1e082cc818708142b381332429028e008882d0022209405180f90186080c03480c7818e035e099813f05c1031e07e822501b616dca6c804705c2050c06b40c38022089406380470072030c3d2830b039e2182063c8250b6e030e10887a4801b06ec07c80fd00222094410881d044a199c8dc8deb22fa1b7400685b7004a184c0a085970bba2104290400d81fa08940068047037e035c0a092308147004441287ef0f4901de1128047007e035c361834d039d012626a857129b6004432987dd048a077402440698d860d32033c0770379017e34684d70bb5016619090ba809f03540ee9690807f00fc01c815c8093199c49f8225004a18f4023851e808b39242b3401d81de134c930401787be3172008c01d002e2f440228011003a2f440228d69036a008c9058c16808b00745e8804516d601a40118c8d182d01160038017803a2f440da804f182e005c03481cd008a0204b5194dd08322daa022d3131a4a01240338c8d16d5005e00e8bd1009e305c0e6804512fa463419a9443002d01160da801d1ad22f440278c17008a482c00b4045836a00746b487cf009e305c5e88113008a482c3d24045803a013c0da922d010219a402c879b1bf205fc16e8045042a1d1c9ad856f2ab2356a027c01d17a206d401187a5002e01640bf883116d635a40278d25208e02040cb805f1a9632d46f9885e80bf2f4422588311ad2013c69281df0f3637e422c8179008a1924063846b1aa2030c02f897711ea4eec37d85551ab6121433c8551068a0e648c1405fa08e05f2027c17f16d61e6c6fc859100925c84965923710da47cc94b808103561ed416e84b5045a352a00ec1b50896003c00e8731002e19a4027805f17921f640518b030bd203ec0b3844d0cda02044938933246e235440b812f1066003c581879524122eb49028bd50eaa5a3c18b941f17b504be2f48167089a02043da81ab0092003c4e689c917c2580c2f88be7025e194415f834e82cf17a4024800f0c6a18e431b8be117ce2f6c097808109d647ca097ca690f3617c42c881ab05ba0cfca5b847281f7003c0518b030fb22e741d1930d2d4a5e6431a86370aaa25f45f38be117b6205c0c096e30e9205e45ea855d17be03ecb3f40a3801e18245ce94610c6a079a02fc1b50146020400e8731009e005c007812f00be2c0c1eb84a7072a0edc5f0405f801e05fc5f0863500bd04be00e8335002d028e00e80170cd220cc00781b5003a005c02787b5208e2e741b6804908961e543f183ab0086019c58184a707c2188c0c98bad271a06b490182ef17be17445ea8433047e3c3c5f08185283e165c7598bda80cf1ed43ca836d0756010c27b85ff034605d42b58c2307924d3c18081670c520c3a027c01d002e19a441981b5003a005c02784cb001e49042218be107ee553c5ce804500ce2c0c05183cc80cf0074398844b049a05dc10684fd033e08049b9405f801e17848979471124e2e7491b81c8809f132c00783dd000e2c0a00ec1b5003a498400788cb11a648dc93986851e162f9a00ec00f036a1e944188be70f9e013c00e922101010076007801d0f4a06d400c85ed1062013c02f817f160608d45f3405f8f6a003c5f387cf0b22044c0038b031fe608540d586f304c2488c5ef85bf265a16345ea404f801e06d43d2801d10622f9c02f8081009e019c26583dd16062cc44a44067836a00743d28649001e20c45f3805f0102013c2f6811302fe019c823879b05ba08541a79275096219ea02fc00f2d9a0f5c5de817f1605013e00781b50f4a00744188be70f9e)))) (q (q (ReplayFast.packedGroup 6 0x3dcc7ca887f20a9005e0009061137604242b0805f20b6005c82f86cd035e06b482e870704421aac3748941123a450c3bd8919003e296200bc00120c2017c82d89bb035a417408485610e0e02e406986ab0712005c7b980c30a8e13cc396894d1286039422e8ec51b6240aa061c0190286048200bc1ad20ba0cac8158db11d8a0a6c0508115002e2ae4421884522522474061401783620f7400b808f15b104862a097c31e29017e00089bb035a41740b581090ac2028438380b901a615ec225815f2ebe04841f2905f02ce007c36a80b9035a35443d6852100221aec211923b00be0fd20b3c001137606b482e81090ac21c1c00c80a102be1e94baf83890aaa059c5e88dbb02f905ae27184f5038d057e83086ab112622548d6883f0e5a476c0e74121865e0cb47b989512055042600089bb035a4174830801901e240cc084905f02be416c0b381d7107e227c0b5811302423e540e88ec483af1c0c83086ab0e5a0b9c0e7c4e3038f13cc82b8dff0a8d05ae1a5827304fa0ca4815976b1ee5059e00f89ba82bf06b482e87030d5621e44a0891d0e561fc482a83f3084504264dd80f120660004084905b052e007c62e82b32786209482a41098002042200fc02707ba007c1f341098e3647a482a4001800202ac4dd8109035a24c41c5839102be430c078856102ce05ac7bf40c3aebe450c1f280c282d70e2c1c88ff1000a43aa0b3c391071606b4498815f218600640b38113022a05aa0b3c167011e1ea40d7c38907be05f600383e682cf059c1ed8ad882cf028401786af2ac2222442886570195057e01786af05125584444885102be05f428d8167001e32dc7bf417d803204840b5cff103a23ba20b3c6af051255844448851005e006428d800f019e3fc487584f31b6e43ba0afc6af051255844448851005e044c28d800f019e32dc7f884f31efe05048774001937604241c5839102a605ec81985610002057c1908f7f02663fc20afc5c706423dfa000c9bb021206b4498817b0ac2054c8198289007a1abc1c583910af6112c271800108461fc4329896b129a469c19082372ac63dfc8768ee900a6141c2e987ff0c6100064dd84e3035a24c40bd85610e0e054c81982890d5e0f9439682c5129a00048d389a082130e2c1c8857b1376042401e815f20660b9416b90f1215e0bf44828701080214220afc391071626ec084803d04aa3dfc2bd80bb01221f8c049893105be42bc40580a907fe12a436c804106a618c428190f321da3ba426890ee82130e2c1c880ab05d2024c87840cd819a0e441c58e64819b38c41c68e1e815715940e74093835a26ea044ce77071e388a041d18f124e21ec480941d0b5a4d92037c1ad013a112c00c81d700de17fc0418093100e108c1f883f907fa222c3da81a328620ddc1e590d7038e02242d28833004a0a8c14f86650156034a037c06f001e009c5ce406f80321ddc22588070f82108c41980930ede0fc4a1a806f15fa2f3c5e98b950bd2481c31c94e5032608bc5e689270c1e1e5c8c7859303ea03d40b3406f80321ddc225806f08122da46b3895d1aba40a43cb88770b26379c066406f8eee0f9c34b806e820f141418e84168127075c04e8093036e04b40e180070d8e0274225804f0032118c4078187103e5c3c0b587930b4a108c41985f10f121994822815f104a53dc1f3808112220f4c0be40938f8a027422580190126079c7b0881f0b221e242f887930f2e169421188330cca041c04782b9056639fc315970f02d6057ca7b4107813a112c0eb809303ce1e4c21180190f8a20cc33287c1009e1e5c3c4881f035a041c08481af2b96164c2c2854a835f17c42c8804f003206bc3c194f7056a4e8c25694df0a95057e332842d2b960f0c0af41098b4e16942f887890b22207c7b0844b2d12078432681092e8a06bc01b85f2820f17c404e8f610896054c01e91230566060cb87816b04c9024e02781d70f8a027422580190bfe020c049823d02063fb42c48587020e198c26a853101be14440b68631070220044194093af92024c0ce88371bbd041e0eb85ff0106013c3e281ad013a00641f4968905a2205429086150c2e186c2d284230b0e432c4198a3b0592041c07895a1082e127c4128a62838f18742e585cf038e45320f3c09d030d075e00c821703a7027400341cf9e460e347954031892e00c435381ce83a3071410d41cf89e2103a04dc09b2aa2467a031c06329ed072608f81191d41012608e8048837b3c1409388ee82070064b7d8027020610220dac0fb0366003c5f68f31189106ce5c88027174906b617d804e802f005c1f3419796ce2db45ac8f1716d1060680084111fd105f686690a5065a41f20bcc6632bad05de80f8ff907223e7a09ec281027a235a0bac6272d7a105a0b3cbcb004e2e62081cab10ad2307207dc01917e2009c62d40f98f124a02075c019020a009c3d28c1d0aba30a2066c019184e009c6ac4077ad8e0f22013c077002220b401340c783461ed41e585ff24ce040c4d98de081871fc421140a38032085a03bc35907ce013c2f4819307ba527a013c09d001e00640134067802220b405d4065905a108a027c09d0995012684a8f05022a3cfa006c011104a00340248065018603bc03480c7227e03e405189812372013c410881d0046019c0eb81d3070a470c0cc83110ae201da033d3d900ce) (q (ReplayFast.packedGroup 6 0x85c40f8f61156a04440f0402d8cca027402a89a9005a034c06391f11f75015663c809d0702013c00c879d00b608640c091272d7a06d40cc805504f1016e63c809d0896016c1fc96bd01a601941be8199042658540d091f080cb0274893405b8daa0274225804f2066509c07588b1005a041c0da80d302da078c12b855f23d9012604e804900865caa024c01102d2070c1508097036e069c096809d055a00cc22580650daa208441287c50f9220b437e842307f6012402d96bd01560df40cc81790a8214e405b80250342118a055d6bd0cca112c2c98383002a05c4a25405b85420ddc1e581a308c50126332844b003202ac02483791b5e03540ec81a30b263f8c10b8161021901260b885d90b9e02742258383009219bc72c819880931764225804900b600940668c630331033600c810304324042055c09d00ee5af42ee91cd274a01260ae804902e6009c56c4065812e07240324097813a010cb9580ef1bae108c0198169035a04b422580190f8a1f243e186fd01b21dd441985df012e186c0d78825082d025e04e80d9035a001c407970f0922061a044c0cd011100ce0a180330d761ae435b86bd0d0e1a0c00c87c90f861be437b818b001e07940f680970156071c62b824917d9025e0a186f90d7a1adc35c86bb00661f243e1818b03ca013c00c81650d061a1c35d81430df207b404e80191142025c21688331bc2553c4d941ed813a108cac8954f030e26cc136809683171a1c0c581e781de108a0c5c18b0366013c05587672065059610b8180815705941f883f903460f2c05685310155062e027809d00320634419954f030e062c12686f32065079604e8413031b07940324181830204ac7d3838b019a00020b2c09d02ca56420c5d59107260fe4056416587f247c40564143809e1ae435e809d0d0e449c01990330d061f243e186f90dee03ac0a181650f5102260448e5e82cb1604819827511620c2439787188287013c81980eb0b020274711826f11621ea412b80070cfd03ae2c0812b019a00042b6826f0716003c61290348067074c019409b836a006404d860b01d640941de40eb84b22f0204dc00f004e0632019c6bb013a061c0a180330d76026caa78422813703c4343809d0032064441984bf0df2079489340338d761ae435b86bd0d0e013c04e8019042e1bdc0c3881f006603ac0c0959123e20fe41f8809b2f3a0782075c09d030e1aec0758143aa9e02ea075c09d103e061cbce80eb0d76013c00c86f92a9e09a4419842d084503ae00c86b70d721aec37b809d009e1af410b81870066054c04d80f103c1026e0a197c30b1214ec2924033813a006402786b90d7a085c37b81870b22166435d86b702ca05dc07586630f921f0c37c954f013609a44198423017610b40c580331d7e0e4475740339f360e4414780332031062e81383911f45059600c82170d721af402781810032085c35d86b90d6e1af4027809d02de47c484e85210f9205dc7888ffd1fee3adc7b684f30f4a1264319818b02ca2dc20f0c1e11f863d9c1958fae83c33e6c1c88fd31ee20cac7de41d9889626a403b83f50b9e17320ebd7070e3907461f88e48839f0ca47c3412b87220e3409541c987e202c2048c0910635031624d80c480ab0154b0a41c798b6003c5d5407b805601ecab141bd844a08a418a41af8c2e221a0bdc28505363b020b5cc3f052609ec76a40c58d9e1bb424d8941128a236c42485c1018a1c5205ec0bd02cf1c6c387831482bf26440078986829f0a741aa412ba0a2387c00041218bbe0ad2084d4d90cf2168a07cc3050e1e2ec426a82bc81cb0a6c87e40e3a2c60c6a041c4cf0ab203d404181fb2b1e16f4b5540db810e131c2db40d98896180a06ad7d10949030e21785668183023c07140bdaa6a0c52001c003009d00b6114802c80fb01f424640ad815a034a05cd4c1017d02ae13981ec8153098c43540939e4e036202fd15d017a137a024c0490496017c0e48ea8809301240de405f80be4254125405fa12a23ca016c6d50cf9007e1b980f90bde193200bd52b026a0cda000c0010712005c00f802d00be02a40a28f9480bf017c1c4802d003e005c00089bb003215ec29f904301260fcc7ca825d097242a2049c9050126109202fc00100be007a049c1d91005017e0e28f94805b000400f802d02a23e52016c01f000226ec7ca801903a1007e0168001003e151c762801713760e2405d80910fc6017c3298093025622ac11f852280bf45440558123250500b6049802d00023e540a589bb002e02ec455880b002e26ec04880bb0fc615ec060402d8002007c2a38ec5002e41842bd89bb2066017c05c803d005a428c25480bb0122194c3f180c187e60ffc06d402d87760a54271851920ae1ac4016849908be238c4258ae91ee60b047ca40b98a7e410c12e815c80bf005c1c4805f01530be48a890cb1ec202a494083b50a6e428a02fc017000226ec17d9042803f0e244dd857b002e007c055805f0182017c00b91d9071226ec2bd8017003e000429f9043120a1404401800280bf0e244dd857b002e007c000805f2086005c4dd88090175017e0ab8f94803f112c00f814f029a0d8402f84a90776428a02fc14f01aa144428185130c7a428c0b686310802090200fc2f922a2432c7b0850d0769005e00b80ab000226ec0bd856102a640cc18f902b0642) (ReplayFast.packedGroup 6 0x74c0778001008a079c001c1ad013a000c8f8803c808b108c04e91dd025a069c0d6804f00320f9410b8187008a3ff47888fc30d6a3fda022d04904d100b607d81b300aa10aa013c0670066074c07780010032009c41987b1013a01bc7e687ca804f011402681d3009e09a403381b7006603bc000809d003215546eb835502aa20cc01395cb00b6010440f8ab4804f013c13487b5004e00b4020835f077e0eca026c03303a6028c00c80ef00ce01141aa883303a6013c13481b702a600cc000804c804f013c07d8063004e0f74584406398a22c6c62f979917d9013600c84232b96013413b805b8856071c0d98055804e323458d404daad236c40ad404580aa011403381b700020d54026815702aa3ffc7fd8f971d6e1b343c3405586aa01340ab8ff4809b03bc03380f102a600cc0e98001009a0064211821707ca3c447fd8fc31ff21a8c05084f3058901360d68019042e3ff2024c6a7018901160778019104a20ca020cecf052205ea01ec3f901a500ce07781d3006600643d2804f07ce3edc04a403397a200640ed40179042574a009c04d111a08e2004c09d0012090c073882d0026083c02a801703fe011200bc2250b6e01a406b401381ce089404e87b1085e077c1238e812372082c1cf871b0b9208c2004c09d0012023c0b380130452005c8238e810e420dd42ef4017aa86018a009c08f013a46e405f806302660112004c09d130220b403280130d2a1c6c38787592372005c18d8041001216d40a5879b08aa0612009c065105a004c225801700120124080804080130274004808726be0ad401e825b0635005e417882d089602748dc8981002e00cc0a580e2809302740098065105a016c0358151009101ae15a88250dbe16dc3b081570b1d016e37a825b0ec20c6c412814b0211004e032809d045207e4101820f0026002c2178e81211e016c1ba812080cb20b404e8167061a0bfc18282c70692101c5d882b300fe021c080805a80c7015404e87b1011e02f4031882d013a059caa997cf2aee1a2c1a3853d281d018e02a809d011e059c4c081bb09f602e418980130016016c159824f0ee61f94a98806d200d0156073882d04860274107800d00aa089414e805b05d6458c170405ba6be10c40d584d880ab039c107809d104a1e32022c0171bea07c40808045044a090c024c8250b6d011604e8041056204c405c4041813a023c09a84e1105a0d3418d4017844e20b421893d9035616dc211856329b2036c0598209020239245d883850486010400b808e80674f641b781ab08620dc43d891c30846086c31e80db00660034020808f041e055c09f80910416186c07c404182ce101a019c1ab0862036c1b8856327a6275c3f38517027e177c807402d809e00641ef83db032d000e027801902c900063e487c50092010402280011012202c3ff800307f60fe40c881710066175401681c11fbd00ce04e8306800705c404e837f03460c1a000c041008a05c400086fd0f921f1402480330032108c05d8003106603641fc83fb00aa018c2ea85cf089602b4032805b042601fc03082b080b7013c00c821900b501960278019037627fc10c810302ed018e02487c500021bf40208045084602ec0018019106601540e483f107f200cc027903d011e0864081817708e2078202ac1c907e20fe40b8809d0896013c00c819f035606a41c181d100aa054c047806b043615040c38fb5059e05da02ac0ad1d72084c06f85f4808b010400086fd0dea1f0c3e487c5009200cc04e844b003203bc21180bb1bae000c41983f907e2072402293a5239a17742ca96bd0b26470c7bd805529d202b2022c4230392000c37e844b008a185403189a900ee164c64b40638176108c0e4861502de0fc4027809d00320e0c0318065011e392410c810302f205da032c42307f2000c04e80ad072647c4327806480c7018c2ee4065809e006415881c5011a016e081858902ed01161fd86f5013a0114b5e97cb05e21772022c3f90dea112c4d481d90bbe0a942e685310159010600087c30f921f140248033008203bc02780890b021bf437a844b0032108c05d88330006036402d923b097e177c02282170432071404782b1192e164c8c340418f8a000437a87c90066027400c8065008218644059427084602ec419831d097d01963e28049003201140e08216808b0604027400183ce00040084041834a067c7b6402d813a14c41c980412a9d00063e187c50092013c332802d03924a14ae58dcb013622c40958001071640d2016c82d0f861f243e2804900660064412802d031a076c63c81df013a02ec36a805b02ea167425f8003009e15b4022806502a60d54bd7908f0116536409f913e8117077c04e844b0706066472c81010986196c236808a80cb155425f809d0896006406980650426037c035876d0a590196225801b06fa44fc1fa80552279011625f804501a605bc22580190426037c2e3806a80b70c741fc923a80ab04048be819901a604cc061404583be199404e80f1097e05d438c835500aa04fc080804480ab53840ab8bba805b20940198c790daa20b400180bb0f861f243e28049005a0154412809d07020d543ce805b24760df40cc94ad090a15d42258527030601f4012405b813a209441680bb08960194083861b02da001c7b6405581e20274332844b009e00644d48593018e))) (q (ReplayFast.packedGroup 6 0x9cc00983570252010a02ac5550b650126196909880670004837823726c208cc88a911d2af2385a00ac0010066435400a8001008f402c002910e8087426419690ba8067000419c8093002a0134000910f10fe402a00ac0011f0e0054014c32921a9005600080291f0e010c00a4029800200a477980151f0e00cc151805a8053000400a8f8720de004c023835722a209cc2718049005201d488e91150d521b3424d97a70b8101260008f870e92004c88c967f023a14ac56b800f154d011e0008043821e01a2015c01323b100a600082a500b500560008f8720de024c18d801500520004009954b00b500a60008093002600a41398354805300040149115223a1b3483786a91eae00ac779849b0ce500ae000809300263f74015403180260d52015c00100b500a6000906f223a3d5c017809f0126004c87e829100523bcc08a804b02be00c403c849300560fa48904031800241bc87e82911eae00bc10e8843108a20d444181632eb20e2441b8e168057000408a90fd005e027c0098de511122144805842723b247f2014c001002600ec259948300b5005600082291f0e3d5c3a480132232046429580151de600a488e8031222a00ec87e829106624264151805f156d00a600080151de63e1c483805a802b00047c391190a563d5c3a48015223a00a40008f871eae446408c8013222a14842a284f122ba2b8a014c6bb00023e1c7428e870662154c84c40158d521b34149849d0ce5004e00080471f0e01640358f57002641bc00a911d0d5200a402a8ef300ca055c88c849d2afa212c464802b1d26447a015c0010052005488e801320de011c7c380551de6012c089805900ca055c88c802b00d60c6c03783028053000400a911d002641bc02c829300fd0056000801320de00a47798015051e43f200ac001002a0164023806b002600a477986bb222a1a847ab906f005e3e1c036849909e25574abe40298002011c7c38059120e42640338001002a0d1c8874015800201ac009831b00b23a1474385532132005488f806f0ea50056000804706623e1a009c0011d0a3a1c00a86bd112e004c84c40158002021c024808900d63d5c02a8ef30052011c7c3804b008601dc112805902264474045801321320a7455a8e7d075203741298015075a44841c4839d21fa1a948738091222a023403c849300c61d3c2858482811b1dac04f8843108a211c429884d123e22fc07b80cb011a1e12048c0290096027c24d957d108621144238853109a236c45f80f701961184046cc4d07c5022e00080471f0e0154779807700d63d5c02c86c9222a126cabe884511b64a4c0364089800201640238f870a52012488f852b00d9021e000911f008e3e1c02d8001223e01640238f87236a01a2024c0010086016427087630026426414e86df04a60e74412826a80270164043800100d63d5c02a8ef30052011c7c3804b008601dc02c811301ba4bec0dc82ab22420e241ce90fd223a439c02486cf0d4a0ebc3b59115043e004c4478493123e4a6c8d84087811e021a02ac00100aa0162043c00100b2011c7c380a702521e4203bc00100b201dc03fc0551de501de000805900ee42ec8da9099050643f203bc00100ee44740238f8704e601fc195909880ff000435e8e851d0e1e7a03bc00101c901b642b911880d70004427805880b70cc484c40598002011c7c390d500b60004036806b2132435402c82e1278601be412910e80b300040238f8705ea0162036c00121aa41bc18a809303d201b488e828d201600040238f87022605140a68ef32232012c015406d800201ac84c8315012607a404281bb26764f0c0b3906f21aa06f40238f8702263a1474386d31de6012c1458065029a4464036973d222a1aec8d080e10a6a1e7ca6f8557110901b6000870480d700040238f87064a4352023c00100da000403281331eae011c09c852100de024c86a8001223244542788ef30932044c7428e871ade3544262800f067a0d0444b80cf025e4262023c00100ca04e4099806f05c2024c86a8e851d0e01dc023911f064e426444b910f03fe3bdca178485266617240354047800201dc03780650266024c364804705c202bc09c81bd040a1c6c6fa807f01fe121404382710daa1322043c82523d2121a03fc00100fd01de000806f00ca04cc049874f00ee447c03fd76d221d01de000806f00ca04cc170809323661eb4414874f21aa1d2419390991dee07fc0eb801080e320bc008406f8002216a036c141201501ae8d994050bae20e2034c32f2175019e198911e80cb000480540638002124c24d84752229016e194911e80ab0544805404f800209fc14c90992ed64472026c327213101163f8866b0e52003c5ed404183e6042a01ec001019242e201bc0411d9e00dc7648ec6806f0a4c1434033828e0d5a016c7a500462f42015c02b0945009e34586990e7e06f2012c387070601c40df8024803358543128e8c8007437424b90d8800300640e98033042e000c0e983d90002000c97d802d006601ba000c00301de00dc0778423000603bc05d802d01a2010c0e9809d030e5c3c00080270059000601980010be2208a01bc0bb0259009e2f880d9082d000e033802d004e00cc0e98001057200dc037804f013a000c0c0927120920622016c03d004e00cc0e980010032085c01683a922e900f603380270066) (q (ReplayFast.packedGroup 6 0x1e9403185e7118201940ea89bd0fa60ce4b3c83ed0e460b6c15d81bb00a9003600d80810f4a00a40088001001e2e7400680630bce008441695cb0ce202545e48927137a1f4c0ea88c1067259e401c804307da1c8c0a682bb00a9006e3d28029002200040078b9d001a018c2f3844b0336257c015857109aa4c5c3d4801b0396181430781d50cda2f2449387e9231e0cecb1f8be101da15342e285cb1d6602544b284cb2cfe00be3d887590eb615cc118401b8f4a004400d8b3480571e940088001001e2e7403185e717be01743388927231e23ec59a860d0a5d00a63d280630bce00440008c17016a2f42012c7a5002220b41cd8094801b00440008749004a305c006874901da03d4b408d5a804b1d2401087a500c6179c0088001001e2e743388927231e005407680f52d022f7a010c7a500c6179c00880010aaa0174b3f80ed001a003c5ce80150037463c4938017abba019200ac00f002258fc45a80812b962f22006c7a500c6179c008800117a2305cb77938b124e066c8c78081116a572c6924005a62e1ea2001c82f000300b4000800300ce20bc032800f00c601743d28bc917be179c31c95030fa6249c49488c111f6485c3fc8723000a0104009843113ae002e0358cf6800b11f400787490a5e4fec3068bdb27de0fb40dd800d00650006417806500c6000419c87a50bce1b12000c06702021ec4001882f00ca1fc4002922f13ae00040058013020217fc0cf8981041a187c1a88455248605640f7807d0425004e17187a480170404a7785510a9e17142ec85cb0e3e12ac0094005800a002c412802e8017000c00780650fe2019c2b88001002a1d94005801b03ba07ac01087670012060a00ac5710eb22094000802522c6005400b8048804b016402a8017810a05342db40158d861cfa002c0030aaa019c08080050a9e1c7c00a400580ce003c03285550fe2001401080170ecd00864128030802f00242258017104a00f401840178eb2040400b8085104a163a00bc02b00aa0344006873e800b019c08087b1000608a438f87650a9a002c2e285d90b96005a001c0670f6220bc03287f1001e018c217805100965ebca1a871b004a44fc9d2818f0bb200142aa805d18c6163c8038203010a2c0c010803f02ba0134315803b0e7e1adc3b38002804317ac19c808f0f5201cc1f0931e800b10bc01294e100d21ec4a1a805300a2019c032800f000a4cec01b908f02ae39248be84e1032a1b5400480290f52008402d4037885e1fa402387f1085e1ec4a1a80510e36014c724917d09c2218c0f48195060a002c00480dd0099001621793a50bb253843f487f1200e00dc0239163008a0012023d3a5035244fc02b803101821d9a01bc157005d00960348067105e040402e842f0f6250d4028810122fa1b540298e4903e203f4027804b0fd201aca6c8047004a00243d48037027604f2035c141005d01a621787b1286a014403381ab25d2040426d917c80cf1cc441787a508ca018a032c82d0129005e3328825002e05e42c74063915a352a02fc5e50c7e045a019c2bb00650176082800f17aa2f7c2ae87a4804f003c5ef40018002009a02dc00102d50166000814880af0004079405580020b82029c0011d01014600091b8809f0004123404d8002024a025c0010819012600080b8808f000491840438002446a01cc001201900ce000831a80630004868402f80024432015c001017d00a60009116802b00043884013800212da002c029000a0054009882f15b2003c556883115565ab44bf88d5127900a6000802920150016000900b000a00a6009821b00820862002c0550002001486a9119024a3d5c08f8f87024e3bcc80586cb221d00160008005008e3e1a002c001005600147ab80292132004c02881151de600bc1548354805f000400a911f1eae004c837831b005e014c1aa82af223a43f4019888123c6097c88783ad075e439c20191c6800b00040328015223e1b6485d80292132443c002832b1f0d00a60008015223e004c6d88ef3005600a40a780311f0e04547ab900b0002005488f8db11de6004c0a780311f0e012c837954b223a1aa41aa82730072086c0d8807b0926126c4338588807315542cd403180021b7c684859f063500a60008015223e36c477986df00263a147439119024604747ab8f8720161e3c786805d12a207c40fe81f3035600a498c86770cea005cb5440298026042c10d4015800200c486a804d000200e4779803121aa005408d8f8700ca004c024910e802b00a40098043000200c486a8015009e0a84026404f800200c486a910f00ca00e400982b7039e0126000887f10e20b82021cab3001e2a8a01cc0010062435401c8323217500e600080390086426201cc001002a00e401890d500263a14743829f00ae0d94a3a85fd06523e1c25d819d2125010e0008331221e12247c34031802a00c401581288063000400a90bb00620a740244029800200a400a804f008604a485d40438002010a027c27300260d5a021c043065e3e1a014c001008600a47c34043800209cc0218ef300a6013c86a405384e600c2021c01500861d2400980a504e6014c01c809908ae50bca674043800209cc00a80131d0a3a1c02c8001002a010c000801304e600e4ab28053013217f47428e8721aa0b8425d819d2126426413e90fc80b3253c054958a8087) (ReplayFast.packedGroup 5 0xe21e9400281f302160f9c2f480010022000c1a186c500c9001600180ef00e21e940068095003a0002001cbd100e2000c03881db00e200041f3800d01d21e92001c0070006042c008882d0f4a35a431c8bd102fe073401a8f01225d000e08580110f4a003c4168007000202540bf8035225e249c8c78003054e2f22001d12d026d00063988011105a0044417800502160f9c00680950f4a5a5c49388fb00021efc00880130862000c07681010012133c2ac85330e92002a001c005001a06ac008843102160f9c04a87a52d2e249c3d88023000600043df864325d2006410589d7179200240e587490fa60cca009c00502160f9c006802d012a0b2c3d24005802e004c1f38011105e1e940028bd1039a0054896808129ba007a00ac00517a2004441787a500260f9c00b80010f7e02543218d2502fe00d42c5912f0bc2249c494967b0cbe3bf427694a2800b004c1f38017003e003c008882f0f4a025400087bf225e24cc46a82a717920084008801307ce17fc00a8017089644b40588081005e001200ac01700260f9c00087bf00222094417801b0f4a05fc01a912f124e463c00a80ed01060024ad3941f00c50086041800880370f9c00d801f82fe00d200dcbd1002220bc3d281cd0bc25374040842d004a349200bc17d002700043df80950c86004c0078193012a004441787a529ca249c8c792651792005c0fb81cb0a860b2a00bc011105e1e941e684ca80272f4400892ab231e249c41780170bd21e92006c397182d0006008882f000100260138d5a800300245e8802d182e00043d284e3089600349cc8e1b11a100365e8802d182e1e9464683e6801300043d28011001e00340048bc9105a02543e9810b07ce004c2f49697045e24cc3bb88d5241248143d440098f4a003c0068b9d00225ebc1f385e903be1fa421780010cca112c416801f002e459404a8be1125224cc37788d51c9a132c2a18009000a0202006c00f00020044332844b001a2f2400d801f0069006e007800d17921e94000912f124e24ac8c7929700360204008844b0042132c00385b107cd008621692330a864d3403086448037003c0cd963f01da457c015400d801e006c0068be080370004225939907ce3bd44e884ca801b1e940078001225e249c8c788b501da457cafb4001803602043d28029002200040078b9d00c6179c0068017124e24a48c780210dde2f24416809500622f8401983e7225a001a019c193045611e426587a90446017a018c00f08960044534841f06f60f9c2c9819300575acc5ef40178f4a005c008402180220004014800f173a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39263 : (runProg 6 (evenMask 217) (s39263,get4 s39263 0) p39263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h64 h74 h78 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3191,(R (R Z7360 u16 16) u92 92),(R u1 Z4 1)⟩,⟨Z764,(R (R Z4298 u56 56) u120 120),Z764,Z764⟩,⟨Z1501,(R Z5248 u96 96),Z1501,Z1501⟩,⟨(R u45 Z2299 45),(R Z6242 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3488,(R Z7504 u31 31),Z174⟩,⟨Z996,(R (R Z4696 u56 56) u120 120),Z996,Z996⟩,⟨(R u43 Z1802 43),Z5442,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2505 49),(R Z6584 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z335,Z3684,(R (R Z7739 u30 30) u92 92),Z335⟩,⟨Z1133,(R Z4915 u78 78),Z1133,Z1133⟩,⟨Z1972,(R Z5667 u96 96),Z1972,Z1972⟩,⟨Z2681,Z6872,Z2681,Z2681⟩⟩,⟨⟨(R u74 Z505 74),Z3906,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1302,Z5042,Z1302,Z1302⟩,⟨(R Z2096 u120 120),(R (R Z5828 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2965,(R (R Z7129 u31 31) u92 92),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3242 128),(R Z7388 u16 16),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4484,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5288 u56 56) u120 120),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2320 109),(R Z6310 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3553,Z7561,(R u1 Z200 1)⟩,⟨Z1019,(R Z4751 u78 78),Z1019,Z1019⟩,⟨Z1859,(R (R Z5484 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2522,Z6719,Z2522,Z2522⟩⟩,⟨⟨Z365,Z3739,(R Z7792 u30 30),Z365⟩,⟨(R u23 Z1151 23),Z4946,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1992,(R Z5709 u96 96),Z1992,Z1992⟩,⟨Z2731,Z6934,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z4048,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u74 Z1343 74),(R Z5075 u78 78),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2180 u10 10),(R (R Z5864 u56 56) u120 120),(R Z2180 u10 10),(R Z2180 u10 10)⟩,⟨Z2997,(R Z7302 u16 16),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,Z7421,(R u65 Z68 65)⟩,⟨Z922,Z4530,Z922,Z922⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z5346,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2336 45),(R Z6416 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z261,Z3589,Z7639,Z261⟩,⟨(R u23 Z1056 23),(R (R Z4809 u56 56) u120 120),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1884,Z5597,Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z6779,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z388,Z3794,Z388,Z388⟩,⟨(R u23 Z1206 23),Z4980,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2032,Z5746,Z2032,Z2032⟩,⟨(R Z2782 u120 120),Z6978,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4156 u78 78),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1404,(R (R Z5128 u78 78) u96 96),Z1404,Z1404⟩,⟨(R u43 Z2225 43),Z6008,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7321 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,Z7442,(R u65 Z128 65)⟩,⟨Z970,(R (R Z4608 u56 56) u120 120),Z970,Z970⟩,⟨Z1755,(R Z5381 u96 96),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6516,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3639,(R (R Z7688 u30 30) u92 92),(R Z294 u78 78)⟩,⟨Z1105,(R (R Z4872 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z6823,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,⟨Z1267,Z5011,Z1267,Z1267⟩,⟨Z2058,(R Z5777 u96 96),Z2058,Z2058⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7054 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4224,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1430,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6092,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3139 109),(R Z7338 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3199 128),(R (R Z7365 u16 16) u30 30),(R u65 Z19 65)⟩,⟨Z775,Z4366,Z775,Z775⟩,⟨Z1506,(R Z5258 u96 96),Z1506,Z1506⟩,⟨(R u45 Z2308 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z181,Z3495,(R Z7512 u92 92),Z181⟩,⟨Z1000,(R (R Z4714 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R (R Z5450 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z6592 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z348,Z3707,(R Z7750 u92 92),Z348⟩,⟨Z1137,Z4921,Z1137,Z1137⟩,⟨Z1979,(R (R Z5676 u56 56) u120 120),Z1979,Z1979⟩,⟨(R u49 Z2693 49),(R Z6917 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u74 Z509 74),(R Z3980 u78 78),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1307,Z5049,Z1307,Z1307⟩,⟨(R Z2101 u120 120),(R (R Z5834 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z2975 124),(R Z7142 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3255,Z7399,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z5294 u56 56) u120 120),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),Z6332,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,Z7574,(R u65 Z226 65)⟩,⟨Z1027,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨Z1866,Z5498,Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6736,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3759,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1158 23),Z4951,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1996,(R Z5716 u96 96),Z1996,Z1996⟩,⟨Z2754,Z6942,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z556 107),Z4104,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u74 Z1353 74),(R Z5082 u78 78),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2202,Z5954,Z2202,Z2202⟩,⟨(R u43 Z3016 43),(R Z7307 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7428,Z88⟩,⟨Z927,(R (R Z4539 u56 56) u120 120),Z927,Z927⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5353 u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z6452,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3613,(R Z7646 u92 92),Z267⟩,⟨Z1077,(R Z4839 u96 96),Z1077,Z1077⟩,⟨Z1888,Z5603,Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z6784 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,Z3810,Z392,Z392⟩,⟨Z1218,(R (R Z4987 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2041,(R Z5755 u96 96),Z2041,Z2041⟩,⟨Z2787,(R (R Z6992 u30 30) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4173 u56 56) u78 78) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1410 u92 92),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6040 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7325 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨Z146,Z3451,(R Z7450 u92 92),Z146⟩,⟨(R Z983 u87 87),(R (R Z4660 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1770,(R (R Z5404 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2435,(R (R Z6536 u30 30) u92 92),Z2435,Z2435⟩⟩,⟨⟨(R Z298 u78 78),Z3653,(R Z7703 u30 30),(R Z298 u78 78)⟩,⟨Z1114,Z4881,Z1114,Z1114⟩,⟨Z1949,Z5645,Z1949,Z1949⟩,⟨(R (R Z2650 u56 56) u60 60),Z6837,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z429 u10 10),Z3874,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1278,(R Z5016 u96 96),Z1278,Z1278⟩,⟨Z2067,(R (R (R Z5784 u56 56) u96 96) u120 120),Z2067,Z2067⟩,⟨Z2893,(R (R Z7059 u16 16) u30 30),Z2893,Z2893⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R (R Z4238 u56 56) u120 120),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R (R Z1488 u30 30) u31 31),(R (R (R Z5189 u56 56) u78 78) u120 120),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u43 Z2249 43),Z6116,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3147 109),(R (R Z7343 u16 16) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,(R (R Z7371 u16 16) u31 31),(R u65 Z23 65)⟩,⟨Z812,Z4426,Z812,Z812⟩,⟨Z1515,(R Z5269 u96 96),Z1515,Z1515⟩,⟨(R u45 Z2312 45),(R Z6281 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z186,Z3517,(R Z7526 u92 92),Z186⟩,⟨Z1004,(R (R Z4718 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1833,Z5459,Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R Z6620 u31 31),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3713,(R (R Z7773 u30 30) u31 31),(R Z352 u87 87)⟩,⟨Z1141,Z4932,Z1141,Z1141⟩,⟨Z1984,(R (R Z5689 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2712 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4011 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1322,(R Z5057 u78 78),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5843 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2983 124),(R Z7294 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u124 Z3302 124) 128),Z7405,(R u1 Z42 1)⟩,⟨Z895,(R (R Z4498 u56 56) u120 120),Z895,Z895⟩,⟨Z1617,Z5306,Z1617,Z1617⟩,⟨(R u109 Z2328 109),Z6344,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3574,(R (R Z7588 u30 30) u92 92),(R u65 Z233 65)⟩,⟨(R Z1036 u92 92),(R (R Z4780 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1875,Z5587,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R Z6765 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨(R u23 Z1167 23),Z4957,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2018,(R (R Z5728 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2768,Z6960,Z2768,Z2768⟩⟩,⟨⟨Z565,(R (R Z4108 u56 56) u120 120),Z565,Z565⟩,⟨(R Z1381 u31 31),(R Z5094 u78 78),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2214 43),Z5976,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7311 u16 16) u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z7434 u92 92),(R u1 Z100 1)⟩,⟨Z932,(R Z4560 u96 96),Z932,Z932⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5363 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6460 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z273,Z3617,(R (R Z7652 u30 30) u31 31),Z273⟩,⟨Z1093,Z4858,Z1093,Z1093⟩,⟨(R u45 Z1904 45),(R (R (R Z5613 u56 56) u96 96) u120 120),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2588 49),Z6794,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z396,Z3818,Z396,Z396⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z4996,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2047,(R (R (R Z5764 u56 56) u96 96) u120 120),Z2047,Z2047⟩,⟨(R u23 Z2805 23),(R (R Z7001 u30 30) u31 31),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4184 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1415,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1415,Z1415⟩,⟨(R u107 Z2235 107),Z6056,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3113 45),(R Z7329 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z159,Z3456,(R Z7459 u30 30),Z159⟩,⟨(R Z988 u87 87),(R (R Z4679 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1775,(R (R Z5414 u56 56) u120 120),Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6556 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z309,Z3660,Z7728,Z309⟩,⟨Z1125,Z4897,Z1125,Z1125⟩,⟨Z1956,(R Z5653 u96 96),Z1956,Z1956⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6850 u30 30),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1284,Z5021,Z1284,Z1284⟩,⟨Z2079,(R (R Z5803 u56 56) u120 120),Z2079,Z2079⟩,⟨(R u113 Z2934 113),(R Z7066 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z4248,(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z1493,Z5203,Z1493,Z1493⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6136 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3158,(R Z7351 u16 16),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3236 u31 31) u64 64),(R Z7381 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4466,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1550,(R Z5275 u96 96),Z1550,Z1550⟩,⟨(R u109 Z2316 109),Z6300,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z190,Z3540,(R Z7535 u30 30),Z190⟩,⟨Z1008,Z4738,Z1008,Z1008⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,Z3721,(R Z7783 u30 30),Z357⟩,⟨Z1145,Z4940,Z1145,Z1145⟩,⟨Z1988,(R (R Z5698 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z6927 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4034 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u74 Z1339 74),(R Z5066 u78 78),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2155,Z5855,Z2155,Z2155⟩,⟨(R u124 Z2987 124),(R (R Z7298 u16 16) u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3322,Z7412,(R u65 Z64 65)⟩,⟨Z907,Z4510,Z907,Z907⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5323 u56 56) u120 120),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 Z2332 45),(R Z6368 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z247,Z3581,(R (R Z7597 u30 30) u31 31),Z247⟩,⟨(R Z1041 u92 92),Z4794,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1879,Z5591,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z384,Z3769,Z384,Z384⟩,⟨Z1201,Z4961,Z1201,Z1201⟩,⟨Z2025,(R (R Z5739 u56 56) u120 120),Z2025,Z2025⟩,⟨Z2778,Z6971,Z2778,Z2778⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z4126 u78 78),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1397,(R (R Z5117 u78 78) u96 96),Z1397,Z1397⟩,⟨(R u43 Z2221 43),(R Z5992 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3041 107),(R Z7316 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z7438,(R u65 Z118 65)⟩,⟨(R u23 Z941 23),(R (R (R Z4575 u56 56) u96 96) u120 120),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1731,(R Z5374 u96 96),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6480,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z285,Z3632,(R Z7660 u31 31),Z285⟩,⟨Z1098,(R (R (R Z4864 u56 56) u96 96) u120 120),Z1098,Z1098⟩,⟨(R u109 Z1925 109),Z5624,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z400,Z3843,Z400,Z400⟩,⟨Z1254,(R Z5002 u96 96),Z1254,Z1254⟩,⟨Z2051,(R Z5769 u96 96),Z2051,Z2051⟩,⟨Z2827,(R Z7006 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u45 Z638 45),Z4206,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1421,(R Z5166 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R Z6072 u31 31),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R (R Z7334 u16 16) u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z164,Z3463,Z7486,Z164⟩,⟨Z992,Z4692,Z992,Z992⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨(R u128 Z2481 128),(R (R Z6570 u30 30) u31 31),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z328,Z3677,(R (R Z7735 u30 30) u92 92),Z328⟩,⟨Z1129,(R Z4909 u78 78),Z1129,Z1129⟩,⟨Z1965,Z5662,Z1965,Z1965⟩,⟨(R u124 Z2669 124),Z6863,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u74 Z495 74),Z3883,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1293,(R (R Z5032 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2086,(R (R Z5812 u56 56) u120 120),Z2086,Z2086⟩,⟨Z2952,(R Z7109 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4270,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1497,Z5240,Z1497,Z1497⟩,⟨(R u107 Z2275 107),Z6160,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7356 u16 16) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3193,(R (R (R Z7362 u16 16) u30 30) u31 31),(R u1 Z5 1)⟩,⟨Z772,(R (R Z4300 u56 56) u120 120),Z772,Z772⟩,⟨Z1503,Z5252,Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z6244 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z175,Z3489,Z7506,Z175⟩,⟨Z997,Z4704,Z997,Z997⟩,⟨Z1807,Z5445,Z1807,Z1807⟩,⟨(R u113 Z2506 113),(R Z6585 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z341,Z3688,(R (R Z7742 u31 31) u92 92),Z341⟩,⟨Z1134,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1134,Z1134⟩,⟨Z1973,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6889,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z3950,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1304,(R (R Z5043 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2098 u120 120),Z5830,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2968 u60 60),(R Z7131 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3244 128),(R Z7390 u16 16),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4489,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5290,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2321 109),(R Z6312 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3557,Z7567,(R u1 Z206 1)⟩,⟨Z1021,(R Z4752 u78 78),Z1021,Z1021⟩,⟨Z1861,(R (R Z5490 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u49 Z2523 49),Z6725,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3741,Z366,Z366⟩,⟨(R u23 Z1152 23),Z4947,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1993,(R Z5711 u96 96),Z1993,Z1993⟩,⟨Z2734,Z6935,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),(R Z4052 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u74 Z1350 74),(R Z5076 u78 78),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2197 74),(R (R Z5865 u56 56) u120 120),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨Z2999,(R Z7303 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3351,Z7423,(R u74 (R u65 Z69 65) 74)⟩,⟨Z923,Z4532,Z923,Z923⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z5347,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6420 u31 31),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z262,Z3591,Z7641,Z262⟩,⟨(R u23 Z1057 23),(R Z4828 u96 96),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1885,(R Z5598 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z6781,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z389,Z3795,Z389,Z389⟩,⟨(R u23 Z1209 23),(R Z4981 u96 96),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2034,(R (R Z5748 u56 56) u120 120),Z2034,Z2034⟩,⟨(R Z2783 u120 120),(R Z6982 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4166 u78 78),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1407 u92 92),(R (R (R Z5134 u56 56) u78 78) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2227 107),Z6012,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7322 u16 16) u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R (R Z7444 u30 30) u92 92),(R u65 Z130 65)⟩,⟨Z971,Z4616,Z971,Z971⟩,⟨Z1756,(R (R Z5393 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6526,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3641,(R Z7694 u92 92),(R Z295 u78 78)⟩,⟨Z1107,Z4876,Z1107,Z1107⟩,⟨Z1943,(R (R Z5639 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2626,Z6824,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1270,(R Z5012 u96 96),Z1270,Z1270⟩,⟨Z2060,(R Z5778 u96 96),Z2060,Z2060⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7055 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4232,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1437 u60 60),(R Z5181 u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2244 43),Z6096,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3141 109),(R Z7339 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3200 128),(R (R Z7366 u16 16) u30 30),(R u65 Z20 65)⟩,⟨Z776,Z4421,Z776,Z776⟩,⟨Z1507,Z5259,Z1507,Z1507⟩,⟨(R u45 Z2309 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z182,Z3496,(R (R Z7522 u30 30) u92 92),Z182⟩,⟨Z1001,(R (R Z4715 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u107 Z1827 107),Z5452,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R Z6608 u31 31),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3708,(R Z7766 u92 92),(R Z349 u87 87)⟩,⟨Z1138,Z4922,Z1138,Z1138⟩,⟨Z1980,Z5682,Z1980,Z1980⟩,⟨(R u49 Z2694 49),(R Z6918 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z3984,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1309,Z5050,Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5838,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2976 124),(R Z7149 u31 31),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3263,Z7400,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1610,(R (R Z5299 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u109 Z2325 109),Z6336,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3569,(R Z7578 u92 92),(R u65 Z227 65)⟩,⟨Z1028,(R Z4766 u78 78),Z1028,Z1028⟩,⟨Z1869,(R (R Z5499 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2527 49),(R Z6739 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3760,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1160 23),Z4953,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2006,Z5719,Z2006,Z2006⟩,⟨(R Z2756 u56 56),Z6944,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4105 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1355 u92 92),(R Z5083 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2210 43),Z5956,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3018 43),(R Z7308 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7429,(R u1 Z89 1)⟩,⟨Z928,(R (R Z4540 u56 56) u120 120),Z928,Z928⟩,⟨Z1678,Z5358,Z1678,Z1678⟩,⟨(R u109 Z2357 109),(R Z6454 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z268,Z3614,(R Z7647 u92 92),Z268⟩,⟨(R Z1089 u87 87),(R (R Z4845 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1889,(R (R Z5604 u56 56) u120 120),Z1889,Z1889⟩,⟨Z2575,(R Z6785 u31 31),Z2575,Z2575⟩⟩,⟨⟨Z393,Z3811,Z393,Z393⟩,⟨(R Z1227 u56 56),Z4991,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2043,(R (R (R Z5757 u56 56) u96 96) u120 120),Z2043,Z2043⟩,⟨(R u23 Z2802 23),(R (R Z6993 u31 31) u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z618,(R (R (R Z4174 u56 56) u78 78) u120 120),Z618,Z618⟩,⟨(R Z1411 u92 92),(R (R Z5150 u78 78) u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),Z6044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7326 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z150,Z3452,(R (R Z7453 u30 30) u31 31),Z150⟩,⟨(R Z984 u87 87),Z4674,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1771,(R (R Z5408 u56 56) u120 120),Z1771,Z1771⟩,⟨(R Z2457 u16 16),(R (R Z6538 u31 31) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u78 78),Z3654,(R Z7710 u31 31),(R Z299 u78 78)⟩,⟨Z1122,(R (R Z4885 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1950,Z5646,Z1950,Z1950⟩,⟨(R Z2651 u56 56),(R (R Z6840 u31 31) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3875,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1279,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1279,Z1279⟩,⟨(R Z2072 u56 56),(R (R (R Z5785 u56 56) u96 96) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u49 Z2902 49),(R Z7061 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R Z4239 u56 56) u120 120),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5197,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u43 Z2251 43),Z6120,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),(R (R Z7344 u16 16) u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R (R Z7373 u16 16) u31 31),(R u65 Z24 65)⟩,⟨Z821,(R Z4430 u96 96),Z821,Z821⟩,⟨Z1516,(R Z5271 u96 96),Z1516,Z1516⟩,⟨(R u109 Z2313 109),(R Z6282 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z187,Z3521,(R Z7528 u92 92),Z187⟩,⟨Z1005,(R (R Z4719 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1837,(R (R Z5460 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z6640,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z353,Z3715,(R (R Z7774 u30 30) u31 31),Z353⟩,⟨Z1142,(R (R Z4933 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1985,Z5693,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4012 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5061 u78 78),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5848 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2984 124),(R Z7295 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R (R Z3314 u96 96) u120 120) 128),Z7406,(R u1 Z45 1)⟩,⟨Z904,(R (R Z4499 u56 56) u120 120),Z904,Z904⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5308 u56 56) u120 120),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z237 65),Z3575,(R (R Z7589 u31 31) u92 92),(R u65 Z237 65)⟩,⟨(R Z1037 u92 92),(R Z4789 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1876,(R Z5588 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R Z6766 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z381,Z3764,Z381,Z381⟩,⟨(R (R u23 Z1169 23) u31 31),Z4958,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨Z2020,Z5731,Z2020,Z2020⟩,⟨Z2769,(R Z6961 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z573,Z4116,Z573,Z573⟩,⟨(R Z1382 u31 31),(R (R (R Z5098 u56 56) u78 78) u120 120),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2216 43),Z5980,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7312 u16 16) u31 31),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,(R Z7435 u30 30),(R u65 Z115 65)⟩,⟨Z933,(R Z4566 u96 96),Z933,Z933⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5367,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6462 u31 31),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z276,Z3618,(R Z7654 u30 30),Z276⟩,⟨(R Z1094 u87 87),(R Z4859 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1913,(R Z5615 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2591 49),(R Z6796 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z397,Z3823,Z397,Z397⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z4998 u56 56) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2048,(R Z5766 u96 96),Z2048,Z2048⟩,⟨(R u23 Z2806 23),(R Z7002 u30 30),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4188 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1416,(R (R Z5155 u78 78) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2236 107),(R Z6064 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3115 45),(R Z7330 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z161,Z3458,(R Z7463 u31 31),Z161⟩,⟨Z989,(R (R Z4680 u56 56) u120 120),Z989,Z989⟩,⟨Z1779,Z5431,Z1779,Z1779⟩,⟨(R u128 Z2475 128),(R Z6560 u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u23 Z310 23),Z3665,Z7730,(R u23 Z310 23)⟩,⟨Z1126,(R (R Z4899 u56 56) u120 120),Z1126,Z1126⟩,⟨Z1959,Z5654,Z1959,Z1959⟩,⟨(R u124 Z2662 124),(R Z6852 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1286,Z5023,Z1286,Z1286⟩,⟨Z2080,(R (R Z5807 u56 56) u120 120),Z2080,Z2080⟩,⟨(R u113 Z2937 113),Z7071,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨Z1494,(R (R Z5204 u56 56) u120 120),Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R Z6140 u31 31),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3179 u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3237 u31 31),(R Z7383 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4468,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1552,(R Z5276 u96 96),Z1552,Z1552⟩,⟨(R u109 Z2317 109),Z6304,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z191,Z3543,(R Z7536 u30 30),Z191⟩,⟨Z1009,Z4743,Z1009,Z1009⟩,⟨Z1853,(R (R Z5477 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6696,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3733,(R Z7784 u30 30),Z359⟩,⟨Z1146,(R Z4942 u96 96),Z1146,Z1146⟩,⟨Z1989,Z5701,Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4035 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1340,(R Z5068 u78 78),Z1340,Z1340⟩,⟨Z2176,Z5856,Z2176,Z2176⟩,⟨(R u124 Z2988 124),(R (R Z7299 u16 16) u31 31),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R Z7413 u92 92),(R u65 Z65 65)⟩,⟨Z908,Z4512,Z908,Z908⟩,⟨(R (R Z1623 u87 87) u96 96),Z5340,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 Z2333 45),(R Z6372 u31 31),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z249,Z3582,(R Z7601 u30 30),Z249⟩,⟨Z1042,(R (R Z4795 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1880,Z5593,Z1880,Z1880⟩,⟨(R u113 Z2551 113),(R Z6773 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z385,Z3773,Z385,Z385⟩,⟨(R u23 Z1202 23),(R (R Z4962 u56 56) u120 120),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2026,Z5742,Z2026,Z2026⟩,⟨Z2779,(R Z6972 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z589 u10 10),(R Z4140 u78 78),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1398,(R Z5122 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2222 43),(R Z5996 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),(R Z7317 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,Z7439,(R u65 Z125 65)⟩,⟨(R u23 Z953 23),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1742,(R Z5377 u96 96),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6484,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z286,Z3633,(R Z7661 u31 31),Z286⟩,⟨Z1099,(R Z4866 u96 96),Z1099,Z1099⟩,⟨(R u109 Z1930 109),Z5631,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z401,Z3845,Z401,Z401⟩,⟨Z1255,Z5006,Z1255,Z1255⟩,⟨Z2053,(R (R (R Z5770 u56 56) u96 96) u120 120),Z2053,Z2053⟩,⟨Z2830,Z7023,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z657 109),Z4208,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1424,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1424,Z1424⟩,⟨(R u107 Z2240 107),Z6076,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3125 45),(R (R Z7335 u16 16) u31 31),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z165,Z3464,(R Z7492 u30 30),Z165⟩,⟨Z993,(R (R Z4693 u56 56) u120 120),Z993,Z993⟩,⟨Z1784,Z5437,Z1784,Z1784⟩,⟨Z2483,(R (R Z6572 u30 30) u31 31),Z2483,Z2483⟩⟩,⟨⟨Z330,Z3680,(R (R Z7736 u30 30) u92 92),Z330⟩,⟨Z1130,(R Z4910 u78 78),Z1130,Z1130⟩,⟨Z1967,(R Z5664 u96 96),Z1967,Z1967⟩,⟨Z2670,Z6869,Z2670,Z2670⟩⟩,⟨⟨(R u74 Z499 74),Z3884,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1296,Z5035,Z1296,Z1296⟩,⟨Z2088,(R (R Z5813 u56 56) u120 120),Z2088,Z2088⟩,⟨Z2953,(R Z7110 u31 31),Z2953,Z2953⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4276 u96 96),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1498,Z5241,Z1498,Z1498⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6234 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3183 u30 30),(R (R Z7357 u16 16) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3195 128),(R (R Z7363 u16 16) u30 30),(R u1 Z9 1)⟩,⟨Z773,Z4310,Z773,Z773⟩,⟨Z1504,Z5253,Z1504,Z1504⟩,⟨(R u45 Z2301 45),(R Z6248 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3491,Z7507,Z178⟩,⟨Z998,Z4708,Z998,Z998⟩,⟨(R u107 Z1815 107),Z5446,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z6586 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z344,Z3690,(R (R Z7744 u31 31) u92 92),Z344⟩,⟨Z1135,(R Z4919 u78 78),Z1135,Z1135⟩,⟨Z1975,(R Z5670 u96 96),Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z6895,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z3976,(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1305,Z5045,Z1305,Z1305⟩,⟨(R Z2099 u120 120),Z5831,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2970 u60 60),(R (R Z7137 u30 30) u31 31),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3246 128),(R Z7392 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4490,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5291,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2322 109),(R Z6316 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3561,(R Z7568 u92 92),(R u65 Z221 65)⟩,⟨Z1022,(R Z4759 u78 78),Z1022,Z1022⟩,⟨Z1862,Z5494,Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6727,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z369,Z3756,Z369,Z369⟩,⟨(R u23 Z1154 23),(R (R Z4948 u56 56) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1994,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1994,Z1994⟩,⟨Z2742,(R Z6936 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u107 Z551 107),Z4062,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1351,(R (R Z5078 u78 78) u96 96),Z1351,Z1351⟩,⟨(R u74 Z2200 74),(R (R Z5871 u56 56) u120 120),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u43 Z3011 43),(R Z7304 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3352,(R Z7424 u92 92),(R u74 (R u65 Z70 65) 74)⟩,⟨Z924,Z4536,Z924,Z924⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z5348 u56 56) u120 120),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u45 Z2338 45),Z6440,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3595,(R (R Z7643 u30 30) u92 92),Z263⟩,⟨Z1067,(R (R Z4834 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1886,Z5601,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z6782,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z390,Z3799,Z390,Z390⟩,⟨Z1212,Z4985,Z1212,Z1212⟩,⟨Z2035,(R (R Z5749 u56 56) u120 120),Z2035,Z2035⟩,⟨(R Z2784 u120 120),Z6988,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4168 u78 78),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1408 u92 92),(R Z5137 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),Z6016,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7323 u16 16) u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3437,(R Z7447 u92 92),Z139⟩,⟨Z972,Z4632,Z972,Z972⟩,⟨Z1768,(R (R Z5399 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6528,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z296,Z3649,(R (R Z7697 u30 30) u31 31),Z296⟩,⟨Z1108,Z4878,Z1108,Z1108⟩,⟨Z1946,Z5641,Z1946,Z1946⟩,⟨Z2628,(R Z6830 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z420 1),Z3868,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1275,(R Z5013 u96 96),Z1275,Z1275⟩,⟨Z2062,(R (R (R Z5779 u56 56) u96 96) u120 120),Z2062,Z2062⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7056 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4236,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z6108 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),(R Z7340 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R (R Z7367 u16 16) u30 30),(R u65 Z21 65)⟩,⟨Z808,Z4422,Z808,Z808⟩,⟨Z1513,(R (R Z5264 u56 56) u120 120),Z1513,Z1513⟩,⟨(R u45 Z2310 45),(R (R Z6264 u16 16) u31 31),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z184,Z3498,(R (R Z7523 u31 31) u92 92),Z184⟩,⟨Z1002,(R (R Z4716 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u107 Z1828 107),Z5453,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R Z6612 u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3710,(R (R Z7770 u30 30) u31 31),(R Z350 u87 87)⟩,⟨Z1139,Z4926,Z1139,Z1139⟩,⟨Z1982,(R (R Z5683 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u49 Z2700 49),(R Z6919 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z4000,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨Z1311,(R (R Z5052 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5839 u56 56) u120 120),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2978,Z7160,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u124 Z3291 124) 128),(R Z7401 u92 92),(R u1 Z39 1)⟩,⟨Z883,Z4496,Z883,Z883⟩,⟨Z1611,Z5302,Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3570,Z7584,(R u65 Z231 65)⟩,⟨Z1031,(R Z4767 u78 78),Z1031,Z1031⟩,⟨Z1870,(R (R Z5504 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2528 49),Z6742,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3761,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1161 23),Z4954,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2012,(R (R Z5721 u56 56) u120 120),Z2012,Z2012⟩,⟨(R Z2757 u56 56),Z6956,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4106 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z5966 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3019 43),(R Z7309 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,Z7430,(R u1 Z91 1)⟩,⟨Z930,Z4550,Z930,Z930⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5359 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6456 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z270,Z3615,(R Z7649 u92 92),Z270⟩,⟨(R Z1090 u87 87),(R Z4849 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1890,Z5607,Z1890,Z1890⟩,⟨(R u49 Z2576 49),Z6787,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z394,Z3813,Z394,Z394⟩,⟨Z1239,(R Z4992 u96 96),Z1239,Z1239⟩,⟨Z2044,(R Z5760 u96 96),Z2044,Z2044⟩,⟨(R u23 Z2803 23),(R Z6997 u92 92),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1412,(R (R Z5151 u78 78) u96 96),Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z6048,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R Z7327 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z152,Z3454,(R Z7455 u30 30),Z152⟩,⟨(R Z985 u87 87),Z4676,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1772,Z5411,Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6540 u31 31) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3656,Z7716,Z300⟩,⟨Z1123,(R (R Z4890 u56 56) u120 120),Z1123,Z1123⟩,⟨Z1953,(R (R Z5648 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2652 u60 60),(R Z6842 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3876,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1281,(R Z5019 u96 96),Z1281,Z1281⟩,⟨Z2076,(R Z5788 u96 96),Z2076,Z2076⟩,⟨(R u49 Z2911 49),(R Z7062 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4240 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z5198 u96 96),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u107 Z2269 107),Z6122,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3151 109),(R Z7347 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3234 u31 31) u64 64),(R Z7377 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4450,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1517,(R Z5272 u96 96),Z1517,Z1517⟩,⟨(R u109 Z2314 109),(R Z6284 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z188,Z3525,(R Z7529 u92 92),Z188⟩,⟨Z1006,(R (R Z4720 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1841,(R (R (R Z5469 u56 56) u96 96) u120 120),Z1841,Z1841⟩,⟨(R u113 Z2515 113),Z6648,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3716,(R Z7778 u30 30),Z354⟩,⟨Z1143,Z4936,Z1143,Z1143⟩,⟨Z1986,(R (R Z5694 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z6925 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4032,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1333 u10 10) u30 30),(R (R Z5063 u78 78) u96 96),(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5849 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2985 124),(R Z7296 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,Z7409,(R u65 Z62 65)⟩,⟨Z905,(R (R Z4500 u56 56) u120 120),Z905,Z905⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5309 u56 56) u120 120),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 Z2330 45),Z6356,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,(R Z7591 u92 92),(R u65 Z239 65)⟩,⟨(R Z1039 u92 92),Z4791,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1877,Z5589,Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R Z6767 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z382,Z3765,Z382,Z382⟩,⟨(R (R u23 Z1172 23) u31 31),Z4959,(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨Z2021,(R (R Z5734 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2770,(R Z6962 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4120,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R Z1383 u31 31),(R Z5115 u78 78),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2217 43),Z5984,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7313 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R Z7436 u31 31),(R u65 Z116 65)⟩,⟨Z934,(R (R (R Z4573 u56 56) u96 96) u120 120),Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5369 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2381 u78 78),(R Z6464 u31 31),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z277,Z3619,(R Z7656 u30 30),Z277⟩,⟨Z1095,(R Z4860 u96 96),Z1095,Z1095⟩,⟨(R u109 Z1918 109),(R Z5616 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R Z6797 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z398,Z3830,Z398,Z398⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z5000,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2049,(R Z5767 u96 96),Z2049,Z2049⟩,⟨(R u23 Z2807 23),(R Z7003 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u45 Z634 45),Z4192,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1418,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1418,Z1418⟩,⟨(R u107 Z2237 107),(R Z6068 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),(R Z7332 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z162,Z3460,Z7474,Z162⟩,⟨Z990,Z4686,Z990,Z990⟩,⟨Z1780,Z5432,Z1780,Z1780⟩,⟨(R u128 Z2477 128),(R Z6562 u92 92),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u23 Z320 23),Z3672,(R (R (R Z7733 u30 30) u31 31) u92 92),(R u23 Z320 23)⟩,⟨Z1127,(R (R Z4900 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1962,Z5655,Z1962,Z1962⟩,⟨(R u124 Z2663 124),(R Z6857 u31 31),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u74 Z488 74),Z3881,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1287,(R (R Z5025 u56 56) u120 120),Z1287,Z1287⟩,⟨Z2082,Z5809,Z2082,Z2082⟩,⟨Z2942,(R Z7086 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1495,(R (R Z5218 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u107 Z2273 107),Z6148,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7354 u16 16) u31 31) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3239 128),(R Z7385 u16 16),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1554,(R (R Z5281 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u109 Z2318 109),Z6306,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z194,Z3546,Z7552,Z194⟩,⟨Z1016,(R (R Z4747 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1856,Z5480,Z1856,Z1856⟩,⟨(R u113 Z2519 113),Z6713,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3735,(R Z7787 u30 30),Z360⟩,⟨Z1147,Z4943,Z1147,Z1147⟩,⟨Z1990,(R (R Z5703 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R Z6929 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4036 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u74 Z1341 74),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2177 u10 10),(R (R Z5858 u56 56) u120 120),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2989,(R Z7300 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3327,(R Z7414 u30 30),(R u74 (R u65 Z66 65) 74)⟩,⟨Z920,(R Z4514 u96 96),Z920,Z920⟩,⟨(R Z1624 u87 87),Z5341,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2334 45),Z6384,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z255,Z3583,(R Z7602 u30 30),Z255⟩,⟨(R u23 Z1044 23),Z4800,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1882,(R (R Z5594 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2552 113),(R Z6774 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3774,Z386,Z386⟩,⟨(R u23 Z1203 23),Z4965,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2028,(R (R Z5743 u56 56) u120 120),Z2028,Z2028⟩,⟨Z2780,(R Z6973 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R Z590 u16 16),(R Z4142 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1400,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1400,Z1400⟩,⟨(R u43 Z2223 43),(R Z6000 u31 31),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),(R Z7318 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3401,Z7440,(R u65 Z126 65)⟩,⟨(R u23 Z954 23),(R Z4586 u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1749,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1749,Z1749⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6494 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z289,Z3635,(R Z7662 u31 31),Z289⟩,⟨Z1101,(R Z4867 u96 96),Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z5632,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z6819 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,Z3847,Z402,Z402⟩,⟨Z1257,Z5007,Z1257,Z1257⟩,⟨Z2054,(R Z5774 u96 96),Z2054,Z2054⟩,⟨(R Z2834 u120 120),Z7024,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4210,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1425,(R Z5170 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2241 107),Z6084,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),(R Z7336 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z172,Z3465,(R Z7502 u92 92),Z172⟩,⟨Z994,(R (R Z4694 u56 56) u120 120),Z994,Z994⟩,⟨(R u43 Z1789 43),Z5438,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R Z6576 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z331,Z3682,(R (R Z7737 u30 30) u92 92),Z331⟩,⟨Z1131,(R (R Z4911 u78 78) u96 96),Z1131,Z1131⟩,⟨Z1968,(R Z5665 u96 96),Z1968,Z1968⟩,⟨(R u124 Z2674 124),Z6870,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u74 Z500 74),Z3885,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1299,Z5036,Z1299,Z1299⟩,⟨Z2090,(R (R Z5819 u56 56) u120 120),Z2090,Z2090⟩,⟨Z2963,Z7112,Z2963,Z2963⟩⟩,⟨⟨Z752,Z4290,Z752,Z752⟩,⟨Z1499,Z5242,Z1499,Z1499⟩,⟨(R u107 Z2277 107),(R Z6236 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7358 u16 16) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3197 128),(R (R Z7364 u16 16) u30 30),(R u1 Z18 1)⟩,⟨Z774,Z4318,Z774,Z774⟩,⟨Z1505,(R (R Z5254 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u45 Z2305 45),(R (R Z6257 u16 16) u30 30),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z179,Z3493,Z7509,Z179⟩,⟨Z999,(R (R Z4713 u56 56) u120 120),Z999,Z999⟩,⟨(R u107 Z1818 107),Z5447,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z6588 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3691,(R (R Z7745 u31 31) u92 92),(R Z347 u87 87)⟩,⟨Z1136,(R Z4920 u78 78),Z1136,Z1136⟩,⟨Z1976,(R Z5671 u96 96),Z1976,Z1976⟩,⟨(R u49 Z2688 49),Z6898,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z3979 u78 78),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1306,(R (R Z5047 u56 56) u120 120),Z1306,Z1306⟩,⟨(R Z2100 u120 120),(R (R Z5833 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z2973 124),(R Z7141 u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨Z35,Z3252,(R Z7393 u16 16),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4491,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1570 u78 78),Z5293,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2323 109),(R Z6320 u31 31),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3563,(R Z7569 u30 30),(R u65 Z225 65)⟩,⟨Z1025,(R Z4761 u78 78),Z1025,Z1025⟩,⟨Z1863,(R (R Z5495 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R Z6732 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨(R u23 Z1155 23),Z4950,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1995,(R Z5715 u96 96),Z1995,Z1995⟩,⟨Z2751,(R Z6937 u30 30),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u74 Z1352 74),(R Z5081 u78 78),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2201 74),(R Z5918 u30 30),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u43 Z3015 43),(R Z7305 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,(R Z7425 u30 30),(R u65 Z71 65)⟩,⟨Z926,(R (R Z4537 u56 56) u120 120),Z926,Z926⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5351,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2339 45),Z6450,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z265,Z3596,(R (R Z7644 u31 31) u92 92),Z265⟩,⟨Z1076,Z4837,Z1076,Z1076⟩,⟨Z1887,Z5602,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z6783 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨Z1215,Z4986,Z1215,Z1215⟩,⟨Z2038,(R Z5754 u96 96),Z2038,Z2038⟩,⟨(R Z2786 u120 120),Z6990,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u74 Z606 74),(R Z4172 u78 78),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1409 u92 92),(R (R Z5138 u78 78) u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),Z6032,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7324 u16 16) u31 31),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3439,(R Z7448 u92 92),Z141⟩,⟨Z982,(R (R Z4636 u56 56) u120 120),Z982,Z982⟩,⟨Z1769,Z5403,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6534 u30 30) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3652,(R Z7701 u30 30),(R Z297 u78 78)⟩,⟨Z1111,(R (R Z4879 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1947,(R (R Z5643 u56 56) u120 120),Z1947,Z1947⟩,⟨(R (R Z2649 u56 56) u60 60),Z6833,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z423 1),Z3873,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1276,(R Z5015 u96 96),Z1276,Z1276⟩,⟨Z2064,(R Z5781 u96 96),Z2064,Z2064⟩,⟨(R Z2839 u87 87),(R (R Z7058 u16 16) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R (R Z4237 u56 56) u120 120),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R (R Z1487 u30 30) u31 31),(R (R (R Z5188 u56 56) u78 78) u120 120),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u43 Z2247 43),Z6112,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),(R Z7341 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R (R Z7368 u16 16) u30 30),(R u65 Z22 65)⟩,⟨Z810,Z4423,Z810,Z810⟩,⟨Z1514,Z5267,Z1514,Z1514⟩,⟨(R u45 Z2311 45),(R Z6278 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z185,Z3500,(R Z7525 u92 92),Z185⟩,⟨Z1003,(R (R Z4717 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u107 Z1830 107),Z5455,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R Z6616 u31 31),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3712,(R (R Z7772 u30 30) u31 31),(R Z351 u87 87)⟩,⟨Z1140,(R Z4927 u96 96),Z1140,Z1140⟩,⟨Z1983,Z5687,Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R Z6920 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,⟨Z1316,(R (R Z5053 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5841,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2979,(R Z7293 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u124 Z3296 124) 128),(R Z7402 u30 30),(R u1 Z41 1)⟩,⟨Z894,(R (R Z4497 u56 56) u120 120),Z894,Z894⟩,⟨Z1614,(R (R Z5303 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z6342,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z7586,(R u65 Z232 65)⟩,⟨Z1034,(R Z4774 u96 96),Z1034,Z1034⟩,⟨Z1873,(R (R Z5505 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2529 49),(R Z6764 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3762,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1164 23),Z4955,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2017,Z5724,Z2017,Z2017⟩,⟨Z2759,Z6959,Z2759,Z2759⟩⟩,⟨⟨Z559,(R (R Z4107 u56 56) u120 120),Z559,Z559⟩,⟨Z1362,(R Z5090 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2213 43),Z5972,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7310 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3375,Z7432,(R u1 Z99 1)⟩,⟨Z931,(R Z4558 u96 96),Z931,Z931⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5362,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),(R Z6458 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z271,Z3616,(R Z7650 u92 92),Z271⟩,⟨(R Z1091 u87 87),(R (R Z4855 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1892 45),(R Z5609 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),Z6788,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z395,Z3817,Z395,Z395⟩,⟨(R (R Z1248 u87 87) u96 96),Z4993,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2046,(R Z5761 u96 96),Z2046,Z2046⟩,⟨Z2804,(R Z6999 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1414,(R (R Z5152 u78 78) u96 96),Z1414,Z1414⟩,⟨(R u107 Z2234 107),Z6052,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),(R Z7328 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z158,Z3455,(R Z7457 u30 30),Z158⟩,⟨Z986,(R (R Z4677 u56 56) u120 120),Z986,Z986⟩,⟨Z1774,(R (R Z5413 u56 56) u120 120),Z1774,Z1774⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6552 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u23 Z308 23),Z3658,Z7721,(R u23 Z308 23)⟩,⟨Z1124,(R (R Z4894 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1955,(R (R Z5649 u56 56) u120 120),Z1955,Z1955⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6843 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3878,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1283,(R Z5020 u96 96),Z1283,Z1283⟩,⟨Z2077,(R (R Z5792 u56 56) u120 120),Z2077,Z2077⟩,⟨(R u113 Z2928 113),(R Z7065 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z4246,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨(R Z1492 u31 31),Z5202,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u107 Z2270 107),Z6124,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3153,(R Z7348 u16 16),Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3235 u31 31) u64 64),(R Z7379 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4455 u56 56) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1518,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1518,Z1518⟩,⟨(R u109 Z2315 109),Z6296,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z189,Z3536,(R (R Z7531 u30 30) u31 31),Z189⟩,⟨Z1007,Z4732,Z1007,Z1007⟩,⟨Z1849,Z5473,Z1849,Z1849⟩,⟨(R u113 Z2516 113),Z6662,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3719,(R Z7782 u30 30),Z356⟩,⟨Z1144,Z4939,Z1144,Z1144⟩,⟨Z1987,Z5696,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z6926 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4033 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1338,(R Z5065 u78 78),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5853 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2986 124),(R (R Z7297 u16 16) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3318,Z7411,(R u74 (R u65 Z63 65) 74)⟩,⟨Z906,Z4508,Z906,Z906⟩,⟨(R Z1621 u96 96),Z5314,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2331 45),(R Z6364 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z244,Z3579,(R Z7595 u92 92),Z244⟩,⟨(R Z1040 u92 92),Z4792,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1878,Z5590,Z1878,Z1878⟩,⟨(R u113 Z2549 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z383,Z3767,Z383,Z383⟩,⟨(R (R u23 Z1173 23) u31 31),Z4960,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2022,Z5738,Z2022,Z2022⟩,⟨Z2777,Z6967,Z2777,Z2777⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z4124 u78 78),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R Z1385 u31 31),(R Z5116 u78 78),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2218 43),Z5988,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3037 107),(R Z7315 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,Z7437,(R u65 Z117 65)⟩,⟨Z936,(R (R (R Z4574 u56 56) u96 96) u120 120),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2382,Z6476,Z2382,Z2382⟩⟩,⟨⟨Z283,Z3620,(R Z7657 u30 30),Z283⟩,⟨Z1096,(R Z4861 u96 96),Z1096,Z1096⟩,⟨(R u109 Z1924 109),(R (R Z5621 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z399,Z3842,Z399,Z399⟩,⟨(R (R Z1253 u96 96) u120 120),Z5001,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2050,(R Z5768 u96 96),Z2050,Z2050⟩,⟨(R Z2808 u56 56),(R Z7005 u30 30),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u45 Z637 45),Z4204,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1419,(R Z5163 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2238 107),(R Z6070 u31 31),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R (R Z7333 u16 16) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z163,Z3462,Z7477,Z163⟩,⟨Z991,Z4688,Z991,Z991⟩,⟨Z1781,(R Z5433 u96 96),Z1781,Z1781⟩,⟨(R u128 Z2480 128),(R Z6564 u92 92),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z322,Z3675,(R (R Z7734 u30 30) u92 92),Z322⟩,⟨Z1128,(R Z4908 u78 78),Z1128,Z1128⟩,⟨Z1964,(R (R Z5659 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u124 Z2668 124),(R Z6858 u31 31),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u74 Z489 74),Z3882,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1292,Z5028,Z1292,Z1292⟩,⟨Z2084,Z5810,Z2084,Z2084⟩,⟨Z2946,(R Z7098 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4266,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1496,(R Z5237 u96 96),Z1496,Z1496⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6156,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7355 u16 16) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3241 128),(R Z7386 u16 16),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4474 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1563,Z5284,Z1563,Z1563⟩,⟨(R u109 Z2319 109),Z6308,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3551,Z7554,(R u1 Z195 1)⟩,⟨Z1018,Z4750,Z1018,Z1018⟩,⟨Z1858,Z5483,Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z6715 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z363,Z3737,(R Z7791 u30 30),Z363⟩,⟨(R u23 Z1149 23),Z4945,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1991,(R (R Z5704 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u113 Z2726 113),Z6933,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4044,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1342,(R Z5071 u78 78),Z1342,Z1342⟩,⟨(R Z2178 u10 10),(R (R Z5859 u56 56) u120 120),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2991,(R Z7301 u16 16),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z7419,(R u65 Z67 65)⟩,⟨Z921,(R Z4516 u96 96),Z921,Z921⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z5342 u96 96),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u45 Z2335 45),Z6404,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z258,Z3585,(R Z7633 u92 92),Z258⟩,⟨(R u23 Z1045 23),Z4801,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1883,Z5596,Z1883,Z1883⟩,⟨(R u113 Z2553 113),(R Z6777 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z387,Z3793,Z387,Z387⟩,⟨(R u23 Z1204 23),Z4979,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2029,Z5745,Z2029,Z2029⟩,⟨(R Z2781 u120 120),Z6976,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z4144 u78 78),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1403,(R Z5127 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2224 43),Z6006,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R Z7320 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7441,(R u65 Z127 65)⟩,⟨Z960,Z4600,Z960,Z960⟩,⟨Z1754,(R Z5380 u96 96),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6496 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z292,Z3637,Z7673,Z292⟩,⟨Z1102,Z4868,Z1102,Z1102⟩,⟨(R u109 Z1936 109),Z5636,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2614 113),(R Z6821 u31 31),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z404,Z3854,Z404,Z404⟩,⟨Z1266,(R (R Z5008 u56 56) u120 120),Z1266,Z1266⟩,⟨Z2056,(R (R (R Z5775 u56 56) u96 96) u120 120),Z2056,Z2056⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7053 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4220,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1427,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1427,Z1427⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨(R u109 Z3137 109),(R Z7337 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z173,Z3467,(R Z7503 u30 30),Z173⟩,⟨Z995,(R (R Z4695 u56 56) u120 120),Z995,Z995⟩,⟨(R u43 Z1801 43),(R (R Z5439 u56 56) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2496 49),(R Z6580 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z333,Z3683,(R (R Z7738 u30 30) u92 92),Z333⟩,⟨Z1132,(R Z4912 u78 78),Z1132,Z1132⟩,⟨Z1970,(R Z5666 u96 96),Z1970,Z1970⟩,⟨(R Z2677 u120 120),Z6871,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3886,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1301,(R (R Z5038 u56 56) u120 120),Z1301,Z1301⟩,⟨Z2093,(R (R Z5824 u56 56) u120 120),Z2093,Z2093⟩,⟨Z2964,Z7126,Z2964,Z2964⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨Z1500,(R (R Z5243 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6240 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 Z3188 128),(R (R Z7359 u16 16) u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39263 ok39263)
