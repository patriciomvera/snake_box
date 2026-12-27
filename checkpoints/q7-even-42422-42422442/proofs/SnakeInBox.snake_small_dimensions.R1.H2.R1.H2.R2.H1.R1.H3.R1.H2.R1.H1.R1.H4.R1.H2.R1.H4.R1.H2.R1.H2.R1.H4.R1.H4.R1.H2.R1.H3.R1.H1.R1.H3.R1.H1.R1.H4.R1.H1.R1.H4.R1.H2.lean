import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s34028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 1044939579771912254) (lf 57349)) (node (lf 57728185999399) (lf 1135020364117164048) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 9298167936022699835476) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 96766955749396) (lf 15638012073) (lf 15638012073))) (node (node (lf 110512261111941) (lf 113262784528400) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040419495) (lf 8265096191712208519192) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192777) (lf 81372987424776) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 1044931881311469616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190509587) (lf 1080971123556745246) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 7084306415907579953182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777877) (lf 747685508469276684) (lf 1777877) (lf 1777877)) (node (lf 16980599019) (lf 93469494558756) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269907) (lf 1144052856904466556) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 7600923348458071916596) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 7674701295563557027852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 1098981674580869162) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 127556100358206) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 900803493189877784) (lf 97318121824393) (lf 97318121824393)) (node (lf 647243) (lf 950363984375562252) (lf 647243) (lf 647243)) (node (lf 8389533805) (lf 8707718968091217477652) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 864780748853870616) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 1008893184392282140) (lf 7583703057) (lf 7583703057)) (node (lf 1745107) (lf 846766899026231304) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 855785095008075832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 900827139937992756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 7822284265248361283614) (lf 3825639449) (lf 3825639449)) (node (lf 614427) (lf 6493992581253686394892) (lf 614427) (lf 614427)) (node (lf 139104664527037) (lf 7674674287159932289060) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191075032088930599054) (lf 105557411463184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421857) (lf 9298113875234985246772) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315726437) (lf 765699907113009166) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 8707691961886615994416) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 6641584554839210524696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695823) (lf 14966620196) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 792723705108496420) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43431850270727) (lf 107213658325020) (lf 43431850270727) (lf 43431850270727)) (node (lf 31339638579237) (lf 1008905279020367900) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 8707664918298619166728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 12751994942) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9371900839435329765406) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 846770197829599244) (lf 761941) (lf 761941)) (node (lf 1148555360443547838) (lf 8707908128071660404772) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 319523) (lf 1144001175226662928) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 855771900063236116) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 127555160834096) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 13086515228) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315169293) (lf 7379562404179991855128) (lf 7315169293) (lf 7315169293)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 1098969579281874982) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44531361882121) (lf 138551552344092) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 1144024264971190300) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 8707502790911056789516) (lf 2023635) (lf 2023635)) (node (lf 16443580601) (lf 6789149506826970382372) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715631349909) (lf 1008922875703066708) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003272882405530) (lf 8855301938875533361192) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 9002812825677532119052) (lf 2089183) (lf 2089183)) (node (lf 3293455) (lf 129753513033766) (lf 3293455) (lf 3293455))) (node (node (lf 8412526037914533249156) (lf 900825483422728208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893181639) (lf 9298113886230101524552) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040712) (lf 7674593213570546450452) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490125) (lf 129754318340146) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1062957276816310340) (lf 1204357)) (node (lf 57727649128485) (lf 1135023662652096528) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 9372081013107238862932) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 9002812830075578630164) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812293645844612) (lf 123158389325840) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040386703) (lf 8855446045267516456984) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573321) (lf 792721504474628104) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 11812470832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 1144003926154002462) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825623079) (lf 9297915704756752678942) (lf 3825623079) (lf 3825623079)) (node (lf 15101272217) (lf 828750301762093068) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 7010555471708161441828) (lf 2089211) (lf 2089211))) (node (node (lf 1279072873654468628) (lf 810731499300257808) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17114325151) (lf 9298023803242437673012) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 8707745985290935238668) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 9003074050948594499626) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 8707908152260916215888) (lf 2483101701)) (node (lf 101716705222821) (lf 1080947480969052184) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053955576127045770) (lf 1062972117002059788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 107762072190996) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946296333) (lf 927848735823216664) (lf 1946296333) (lf 1946296333)) (node (lf 62126769446929) (lf 810740295393411100) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 1062950677867495480) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 954862087049461892) (lf 1008913530995081268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 9371810767442782191646) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 7010501415318493364236) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 101166076067876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140077751713934) (lf 123151744991248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171361) (lf 9371954894725486215220) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 12617629710) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 882808892869345328) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 1342130965958639626) (lf 8264898033328603856920) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100948774286038799349235726) (lf 1062965522482430002) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 936838893184614436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 107215269134364) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 900825483422728220) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 855787292420718600) (lf 974937) (lf 974937)) (node (lf 139104664330421) (lf 13154648132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819341483) (lf 9298239963929923944478) (lf 12819341483) (lf 12819341483)) (node (lf 761885) (lf 8707628891700623392780) (lf 761885) (lf 761885)) (node (lf 3162371) (lf 6789194543922755797030) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 1008898681950502928) (lf 1368227) (lf 1368227)) (node (lf 6778691653) (lf 8855392024062220468288) (lf 6778691653) (lf 6778691653)) (node (lf 7047274535) (lf 1071944682177413140) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 134152230699056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852274697) (lf 10938974224) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351139265060569100) (lf 8855301930079440338968) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 5436465169) (lf 6567671468958578475016) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695761) (lf 828755800662409258) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389073414974177288) (lf 878294296917508126) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 1144027563506122780) (lf 103916265447573) (lf 103916265447573)) (node (lf 1630359) (lf 6124985642184786214924) (lf 1630359) (lf 1630359)) (node (lf 135256306548920) (lf 8560036937906308562980) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7969714099905612644488) (lf 1144030866671910996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091061) (lf 7822347321140702724136) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 7231952416195958210572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440913) (lf 7010555475006696325162) (lf 3440913) (lf 3440913))) (node (node (lf 11342766215) (lf 1080969471201902608) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 9372026963314640552008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960348811304) (lf 8707628896098669903892) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440975) (lf 12617973816) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1099005865044639848) (lf 1204359)) (node (lf 31339370061833) (lf 1144037459110920208) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035209) (lf 9372081028500401651824) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 8707691946493453205524) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 139648916504592) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731336846) (lf 9372026936926361485336) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1080987069898670280) (lf 882793497022201864) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 882803394237464626) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83418980840616371454885892) (lf 864783498371137576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7986421799) (lf 7600869293167915466782) (lf 7986421799) (lf 7986421799)) (node (lf 761939) (lf 936836692819181580) (lf 761939) (lf 761939)) (node (lf 68727732084845) (lf 96768029491236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 954846689523597328) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 9371846808334429126708) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 114358605185036) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 8560090987698906873904) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 129756331606096) (lf 4630618117)) (node (lf 128105521160357) (lf 6641539518842936737816) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315529741) (lf 1062972117538930708) (lf 7315529741) (lf 7315529741)) (node (lf 138554573168874) (lf 8781695095570539806740) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9463480452) (lf 1080971123154092056) (lf 9463480452) (lf 9463480452)) (node (lf 132504104607913) (lf 1008898681950502940) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632852) (lf 91268592222216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 107764757299268) (lf 16980549875) (lf 16980549875))) (node (node (lf 204823) (lf 1135014320561684532) (lf 204823) (lf 204823)) (node (lf 106115288703145) (lf 9371846796239801221150) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 9002749775282748817420) (lf 1663131) (lf 1663131)) (node (lf 1139544861982818492) (lf 1062952877159186468) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123708011454617) (lf 756691601501437968) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305118368) (lf 7600959383852160712768) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906709733) (lf 130851414065166) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 104465416306736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 3288686605) (lf 7084360455804573614104) (lf 3288686605) (lf 3288686605)) (node (lf 131405666967695) (lf 1540179) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 765703206855852070) (lf 16175194319) (lf 16175194319))) (node (node (lf 927828394254614662) (lf 113262784528412) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864341) (lf 1080969471201902620) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 12617580552) (lf 974919) (lf 974919)) (node (lf 2023667) (lf 1099005863165591656) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560971784) (lf 1008916278633300040) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16845873323) (lf 7822230227550390878248) (lf 16845873323) (lf 16845873323)) (node (lf 16980353237) (lf 6789194529629104635916) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 8707691956389057855526) (lf 3293443) (lf 3293443))) (node (node (lf 3557105701) (lf 864790088797028368) (lf 3557105701) (lf 3557105701)) (node (lf 1026937276696404162) (lf 9298167925027583557696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 6493992585651732906004) (lf 16040927463) (lf 16040927463)) (node (lf 3375433) (lf 101167015591986) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605869319544422404) (lf 107213658325008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468651) (lf 8265042148516679974936) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412305) (lf 7674476113383164837896) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 1062942981286101034) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 1144030862041055260) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 6789068428839538032652) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 6567806592340562624548) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161560200) (lf 1135030264486920288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 9002839847275296391180) (lf 123709890896033) (lf 123709890896033)) (node (lf 3358995) (lf 8707664936990316838954) (lf 3358995) (lf 3358995))) (node (node (lf 26940786663461) (lf 954873077803057168) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 9298113889528636407886) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 6789194534027151147028) (lf 15638257833) (lf 15638257833)) (node (lf 3391829) (lf 114361557975096) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 15973449838) (lf 1335435)) (node (lf 97318121824421) (lf 711652306021744664) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 9127485448) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 936852086518841364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 878288798956634136) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 864777994168942620) (lf 3288670225) (lf 3288670225)) (node (lf 131956429430984) (lf 10738532360) (lf 131956429430984) (lf 131956429430984)) (node (lf 7852679219) (lf 1071954578587369522) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 1008913530189774888) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544570589206) (lf 9297969747952281223198) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 680011) (lf 1098966279404814348) (lf 680011) (lf 680011)) (node (lf 1711436586065690716) (lf 9002812838871671652388) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777367054) (lf 1143997876691730448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 9298086853637220974644) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 134149814779916) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 97868346441776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 129757942218856) (lf 10000343173)) (node (lf 128104984289417) (lf 8264852997332330070040) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124497688330010636) (lf 1004399484933111844) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 62129856897103) (lf 130851816718356) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9463480452) (lf 1144003925751349272) (lf 9463480452) (lf 9463480452)) (node (lf 12148170899) (lf 864790088797028380) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 8560081958509419560968) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 1540256) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 927848738507571264) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 9371873817837565493278) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 91268860657676) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 8707718976887310499876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123158188531870) (lf 954849988058529808) (lf 123158188531870) (lf 123158188531870)) (node (lf 1597507) (lf 9298059838636526469184) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 792721505279934484) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 8781587024572645507120) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 8264952076524132401176) (lf 7315218445) (lf 7315218445)) (node (lf 8191291231262545068174) (lf 950373883738456132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 103365234393126) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 26939175854089) (lf 123158389325852) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740197) (lf 954873077803057180) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777863) (lf 114358336749576) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 15839002732) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 954876383787122766) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295240175770) (lf 7379562412976084877352) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1040479) (lf 9002803818478277361676) (lf 1040479) (lf 1040479)) (node (lf 3211529) (lf 1044938478783889446) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 1008905279020367888) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 9372081002112122585152) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 7010501419716539875348) (lf 15503777959) (lf 15503777959)) (node (lf 3539273) (lf 8707908135768241799218) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187370119) (lf 105564055535632) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243151) (lf 7822347312344609701912) (lf 12819243151) (lf 12819243151)) (node (lf 5436416017) (lf 720657313366704136) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107241) (lf 828759099197292592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 954870333990141982) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1135039055815114780) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 8781316788803793485836) (lf 6510288921) (lf 6510288921)) (node (lf 8523833459) (lf 7674611236765148987428) (lf 8523833459) (lf 8523833459))) (node (node (lf 1946378251) (lf 1135039060579942512) (lf 1946378251) (lf 1946378251)) (node (lf 1581247) (lf 9298239969427482083368) (lf 1581247) (lf 1581247)) (node (lf 1013431976714698912) (lf 936852085981970444) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424537) (lf 8707691958588081111082) (lf 3424537) (lf 3424537))) (node (node (lf 31339370061863) (lf 1144024264971190288) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 9371954909019137376334) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 8560081965106489327636) (lf 15638241449) (lf 15638241449)) (node (lf 3539285) (lf 9003074058645175894072) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 1062953978281427006) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1144027563506122768) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 9371954912317672259668) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 6789203541226405904404) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 116559171977232) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819193999) (lf 8855392002071987912728) (lf 12819193999) (lf 12819193999)) (node (lf 53331750363153) (lf 738678308946083848) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 1062946279820984368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 1134996726899245086) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 7379454321087469649950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368537) (lf 765699906978791436) (lf 14564368537) (lf 14564368537)) (node (lf 2072827) (lf 6567833613938326896676) (lf 2072827) (lf 2072827))) (node (node (lf 1269899) (lf 83564762955792) (lf 1269899) (lf 1269899)) (node (lf 140200686117023) (lf 7822284277342989189172) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 8707718963693170966540) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 12617859114) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3342697) (lf 130854635290686) (lf 1089541)) (node (lf 101716168335497) (lf 927825091356753944) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214667) (lf 950367282910494732) (lf 5302214667) (lf 5302214667)) (node (lf 925805) (lf 7674728321559367811092) (lf 925805) (lf 925805))) (node (node (lf 13624500363) (lf 864774695835664408) (lf 13624500363) (lf 13624500363)) (node (lf 35737416572945) (lf 1080950779503951900) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 7010501413119470108680) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 882806692772347960) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 927848737702264884) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543145) (lf 8265006123018195828766) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 6567779557548658819084) (lf 1007643) (lf 1007643)) (node (lf 139104664395965) (lf 8560118002699601379364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843104918) (lf 109955994845200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 9371900851529957670964) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852597349) (lf 792721504877281294) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 8781478938181588418608) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 7084306412609045069848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028331806735) (lf 1062972119015325738) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 103365100175396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43432789811215) (lf 98966985670684) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579221) (lf 1080962874132037660) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 846777894142672904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 1062957274937262148) (lf 16443416757) (lf 16443416757))) (node (node (lf 711652314142883974) (lf 1080969474624847936) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416524441) (lf 8855446048566051340318) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 7010528436916257636364) (lf 8389369941) (lf 8389369941)) (node (lf 1148555359906676926) (lf 9003074047650059616292) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 352291) (lf 810740295393411088) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 882793497827508244) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 8781713125362212110384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 138551552344099) (lf 1122313) (lf 1122313)) (node (lf 1351106279309082636) (lf 7600923333064909127704) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 5436465225) (lf 720652915320127496) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913489) (lf 11141382182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44533509398541) (lf 139648916504604) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 954876376337989660) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 78074720927756) (lf 1728663) (lf 1728663)) (node (lf 15638143161) (lf 846768000416923684) (lf 15638143161) (lf 15638143161))) (node (node (lf 101715631349897) (lf 1008922877850550356) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372394033306) (lf 9298023796645367906344) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826975) (lf 97865930522636) (lf 1826975) (lf 1826975)) (node (lf 3326223) (lf 6567833617236861780010) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682161262724) (lf 927847081589604368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503794375) (lf 9371900862525073948744) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 6494019607249497178132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539277) (lf 134152364916786) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 13154877508) (lf 1335429)) (node (lf 31338833158153) (lf 1144030862041055248) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 9298240000213807661152) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294652502150) (lf 131952334995472) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 855780697633505422) (lf 9298167903037351002136) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595529) (lf 801728703729385480) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 828760198708920370) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46731190509573) (lf 1144001175226966046) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228325415) (lf 9371702681051725103134) (lf 4228325415) (lf 4228325415)) (node (lf 1777865) (lf 103364831576076) (lf 1777865) (lf 1777865)) (node (lf 2056435) (lf 8560081973902582349860) (lf 2056435) (lf 2056435))) (node (node (lf 1279072873654468620) (lf 864774695634010128) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 9371810779537410097204) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 129753781469226) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 97318121808009) (lf 1134990677302804504) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315480645) (lf 9395920908) (lf 7315480645) (lf 7315480645)) (node (lf 1135039063399416036) (lf 8560226080294565445652) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1946296333) (lf 954870333587488792) (lf 1946296333) (lf 1946296333)) (node (lf 12953460905) (lf 864783491727163420) (lf 12953460905) (lf 12953460905)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 1098979474886524984) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 954862087250813060) (lf 1135006070465789987) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 7822320294045380313118) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 7674584201973245181964) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 855787294299766820) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 106113677910169) (lf 131948911755280) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 9298239976024551850036) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693637) (lf 107761669537806) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1062952877964492848) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1400971) (lf 8855193843688383250456) (lf 1400971) (lf 1400971)) (node (lf 100949364644900102929465358) (lf 1062972119552196658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1062939682751217700) (lf 16175194343) (lf 16175194343))) (node (node (lf 113810124955787) (lf 109962102112284) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 927847081589604380) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 882808890184990728) (lf 729111) (lf 729111)) (node (lf 9298262528114529304756) (lf 1062963872007028816) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573011789929414664) (lf 1144019869408149568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685041835) (lf 9372026940224896368670) (lf 12685041835) (lf 12685041835)) (node (lf 8389369885) (lf 9002776796880513089548) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 1080956277062172688) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 9298113881832055013440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1098966279941685268) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 7674674294856513683506) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 13086457872) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879669927) (lf 9298023787849274884120) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412361) (lf 6789032397843495747592) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 103365502828586) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605750796) (lf 810737553727979550) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702859493557) (lf 1008922871206674460) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023575) (lf 6272559594774731063308) (lf 2023575) (lf 2023575)) (node (lf 1108019664322756792) (lf 8707610890496253411364) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7969822190145161576596) (lf 1080987066810892384) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139101174472885) (lf 9371873823335123632168) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 8560117989505461846028) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 8707655929791062081578) (lf 3457297) (lf 3457297))) (node (node (lf 15503532199) (lf 1135012667535654928) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 9002776801278559600660) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457359) (lf 104465953177656) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 15570796648) (lf 1335431)) (node (lf 57728186064937) (lf 1135039055815114768) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769540) (lf 630578720192692232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 9002839851673342902292) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 139651063988240) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 9372080980121890029592) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123159329751240) (lf 1044923083607834632) (lf 123159329751240) (lf 123159329751240)) (node (lf 1085498367919390896) (lf 936846589766008882) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516071190675) (lf 878307491728326696) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228276263) (lf 7822230222052832739358) (lf 4228276263) (lf 4228276263)) (node (lf 761931) (lf 1044923083876270092) (lf 761931) (lf 761931)) (node (lf 14020088513050675347548) (lf 6789203550022498926628) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 1008889885857349648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 7822347327737772490804) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 8707664940288851722288) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 130855843250256) (lf 2483200005)) (node (lf 128104447385737) (lf 7084261376612771282968) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315431437) (lf 14161182740) (lf 7315431437) (lf 7315431437)) (node (lf 138554371817700) (lf 8781713109969049321492) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9463480452) (lf 1134990677302861848) (lf 9463480452) (lf 9463480452)) (node (lf 131954281685160) (lf 1080956277062172700) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726246480931749908) (lf 6567806576947399835656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662549) (lf 114361827065936) (lf 16443662549) (lf 16443662549))) (node (node (lf 188435) (lf 1144013272338382900) (lf 188435) (lf 188435)) (node (lf 106115288703129) (lf 7822347315643144585246) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056347) (lf 90169349013516) (lf 2056347) (lf 2056347)) (node (lf 2089087) (lf 1098981674178215972) (lf 2089087) (lf 2089087))) (node (node (lf 105563922088088) (lf 810734797835190288) (lf 105563922088088) (lf 105563922088088)) (node (lf 869299194305052832) (lf 7822320312737077985344) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443580645) (lf 738678309751390228) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 107763951239216) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 7315267627) (lf 7379508360984463310872) (lf 7315267627) (lf 7315267627)) (node (lf 131405532717199) (lf 1728700) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718443) (lf 792724804620124198) (lf 17114718443) (lf 17114718443))) (node (node (lf 9346855575561) (lf 116559171977244) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 1135012667535654940) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 7674728314962298044424) (lf 581655) (lf 581655)) (node (lf 2089207) (lf 15570567272) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929301) (lf 1008916280780783688) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819259563) (lf 8264952085320225423400) (lf 12819259563) (lf 12819259563)) (node (lf 138553499295956) (lf 846773496364531724) (lf 138553499295956) (lf 138553499295956)) (node (lf 3318163) (lf 101166210285606) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 900818886352863248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954873085387358340) (lf 9371954901322555981888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 6567779561946705330196) (lf 16577798375) (lf 16577798375)) (node (lf 3408201) (lf 1098981675117740082) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869320014209030) (lf 98966985670672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819243175) (lf 8855337958876459368472) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434513) (lf 8707493781512778776584) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 1098971778305130538) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82814444134824463330082835) (lf 900827138461597726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 1080987063388209180) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 846758103201513484) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 6789167521225479897124) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269787) (lf 1144037461594194016) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 9371900844932887904296) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 101164465455116) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 846777896424374314) (lf 3293461) (lf 3293461))) (node (node (lf 31338833174565) (lf 1008916274136809488) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 9371900865823608832078) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145189) (lf 846773496901402644) (lf 16175145189) (lf 16175145189)) (node (lf 3424597) (lf 8707908139066776682552) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 16376103028) (lf 1597579)) (node (lf 101716168335525) (lf 756688302966538264) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 1004392886252634124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1062952876085444628) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 810737553325326360) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 900806791724777500) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 111830139851395719213236274) (lf 1098976176351641650) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117108257235077) (lf 1135014319756378152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 9371756724247253647390) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 10738565132) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 97867541135396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572064459407374) (lf 86863432089616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926222979120) (lf 9371873829932193398836) (lf 175926222979120) (lf 175926222979120)) (node (lf 1597603) (lf 8707529813608332689422) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 846777896827027504) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 130857722298476) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8855148807692109463576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249124504285802479628) (lf 950373881590972452) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 69826572574799) (lf 134150351650836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155204) (lf 1144021517937393688) (lf 1155204) (lf 1155204)) (node (lf 16308936883) (lf 900818886352863260) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 8707655911099364409352) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 1044939577892864062) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 954868685058244672) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 8265096195010743402526) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 6494019602851450667020) (lf 794717) (lf 794717)) (node (lf 14093884494345342271550) (lf 8560226089090658467876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1008911880453079192) (lf 1008893184392282128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 9371846814931498893376) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 801728704534691860) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 114361021104176) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 3288637453) (lf 8855247886883911794712) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092566125297806) (lf 1062965523690389572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 1044926383753330726) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 131952334995484) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740181) (lf 1008916274136809500) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023641) (lf 129751499767816) (lf 2023641) (lf 2023641)) (node (lf 16577896681) (lf 16375873652) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715631349911) (lf 1008919579315667022) (lf 101715631349911) (lf 101715631349911)) (node (lf 1126004373065187498) (lf 7600923341861002149928) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778271) (lf 96766418878476) (lf 778271) (lf 778271)) (node (lf 3293449) (lf 1098981674312433702) (lf 3293449) (lf 3293449))) (node (node (lf 810740302977712260) (lf 1080962874132037648) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 8265069196502723313736) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8707601874500905631764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375437) (lf 8781695112063214223410) (lf 3375437) (lf 3375437)))) (node (node (node (lf 110512261111943) (lf 105557613084688) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583345) (lf 8265069170114444247064) (lf 16040583345) (lf 16040583345)) (node (lf 7584096337) (lf 6272559592575707807752) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 103365905481776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1144046255204073500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973286937) (lf 9002677717688710758412) (lf 5973286937) (lf 5973286937)) (node (lf 8523833451) (lf 8560054952304818077732) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579283) (lf 1144046257687216240) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 9372026945722454507560) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976446263456) (lf 1062952875548573708) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473689) (lf 101166478721066) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663433) (lf 954876376337989648) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 9372026966613175435342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145161) (lf 8707655917696434176020) (lf 16175145161) (lf 16175145161)) (node (lf 3359063) (lf 129754720993336) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 12752224318) (lf 1106053)) (node (lf 31339370061861) (lf 1008922871206674448) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 9298239993616737894484) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 846774596413046804) (lf 7449976939) (lf 7449976939))) (node (node (lf 756688309476966532) (lf 116561319460880) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040583339) (lf 9298113859841822457880) (lf 16040583339) (lf 16040583339)) (node (lf 62127843385361) (lf 747685508200841224) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856721) (lf 1071953479075741744) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29139004497941) (lf 1135014319085289502) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 7822176178857304195102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 792721504743063564) (lf 15101272265) (lf 15101272265)) (node (lf 17114816755) (lf 6789194542823244169252) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279038238836817932) (lf 711652306021711888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564831) (lf 8265006135112823734324) (lf 1564831) (lf 1564831)) (node (lf 1925349) (lf 104463000387596) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 8707718980185845383210) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3285391) (lf 114362363281476) (lf 872488965)) (node (lf 128105521160359) (lf 954846689523630104) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772278987) (lf 950373879980359692) (lf 15772278987) (lf 15772278987)) (node (lf 1024109) (lf 8707745989688981749780) (lf 1024109) (lf 1024109))) (node (node (lf 1155085) (lf 878307490654584856) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 1134993975837704220) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 936849888300892216) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087250813074) (lf 954870335466537012) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 8855301933377975222302) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 6789140486433576091660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104127525053) (lf 8707691955289546227748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843104910) (lf 113254932381712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691323553) (lf 8855446060660679245876) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 936836692953399310) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 9002839867066505691184) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 7379454317788934766616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028197523471) (lf 1004400585250062384) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090831) (lf 855774099891798052) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9961593089371192508422) (lf 107214463729692) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325255864371) (lf 1135006070465789980) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 8707691939896383438856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1071964474192019524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 864792845361676440) (lf 9298167906335885885470) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820701) (lf 7674611223571009454092) (lf 6241820701) (lf 6241820701)) (node (lf 1148553160883421374) (lf 129753378816036) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 417827) (lf 864783491727163408) (lf 417827) (lf 417827)) (node (lf 5704851525) (lf 9371873836529263165504) (lf 5704851525) (lf 5704851525)) (node (lf 9003074085041038983332) (lf 1044923084413141012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 9003074054247129382960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 89620398407696) (lf 22541129293831) (lf 22541129293831)) (node (lf 11068532859376584917004) (lf 7822284261949826400280) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 6510223439) (lf 6051162634893771505672) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 792727003643379754) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398537) (lf 139651063988252) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 1080977167783411740) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 720657313635139596) (lf 2023647) (lf 2023647)) (node (lf 135256306680024) (lf 7010510435711887654948) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119309428072601) (lf 1080980471888609364) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953559221) (lf 9371810772940340330536) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 846777894411108364) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 6789194546121779052586) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 954868679756480528) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 8855446071655795523656) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 6789167512429386874900) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359055) (lf 1062952878501363768) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1044949475376562256) (lf 1597573)) (node (lf 57728185999397) (lf 1080987063388209168) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 9372026976508780085344) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 846777894947979284) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812294652502148) (lf 131954482479120) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731369638) (lf 9371954879332323426328) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353743) (lf 828750301493657608) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 103366039699506) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801187861) (lf 1144021518340046878) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325399) (lf 7084360459103108497438) (lf 4228325399) (lf 4228325399)) (node (lf 14564270233) (lf 855771899526365196) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 8707655926492527198244) (lf 2056427) (lf 2056427))) (node (node (lf 10478164980977407000588) (lf 900803493189845008) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 8855337974269622157364) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 8707800028486463782924) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 134151828045866) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 127557308317776) (lf 1409392645)) (node (lf 128104984289445) (lf 1143997876691763224) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315529797) (lf 14161117196) (lf 7315529797) (lf 7315529797)) (node (lf 1135039063399416036) (lf 114359142055956) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 139277) (lf 1008895936929988632) (lf 139277) (lf 139277)) (node (lf 16174686377) (lf 900812289282998300) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632900) (lf 846767998537875464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 12349341752) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 8265042151815214858270) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 8560027917512914272268) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 936852087592583204) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123705863954585) (lf 138546786828304) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 9372026952319524274228) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564549) (lf 8707800029585975410702) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 1098981674983522352) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 1925291) (lf 9297915701458217795608) (lf 1925291) (lf 1925291)) (node (lf 100949364644900102929432590) (lf 14161428530) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 1071946882005975076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 109964249595932) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 954868679756480540) (lf 31339638464533) (lf 31339638464533)) (node (lf 680007) (lf 1044938476770623496) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 13959954512) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685041819) (lf 9372080983420424912926) (lf 12685041819) (lf 12685041819)) (node (lf 15101305045) (lf 93467883945996) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 96768163708966) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1134999473395925008) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 9371900858127027437632) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 10738630676) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 8707691962986127622194) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926082057) (lf 89620801110032) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243179) (lf 9371810764144247308312) (lf 12819243179) (lf 12819243179)) (node (lf 44535523123217) (lf 846753704886501384) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722499121) (lf 882798996190953514) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389090457605750792) (lf 878300893987373086) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973625493) (lf 1080980466318344220) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002143725928598) (lf 6493920523659648335884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 135255501242552) (lf 91270471270436) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 7969822186296669536392) (lf 1080987068958376032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551351550132) (lf 8265096200508301541416) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457348688) (lf 8707691942095406694412) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 9002803834970951778346) (lf 3490065) (lf 3490065))) (node (node (lf 1035920284480454790) (lf 1144019866924613648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 8265096221399022469198) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 93468420816916) (lf 16175145191) (lf 16175145191)) (node (lf 3539279) (lf 8707746009480191049784) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1099008064067895404) (lf 1597575)) (node (lf 57727649128457) (lf 1144046255204073488) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 1004384089891045384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 101165002326036) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 89620398440472) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 756691601501437980) (lf 1450033) (lf 1450033)) (node (lf 131955422773448) (lf 1062937482117349384) (lf 131955422773448) (lf 131955422773448)) (node (lf 1085498367650955440) (lf 1044932980823097394) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235091) (lf 900827139132686376) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544570687510) (lf 8264952079822667284510) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007709) (lf 1062937482385784844) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756268) (lf 846774597486788644) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960982613777399830) (lf 1080947480969019408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 8265069185507607035956) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 8781451916583824146480) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 134154378182736) (lf 4630683653)) (node (lf 101716705222793) (lf 7600770210677578252312) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249124504285802479684) (lf 1826976) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 138554573168868) (lf 9003074038853966594068) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9463480452) (lf 1134990677303123992) (lf 9463480452) (lf 9463480452)) (node (lf 1466419) (lf 1134999473395925020) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 6789167505832317108232) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662517) (lf 129754989854828) (lf 16443662517) (lf 16443662517))) (node (node (lf 253975) (lf 1144021519816441908) (lf 253975) (lf 253975)) (node (lf 12953526453) (lf 8265069173412979130398) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 6789149493632830849036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 12617809956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123156108132504) (lf 864777994168942608) (lf 123156108132504) (lf 123156108132504)) (node (lf 869299194036617376) (lf 8265042170506912530496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638241477) (lf 747685509006147604) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 8560226095687728234544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 2885984269) (lf 7600869289869380583448) (lf 2885984269) (lf 2885984269)) (node (lf 131405532684431) (lf 1540191) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 801732003874881574) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175854093) (lf 116561319460892) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716797751741415444) (lf 1144019866924613660) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974871) (lf 107761266884616) (lf 974871) (lf 974871)) (node (lf 2023655) (lf 1071986464424575084) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 1135017070347386952) (lf 84122774184073) (lf 84122774184073)) (node (lf 12013887643) (lf 9297969753449839362088) (lf 12013887643) (lf 12013887643)) (node (lf 794719) (lf 7010555458514021908492) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 855787294433984550) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 927840484519739408) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026930679425286276) (lf 9298239982621621616704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 6789140490831622602772) (lf 15638257831) (lf 15638257831)) (node (lf 3424585) (lf 12617924658) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605869320014209028) (lf 107214463729680) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11879637135) (lf 9298059816646293913624) (lf 11879637135) (lf 11879637135)) (node (lf 6510223433) (lf 76974940848136) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488242360368) (lf 11409817642) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 927848736225869854) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 1135030259721961500) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385241) (lf 7231790286609372577804) (lf 5973385241) (lf 5973385241)) (node (lf 8389615731) (lf 846770199440212004) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080612379) (lf 1144037463741677664) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956063) (lf 9298167911833444024360) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 855787292689154060) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 7231952432688632627242) (lf 3375385) (lf 3375385))) (node (node (lf 22542605918217) (lf 1080973869248479248) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 8855446074954330406990) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 7010555462912068419604) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473749) (lf 8781695115361749106744) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 107764890763326) (lf 1335443)) (node (lf 92919941079177) (lf 810731499300290584) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 1004396184787566604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 1098981673104474132) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403045515) (lf 878300893584719896) (lf 10403045515) (lf 10403045515)) (node (lf 4362477585) (lf 927828389891653660) (lf 4362477585) (lf 4362477585)) (node (lf 942163) (lf 6272631650169745866760) (lf 942163) (lf 942163)) (node (lf 16846332147) (lf 11946688562) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136316053) (lf 864790095440904244) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 7379562407478526738462) (lf 4362543157) (lf 4362543157)) (node (lf 679963) (lf 6125057699778824273932) (lf 679963) (lf 679963)) (node (lf 1711436585663037532) (lf 846777896021721124) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88521357582479) (lf 92361661317136) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421881) (lf 8265096207105371308084) (lf 106115691421881) (lf 106115691421881)) (node (lf 8929278100447367282850) (lf 738678309348737038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 7010591507102250238000) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 134156257230956) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 9297870665461944008728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124504285399777292) (lf 1062972118612672548) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 69826438324303) (lf 747687708834709540) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 89620801110044) (lf 1171471) (lf 1171471)) (node (lf 1089970077883973778) (lf 927840484519739420) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 96766150443016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549813) (lf 1071961175657136190) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 106115288604825) (lf 8855392005370522796062) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 6567806579146423091212) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123158188531864) (lf 1080950779503951888) (lf 123158188531864) (lf 123158188531864)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 828750302298963988) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 8707908134668730171440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 7315267621) (lf 9297969744653746339864) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125265038) (lf 1062965524495695952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 1062940782262845478) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398543) (lf 131954482479132) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025331) (lf 1080973869248479260) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777815) (lf 720654015100207116) (lf 1777815) (lf 1777815)) (node (lf 16577896633) (lf 6272640672762163413028) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094462601) (lf 1135020368882270286) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004373065187482) (lf 7822284270745919422504) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1843423) (lf 6789203536828359393292) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 12617826342) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682362613922) (lf 1135006070465789968) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302198343) (lf 8855365006862502707272) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 9002749779680795328532) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 8781713126461723738162) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001325701) (lf 107215269134352) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040468623) (lf 9298086838244058185752) (lf 16040468623) (lf 16040468623)) (node (lf 6510223377) (lf 846758102933078024) (lf 6510223377) (lf 6510223377)) (node (lf 132507192107185) (lf 855780696961564720) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1144052852273938460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272277) (lf 81373255860236) (lf 15101272277) (lf 15101272277)) (node (lf 17114833147) (lf 8707628904894762926116) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579275) (lf 1144046259834699888) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 9372080988917983051816) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1098981672567603212) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 882808892466692138) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128487) (lf 1008919572671741968) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 9372081009808703979598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145129) (lf 8781442893991406600212) (lf 16175145129) (lf 16175145129)) (node (lf 3408215) (lf 134152767569976) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1044942878306795588) (lf 1138821)) (node (lf 26940786647049) (lf 1080980466318344208) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 9372026969911710318676) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 8707664924895688933396) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803497552822404) (lf 123156241842192) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040419471) (lf 9371900836136794882072) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192721) (lf 765699906710355976) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 1098975076840013872) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190542357) (lf 1144001175226703902) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228325427) (lf 8264898036627138740254) (lf 4228325427) (lf 4228325427)) (node (lf 1843417) (lf 801728703997820940) (lf 1843417) (lf 1843417)) (node (lf 17114816747) (lf 846773497975144484) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 756688302966505488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2089151) (lf 8855301945472603127860) (lf 2089151) (lf 2089151)) (node (lf 1990885) (lf 7674728317161321299980) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 8707800044979138199594) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 129755526299716) (lf 1409359877)) (node (lf 128104447402121) (lf 1008889885857382424) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 1062965519932293132) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 9002893894868871446548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957195) (lf 900827138058944536) (lf 1140957195) (lf 1140957195)) (node (lf 62125695639569) (lf 1144001175226662940) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728659) (lf 8707601867903835865096) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 1044936279357980728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 1008905283517022260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 9298023791147809767454) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 846766899294666764) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 9002839860469435924516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627843072142) (lf 116553869918224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171377) (lf 9298167918430513791028) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1062937482520002574) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 101166881374256) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7822176175558769311768) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 1004403883784994864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 882795697656070180) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961593097067773902854) (lf 105564055535644) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 29140480991253) (lf 1144013269854748700) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 101164197019656) (lf 729159) (lf 729159)) (node (lf 139104664461493) (lf 1098986071956291652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819341491) (lf 9371954882630858309662) (lf 12819341491) (lf 12819341491)) (node (lf 1024093) (lf 8560054939110678544396) (lf 1024093) (lf 1024093)) (node (lf 9408965512754617893054) (lf 134151425392676) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351843) (lf 954855485616750608) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 8265096213702441074752) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449944167) (lf 1062937482922655764) (lf 7449944167) (lf 7449944167)) (node (lf 3178821) (lf 129754184122416) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 107212584452112) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351139265060618252) (lf 8265006119719660945432) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 7583965263) (lf 6272523563778688778248) (lf 7583965263) (lf 7583965263)) (node (lf 62129856716849) (lf 801734202898137130) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035244958226898321416) (lf 756694358199435294) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 103916265447589) (lf 1135020364117164060) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023623) (lf 6051198665889813790732) (lf 2023623) (lf 2023623)) (node (lf 135256306679992) (lf 7674593222366639472676) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6789122479188201341064) (lf 1144030864524427348) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980123837) (lf 7822320299542938452008) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 7010591487311040937996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 846773498377797674) (lf 3408145) (lf 3408145))) (node (node (lf 10847144904496058220550) (lf 1008911876090232848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 9371954905720602493000) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 846770198366470164) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408207) (lf 1098981675520393272) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 13960183888) (lf 1138823)) (node (lf 57727112224777) (lf 1135030259721961488) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 9372081019704308629600) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 138551552344080) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369614) (lf 9298239960631389061144) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353737) (lf 103364831543304) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 855781796473192498) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83418980840614172431630340) (lf 878300894658461736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7986470969) (lf 7379508364282998194206) (lf 7986470969) (lf 7986470969)) (node (lf 1777817) (lf 882793497290637324) (lf 1777817) (lf 1777817)) (node (lf 2072701) (lf 9002803831672416895012) (lf 2072701) (lf 2072701))) (node (node (lf 1279072873654419468) (lf 927825091356721168) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356228145) (lf 9298059832039456702516) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 8781587004781436207116) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 6789203556619568693296) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8781713142954398154832) (lf 2483134469)) (node (lf 101716168319113) (lf 6198817661073102192664) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436383245) (lf 1062965520469164052) (lf 5436383245) (lf 5436383245)) (node (lf 131957302051044) (lf 8707908119275567382548) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 237581) (lf 1008913529116033048) (lf 237581) (lf 237581)) (node (lf 16174817457) (lf 954855485616750620) (lf 16174817457) (lf 16174817457)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101521842143284) (lf 104466222415934) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2080579607) (lf 1135006070465912884) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 9298059819944828796958) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 8707601870102859120652) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 1044938478649671716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123708011454623) (lf 139646432673808) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118384) (lf 9372080995515052818484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 114358739402766) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 12617908272) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 3288686629) (lf 9371702677753190219800) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644899552838074382) (lf 1062972119954849848) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 11007164452) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892837519) (lf 113260637044764) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864357) (lf 1008911876090232860) (lf 64325255864357) (lf 64325255864357)) (node (lf 778263) (lf 1098981672299167752) (lf 778263) (lf 778263)) (node (lf 1040503) (lf 1062977066146562152) (lf 1040503) (lf 1040503))) (node (node (lf 10330573028832560988168) (lf 954873085252239432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12684976283) (lf 7084360464600666636328) (lf 12684976283) (lf 12684976283)) (node (lf 16980386013) (lf 6567833600744187363340) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1144006672784883728) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 8855446067257749012544) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 6272631656766815633428) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 9002839868166017318962) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 107212987154448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879669903) (lf 7822320290746845429784) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192783) (lf 7231754255613330292744) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1044928582776586282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605734408) (lf 864780749256523806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025317) (lf 1135023662652096540) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 6567707499954620760076) (lf 1777753) (lf 1777753)) (node (lf 134155989614776) (lf 6494019616045590200356) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 7969822190145161576584) (lf 1135030262339436640) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 8855392010868080934952) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 8781478918390379118604) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 96768432144426) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 927851479636181008) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 8855392031758801862734) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 6567833605142233874452) (lf 15638257865) (lf 15638257865)) (node (lf 3375445) (lf 9002947957855609290808) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 15839232108) (lf 1204363)) (node (lf 57728185999369) (lf 1144052852273938448) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 1004400582565707784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 855787293226024980) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 107212584484888) (lf 10403029131) (lf 10403029131)) (node (lf 4362477609) (lf 810734797835190300) (lf 4362477609) (lf 4362477609)) (node (lf 131956429430990) (lf 1098966279136378888) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085497268139327664) (lf 1062947379332612146) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117110136283283) (lf 954870334661230632) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512781245633052694) (lf 8855247890182446678046) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 761883) (lf 1071944681640542220) (lf 761883) (lf 761883)) (node (lf 1711436586065756252) (lf 8707664933691781955620) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777399822) (lf 1134990677302771728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 8855364995867386429492) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 130851279847436) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9002812845468741419056) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 128105521225897) (lf 7822131139562495524888) (lf 128105521225897) (lf 128105521225897)) (node (lf 12249052440094292082700) (lf 1004396186398179364) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999))) (node (node (lf 1155210) (lf 1135014318682636312) (lf 1155210) (lf 1155210)) (node (lf 11289920812058490978322) (lf 1144006672784883740) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 121510330671253) (lf 6567833598545164107784) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 134153036365940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 188423) (lf 900827140743299136) (lf 188423) (lf 188423)) (node (lf 101716973658265) (lf 9298086841542593069086) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810525) (lf 846767998806310924) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 8560145024297365651492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1008911880453079192) (lf 900806791724777488) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869298094524989600) (lf 8855337980866691924032) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638241445) (lf 765699907515662356) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 7315218469) (lf 7822230218754297856024) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297862) (lf 1827004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 828753601639153702) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361898509) (lf 123156241842204) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447603) (lf 927851479636181020) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038938879508502) (lf 8560226073697495678984) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783987) (lf 1099008062188847212) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 1144024269602144328) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845791403) (lf 9371756729744811786280) (lf 16845791403) (lf 16845791403)) (node (lf 778319) (lf 8707655913298387664908) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 936852087726800934) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 954862082686615568) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 9372026958916594040896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 846766899831537684) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 8707746006181656166450) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92919001325703) (lf 105557411520528) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040468647) (lf 9371846792941266337816) (lf 16040468647) (lf 16040468647)) (node (lf 7583965257) (lf 720654014831771656) (lf 7583965257) (lf 7583965257)) (node (lf 13577312604388730732592) (lf 801737501433020464) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 954852741804097566) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 1144037459110920220) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 8707529812508821061644) (lf 6510288969) (lf 6510288969)) (node (lf 8389615723) (lf 7010528450110397169700) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 1135039058432458864) (lf 1946378259) (lf 1946378259)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 882808890453426188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408153) (lf 8560118005998136262698) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241189) (lf 1135017065582231568) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 9298167932724164952142) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 7231916391796985692180) (lf 15638241481) (lf 15638241481)) (node (lf 3490133) (lf 8781713129760258621496) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 8560226103384309628990) (lf 1597587)) (node (lf 128104447402149) (lf 864774695634042904) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 950360685840629772) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 12617678868) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 864774695634100248) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 954849988058529820) (lf 7583834161) (lf 7583834161)) (node (lf 679955) (lf 6493992579054663139336) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 103366442352696) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 878307492533633076) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639465) (lf 7600923336363444011038) (lf 3825639465) (lf 3825639465)) (node (lf 1007691) (lf 6272631652368769122316) (lf 1007691) (lf 1007691)) (node (lf 139105067245757) (lf 7010591500505180471332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014166282391) (lf 98959536390160) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691421873) (lf 8855392017465150701620) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 747685508603494414) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8560118009296671146032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 9371657641756916432920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285802430476) (lf 14161313828) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 69826438291535) (lf 765702107344224292) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43431850270731) (lf 107212987154460) (lf 43431850270731) (lf 43431850270731)) (node (lf 1482805) (lf 954862082686615580) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 846774595607740424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 1098982773421408318) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546515) (lf 1008911880586788928) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 9298113863140357341214) (lf 12953526441) (lf 12953526441)) (node (lf 6510321693) (lf 6789167508031340363788) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443678942) (lf 114360215797796) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 303139) (lf 1134993975837704208) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 103364831641620) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 8781695110963702595632) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 7315267597) (lf 9371756720948718764056) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092016033906830) (lf 16376291444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 1071947981517602854) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175837705) (lf 138549404860444) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996995749) (lf 1135017065582231580) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728711) (lf 6789041407241773760524) (lf 1728711) (lf 1728711)) (node (lf 16577798329) (lf 6494001601647080685604) (lf 16577798329) (lf 16577798329))) (node (node (lf 88520954912905) (lf 1144027568137027662) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065121946) (lf 8265006128515753967656) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 8707664920497642422284) (lf 1827023) (lf 1827023)) (node (lf 3211535) (lf 8560226090190170095654) (lf 3211535) (lf 3211535))) (node (node (lf 1026913085091496068) (lf 1144013269854748688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302181895) (lf 8855392028460266979400) (lf 5302181895) (lf 5302181895)) (node (lf 62129453998121) (lf 90169885884436) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 9003074055346641010738) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187370117) (lf 109964249595920) (lf 110511187370117) (lf 110511187370117)) (node (lf 11476983951) (lf 9371873814539030609944) (lf 11476983951) (lf 11476983951)) (node (lf 7583965201) (lf 8707529810309797806088) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 882802294725836848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944596496403) (lf 1080953531370700830) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 6641584558137745408030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 738678309214519308) (lf 14564368585) (lf 14564368585)) (node (lf 16980599027) (lf 9002776810074652622884) (lf 16980599027) (lf 16980599027))) (node (node (lf 1302683) (lf 1144052854756982908) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 7379562419573154644020) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 12617613324) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 1062952877561839658) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 1080977167783411728) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 8855446078252865290324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 9002803822876323872788) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424599) (lf 882809993186279486) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p34028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46be36485510e5546b6154839aa357041c0a651a98156346a8bdc55b06ee45ea8d3c0ab1a29469639b91190ad5159e2b1838920a1130608e84c0890313dc2408566a347120c0348cd8a3431bcc886519f8be6465c2ce517586ce45d28cec1050311466e034814aa33313748c751978c4e1c0439351958b6e07728c7c563231d45ee379917b208d464e27b84830ad1464627284eb231f0dec828518d8aa213028c5c85510a64442884c53f221144f63dc87c110aa204c3c58811227a0652853c4a1214d4626884812f102a06543cac7c50f29461e1b48eb8a30b14cc39547b5907e1ed28c1c53f09f244240a69181901a45fe41f8778a2fb1b54368859ca2f70d6c88651799092211c38c51778de6440a8bac7030e55304e05584fb00d20f74609814f22e7135c3ba88550ff545c63dc87c110aa204c3c58811032a145c2b550c5a18a0652881c37322064442860d0c110a545be3dc8392a2db158c8b64ecd89063b328b6c38520a1454e2ac853f22a545ae2b19169870a42c28b3c5610706068c2998740a24f449c3c551658e0e1c142ce5163807e04848b0c0170171457e25287050d411dce2508772a2bb21543c59052a28315848a0515b894213028acc53d0aaa1ee44048845072e15b43368718a2af128425e5155902620428a9c4f9224215aa8a8c1310299453e0c4914da19e1dda8a5c175025e42d40ca5149a0b205328a3c5610716193c3a2408d82820f94276408b8116001404651458e1215841c58740a287153c395514187161d12869c5f321a544fe3c588550ddf1ee41cb45d18ba216c4377513d899615aa89dc1611fd144e635986bf226f194c32a859ca26b1ad4360859ca267193c39f512f8da6158435886b90dfa44ba898c10721b7126c86d512f8e7e44b632186490b3944ae2aa9049101221543c59046a253143c0b550e18ab24382893c855101143862b5880910aa1e2c42990e0a203156488051258a9643fa871c54b21c5441e2ae9106a1cf13d424d90e6a2474124890c395223f204440987c0a23b142c2fd86eca2370de41d851199012445e42a8852a22b1bcc824880910aa214c88651138de644462ac86cf06e61cda887c3731d8144362ac86cf06ee1cda885c24d0b39438e1ba90e2a21313e42b551078a0215342bb51058e6e440e42988550f720e52880c53d217243ac42384c91092202c2b550ff8d9e0dcc87550dd8aba437287ec3e1083543ee4248846a1f3212c3f984b0a1ef202c82450f58fee204c4278716a1e702ac0348c62a1e302ac30f8d1487ff0ffc3f8c7f10fa721243e947f3907e1fca877c54521db126c27884b10bd64122875c5590de642e439b90e9908e212442b50e789620534872c7f110921dda871c5590de642e442388490f1a215c870c19509aa1cda86fc7090da615841be8740a1bb141c86650db896243663f9883f0f06062286bc5d10e7d435638b856b20db41b442350d38da615842f6859d0e0e190c39f50d18d621ae42ce479390261e4a867c8490f0143362a78576a19713ac37450c980c603b2863c37120a643161ca90c38f16430642a87b8a17f1c2485ec387217715843698740a1731bcc38b50b782ea414c85ac18921671e2c42a877ea16304ec82850af8da642b6361879b8a021ba22ecc06f0f3621043ab45d78bb2175c276405f8392176402f50ab8b6218ba05dc7210b7218ca05bc0b7000e02ea854c4eb02d915ce26c84db0ae5429e2a684c0a14b142c30086ea8f9b201c3e650a3a1261e5a850c72106d9427e1dd84ab079541060e69040a13b13fc27646ef8cf2180a02fc05f03d9185602386148dcf1b9c26d86ee8307060c0c0802090730de41ac47498e92000a3a5c74b00051d363a688390d55426e41c8843103d426684686329077071c02282f303c5209627f84c08f5b21043d6477d829e1d563aa877c8e631d4c41e47298e5214ac39843d9877a0f623e5c7cb104a20ea84bc6990e9f1f2c3a7883b0d5542560e3804103b5424e420879aa123071c02485c303c1423e315908d8c1a183c29a508b838e1a7c2e081e300120af23d2c79d10861e92844c3bd0092170c1ea47738a02130a3a9c7530ee51e8e42087a2a10f184431747af90861eba31ac1c70092170c0ef46318c62161431a50858386013c0f3508390aa1e2a840c04d0b92079a2b9c55d0ae61cfc29784568faf20bc3eb4ca583fa07c4652507f8aba141c2bb440b8abe4192200c40b080213b283ec70d0e16167283dd055035210760be8020882f107426c84168c2b0ef425d85bf07b1184e30a86130a6941e6286816ca0ef14340b745eb901617a642487f08afb17ac2be85e8a0eb1514257818720e71fcc41f8782a0e314fc0c3856920df1e04836c849101541ae2108436884f109c22f4e479c8e08a473f506999fe08a46824241838e0724120506783622a62267c4d5099e1cda832c3e108b9418e1f0855d09121162830c7090e85417e2a6854f167d4176143835ea0b7053c82cc78b10aa1dd282bc73706b71e4c409885c82e3185c29a416782e213740b3435986b614cc1ac5055827e05ec0d450538ab605d4825505182fe068a827c4e709b641360418418a0970dc482350498aaa13c429c856aa08f04d40ca50458a7611f421b50438aaa121c27c856e813713e42b34097812e026c29a504181f20af281fc03f0165) (ReplayFast.packedGroup 6 0x41ee02284c2a0eb1b3c39a50718d46186c38950678aae499a25ec4a109793296195922c90ab143c92747518a8a1d42424c5552305210e2aa91709083156c8a5483f8a8a44c241ac555227920be1629096904f158c83d4823893641d240dc55520e1206629c90ec902f152c8ce48138aaa464a046c5630119201e0fd8ca48e7b080c840456f835a419a0cbc55b032d0ade2aa856e838b071415b41e78382079a124c1c304910f2e1dd83ca8893155c22444b1893612c2256c49b095912ce24d84b28adb15542b647378ab21cda0cdc55b0335064e2ad81928333156c0cc47398ab21ce239ac5590e69113e2ac873c889b155c227444b8aae1132223c557088d074e2ab844a837f06fc0e9476d90261db23c3c8130f0d200642188008e97210c3a547c990861f223ccc8430f311f7e41787de8f5720bc3d5476b905e1daa3fec83f0ff91ec641f87b08fff21243ff47dd90921f723d4c8490f511a6e42a869a8a4b215429240f390aa03ca3dbc7b7104d20163db88228f9f1edc3e74761900e1d823adc8070eb5160642085808e9321043a4469b906a1a6a2c0c8170b01200e40d8580900320642c04525900614923ffc8050a49135e40084d68ffb1ffc26b47718ffa135a079c77101e512062aa8480a4e304d40cac55b032949be27c85698aaa15a2936c13b03451cee2ac873aa097156c82551cd8aa2473286bc56121ad41962459064a163158c858508b85c6422a830c56120c1109e2af842683c7071c0f141e1838e07821e8c3bd07a10f5e1de83d68d43129435040fb894e03ea0eec1c703b9077e0e381de83b7071c0ed41ed839207b22bcc55d0af115de2ae85768aeb15742ba44c58942131225fc4a1097d130e25084c288530f0421443d3877a0f4a1eac3bd07a911662af84588af715742bd43e9877e0fa222dc55f08b5115e2af845688bb157c22e445f8abe117a3a3c5610e8d1cfe2b0873e8e8715843a142bd839a0af20d3c563034d06862b181a0a0a3158c82841a38ac6068a0d2c56303491d062b087408e8b15843a250bb8dfa42ea8afc6d722bd41562b19054a4d71774373519f8dd21b9c8f786d1233d06a62b181a8a4d311ec30f9030a45f187c91752678326148422452658c62498e30f8ed8a4c304c404dc4f90aaa053c8c0809a8efb13e4824877d1029497e285925d8bf61b928f3c0370109473625086c523cd435e36c90d69e3b0b441698f1ca1f31a9c87c478b8f1621548e6525b8aba142c247857aa3d7155419391eaa4971a9c925525982ea45ea92bc84f0fc3204c3f050f98936152c87c47f78fee213a92ac6a30dcd1f4e1ee906b07f61f4c3ee525382ea0622928c6f30a961c5a86ac55521a943e638b810d21f1493e369833b0dd21bb435a90d2a49b1fc41fc51098aaa4422925c54b0ea115ae2aa856aa49313a420d5247835a05aa423c849108e1c5a922c55b025e06528cac1c72329430635e86e8872743041c952418e021bfc2ce47d5907e1f52903d2070dcd1f1631492408f131f143c452438a9e46e2920c6270b3948fe0ba9046a0cb194483252338dfa48ca429c8550ab2214c39b50cd8aba4332919c5610c9e48ca899c561226548f60558c74a477182c31750e1a1c2132c91cc4c920ad48de35e923586761b9a260c503098148ce1c587428fa31f943e850658ac6033c83244af893612ba918c5630a9e14240d68576a45f108421d44bd897a0f34317522d820a47968fe839a8ef347943bc522b8aba06cc2bb5229820e439a913c06b01dd430e2ad90c2a44b433c3dd522387ba0ff2910c7e50ec9474e2a491d2a43f03f48c6c501231948762a88150a4370dc4908521986460a941cc42fd838e0bf290bc6d30dd148160868188a1b70bf490282fe8ea3043486d40038006201c3a8521586460e62909c7032411484629f81752313156c8c444c18d921302907c12f029948361ba8394a41745744045209870e47d2903c6790e51411e2ad8377208d1e0640588490f02062a902c04503bd480e8678766a3cb20fc8f251f38a9247ca3fbc8130fed1dbe3e2876ea40305248bf87688fcb21543f241518e060da435e872a829305442658148a2d315740d69168a3eb15848fa51ff8a4614540c451fd829a47ee8bf87bca31b12848c651f988e214fc2aa842123ee1d943b58855105e1f944078449098e15a28fbc0ab08d203aa8fac64f0e8520b6417882ca3e702ac0c750cb89ba432a8f8c535232e10a28f7c6d50bda1b928f6c4ed0dca17ec1f451eb8262460a85ec703217947a638183892175479e1e684bca3cb1ef41cd4825894215443648824a3bf0cec35e872923be1ba28c6c6bb2319478e1918394a3c3158c0de9050a35713d48d544c18942154426051df8c52189c8be48119022204c3e0839aa3bb0a8c1cd51db8916102a862c55b2189476625084c0a3af43ec3dd51d58a9604148ce914d0299415e2ac9056a20b156488251d38156061a8e8c2af075d473e35b859ca34b155429e86f3234947363bf818aa3971e1c409884ea0af415c0ca51c98a5614b41ae50c3832a430c1cc51c7a1820e5a8e2c49b078a12b28e1c03701691ece42a87b2a383194c8de51bf87ba1fee42a87fb09ad46f636b86d90b3946ee291910ca373157424785050ae91f0e3e287c2a36f216c3f5c82f0fd546d682291b38a42062a8d8c069029d)) (q (ReplayFast.packedGroup 6 0x45260ba9148a5ef0de41d95167a5ee15dc26d84dd22cd4bde296852b07064bdc1c18740a82715642ab8a02a82304146e6540f8aae46fa26bc7d709ad50360838dcca45315140989228a81705d49225409815615240c55407819e0692873c10921cd50162c9862ea6cf15041e29366a1eb43d42584d599ab209547b654038c4a1c62a00c4dd0aed4ffe9ff940328023d9aa01c24f04b63502a00c2551aa54ffe7838ef504a2349a6a5c24f04b6352a9fec0f502854fee02293f98b82078a9e4d3c902994526097914924894fde034809aa23314542b5440f8e7644642b44403881e100c27653f58a7212c29f9c7dd08754efe2d993bea7e3406c7ea82c91e694fbe2de81e2a7db2cfc1bb8c08a7d70f1425753e98fee42e29f0c0c327c1439e2a190e6a7cf12342bc53e58a2e145482b53e38a0a15da9f0ccdd18ee037c6d153df87c2122c20d53dd890e15b2929c53f24a54f6e1b8813510860e529ecd39d0825475619091d4a7af1e2c91f53d5820a2122363c6c70e51451e3699146a74f04149d353d381564f461e28d8aa79f45fc8d5412b8bda1b9a092c12b0012049240dc47d0156206a9e6c10710914f2e841923ea79345fc4069048a78f142c2fd8412990301a464050e782621a9c87353c586364cba9dbc545276e412294fc4f3253d4f0e02080b0813f027c01053c18d7a1b9a9dfc5b10e514ef6067845ea7771bcc87c48019002179a9dcc1070a8a44249dbc80b219e494a9dac48d0ca21a52873c32121cd4ece19a93b186ca4e429d7c5290ae94eb61b586bd075e4eae9cf8728a75311f49b953a7864205329d2d04927474b2c40453a180b2479a9cfc6870dcd4e7601e83d8a7370f0429a539985620eba1bec37d272f193c8305395a2aa41229c9c6110c654e46157938f86f20eba9c6c5390ad14e2e8939048a7131a8c8ba53878bba19d29c2c4eb035146ee2f790d090b321648dd53838082078a11dc1e904754e062dc860b0b394dfe384835ca613030c98481d2a6fb1804376537b849a0d7a9bcc0c301d14dde061819283cb20348bf88090f6604c40a6814f01fa018c0f242ff85560eba0f2c2ff04860ad40f28316a6eb081c7d3537380ce45c2411d15b22ae1c9c08d913c82fb0f140868822819700840be80cb03414c1631d86f3222e4c1439c80bd06de069a9b8c17503294dbe055861f1af54db61e29026a6d7043470f536981864ada9b3c4ad253a10fa9b2c54120d64a7425653638fc221729b0c13523421b3c3fe8858a6bf1dfc84187e526234c440c9535da3ee198421d535b8a9e05429acc5bf07a14d5e8aa856aa6ab18a41ea53538c9e1d129a8c461269f139c20d534d87c2115a9a5c80b2527433c87d9292a693147c21d5347a2aa15b29a2c077027a4c6a292c4210a494d0e36886a0a683136c2758168a67f171499ec04307a54cee287834326664ce6275816aa66f143c1a1919ea66b0f7493953338a1e17f41a186eca66317f41a186e6a5434a84258532f8bfa1b9a996c1a92657032406680208e5f1c0c1b4872e80c307a40305329a24e15a2993c6fd264b1b4c39f53238156361a990c0cf03514c7e3679294a0eb18ec83a531d8bf2167298dc50f068605b298cc5c307b14c5e275816ea62b1fac4075313827605ba988c4d308914c3e2329272a61b0f0c20c530b8786499a984c52103254c1e1f08496a60b445c3f286f30c761cd4268844aa55f4abc83c53038caa194c8685301a19e061a97fc4e708bd0ffe1e2854107fe12ba97ed13104894bee8bf9066a5f31d5442852f789d6068a97ac5fd06721b9a979c3dd0186419c3ea83fca4fb042493e92eea5e31f541fd52af8a1613a42758419255e1baa977c54302121a9c25852ed8d76455a975c0bd03514ba621d92e78fbe1e12972c6010bf20f52971c08725c3004409052df8d860ce437452dd8e121d0296dc7eb0f214b663798734a5af139c37652d58a92433c3ee818725a7148421b52d1a1ca0522967c51f0e694b3629187368497092c1af408181020f3c20a52cba106445c8ddd1bb208d4b262ce8645884a191422b52c78a3a064a962c17f03514b0e00b81208fe31fc425650678f1e1fa483352c18fba20ac33952bf86ee4aa488652bd806e02d4007808688a7184c2298428a57747bc920872aa57304c4190814ea55f1a8c95752b787ba112295ac5e31003200440f52b3807a0f4a958c5b90c594abe1e184aca55b153c2bc4095812a02e2955c54f254d4aa642e879303314a9e2838574a54b04bc0ba8192a547194422d52a18bd2202c2b5529f878a12bc21a929d8fbe1fd294dc4af0bd24a664058568a49b15041e2924d095d4a5e09f8020a52b1bcc39b5293a3fe1c5a948c61f0ce5499e285860124ce1062425c84b0e2d4a3e2ee86eaa51b16fc1ea528b8a0e15ea944c42108914a1e29084488bd715a42f584b0a50b04fc07d52838ff61fba8cec36f0351200e2a4810723560f148ce40038006200a940c5b507a949fe27f915aa4fb43940a5527b8c3e19c293cc0490b86078a93bc64d24eb1bf439f52738842111a933c4e70dd549868ab915b023e0f52927c4350a3e1c62916c04707a9467687284aea32716d41e8518387c2104a840c501210145c61939260a29700f489ec5bb07a944c601c803d097d43b607e84c2a12f16e42dd86e509ce104a840c54d0ae9) (ReplayFast.packedGroup 6 0x11ec23389fc8fe3126c2a087fe80eb234c46a802080e71fc41fc400180e6000403a55218ca24d32a8fc63b0e7646dca11551d92062414010551b870a50daa00c1a5034e14b4a0055198ca2102aa54c63b08ce19ca9f5c54127d54eb629f9454a4fb13d493e53a782624e9a95fc135257d0ffe27983fea49b13cc92650978b62425a5eec47b17b917ae29c85eaa5bf0b44a54469b866a4eb2040c4ff0101127e28092de81e7127c079449d893a1a6a871c17521c5543e2b0950eaa2f0dac87a531d8b7e4c729d0c221274151fe09d947ea78702649e14ef180763bc2a8ac507242d4bbe27a92eea53713c429c929a8e8704ec3a154e989fa53a2a3bc50928ed459e0d79166a7f70be49fd51cd89fe47328afc2bb22bd514631d94510e714ede08693b6a1c31bcc1ba90e0a13b06c488347438356463a36bc6d90dae4594896874288a7128484e40a18a6a028422954ff88fa10fca7f938caa27492c29190f8aa2305fc0d0550f89460efc28786d309d94d8e1c090baa1eb1af4394502b8c4a188c4bc50298d4e43d2709c46726c5377627e854d22ad32e68148fb50cc240aa657cdd31c260b046ee4c9b8456077a403c5330e59081e64d8cb9100e3ba41038caeaa1b0ef41df850d083150d6a1a9076aa171cdca84c4d50329541ea828f7904ba3d92a82c24f04ae3e82a81c7030e59413628683bd077e17fc8264cf5815633d2a80c7030a6953fe3ef880ea9fb35446b682531a7d32e664d8cb91e1607d47a553c7877a0efc9e354fb8a721e049c654f9845a5372a7bc501097d53d61a09128a9e704342a290b6a9e31af4287833b242d53be1e2893ca9db255c1e28968a9d711fc94851838916460aa74c54d097d4c7625d83d6907f17c498e471d89ea20fa38ac7150a2a1c72a73d4d70dd55396140823ca9c74e8c2b651898a2a148c8c440b5800a003c05a54e196ca0ddc58054df8b760f62325c64b0c8e167239ec1cd03960d820e0c1c10e79520e0209482a9bb16dc621c04103bd30a64089048983b310c60e82571851310e12a8261188530de60d8c3704b230f2a6dcc4704be313aa6cc699038952d6a5a8c34a9af16dc11994cd8076077a113c227299952d61c694b4a9ab163431754d38d0e0acaa68c4210de65242a67cb21078a2c72a66c5d5299701640f654c980720222851d0a3297d531e27b8bb2a98b0134a5e54c38cca53062e385e4a97f013ca5ec5cd03cd52ee02785c903cd52e62b682b70a26131c22454b78dda1ba42f69134a71b13c49c654b58aba158c0dc54b38d9e13c48d254b183ce52be2f287a1900a1e82a56c5090aed52ae28786eca9530b3479954a788124222a52c3dd08d61122a51c509036205aaa50c69f0579527e01b8094a93b0b341618f0297bb119423a8bdca5db38b479f82cd1fe11f66280855125d90ff63ec883307fa19d41ed863708bd4de62349378a93712c483991d2a6cf13cc9b354998b6216e4372549789ee11ac2b4409d81ee0274010549589ee0adaa49c4c709a615a48938194a92311bc31d948fa91e1cd426484d10ad24c54223548f90b621743f59155088e131c2b44f079aa63c1c1308faaa91b17e4375440d8dd605b41eac03d0b6a10341ea548b8c2216f431742ff867e0bfaa44c82d101d3c660058019016132ae2dd85bf0e51326e655820903fa085464d4cab9e32083c0fb8caaa90f521c7d74f199e32327aa43cf3504b635faa3dd47b1e693bd6a438ef51a82095c6934ef584b23bd2a43cd7b1e6209547bf548586620bfa05cc01b001a02e2a41c5bd03bd17ae27885eaa9031dbc40a547f8356068aa3ec0ab01dd51ee6bf947984aa3e0aa3bc1b1219951d62e081dc9deb098477a54739f323e9c16282c305823f2470093fb1e2151c63bb90cf03093d0e77f8f4304a63c3aa37c2c91c7551b67888d3304be3d12a35ced904b239d2a34c2c11c9d3f3e03e807700413c661018ede9e273a841608e449de308ac0ed4e039c063bc47c9824f1e2d3bc612982571e05382600b81289c073dc47b1825d1de1374e7018e091e320b446e94e09859e0b347044e039f9e380c1698f12a8cf519c691824f1a9d519e12a82511e05519669e8f6304b63bc2a31c5bd03b9518601f8128831f1524057818c830b061428b818e8d8b154431486c50e4d517e29d847b0ad1517605b8d1a8087010c04a51b590161f74867853f2369516e05b8d7ea8b301142625457808a012425f5455a74615aaa29c36f24214fce9f9880a8a331e443f5878f0ab6030c1ee87fd0a321122980d3010f19514628f8446a6c7108431d843b26c61cd2a27d259146151268ab944922b551361d48576a897456c8ab80f92893011c09054478a5614b41af54458f2648fa22ec45d08b613a429881a8a88702ac6c25441807e010c25f441d82f6069c0d28141083946f68de8744a87f01049f751c18e8247043a153f789064fdaa1ec4f90ad550ee7dd80df1b2150e609a817506ee4e2c0ca52998fba4a62a1bc17f034950d626e84e9083150ce36791a482f705ec09f81a2a8631a9c40c52a18a724a82942c17b250950be1bd81a4a85b04fc8c7542b825e4f52a14c5e500de509e3ad8820a84b04c49ea445188a2125aa11c42103a550860868dcca83f46cc21d541d8a5e1d0aa0dc63b0e7550660c082bca52f050494b541781563392a0ac10709ea))) (q (q (ReplayFast.packedGroup 6 0x66429184ceacbb0a5cb2dc32907355966238856d2c462022a93c31d2a4d4f6e18e93daacaf0e1c3a24847a18a0e5429188470f7559562fe86ec90a7214c3dc5653a106445c39c873b0a4654228acd11722b144662e086ca90870dd43dc87c11086445c8aa9119099d594618d86eaac9f1bccb26c31d2205592e12f8d26ac931b543765647901215b2b22d1270ad92d9e4e3806916cd590e02281e2ac8307ac121563f8b721b2ab1ecf29075a3c42b1dc6f30e3158e635190b8894f129c25282bc8b03160435454518e761344a2856378da6485cb1ac6e50bfa0d12b19c4f9064a4f6ab18c3772c4554be1938b6086630cc4a97562980ce58a2b17c48726e549168aa8793287a145c922505789f204bc1bb86cf28aa462428b9056ac5b1b3c82b562b8bf6105a8b8c06d22e15856ad29614ac4f575cb135629864e053ab13c5f10bf241f41af835d049a0aec41f56258be61b9ab11c7e52106030c943c199032e134c943562189f25692b0fc335075d581619b9604ac3b020c0b6561b8c4a10eab0cc46f13f54e6e251939aac2f0a740755615a0920adc50484871809584e24382b6aacf559c404561193c22ec62388bb0ac1f3c047a282591a6511ae241846b13c5583629e90b8aa630734a98560b93d613044f25609a0da1c62b03c6210e3158160419078a92f018c0b65399867e4e62984d4972611580e3e4881ea61311c498455bd818656f2b00c2a1090156f6984949789a6112a988c621054219da978c3792af93d7e21080c326213cee23592f1292d335e66b8f3b03ea3d7a1adc3372b79066e1ad819a847f0a2411f55ff83a23ca298bc4db262d092e0c1824b004157f631d8acaabf7041c25855f98016007409055f78ffa2032afad15b098a13fc84455578536555aaf9d1052bc7578c1ca531d808e4c72af8c29f072d57be1308e82a92b0dc4890530f87ba525440487e5261d4d5e9ab87c0abdb01140ed55eb8f760e6aaf4cc991c9e07d473140fb822603eaaf3c13506e20662af2c799037d578e3dd90cf23fd57869059048abbf15148d58107229d577614b8a4eabb70a9433a55d9958e042457855d7839a072c1ac47418a561d021fdc3dd08c60feaaeac38720c1574e146828f00b7016c0f655d18b7616e48ab55cf8fda1e540c955cd8c6e4cd2ae5d5c92b764b9c99c55c98a961894add95c7a3961c62ae2c6a30985570e30d94fd04b2097c7b2505b825e416c0c950298a8640a2ae0c397244a062a3d2c7a5049156fe57783c515bd060650483c513ed03ee0c080faab7b01f408c8166a1870dc441bc135218516062c08836ab771524adc50638a52418aadcc0af031556de2c48020ab6b1f0c1cb49cb852e0a7414f89caab670a741cb55b18152062aad7c29f073556b621a95abaae21c4a89fd13f032915ce2b9864d091a14a4295845709ce1cfaad4c61f0a9602ac23f818b26931e143c487df10a24d2299ac4632669569e21092e7086d4bc6978880cab4b14f42b55291853e4a42ad1c625015a4ce4ac9524f8a8e493a9afc0c308424d7c0c5530d87b64c32ad0c2a507354ba605592e92811567e1e18416ab3b0a8c1cc559b8ede1fe2ac0c4212b0112b62a084acab3310849f3558981861084ac455978b760f42acac61b0875564e2a39402ab231234840524d87ba49323f1c47f015a1f8c9f3558f8c463452ac6c5052b1712242ba558983324b6cac055878c2e10a2ac2c46920d5560e31b8744887b495c21e558188d21122abfd57108794da623c842126d14e5e1c39396a14f13f485347e381d61dbc3f1557d8e06421c1af557b8eca03b2abcc4fd28824a32abbc0ad1b294f6624483e10a0a4f64a9655758fba4f9aab9c7bd07314f9e23f80ad0c4610ea2b9c64d091a4f9c2b98574899b156c26647ffa25a1cfa266c421018611a4a958193099a1ffc3c6557187861a8c6ee5029821240a2ab7c24f1e6955b609a90c4aad710843f845d9838201342ec5179852e0e6a3d7c7bb0a4645e20e2c79d0f5e07122ebc5d703d955a6523806b1321559e88b873aaacb019c64455638812101c122956180924c62aafc3d307a2422401e85b5048955760348c98aab732ac1e85559808a0782aabc6230ced555602293eea51b13f4853928d29d1554e3119405854202b46ab443f8b0e501221cc4390a2610fa940c407250155462e1883aaa9f030c224554d80aa0212aa4ca87078a29da754d5491d51552e2e08c42aa93371c0a38c949fef3e847f986651fed551e2dc85bb0989551615783b6aa87119415b55418b82078242cc78f10b1114e2af83e108a554fe23a847d131954660e88f348917122ca8c553d87c6176a36bc6d726a554ee23e846513f554e615783b2aa6f1894056843aaa43122ca90530788324c1c20b5535878a409222dc45b08be0f8424c55338c4a1c52a98c1c705f527d623a89f4897b13fc25e552f83ae0c12a96c505091243f2a95c4210186064c96d8448aa530a741cd552786ea43142919104a6931c6499cc51526913f1630f87149f131f844184f6d877e128c27644818c4619ca15cc53b090103ee15c80fa9e873d0c7b6825d049e3e227b6cfc504ae3db207dc13901f50f9626d933880c30f940305525a8c607742e0872699d333a463081fb19d93ea667b8ce704ba33b26f9cfa91f5a12ac6f9552380aa00dc04449fd88fe) (ReplayFast.packedGroup 6 0x269c0d7925913714c861bf953893f702dc31280af1a2a269c28380af0c4a15ec230854b0e1e18c4246868513f61b9c21086a323bf10ec38dd2570e35174e28383350a9e0daca8b86bd2ad2174a04ec09d034d419628791de8e8b4c8450387452dae269cb0a8a052c3215b42b5910909ee26444f885fb246e275c18e90c713724194a9d5619a642281c3a2961914160dcc40a87c3072a0e5cb448325063a17f44c8923713ad4c86b0c8a0b06e61b3cb5989912dba202488b92cb0e7626e431d813b02fe0e1499089faadbb5b5cb0a8a052d9f11ec2b656b3adae58645058373134e28141929152ac331d14b6b8a0521760dbcb6889b92d9e264490889a6ac2b5b5c502853f134d4a469ab83968e8b28243a28a0b2dae281429e9291132213e42b58809222e444a9a8c6a324a14a46504874514161bccb6b8a050d9e444cb27910306e6469442f89d706360c8c27b87c3138e27c49a883968e8b4e5c50396d7140a1d144c884f92c2a20543e1829f064a0e6a3a2d397140e28243a289b92dae28141c3813b258a033c4fd846f0a7a5acc407882d0da6450431b92908e8b0e1cb6b8a050a7a1b4c3a289a70cae414c8939618ad9f53c4b6789d6adaf5b7450490bf14165b5c4dc9259134d5b762a796dd2dae26e486389a6adbb0c740a889d6adb70dd41cb92cb0f715b6637996c4adaf5b4450596d714121bccb62916913215b5eb688a0b0a9e054491889d7134e2644b6ac32b020a5b4e36783732be55b463699144a1a7434c3829324a6a3143c29e888511061804041829f140e2154505931f21fe21743519155214a4d442b656cfa1be279418e89a70da6431c8a289b8ad6715b4b0c84612d654c0e19495a0a4eb1b4c9819274ad9b0d0c85256cb867644a2b64d697101145668ac931ea59b43ecb0648438f72210c41a911709924b32b63c38506b9174e39586e70dd2174c9204079827a01e483b563dac7a393ab62c32522055b0e80b8f3504ae3e0a8aec1752b7645743bf56c1a19e56eab5fc4f9274d5af60828cfc906f0c7441b4f3b89ee0f7479d51318a9a44c494655698d82428e2d886e68d5f16b43574b67a1462d9c036806713e1428eab48a6e8f9714242bd46af8956427c3e586ae8e9f12ac3a7909e80bf0b9c0ee405d80be07b402e84ec837f428c0df56bb8126000a7e9cce5021e341a799cbb508da2efa78ac00f000e0222702ce051bae3ccc1658f149c0b3f4c70282c91c393f4e16982c71fa55ae62d782d3006606fa3d3c0c50ec21e9ab5bc5a7037d5ad6021949f08295ace1c58657019e1172b58c375108145461929150a36313ec8d8540786fe501a9fac0fd27e9569e02a94c8aa3f06c4a5652d1a5a24faa7afc7e5210605d47af47318a92429c6ee80fd0786569c0c246ad88ce547a087c0f109561a6408787310d595abeb5782cd058e3f42b57ce150582382ab56cdcd058e3a72b53d6a7260e1262b55cf351c3e0b1c7ea56a999a20fd480542e585ca4102b53c50b0a0e1262b52c6650cd640eab51c8092d4318ecb4b569f82ea44aa9f9c5470842119430f93f30ad95a7623e80ad2d37144ca40d48101d50276287834102de05ac02a8039013956de73183131d3907860e395b703c15a6601d964b8b6e07828e7c37f07691b162a886c5239e1c9aaacc2f92ab14e16025802501a601ba783cf072c9547660509384a0bb05fc384905d2281313628191d8894f129c62648538de60dd40ba913f072e135442956978fca445c0e956958a8659cab12c6d50da216748689624ad27193499356918c2218341af568f8a1e1ba2b46d4f70d955a2e17795409e473c1479181fd1dc137566ea82cb1e4d3c1eb458f0704b635eab45c26104ba354ab25cf312c963c1ab44c29d052e271ab43c6fd22850c663678318accb192c3474831820a2102289c53b08fa15b2223c82910621f948aa856d056e144c2638446a44348848fb56638aa21bf43934e3b9c763ff41668f46a59f128425286caa36f1804041952c83a7112c0e984d1259d134e23895bd1012598cb32444d8332065c26984d50a42148c22691b7089d4d7621084690186152405581750326573c3c687910fba1dac9ae40a787761e743cf874b0eb6029c0375685821a33cab41c34129555a062a886bb22e959fe1b991c7222559f61b881352cf705d489f5679855220449ee567786de44aab3ac53f0ad5469e05b91a6ace7041c42044cf86ea133a957c6fd0cae4c920acc31d0721054e0ad815902a64aba267d1172106133aadec7e5210656f2b38c7eb098e112ab32c56d056e144cb32566f8a7a15b2b36c37508e24b6eb11880925b501ee41f86ec80c301ec03050978a16425a8fac38123e94fd627893f4a7d713cc9f551eda3de47b28f8d39b23e1526e2a2949a9047154441150e18a7a4382a39c2bf28e514662368518a3ab04c48ea53618ab24d82401c4f5100505f6279817c8fa7118c3e952ffa5fe1d12b35c5fd011559a6300841885c70b8c34f86caaccf14f4b0452d789b24b5ab2cc2af2c3d58b609a962ca7cb121c9ee93e5056d4b6e06184712cb20adc28b8513098e065c96d954eaccb132cae756638a2e15b2ae7c0c32b9e074ab0cc56d20925862b30c6572cad4c2606184712cb215b41b788090e8e420c3f286372611597e18e8394ab6b56d440a53e5899613249f244cf832e)) (q (ReplayFast.packedGroup 6 0x51ae73892e5886639b21cfd2e50b821d3436185010d76078c0ee800928ae14ac296839f26320ab4318439f86da0e7ca508362a5cb1d34a3593190a0257d4261863500924b94b01c2290dcd57d62de80452aaa077c176822d0dcd554676783f51d8551ae28095510aa21d34a3585bd0c62017c9cf5551abea55448ab53199d6a09647354e858b7a0bd439094750c6218cc0f7865b0b261b2c2fe84a92c0639ba3a6c0b707b3346c01682511ce900b605b972d1cca341412a8e7b1c8216f441d8db9005a0f6439286310c66196c3058e852e663a1cb9790890c6a012498c83eb0bfe07bc9f784a91d020afc16f85a30b8e39dc2f286990e9a207ab97ce7b04aa39042de883b1b7200b439286310c665ccc7438e7f09565cbc12a8e411cf616f441d8772ae67164c32d82f528ea5cac36581ef009200ec2fe84a91cfe322474096038b4a0fd41e59459ac0615f21eccd0504aa39042de8e7b07b21c8425a927f8b2618ca1ecc5bd107636e4a2c973307b249fc84457339d0e36e473f84c52e615166743945900925cc473f44b590760bd4b9586cb2d1a12d4a2b573189565cbe0568882ae5b5ca405b9726ae570bd49fc5729ae52097c12c8e64ae5339c41288e82ae4f341468a82531a0548561519214ae4b0e543de9627a2fe45420b5d32b104d032e09d835b066e589c0b7816b092a01dc08980caae470cac9ea57218c6a130a229c5fb07c2460c2298645079a45f2b29c3752ca5074e3ca885f0f221fac061863b03a54d362828489275e4d32943c7e70f1a4a1aa2cc04928b15c7e0de81b902764b12a0ac371064a5052b8ec0ad0c4a10e2b8dc3dd08da112ab8cc4212a6d5b26b64938cae2f447c289571582ea44fc1cb84d50f721eec88b90cf23fe1cdaa01c54b28055b7e29f80a9053a5b7ab89c107095d5c462a8918d0d761f64393804722795c3e1ba9210aacf559c88452dd8da64b72b86c54d09fa1b0c6ee96d724c1495e92b8718aaff1e143c487df10a21c6438a851f2afd5c2eadd85232b255c262da84c2abf71514afd484b8fe6148c42551fb820a0cac8fd81850f06433c8bf87bb029203941cd51fb81c603841cd91fb02915c1e291818aab0b51c40a4541d823e561297fd41d25fd526e08384f529355c16055854d09fa50243c1917f029603f4898957918d95c0e0558f5f0eca4de2ac5c54d09fa562ab80c17528115bfe26180fd0309061e2a28107030d5bf630096b2adf7141c0d7857aadf31b4c85256f7a4060612b7ac1af2199561608b932aa1c315240559584a16b05d48704fe7a39649420cbc54b06ea05d44298fe721c65b9c06a82d1216a065ab79c5090a9e15d435d87d9231a046cb4496f1a5021b9ab77c61b2c755bb6287833b02d95bae366968eadd304ec1c292c4adcf05d41ba818b0efe420c88b937109aa4a52b72c16707ca1044a5556198dce5a3c2ee9618a44f0a6491356e380fa05b2b70c6c318995b7ea40856ca6bf05d4055846926bd5b762558716aae745fcab9476d8eda1f02b6bc5b50dc95b3e0568d14ad67142c20d55598b8255623a0c6d30e8241fa773c17f0e120e241af4cd7ad663b9c1018cd6ad67073c1078cd68f43079c3d085e2a443108491084488e8f139c26c833b0dd914ce1c580cf0e8e14bc299845f09d206a2b44d10702c2429ab13c337010641dab0cc3e5262e03f403183feac2b1af497a560789f254ee884880d22fe4e9aa9cc0d3029554460e681cb06c550be58783c516250fe621a865d07f1507ea9980ad24ae586a11cc23902cd4df614e888ca69f272c9a1d34316c20a844e2534385320a6c4f452cda9de24da0dfc1f7037d3bbe12c8eee9fcf0dd40ba86f3220a13548624f1d8156338a288c131274e04143ba87770ff6433c28e851103110f5e28083d6991f39640ff8c8e9c1b383478e8fe6a40b08b48ca46c78c521b1a70bc31d218d282e2a29204941311ccade47cb835a1f2a503c50f06864df2502c53f216d27ee2ce907d0d6a0aec9a149f1804e168c1fa84ab0796580c2f3405f8452017a4f2c1af285d275e09d81ad2a21271e2a580ab2c76213c3c387e1283d26e631d84730de653ac41484d18fca445c93984d10e69269e27c91a493230d941bc9484910b152cb034883910626442e98a0509f21d144f290df141627c44eb8335110a1b9c35186bd14125694966880a910b220c4c885d3140a1d144f289f113ae0cd41b290df1416221482b89b906f605fcb1389c7064e3fa2441c74513ca27c44eb83650ba6281486f8a0b110a220c3a189b9134e14fc0ba923f22f6420c504880920ca5b3c50349f18e8a27944fd89910e8626e44d385d3140a14fc1a0850f21be282c1bb93ad259613dc40489f10ada118470b89c7010618049a796829c2f1d144f2831f06f23faa4fdc3210262174c50293d5134d174e3a289e52a7228241b389a70ba6275c4fd81b11322041409281af1372437c50583770642385c1d18e0caa731d144f2953913f7174c4eb874513ca269c86e8a0913f626e41bd90b1132204941908105016e54ec057833f19e154ee4e389d7134e02dc057862503a233dca318ce693f7174c4eb874513ca269c28385770a6e437c50589fb068226441bb883093f71d144f289a721ba282486f8a0b0de627ea2e9c74513ca0d9419a911b110622143a289e50ba62824a9cd0df1416) (q (ReplayFast.packedGroup 6 0xafcaa580f1191a085c64b40f18afe3ae404a875d212a0bcc15f954b01e2088435440f1812a15fc3ae954b1d72425416f82e704e603c475f8e9b060e3aaa078c0950afe1d74aa58eb9212a0afc17982df05ce1f342d58217105e3a2c3e387ad01e11f366e582171b791d762d48eb9012a15fc2d582590c361d7404881db1de2077468c8005008a318c2c18ce5105e1f1c84981c103da34023aec2bf05e60bd467285e11a31085e2f08c791b761a6410b46a99b6a1784730457f8b5209643a98c868443080c3ae40959d7216a412c82530ea602542bf85c9044239046828e530082086c10e972b1cf232247438217057e0b4416293831b721f3473b4221812a17242bf8eb90b5209643a982210d5208a410c8e571a020104b958e61042e0afc16882c5270636d472a87cd8b0e4102354c753012a17242e38c76812b07bc75c85ab0b52096412987530d521f347208d05012a01043e7972b1d0e27c42f38db9103e0bcc85547cd8d5220142d48259190a086468087cd1b3d32163a986a9100a367413a8e3c8d5307bc35485a904b21d4c8428e5d190a0864643c0b719fd321605b8d0098ef38f413b8e4c84430884642821919050886110822b1c791aa62d586a8900b07bc3ae85a904b2094c3a987cf012a08ac67f949f1b3902567208d051b4600ec04a47cf9906318c63b87cd808202523aec5c907ea16ac0e086a98c4652ba2f0c0350b5620bc357874f0f9a18842bf88210bc1085e2d582170c4a188c354909b0af916a673585a91cd21f3c73685ab0ea638fc30d82e7100a08bc1148231190e5ca47328e6f0eba5c9c7338ec2900b0b9c84a8da08b531f3c73685ab0b520fac3a98e3f0c360c6c6818e511ce639ac40281db03ba011401d85b71b6e321ca1a8e6f05a2085c0a38a409ca302442e0880503be01047674d039cd607bc3e78e6d0b5616a41f587531c7e186c4028e5d0122481477882191ce639bc6438e510b9251ac2f389f11a06399e40f8db7008242aa72ec61b2e5920be01a909e900b20bc17980351b6d1f3e3a98e3f0b86012431a81e31cba39a44028c87043a1f3c72848059cba20147344e5d8ea638fc02485c303c60b9c73548058ea638fc02485c30c6a07bc2d483eb0c3639747288219043e5ca47328e6f2e4e19ac735857d107620846db875b004e051c4024e5d8ea638fc02485c303c61f3e1848e6705be39aa2d4c7531c7e1f3c2d487531c7e3aa41168e6f043239442e48e5d0b4208a40f7861b1cd6321c1fa802b078620bc0488e7325ca0114afa85e71a06207c855c7c9215520be17982f51b6e39cc417909e9d531d4c71f86351cda3aa473794dd1b413aa63a98e3f1d5201140ed82f31cd53aa672e8c870ea638fc31a8e6d07ea00ac6db8ea91b414b966db8c871cd2059c0a382d114a520be17a8e73095620ba754c6351cda16ac020954b03b639cc255909f1cd620be16f82e71cce20bc73445a99cba321c3a98e3f0c365ca47329727008239ac2d494dd0c6a076c7378e6d05e60b9c1fa82151b6e39a40b38147148916a63a98e3f0c365ca4b9380411cca39acb958e730b52397464381ef1d5220ec17985b70b8639bc73683f50cd65164855c02b07ea0f2c2548129002e40fa754c7531c7e39746438db70eba1f3e8448e6c8ebb009c0f787531c7e186cb94972700823994735972b1ce616a42558ea90f9a1f3c410875d1d8639a40a3882f100a399c1fa82df1cde3c562db93829d8707bc10d82311ca239bc2e483f50cd61792754c0270ea638fc30d97292e4e0104735972b1ce616a484f83f50c4a39bc2db823103c639a415f82df028e043c7334e5d8c365cb43a98e3f0076326c11585c31cda05746d0c4331a05057678a80b080af015c0ae8084907b07dc2e4804f29611e862e4804f0f4103c607894d8900b01c402580951b411d4e12b8e74812351d49fd85c127f24e0c0f78023009200ec40297290ea6481410c8229107a39c46e38ec32aa23aa472e81c301220eec02680710eae1d24078908b1d2d20160f78ce52e4e34546878c63240a086411485ab1a26340468483f50b9201340a380710eba201431185e49d9f4c6468546ab89563b222cfc687215504462e487a080bf3b3c02f874d0d564c643a9803b04563bc464d972b0c6a0afc17982df0b3e044441ec25925c904467618ed71b8e3a5c01881108ea7325412c8c868d57017c3a685bd19363262088c4ab0d3203c4355883d015e1d4c0884c9b8076326a02fc05f1d9f39d412a8e4e9d1b02bc4d54e858dca1b4415e439f874e08dca69405f8e9a017c98c85bd073e0114746439f873e558402f8eb12632018c3a68dbf2e6a555474f81672e65017e742839f2ac21d34afa8ecf0b7a017cb9b86e70d0e481411694d306d618c2b9bc5bd0e420bd431985930d953b3e12c9561004a018c76197370b820bd402f920528ea3aa4767955103de08642d28e5d0b9201342f3942700e15cde12c8dc72ac23b0cb988ed69d0b0e7cab0874d1cd63a14afac83b05e6167c2de95f49d0b39ac1cf95611cda00946db97371d0a5cc47395737aac251aaaaac2ef0452518a746d55503be0b8417682191d1a3a7c1848e58ae6b16f403197311d6e017c0b38eab2e67051cb97c0ad015e260aafad205004a01140ed81ef043251ac12c8ecf2aa239742e4804d0bce20843ad80ad00dd) (ReplayFast.packedGroup 6 0x13c4a2a92f2a60b256497dc4f1021204c419093c8a5ef0d94468833525ee1d0c47a90df12be466c4ac943912b606c488d52f786ca23448cd8959001a007c454812325d7041c70f519b877a1f64280895d23360cd436188d11bba485c261895b12be047437988a92212202c87d9402a3370ef43ec895d21be257c8cd92eb25e71d0c47a519ba5e6256c1de87d912ba14048cd52f3877a003400f94e9213a0482975c6f3221a2174a2288d0a33722a429e8923077a003400f88d1024257148cd524b89e6492a972c881025a23449b8878d25c7433cb8052c986ee257a7b4d2c904b609547b452c99aaa093c6a152bb9a4a34fc12b8d6ca4d752042b448078a5a201a924c18b01d205cc97552298aa2455a71fc12f1c7d473e1b386308c0b153c2ba40378c0a00da417c04505e6076a2d1c5a307ea20ba83bd0770a1a49228e3c5070dc9466e884810526950b8e2e082e2a3330a0c1d74d51ad161b923e8cd511a4a093c69f444987ba0f1421083fb0fa2112226bc3dd09ae0fea320c641077a1f621dbc335076d4606ad284c92529436e2fe868ea0e31b9c838868e8c83140432042fd85fa436a8b7c2051e99458631d84d0a29b11bc31d96c8a25b4e5442e510ba3325bd2869c3851d8142ce0678494a1571c0cb8850858a9e421284fd275242d426e15483731d1e45ba842c507245541a60f98f9ea0b357ecb8985818b5a16027e9c6c309853d3e1e190e09a27344c2894f49863a59e2789c0ab0a2641bc0c24ec3823a130a75fc2a32cb53aae905856c9d53141cb2a4e8188e63a0274dc6c3214d3a3e88b87e50c7611cca284e8b88d25c0a743cf131d1d3a061ba81d29cff119c30f86f32c7618ec2688844889b1f6c21d41d38c76074c061844c938f187c23f89c69cef4c144224e73a38e1ce2737c03f22c2048a736c1251b9939ae246857a9cd318ec30f903a9ccf12bc94e90e09b0f31c49598d869a333464373475d86561d722dfc5072372123c2fd911d0a9a1b9c27385be9ccb1b3c09a87fc9cbb13ec8cd4e5b818611b41ee812f25f646c2729d059236139461e992b302cd33760558cdc9c8f515c9fc4e3f89f601a49794dcb8392071c11e4dbb8a9236de055878b82ea1e2c82545bf88265acc2df939c9b67139c36892c880e713cc1e2846307ba01ca6d1c32524513686acd947c9b3f05d438e4d19a102429c6ee8047250106560ba925321660652689d06f2811341e0ba8d03a47e1e9c3c6417182e20d8a680d3330bfa0ab4b1286270c8e1a3a649c37907690b9634f82e48c3314ac30c4c898daa17b43764c8785ea51d2642c6d50da231da641c4eb209e020c30a907898ef1a5c9c0869494af45340a549f1855e473a147d10b051d201635e93aa876f1af41db480180724b8a1dbd3ab076d1f3e00a801f02863db23e6c5010dd91ede09883252ae646c2104cf4f04123d223d6c6d321a652aa3d3d0cf28111dce1e287d287a7011c1e94763a8fa1db41c8475d82124b423a9c4f90d5304c4b1446418fb21aec2a88cab2575181e1b382af25ed0ffe036810707fd1786a3194750e51173606195bd2af516ae2a296728b5315249af457f815651c48d843bb8366441a173c6b322590b7e8c0915082bb13ec1ee8510812b012c1fa806f284e15f2020c60b0cfa18ba016c09308861e9c124400f8ea6393c04a800f0b520964129815d005a39fc68780412e5653e4373402d82ba02542d48253005a01242e181e305be18d412c8219016e342468383091a01057630d810f816e3b3a078c147004e01c204ac00f0b5209641298753012a390c7588e7b045218d204acc87012a343c8348634812b0b9c9c190950b86391a01bc65f0b9a110c06286410f6e1d8a007c5a904b2094c3a98eb9001e00dc72782e7012a341478a8e80812b0b9c1149205212a344a01bc753006e393a048c1c30126012c3a44037806e003c75c85a904b2094c0488e811a263a9c04a883b05e6161c84a82191cb641041848e94812b0104b958ed11d4e00ac03183c31b8a059c0a382d10956016474a82df077501662d58058812300dc0158eb90b5616a412c82530c3616dc41d80912e4e34246729205028e0afc17a82df01e23462048c5b7107600ac2d5804129ba4e0cb95822d057e0b7c73c8db91d0e39dc0a380598c4a043a01bc00f0b520964129857f006e322463194f9192500dea6b80b71a25003e75c85a904b2094c3a9809507d60fd402c800f006e0b9c048909503b600ec6314091845208bc64440379c8233fc6418235006e057202ccc8700b202dc682405985e63bc405b8c62801f02541fa83eb1d7216a41298753001e36cc63c8dbd1b7208ac01d8ef101120b7c02c8dbb061236d2007c7530b52024404a825919fe0fd464183eb0bba00dc058800f010e085e1f294aa8123186c10b809124d50eee3b98a56842f02541fa83eb1d7216a412c825305ea085c7438c971a3208ac01d815c842f3ae416f82bf006a02541fa83eb0b5616a412c8e5d016e318c115808b028a03c63128fd2812b3ae42d4825904a61d4c04a80f11c82341402090952e560afc1798e870bc236e2078c0951d7216a430381c30afe1d7402090952a96077c15f82f305be0b9c2c180f129961aa410b8e9b06123aaa10bc5ab077617846dd8dbd0d321724100880081e315fc75c80950eba425417382df05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x49bc406917f2752246c158886112625afc470486186ca587a34dc37b02fe1a6a1dcc6752b36205c43a84710aca0ef400683bf00360ee44a4853b0fb224f405988c909e202ac2b4880b102a1f743b790e129de24dc28588610bf6106403180e9017a245e1c28915ae3e546a430c94d102e16542c884970cb2251431d8d8e877319d440b88750aca003400d80b30772125c4308471070a02b41b98d8090c3003400d80b308e215944be88e5055202ac8fc8d11017a0e14b8f43b987720ef43ec88750cea566c40b8471077e21844af88e5271a202c40a87dd0ede4384a76850b0bf610640318863853a51f2430c53b10ea205c238856d1012445c43086cf06e61cea430c3b9102e18f431f853b10ea11c42b688150f86202488b800d003602cc1b99111242a1be44318861070a510a431c65b077a1f6440b887508e2159443185fb0bfa124c48a9535122d218e1c2901c877321d433a959b102e11c42b283b91302218c210853b0ada20244058815222e1f743e1930f0cb61b3c1b991110e76485437c86fb0c7e246c1c285fd20423aec80f8493209a06f2810d2b50b4a168421a501d877a0ee480e90210b4a4ad2987c9811fa625e233ad59b102e21d42388565077a0efc86f86d3228e47a498c9141092e25e44a488b70c6e0aa427c930f088e19d44aa85dd0a16104aafac6010109566e40b8875269714f4238934b0ad955ee0f6828ca697202c3ee971890eb205c29d84652c4e22349a5959b02fe1d0c1bd886724de2024406911722fe1a6c447957b10ea5afc435469b8b2e007c38183670d360af41ae559b902e119429d96452c4e22349a5886f21be566c449534b902e21f49a5886f2c52223c43590b52be958a623283bd0fb2220c9c688092106414c435534b902e451c449887d08ca14ec2b688091016445c867934b10d5589e40b84650aca16542c4865b092e589c447862b0c3e534444990df1d9606e498c81bca9a314eca685627902e11942b290bd1fa6224aafad0bf1125449e893966eab3748fc435557ba1be224c379837b06ca41d4b2c888ca0e317f48385551855e324aa4bc0fd292d552e1b29658aa3b0c2c6da550f8bbe488a71cc10d1c71543619293cca9f313e416f54dd8de658226eac1051baa24d2a6cc80b287927960bf89e4a9a70aa4b3e54b181fa3c4a874d0e90e31528e44488af001a0054043849312a601a463853158aa20ef4006801f262a12fa648c00d002a021c1de801f0036441c09194a3119a01d443583c500d23242a51d4a3110643cc4a754a3877a041c6e18ce5078a02ac43f5315a946455a987d45f262a4cd21fcc46f271a20343ea880b0fba14e427b83dd08420f141fc930ea95f0ef4006801f29d23774a51c6c9024152067a28d9504aa3e2aa35c3bd210240941e288d4a8b343a4b1d54539f063ebc1299016a8a353a49fd8ddca86b01a4a1a850b126d50d61de83bf00c601a4b348936a06701a4033891480af142c1de800d077e44742fd833f00ae10623c0c0a90f013f4e40b85950b22196c31d8659092e40ca6eac3bd01fa041c7e989689ba745fcb5f4caf995e374c16282c91ba93da640495429e133da47848ef704a234a29e4c0830c0254329b8c1ab13e14ca69949370a7570ef4006801f0036005447c87d92a394e6e1ee93609d873b0c46c854b0a8a24e2761c53d1d8533760618cdca41f0dfca3f44cd825e13328cdc6a721fd453e1de800d003625f46e49107112602cca7680ab1a1d3b0e29f853912451f5e1de89650fb225e21fdc00d003e006c00a807510d62334098832509ea46c403483c50ef61f5c1fd4dc9891e4f1a4afc3bd12d21f644c04939877a24e24aed6270f05256631d8dc8927325c43ec896292470ef4006801f0036005403a87d911c123d6034844891530cbcad04881877a003400f94e91bba1b0c09048179102205c2ae88a912be141c3698ec291a305d48a7920e91534eac47a8817273625742a788811152466c49c83bd0fb225640a888d1124604342a296b0a757205c9cd895d273b153c979c70325e54e6e44088a923365b6449c502989ea40a24adc6c31bb9205e44088a9233624e44ad84f9102e257c9cd8f6d12b94e6e40b895f110222a48cd893912b613e446891092e1e203447a917f0e064bcc2a8895925cb041c8a8481792b6220445496d111ea205c4ae90bb28a6234240bc8f511a2220445484f92b4a202c86783bd02ea494c40b80fd020e248c4ac8fd38a023f4a761d1450f9d2206761895b11a24e6c47a919b127222044ae854f1c2e05444914881910223449cd88f525ca257c8cd89390a9602acb73539b9d8645a44ad52e5a5ca4c6609d950ea5cb466c49c88f506e24b94a874f6d86e650ca761c50f233624e4468853f263223d42b1813b2a1e3db44af86cd1d8625649cad0491012202c9c0d117219e4d2e88885232b753b0e8cd893906e60ef43ec895d21d6593c3518ec312454c668cd893911a20ef40ba8e1706e2248c895895925ef1b0c76152f38ac605fc9cd4f278152342a761c5031d8532be6e98caf05860b1c79352c984665a628cdd2f7233600342cb801f0b124bcc4ad8129259222a41a0947729464c1636590caa593466c4ac92f312b623442a2850725ee248c873895d2dea23d486f92c910614bce97990df12bd4bce8cd92f712464c1445489590a72) (ReplayFast.packedGroup 6 0x246431d88dd1b9223d446649198a82205c210812f0772573cade81730fb6128ca9b88e090eb0ee440b89192a3e219c08384f50a8a05d42ab842110ea17a43f884b10de61a8c8ba888e9233003400a80570036034440b80c3115702cc78e48758f1a48fa251c55d0782128c2a7950083a742fc8ae81d28f23433c43a41d386e20ee42ae88170782128c45588e511c24aac2a7870308c214d4435817324e21e443f581d311ba37249b488cc915723941b88135222621743c988170332030c43543fb8a86466a1dcc3b907f625d41c388aa91630a7cb3e48ab87720fec96e897487f70ee402b88fd11b208f60ba923f2d821e3202bc3b9102e003400d858900ae08f444483fb115e4c644ba837311b2229c4b880b308d202ac1c28d81092e124c2fd93c9246e24640ef892903a234a2453c3731053444c3bcc85f0e8b1f0cad943fb877208f44448057071a16542c48145037a0fec38796d912ea1b4c8a3914112da546c13e82870c5a0aa40078e8287f723640a28889001a007c00d89390952041c09180b3282d08f602b8817001a007c11e81ad1102048c3bc87451052229c1fd96d112f90fee40b800d0036372405983fb228e0ef4a768dd519e9229e45d9147116120a60d6874511020ef4006801b1052225c45888ab1b9202cc9e988a6905322044a7882911b9253e3a28881064a04c44a7896523561dd488b9113273a25e24a7c131064a1b3c4408557001a006c00a8dc90166021c4aa8c13129d255609883250d9e155c24d84f523561dd488b87fb22260f749ce89548e8b22043a2886710d6223419281311b92200c43f4779847a06b402b88170b2a164432d96d10cb21de431d8373070a408a4a9cdad07351de6440889311ca25a445d82a91baa1d0627a8577864a1de48a8423d80ae437411e89590aee1d044c0865b001a165400d858911ca02cc31590f08e830e2c3a045778a0e25642bb881722d65b448a7895292b308f486e881722d625644dc8c6f116d26e615489b898df0c9484d4959a0fe003400d80b32352254e2a688dd112e20a66e483fa847b4374447916b10ce5b44b6c889280af205c2ca85910b12015c283823d1052459cb7a86590c56254c449888f1cd222324a9c00d003620a40d780b3220e08f400f895311ba25943a180ab1162048c0838ce492a7141c41496f50b12165411e81af0c56003400d80b322ce254c47290f11301254e40b863b0a0e5bd42c48595035e18ac2c891670cb240ac76a4829905245ac452823d128a205c0068595003e16444648881127a048c083838525ba253432c8958905321f4006801f003606b445288810246232449e8107016602ac67e423d877a003400d80151b9202cc11e887d126e23240558829035a2294440808700d253bc637482990fa02ac1de910729de343a11ecdc9102e003400f801b002a06bcb7d910708c208f443588cd00ea27943a184f3017a23d444b423d835e41fc29b96fb08c2441c28396f51b92205c0068597003e162400a874306f646440438123055e5544430833f0d961b942ee823d114e22dc455889d0d4e01ca11ec23d020a041c492423d847a21fc9268882847b40cc63c4057877225041dc88d921be25d41bd87431112205c00685950036164405880a9047a4b1402b896d0cb218ec6cb405789d60ee4444881700ae254c23694a2847b0ee44448ebb11b202a4006801b0162437c4ba8743115e0dec40b801f0b1202f47b4882912da0abc43089290242078c0828ced19e63ea467c8299075219e4144823d12313da646c90df12ea22bc006801f0c7625b4157886112520484b5e4ebb8772437c4ba8743115e222440b800d003e006c7e98ebb0c7625b499083651ed13f4e00d83b906f605fc0d28743115e2224006801f04fa21847b4c8d9016224a409080a9020a339275dc889001a006c46c80b10152345a414c4732d2e20a4b004e7f8a8e39fa6d7c829295136b69e787bc99c35a5cb23487582ea56ea1fcc4f7266a1f947b443b9902e21d41dc83f92696241429d935f11c1246e0568ce089a71f7c4269592883314ec210948e87f30fe400a801b01a221d42b28817077a0efc26984930a1617ec20c80631236030c38793ab08e222fc9c688150ede51f414a829d053223c4474836706f20cfc1d7491b8e1e11c448d93ab0a7613c445f8da58ad202ac688c8150ede03a248dc70f12363a2c491491b88e24e3440a876f015a4de2269c471278e134c0618da50aca06e40da869b86ce19d61a0939089a71c3c1de800d00364eac47983c501664c8c45f43f9902e21d42388565077a0efc24b869b09a61c3c33a80c3120223c49d590bd05520fe49c6890d11e6203c31d850b082620b49c346758aca125c00a801b01a2205c33a887489a71a6c2b28497002a006c068881710ea11c42ca85890c56246c36987091a2236b426989010a764c22269c4711b1e4b6c269836f2b05363e30f89049a2311c40618901120a23c4b2b82a90c6e111ca75491b8b1216543158565092e005400d80d1102e11c498792691b5e030c480469b8aca125c00a801b01a2205c43a847121be19d406189011fa6243233ac4711b5d0ee643a88172b3619d41dc869b12361c0c0bf837b06ce0d742cb801f0b1255f4a8b82bc923711c44c089790c76111cb00469b8e86566c34d88b706f6205c43a84710a76)) (q (ReplayFast.packedGroup 6 0x1b9a938c54b252548b66ee922d214d49a6246928aa4af06b409d96caa0e741cc9f550c18a1e0cec860524d87523a2271cc3891c7147b688e850b068a0bac37245d98b065352276c20309d916d635886a089db00942ec43d78b6a10041eb84eca38f003c68a8e7104aa392a7c3c50109d9180e2db822d0c053cf67c38d8d04aa3cf28e2c5bd107546f6290852324ae10ea8d4d49f19a11c1ea2481248e0b1c14383913723793fae7f58ec0a337022c5b38cd0a32313f4a24514f8392072c1465131800a4b82885cf2905863c6a771cee3195943ce086810514c943c600392c2a187152ca04861f01564d2284dc0692b094176280905ca0d31a9c6cf505d8b661afc3724feb9fd60ea4802504d82122b32810c4dd2042432a81dd5d10d1e16ce2da85b322ad383e1908e0e9ba7374c40650338a7e204a811c1ad295940862d986eca03f0c747f44ee39dc63d6280ec13b035a068a7e9c0452c953e6e19482a31f353b8e1078ee29f534b2c3f74f7b86763fa27b4c3752a124a5262ec3852659316e092936a98b3316c62c8c5c9ecf0ce4a464f4b8e424ac2791c1fd2975316e2178c5a9e3b08c4b254f0b807a537a77ec38506c51e7e5618107173d1d8634586ec806f035c01b40c58f3e1d840624ceb84a6350441d8cea9dd33eac6a982591ecd3b86ae194fd04a23de26a4d5c31f4134be697825b04be094477e4d2f9a3e34bc1278d489a3f094c12e8d1e98b310cc62c4c5b8862316a762c4f32389133e26788089d77143404190fc9ce711fc23d89f29c3b3dec7fd82591ae5383623c8cd29baf383496f8dd7059e387201bc04f011e00da734d667056d1f463e88e691e0a09447794e6984b609547b24e3982fe4dfa713c3d126b25b5a6eac0af1b1536c60348cda882b0a8420a4dad87ea0f2a341c68308a1210e1ba88428d5f00d43574dab87124172148c4f1052121d62a388749b1f152cb1d40738a8201ca6c0c53b2751345e27a971299f713f48984cf9835e442a67ac6d3238d33be27a95fa99bb028cac34cb180ae47b23f1c2a10fc53246234952a982714eca7f48238a06208a538c5472c3527fe23f96009373558caaf49698a824a7a3e6c54d2af10bce17980450241163e2c1858f0daa17c43e686ca92cb14fc994495988fa5a6a4aac54912aa148428f95c7281125562a480ab08764ba43ef8523109a1c624a7c1752b61249615490c30732145c3e0915527b924868c680fd123304d40ca490f94be041c5634071828e01c2482cc872e4123d602282ed03b523a612e825f19fd1d3e16382cb1e8d16b6792825f1a49084e2d6874e841308244748f2303f20804785420984260824102820d1e95084e7708edf04263ba2474c1f103ee41a2455c8ab03e6082c65848ab9dda07fc65440bb8c2202ea44ed46f1bbd226623289fe911b54fc4c9847914e121fe6788cfb058a33ba43ac4692e3121c66c8903104c23cfa40bc56709d64502299c6570a6519fe1c58657019e4bfa32cc4f121f118162a785790c0a174e28481b2882b02a407543ff801a0054043801b01662294464887d21e624da1dcc6890af50e8e8ab82f9097d0a4608392a0840f154497941d388e25b7a02bc3bd001a165c00f858900ae0ee40e98207117e0a446e488f3074624141ff88f9078a0de4157886111da04a436586a7021a389a1ffd09d11010a460e980570772081c86f890d102e16542c889010cb218ec48085950b120a441d1c8bf0e1e51dc2a784a322ea4eac44c81730d46526c437420780ae074c1dc88170b2a164410390bf0cb2243445f8207120218ec1de800d003e0e8c48293ab0fb24d6c47681291c710e8e478886f05521bcc1b98e72852318ac6c7903a840f42fc48688bf1b92003400d80b3040e22640d98c90840f23c46e4886f0156003400d80b3040e15244798343265e1a8c87f89052756128c9ad84f302e61d44476420790de23cc006801511d202240358c7483a7074c1038291217e2532148c2070772205c86f88e502ea04d41488dc910fe255c1ee952b11250a4609a90df040e239440b897d26ba224a103c3b9102e174c2a7887510fe081c2b882910b121654315902b20610a462e98875040e0a4420a83b9036215342b8881710fe153c9c8800d003e048c2ca85970b120d941d5863303c61b2c15e8697195e4cbc2ee889d118a248449283ff121d0a462cb801f066a0e8c1d482bd2391081e1dc800d003602cc00a805701a2105443a85912516125410383792aa20abc19f81ed0521081e40b800d0b22162400a867f0d060de4aa8886106820cfc0f181ed010e081c9f08870882b0ee42e9854f0b1216546e4862b0e66164432c887500ae205c006801b002a03440598415115618ec46e8cdd111922ae1de8ed51d8a10cc68b44158a0e0ef400683bf002a06c42b8841490ff141c1de800d077e0054230928b036221fc20ac4132bea105243fc46908c621fa43ac3b90ba6153445545d38ba60ee4283857508c221d4455c81703a621f4061801500ae006c06883b9077a22ac6e4893729de36aa43ac1d30772205c43a88c891571ccc40b85950b22251432c863b1b6121d61de94e901fa1f644a481750a9606243bf963110f9174e1dc8057102e006c00a951f01a2220443a85d301862354006801b115521d61dc85070aea1184a8f881710ea225c43584f50186) (q (ReplayFast.packedGroup 6 0x14fc9ee55ad81520a74ae0559b86464412ac3c0832611561623886cf06e63a3ca0d863b1012216cb389612ab0704d4367952684130aa4ada93dc83e307c41045579ad4615b2ab7c31d073555ae3f290cf256e558e29095b09d772fbc3008eba8bef17dc4fd555f91ee23e442a554396822c4cb278b3ea68f4d1c3e0553f9c2e2e7aa9bc5fb0d2154d60dc8eb8aa57117c02b550988de5a5aa83c4eb09ba0ce42fe86eaaa0b13a49625503a0ae437c578550186f6552aa6fd5b10a4622129f6cb3f2422437c9f654c58de622129e3cdcd1c3e0ea437393c71c752d46884880d22fe5afc40590fb1012445c29f86cf0de61cd431b82af11061d4c5a89071867e41c29abc373064a13e4a6f41fb864a4d5a0e2c6f903f60714a62535786e613e41ca93572d8953fe5438af117463c34b5f94fda5c21dda6e9cdd317450e0e1c192dca9db4d8c54354eb86825542a72c8150ede1d2aa6fd30d07324d5e28a9356a9b702dca6ac0a91afd451638491448ec3068c275876107694a7e2fe929ea3b319449a6514582fe158c1c4914523b24182a5dd64d2cbe148c3dd94ada19e56c2a51c36920c9515e1a18d00889f217c227530da2220c941c944d389a621d294cd5811b1e131c94c4d8fab024c348354a459b1e29121d1d08907454bf6a2b92fca93b151ca33c61f28cb1bcc874d0e922191f6e31d86f30a8e187c21084d10fb62114ad65429869e4dd666e853482d314240d6813b02d14806034832b240203ba879c01d0016058409048398396073441c504da1e6413450f52c399a23cd41079012a57735fc80b82591f054ad68688728998b0964662516f8a7615aa7fed0d1233d3e3e1c28f8e9fa30c741908a429f4b2d545ab8a412db22d3a7c7c65108b93d4e6f88fa505963e3a77ec7031df93c969618f79257609547924f17a88651821b0c52d06c13a6674c8fd11e360b3c7f14f039a463c0c12f8f169d333a6479482c91ff93bb6a339464998f1f4466392b49dd318a43ec917d008e497c89e4cc785820b146234ca9809a1724a14428d8e060d8204ac02b012908461fa84ec840b3ebc0fccee91f0507ce325828c83e307e4102822703e63e9c0f88f5283e707cc8b741f99e523c4410881f91952089c776420b840a3ca47888211195108161058cc7040a32f2105c20b26e9526e7c1956f1f5d523e1df83c108ae015a9c7c367271d523619f86e6a7830cd49e0547fa9ca1a3aa37c3672a05512631b8b2b07f22ccaa1dc5411d893eb6325868e8d6f154437f86b70e5500b6304802c8c97194402b864a9f03155cab5412b8d7a04aa7bfcfad1afa09447c04ee984a235fa6a0cee91a823dfc1288d7a9eff3dfc6a0c25f04a6350261ccc391ba13d96005801d025130f661e8f64a797143c64490d12c4a5a3a008c011000a04a29d4ce41013223a220ed32b08393d967b28f04a45311dc1e284389c83003c7388e411d0539c60078e709c83093c7254d2fa0ae2d5a474cd2f11d2392c12d8d149a5f3904af78d049a4334bc690409d86fe0272885c03b29ae4fe43734f63820a38527a2c55124f2391c91444c58aa21312786c10d020a2a1a77fc25f1ec53b86770825104b237ea770cced04a633da6a4cee11a913bce997872127513bbe12782531e89376e127825b1a9934eea1d8f109a433c34627cc4f04c23bba627cd2104ae34ea61ed5071879311e69882511dfd30f677982531e4930e69af82531bb5306e61c8c3d18353116b57910b1bbd30f661e825d18960b046274c3d988e0b046224c39a9b64f2c61e825f18714f2e16082611895494e92993cb0efd0b36a2482cd1be20b1c7c742cd859a0b046f754499e0a52746e85443802e0024058506fa0de550aa1dcf6f04aa356aa0bcfc727c309846ad4d299a523552704c0071c114f4e04c903ea79f34cc78882511e0138ee71d93cf059e0b446ef53cf9c2a0b4c79453c98b6e20ea9e3d32f23294eae05b8d72a7531ac435c85fd2cc94e762e09382a70f087c8ca537f8076076a9bcd43b19b14dae12b8dfa9ecb54147b2535f9bd2378c12e8dce9b07360c12e825f18c9360e653825b18e534a66c1825d1a514d2e14a946d04ba096c6ca53299db20eac7e346d985de51d232ac6550db2595a019c5af0066000a752c84f0f0e0612749ce491d4a0b047495323a8fe3da629690229b1f0f1452348538e060da412546a185761a82227c54b10a6113cb73878d21f6097c6c7444f82ea3da204ec1ab02760274936419b88ae116431b80bd0336113a3afc47f0c3e46f23a5c0a9244d031e063874b0ebd49ee23d927aa61f47fc38c512fa25e49727e7c33d1f9e059a8cec53f2b6256ccb6f8173017a4672984c34325b64c6a688cd1127194bfe23e92f3a71a4ba6086880b25c3433c8f952df82da4b6e0b392d3827606e27b5c4ab0e253c366978f0d1ed609546ab4f8581561e1c3f08f47a5a6502279cc3970f721f0477bd11722aa460275ec54b08fe02ac30f91bd28113a6616082c51e8d397eb94972686273a6475e83131cbd350e79c8d431dee09646944d4384c2095c6a14f399b063ce412a8f84a5874aec12c82611de5025e04b903ea3b313848ec52b5a56a4b0c7cb82c11e1d4b0e16782c51e054ad67d28f0505923e3a19bc3372dc5497628586d324b94a86270861322f94a7e99782b1190a1bb2949c33f107e) (ReplayFast.packedGroup 6 0x52642a792ab21ba1cfc2b09275226e545467a8727094a0d0c0ad84030ba15266a4c854f0d721c9aa37c65700ae44daa2ec9bd29e6276aa18d1652649501e03196eca397472c38a535d821a0c74353839b24e21eea991c10d28614c3e08384f525c5466ea0a919aa5f30c94756495d820e13d44ae52e3855215da271c3232b4106960bf9051034a138c05042df820e13d416f52c1820e13d42a291510eee433c87d930e8143154c050528fa76e296a912ce1714b1474e1b8912aa3372d0c8c7c1312a1945be23d8672a2cf0c94b925145a5f21c62852d0230a5a407282dc3730f6d0cbe197806707361db407346ad8d9e1ab27c4c36f017a24527afc38912293a2e91281849c2706cc9f14daf864a431a4ffc9ff1f124f9a5efd1ad11ab489475e469b8a96537a33fd6d918050bfe17f867f11aa234c34d809d153d1a6e17f8bdf0d3619fc17f8bdf28ee2bac29d8aed08f64d8ca718af097bf19fc577854721be2bc45c9c62528c92d9e351928e8cff0bfc5c9869b16ce19fc17f874316e22cfa5c9c67f05fe1d0c5b38b3d110656d440590cf0fba1524ad8852127cd2d9e5b3867e96d311ec23a8bde96cf220c537c51325c6202a33fc2ff0e8629bc17f867f0362220c56cc0ab28b919fe33f95c305fd19fe17f87430cfe29bea3b93631676300c3aac175172519fe17f90df0cfe1d548a28c048eab220c05590a48cff1d0c0d885df9676571c60045cd90ba4554289457b86fe4c8a2b9c47b29c5146605e895887fb11942338bfe85ff19fc2b982ff035e0ff492d8ad919f227948c78aef017a13742bd8461091a220c6d78ae287fb15cc33f82ff035e0ff486e8aee87fb15cc33f82ff22ce2bc4367817f15da187c3798547035e501c4418ae3015a384a17fc573153e2d9c17f88830cfe490c56c8479055e146217fcb670cfe153c2b98aed28de45d42dc936315e20d9c441847f153e28941bc82ff2afa2abc0b9853100ce0a9c1fe958d0b990ff644182a70ae628940338b670cfe11fc54f812f15b229bc27d85df26b62afc19691b120b61d5405e83fc96cf15cc54f8b670ae6220c33f8b692372123c294952115c602dc23480ad1b212da62b9867f055e220c56c84790a33220c5128ad900d2141c28c8ae3091a4ed4b358cd896cf15cc4418aef14f302b48524a6f8ae62b6423f8a9f144a19fc57185070a3115ce33f8b6916ce15cc0bf837b035e33e44f281a324b62a1405e84dd14de15ec230848d110629e46d7c421256e318e3f387dd10e915ce5b38a370cfe2da45b3817529a229e42b98a871727340c4414b678cfe2d9c0d78c6296cf19fc5b48379110602ac5c9836724864e6405b8b67011631b2631c88301562da415783790cfe496c1da833f016e2d9c6314b93972619fc5b48651269a110444180ab055e0de49cb8daf22dd2e4e5b4939711062e4c15783791b5f21840928883015602dc67e8105174249645894b93968216a45f94b698cfe2da40d78cf9110602ac5c98c050c6202dc3128d1497272da433f81af19f245125b4cb692a9628dc5c98a82889b02ac2a484211ebe11325c9c67f06ce153ca76888306f20bfc52382a708fe1c0c396861b1726563453c8f5f1b5d2da6aa583670cfe0de417f87030a9e1cb439585b92afa220c5b48b3d16de019c7458bef2b1a58025b4c3670cfe0de417f8173110602ac381854f0e5a186c9b1854908fe2e4cac68b6916822ccc58284210c760a9c960843a97270d9c1bc82ff23352da6097935d08fe2da403382a728fa1d9c9ad90cf172604148e95569891215ea8a2c88301564512aa5c883015618c405b8d952a0718943118c0498c7022c6315401835e0dfc0679400a9a316a4441516f91062fcc5f1848d08f201a46c892bd19b1451631880b72b1d42963189071816e1c4e3128d948cff19fc3898367144a2bac27c950306f6220c289880d22fe1aa417f8aae8e2719fc5778553144a2bac27c853b0e26540c8a28af10de61b3c8b788091016203488b90fb22fe0abc39a88830c6e1aa48388aae8e2719fc5778a2515d613e429d8aed0c3e517c404880b101a445c87d917f2a060dec86f8af10de6534436792d90e262b8c31b86a3019e220c962845d0d5213ac24c8aaf067e4292a81c67f15d62894a818a9ea7e70cd49f954ff815625629f9d5172ad2421a9e3c45b092d19fe33f888301564b1e1b3945a9aaf1cd40578623267119fe33f8a81150a2dc64418b51abf6144a33fc67f16a23004b038ba096a3220c2a992c716e2451433f81250a9202ac6ab8b5129fd355e5ce8c03020a06143c493c710a258e25b8c8832c264fb45ff467fa58e57bc5b89501150a2a0c44180ab0a264fcc4058a7921f619fca628a8696e357bc963837b2c36552c6028883015636045b882ab0c6202dc31182a11aad586eaf79613a21257ee833880aabdf3004963837b2bde552c5ff55ef91064fb630f847f12a94b1e9638a852bf628da963d5ef2212202c9f69067a1f6433cb854e3f86fe0eba2adc45f0a5f14a4297872a8a3304bc27d855b07ba396c71f80c320ce0c6c2ee86ed0d9a146496387fcabeb57d45425601811633422e6cae30c761732afdd0df2beb496454355c38e862cec0ba8c010e86570c59d55ef9676300486f95c7a4b2300aae1c37d22f6300a4f8c33513e1480e0c2920301dd56f6071856cab6b)))) (q (q (ReplayFast.packedGroup 6 0x113c038810b17be0302085c0c122d22d340ba854520a60406a56878c81e7418cac640c1942e45a44df80bf86ea58c2038d0bf05be113c03880c1114e02fa060c0bf0a8a45a46db8b4a817f28548b49259137901c60388091853e59fa038c44f05be42fc3bc82a900e245a4b3e935d163501c616f844f217e1de48b482a900e259f458588d509c501c615490bf2cfa0afc0798907121607bc15486210d361eec3b3882b235a0e5c186830f00e22ce48db8b31090a0244861407190561d9c05481010216126c2ab84730ce610540778445017e03043b8874909e61d5c03840f3920e242c15485450c4202a434d8677030a1eec3b3882b0a461bd437b877f0f061e143c491ad072e1fcc3d58851060e0c34134871501e616bc1338b39236e2cc42798485095e480c1fa931084cf02a40c287850f5609a41338473240619cc20a804b005218e4b5d4779a2d222c44e0471d8a8a1c72227c44f0ef22a3c4198a128d33156424d813109ea1b3c97287750ff60dcc19287b30632173c6d183150d321ddc2f491170a8a58e482c91108ef3113c85f8779110a2f7e2a282a912ff0dcc1cb95ad12f71ee4291918a92f30dcc97283252ae522164cb884b86e6552a3bcca93261e285a227d0bf089e212cb6c837322261de44ca484b942a2a44419c10729fa4b92227d5ef089d19de0548ea51109113e85f8677089d1c7638e884b19dd19de85f82a9261e2f7c18d83230cee293c42888330c421c544bc9254909b043442646778f123af2048c0a90cee105404880ee92f317743008677090a29da227d2c113310b7e16f850f217e25ec4bf8bf7181625e44bb8a132092113c1b99639102a58045d587c302fe04ec07d921527722de22c0d049101617a4278858097ef42fc16f897b12fe42c45fb94072b8f1514a0dc3730411501eb1c8ba697ef0b7c4bf90bf12f642c45fb9129a09220543e183732be1160640c8581095d2fde154833b071a2fdc0dc912916892fde1b9896f12e203ec287817f02762fdc3dc921927722dd25fbce8f13022fda858ca0f09e241249d683730d9e20244df9117283628044c0c0cf2dd125fe85f82df12f615146078c11142e25fc7a48bae92ff42fc6088a17181e121c82488092106414c5a6881505be1dbc154898112fe03ec09d817f2dd2317405e8119280e03b24bdc97b2162444cb3f885d22aa412414e8a0ca16342c486494b328430fec4ec50b1a1624324a59913ba4b226ea858c50f21624326154967ea1631bcca59897d827603ec444888722065ba49958323066e27224bdc50f2162303450a897d12f6113c99190492c022eb440a813b01f61dbcb74932b017a033c19b811917f62decb76847105464322858c5452842571c99189df04120dbc89d91d321622c6a89dc38d06da44eaae3ca1117524d76154935ca27744ec99190492cb2277a89dcba9021a0c7489d8e1ea84350848b595c72092202440590830d36599682989c0ab8f2844a698b46a843143c1c681b92842412440588150f861a6cae395aea84304ec07d8a1112ea25cc34d87bb09c650845bb55c7827603ec44888930646273ca10c33726565ba29dcc33718b94b8e0de8eb8a0872d2c54893b918191296086890e85bf42fc252904305be434e1b9962902ea50548958a8aa0871294821919b151228ec85a8a90a087410c7b6d6d924b22e5c7b65043ac36270451f8b97020e4b8a252c4a505be272e1c681bd21a50b7e5498c0f1822285c16f9042894b0e340de84a52842571c19c89cb05663a22ae3c38d037a5994869c37321a5508625481252842571ab32c38d037a1514756832513322a34b2dd3dd2cb31a6c405565586462c22b25c3232205436686c93eaa7d34fa425856479526200c5f5512986ea05d4b8a913f01fa04b48945645963258e60869624a5cb13d49725631a5961ee4af8562986e6552c51e480382620c944015627adb228c2960c61f2581416637d9058ac4b0c74b69561fa22e433c8ff9110a3a705d48258375225645ec5d3504ba3a62ea2227c17506e2412c8958795181a113c605561b82ea474c1b885ab151958065a18b4b29662d22af7d1130de6215c87d88849edb28e451f8f6d1479571e1c6958f025a570ead08a5f14ba2964a59c37329655686192954b279a55be1b98ba8894b0e34252958eaa97041c27a9166894b1514096956f2a9612949e6912306e62a42252c711094a13d454544a58e22303c545837309491c463798a8d25821c446d1558f870a4782aa5c545025a552cab7c31b064a432c5488a8f0d4643faaa5d103181a4f34548476d8eda47daa7dc7bb2add4a261ee84630fca4a22870d049101643ec3ee854529f63c4c87085232db9213635392708f2f0c8c86340918a8a148c0bb8719109e21343c387ab030a099c134810b01221e5cb5b54fb88fa02aca7d550d80c63442802d005071e3fa219bc119066d1a6e86790fb0d3553b60838740a9bf3a241c78ec0a9a30e349a78e7aa1cb439468b5499a0aa0af2299c38b034e05ec02b841c834f0e2c29980cf09d6069a75bcdbf1d6212ac75b5275871205fc1b1444d88d2113289bc1cb038e3c646904dbd863a296267ac4a9024a0e340db8cf51462043418e8dbc99eb041c1928dbc8483004c0058087048129261918a48972f13c427a8a38894b041c8b344038b522e5a0adc6d30a1e) (ReplayFast.packedGroup 6 0x293423c8ec5054601ac6d045278482022c2a28527132e29d452680ab09e60f1423c806b0fa6214c53e45278de612a429380ab22ee0c6c37385f307a21b741918a448dbb02dc6c54527ac96261a1e4c6f32c95090628385fd25ea0ce435186c10dda32241208223132e22dc53a80ab09e60f1423c9365121629f2111c54521fd067e38880710d32141c32d90bf0a8a12a41c68a93133202ac0cf8125094a297c0c286a70efe1e0c3f287f309624fac25984c714ee0f0c1e485bf091e17ec8c18417068a29fc11181ef08d256046f087a11c55067e4cc817f0a0e158c25489070d461b0445785bf24b6123c8dc85fb27b20b7436e833905de0bac293852b14fe293c1ae808d08d2067c2eb900d1e5a07dc7ab48af933202ac45d88b90a0e12a453b9549115e13cc23c85fd06724d943768c8914fe242e2468db2920f141c25492f5115e123c46ac5fb0dca13ac27396b3082600f4785954d0d2e1a3413d92c4915f293c4cc80ab0a8a12a453b9549011613cc23c806b0fa629fc429c48d19b11de608385070a8a16fc24785fb06361b9427396b30826018c1e190e502911dc62fd850b23051a660388699217e1de442993950ee222b4457838d0d7a0da433987290f8a47bc26e958e90a71a6485f807110961de63bc8853151a297c97f8998910b04b4ac748538ef20e346d186a32b1e1374275963521951de60bf870309521af41b486c70e521cf43138711117645f4057925f2ab6552405b8d768e23041c057895d03091a663bc90bf0e2258e4429892f12561a6452e48538e2258e41b986cf2db2570c52c84cb23491c463888a93181e2ebc401c32b28491c4638893232b8604c452f471197522a3438890288ef342fc0388385071a245406780bd2b1e200c3bc48338d460c6c865482b89e257ecad2480386e61514425882b132e200c545482bacfe45dc41583230bfa0a744c347b185221ec49e6482b89d6137487f91770f631a8cb284779825a1ec43bc8325151a26640e98a7e8ef31de454993cd181d1ec609687b12a0e1a8c6d1829d13311ec616a87b1279a57723d8c29716ed1de61cd89530f822a348aa84f12b490b561928323149d042e8f9829d0203433c3dd826880e301c4080810b217e0b54918935b0f621514b1c945d0ef22c5a3d8cb4b29e62eb216ac10b217e0b543d8963906e6552c52d47b1895204942528a150f5702a422742d580e24d6c080426986e60562080c10b00e242fc3d5810104d20b543d89049102a1f0c1b995b285ab303497f8bac84d30c3c13483730a8a0b54401c4f10c730a7494842d59a0e2d0a134cc0d2bc22d2a080c10b217e04041348639208509a616a838d181a2a445d6958f065604b49e64101821601c485f810104d2410a3d5c10b217e1eaa3d8d63917491eae50a9395141918e62548125071a0b540db940d15124a3c51d42d5871a563c09696392b42296a134d19b06e62a24b4f8a3a83d348c42a28db71636043418e91f30f061ec43f981e90d4612c416a84f303a22cc458582678c02281c1a18c8283d348c495584610a9e1c9c30d80b70152141c8f992030f0a018c3d58269216e2c6c18e81d116160d0c37490cb1ae205b436882c920823572085c26700e242fc08581e917be18e23bcc17506ea56b231cc2a926b648c41ad810d055247cc86794fa86b759f458d41e983d2042c13390bf06b618e4ae382a92cfa1a6a31cc5452dd2033ca0d86388eaf11cc3ab463985520dccb1c8397172a3a3c3dc435b8c725ba405e80cf0ef20aa45d48bf90152043423996f701d5031e290852302f205dca4880c683d3042c0388267217e2f7c187833b05520e340dc83690e063a7c07d85452cfa0c8c5a38909121a2c2c278929106b60dbc185824b03d23962085c26700e242fc085935b0952049415485450152113c086897f121d1d5e20a863b2d2e1d92227c0b719f9042e13382a9217e113c3ab88030216121c27882a90a8a4a44060837525e628c2085d0bf147203040858a5890071d5c13390bf055225e40604757a17e099c227838d037a0aa4a8d916d070a02f409687570ef3121cb6f4757895204943ab8a8d0ee358e452c4757820e13d4652956f1b81113e85f82670eae0aa4060854512f259f4227475780e204061c681bd0e060da4a8d916d02fe0e141af80cf09ba13ac1378057020253422d7ca3f10062cc2133c071217e099c2d7935b24621bdcb1c88b113651d261e2900a8def277ca7989c08deb2ea4a798b468d3758e458a46398c7205d4a79904a8c732c6c31c8b468b5f42fc03882670b5e1a6c89488b113751a6e508938b2cc919ce38186d1057616d22d7d6e9017a033c18785af2c72284431cd049053e0c7440845af93b2277c8a689d4861f5ba40678057019a1c0c1c2817f2a2204ec1b4833b01f61af44298119060a00ecb76426780e242fc133935b053e0c3ca76963913110c3e25287411331099e133829f061d113e5cb8a39088b0dcc948430f86e60e5c3dc93810f750b7e1b9916682031c0ca8883690d7a1a8419c810084cf0a7c0608703071a05fc1c2958f2a22137427594ed151a22ec82488150f86138cad78a4f06360c7452f83690d7a1a84080c35f0dd6093441f40c1ac362d1c8c78a3e80e30b7c85f844f00e203045098c1122d22d240ba8545020248fa085c375021a5c52060d0bf05be)) (q (ReplayFast.packedGroup 6 0x3020f4d2ab0a9e1234342868b232e015c89b8ffc825704ac38184b30b5e1bd437b829d03d116be3888343025612cc2d794f30f2e2d5a388c12b096615143889243015e1e2c58d88af16611c4609584b30dea16bc0ba84f109661c44a798933126a2d5c1b89053026a4f2c191908312ca189c32387b908c20e4414a86928e2317f499782ad0d46372c3a889351a0116be09584b316364bfc4e044b38e061af419d90c1246e0da40a885f3240e1ca429686270d0a1cf4a47917c825704ac19d86f71b760cec2d786f70a8a2d3458d810d0d4e02ac0c288530f062cc43f9925b091e17ec25981632b3d16be37a85af169a4c8c58d45af8e2216bc37a4711a9e62eba2d7d32323a504ae095823b82ea1514829878d219e56e20c1d17d296d01de2878ea909d60cdc99786c10da213842fe8c89296a0ab46e593b50c96015c34a868f226a18443a68571211a060c9a2807705f208ea257d333265e13ac35193f5048306e4b65412b969a09040958b1a848304349918b470b7e27044878b308257151409585bf13822cc40558479078a090458582a3120e1d9c86787dd1e8d09062df8b31078a13cc4e084790a1e322448689090bfa4cbc3a386a3226a4d9459c848d0c8904ae4158b46818304ac08090bf0b5e09040608711071a4214257838d210a06dc8c3471186360e34842873b147109061209415071a42148c78b468b5f04ac08090bf018209048ae831b22ee28f2120d15d147d0306095810100e242fc42580c0833f5b645a240c189ea041c18d854511a2030412085af0d461de2095c071020242fc1c6819f025642140db9187095204941c681b719ea5034257d43929e62962095c4af282a22e445d94f314be1af409583690ce616063e28728895f1c4451f42419b4628fa0cfd0bf00e204040cf8241095e505492c857d8f2e2932257d62922ee5b641918a2e848312bc120817506e20b54ab64241968e16fc2d7419fa17e01c40808241095e0e340d984a9265e1a8c2be819f0b7e4d64b2384a91d921c74aa4457d86de0e340d98ead055a537a257c565018109060388101095e16fc99786a31b460902257d0bf1eda434a0cfcb47181e5a54546410180e242fc0cf84af0afa0c6c2c08101209220543e1952882030d0c19d831b0b02257491896e913020a7405e80a912de0434080818492df2e541b9876d072125769188ba916ee5ba44c0810d054602f45fc80a9030a1e143b591f68afb42fc038819f0afa12ba487c0ab10a51bee2fe8c828afb15f42c0817f0e060e144c086fb2a22015c05493cb0b0a189c12681dd016e3534699884d84ae365237dc5fd26664cbc1568dcb09ce1b4435c8d010df3192c1e093bd00ad16062c0830f0df20d0c18d817f0e0648c4287916b070a5ba40b086fb0e770dcc89146fb93b227241b9810d052e07446fa8dd904de51d40ed919506c6002474246f982fe1c0c1c289812a22015c9e58d010b0a189c12681dd016e0dcc6a145eb84c2342a2c0c30f24622844278898113be280c08680af20de06122bed23706761af4381817f06d2481c394873d0d0a523c83244af833e45a40cf8071217e15f425785eb296621340cf96e9130202f482488150f86202488b87e5033e04ec28785450d9e0dccb1c9111242a1cec4978b991256147c37d86f916aa18fca5283430b022e3c07e961c909b58e44ee45eb8bd6229ca0345eba842283a257c84d121e25742578b7d05465ba44c080bd23f22ff2257c5fd06862ebc08684f10a1e1514b748981017a2ff423885690bd64a6c404880b0d460f0c3f290cf0dd6282c8278521294a12ba4aed323130243845cd490f942e4c8c4ef484d942226045fc8c0f17525ba405e9513109a131c3f395808afb067c03890bf0afa2604487495386e657044bd8396921f015c34c890f2092202440a91170f86444c1b995b323c62732487c3852dd2015c07d833b0276243c5078b7512de0c8c9958373015204646b3949f2dd9243e28786f3114e25f22bec9810afa13c448796e9017a1da450b8bfd16fa0a8c8fc4769817a1da2487c0570d3115f607d813b0ac65ba406680c90af9242e19191dc8ed3569440a87c30ed20c8c8bc4769939e074c5b5469981f60cec0bf813b0a1e17f419b82ad1b9631722bec0bd00ae0cec2878a1112e62fe401080a9053a0cdc08c8b772dda0c8c031807f0076548c60f80e717ce34942eb876909e611b469a87d503ee488a000c57d284e0002257cbeb17224c8c5f3419f80e242fc34c819f121e4aac246846124864d6cb9784af12a625744858a5292bb0a742a284f3078a3e143e08853021a29541b991e326ca0e4452086a32789254e2a284a914ee552453f84a509e6399a257c545131a263c4c484f3078a0434835929d095d243e34c819f09524d6c09280b7020e1e860578cfc848309043d0490788f201aca3e4527821a1a9c48342238bf6460a0cfc71100e21a6428390bf071a067c29387a1068a16fc111899714ea293452e80ab08f20a8c035810d2405088e1c683450de6088c35186a70dd23e9436683732b351e863d085bf063645dc4cb8a5d1217043408549079fce06123d0c7a1132e29d452e80ab115f0434429d07303091e8611186a3265e0c6c8bb452782fe141c25485270b7e123c8dc83390a56235416e82eb2d8d149e2a282410a4e1a8c111899714ea) (q (ReplayFast.packedGroup 6 0xdcc29f8a01011a27723a3c3730d9e14fc88983c921fe593c8d2885d0d4613dc8aa838d13025ba402b87470a26270c43989d3079e561a3a3c98100ae04ec08e92f701f631343a396ec8ed3272c05041c588ea1da40e248af807a31723b4c7510ed20dcc4538ba70f4f5934b2f85230f4e1eea3b4ca0f2c9e27623a8c13b0d86047497b80fb189a5bb41de87478a561a6601e845382fe0e1422941c588ea1a643a381c48d330e340de8699071a563ca8d8751017a0a74b3f8a8b16ea02a41974699941e5b644c94475910611d409d869908fa1da234cc475110630044b1967f0792593c1548b6d173a1a645ff447591061ccc23a85131012205488b87c306e6444cb2f80ff150911d623a8c008e2f144c7898d131122202c07e8523078643ecae28716912302ac8da851287ab1b0c08e92f706765bb41ea86e690971934992440d8a021b0c08e92f706761032228c3d50dd5074e8908512814301c4050845103a5114ea88932c88a3114c8c68451022a04ec2b184a10e0605fc2a88535083e1f641e180fd109602ac82292e70309212e3ec918d008e081c8f4817f11223172229d18d08a2045409d87d9008e081c8f4817f12e63172228c7d9231a011c0108207071a57e4878828da52e563a0e9c0710142074c228845308fa0a3409d87698a26202c40a90cf0f864672229c28d027615248a38a172bf6224c44885010ad615b427b846108ca27e42298a02851b451c14686f58156152428085131e26202c07e90cf0fba43eca0485210a4641141e184c30d461b0c38b8baf020a2a4a146c38d037a451c50b8999026213e4b91828d13bd11468a380a108a2303a28cc7bf02b111468a384512dd202f409d8a1112e625d4280838d13022fe428c8be7079e561c5bb82a30eda242a28cc42108d202ac1ee92b724421f9c3f682a3219e1dbc5bb818501d20d0ca4b4451a28e28441c681bd2a36033c5fc84690f150f3e08a811b26550a36ac7951b019e1d443b441d380e2028428085492da2074c14680ab0a263c4c40580fd219e1f7487d94090a42148c82283c309861a8c3618717175e3d24608428d8a92285c37a8a1483a715245088c0d0ebe303a0d2c3cf0985028644180a123d202ac2a48c03034a11f48f4828d150e2604b748bf3017a074a146c54923d249bc1468dd2834b300c441838d180e0aa41048f8912b102860d28883071a02848a38c03150e1524055847d1e26144c09d80fd1016205486787c30ede242c5b983852612018c92440a191060e342a480ab01420aa43af8c09180214647af40a1910602ac0d2817f0ac60e345ff8c07150611f478985130da63d7c384914101fa205422880a10f863094485949f26122dba3afc0ab0ebe56a20d2c883034a451c6018b5118111e2e3128954834b0e340a281bd064a220c2a481a5180659e460341a58ac61b4c1c48709034a450218cc7b92c3e1eea0e2ca8b1b7a45da07fd109101a45fc40491170f6613e43678373064a04c49ab83d106324444ab38315029e03fc0e2477981fa13261b983250991008610380208ea313ac24f44c9abc613223a6c0af1d4a564a3a3c6cf06e60c94b6c95f301fa04148c68ba68d8f1b1c1ca44c9a20a0e5426a84c923f90236046965e8d8f1eec29196c08cff0dcc19296d922a6300223ac67f15010b6e25095d1211d0a364b3870f12be0da435e96150d8e1ca45b9862708ea45f492f8be28147463435d85510942158c0bf870321561c9c8468ee909790086381817f06d21cf4010408d88ca4d1a010c5630aa205fc25087030a6a46343ec80470d7614041b486730e5e045c89e908d2ba245f42ce808d0bde008437580a305b60a3223ac47522e11bd623d856d1016433c3ee90fb0de91c4683387bb2b5d1bdeafd856c8deb3f1435185578c3e155c38c46dd88b2015a34dd27920f516be23d861f1cd2155e92791ff078643b2292c3cd0985112630f916e851707240e5828a87a353e488442418a8a4362095c4f308c61122085d49701cd04063799028818303f485b40778aae1492038c07102020304095807704824574085419b891a066a085c3d10b5e490c086810b136e02bc42945af87a204341b983fb137e02ac4298185165e433c2df87bb068605641518b0887a3151425488ed11d626cc05583d124864aac2a78b0f285e118424684f316224d943e986a300d64cdc57f43d18a8a2c6487f83c922ee1a8c9e28afe848304ac0388101018201dc12095e1048253cc120837502ea414c3c69083219e1ee42a2838d031203f41e891e316a50f460dc933a848309041e88b1506e60434257d1e3088b02bc74543d18a8a13c414b844484830904b2283d12c722bfa1e8c4a9071a0d0c999932f0d4606e41f280fd1eca43bc47e8d00848352cc34d41e98676143c64486bd03d248da11dcea9265e1b3435190ea80ef0304095810100e208ec8ae833b0b7e12cc2a28241137e2cbc1b98479078a3e143e0807716125954ace4241867616fc2a284a900ee43fc8bb86a306461b9c4d88b030be602ac1e283d10db901de19d8076847704ac0388101018208ec1b984b306760e341208b452092448c40596550bd212ba120c33b0a8a09042789101234a1a8cb75424189660e341b98b45263e43fc8bb832310ae59fc3518b07219e43eca8382412c7603f412f8184825742fc03881010256) (ReplayFast.packedGroup 6 0x431c192917b15191db60e395e911cd1da68b291328ea32c5c5a5964f16911d161ac941906bd195e92c8ba88cab2c545a2964f168d194e70b8ba68aaf194c2ab970f025e5c8c5d74653a16a58cc70b8a5e833f28e40cf8b468aaf385c52e44c79b5e4892197cb4511f61b4c19786b30d7e15fa197cb151472152c36985010c3e0cbc26396570c6e195c59a846724e61f9c86787dd21f6155a2d7c1750a7e42d4b198a9106e220d4af840ff857e138c51e80ff1699138e1c681b709c628ec0488a3e89c7138cb6c8b4a89c7442440a87c31152138c19c92f889c75b6458543e98d8658cc4589053218e420c18d83231012292cb3a96f909ee29ca1ebc33907ad0f3636986c30a02595c31b865707d228f459b890322120f44338880901fa1f942619335079a2cba1f4c6d32cae195c36185af06720fa4b098a3a87d314fc1f48a35145e11bc9a384e28b5f1b4cb2b86570c6e1404a5a86c30dd617741eb85af147623fc1e8867101fa5c222d7c3e9146a28bc23784472bb50fa628084f92212202c86787dd21f616ba1ebc5010da61b0c37596570cae194c32a87cf22be12847b396f9107e1d14009800b003a455c0a183e907ad1d16296852b070e5444338471191621c42398cdaf15151c466d78a8887ab432c1ea4671a2be15fea3796568a33028451c8325168a1c445a1408d8a7e2c4caa195d525ba19341b7808d16650fe628884750a960fe4146c28d2a7d052636984750a96595c31b8657029211ec30f856d1016203c87d882d1f8a2d9c33843f98a2211d42a58b3d1626550c23d86d32cae15b431b86571016203440a8b3321f645fc3e183f91f8a5afc9818b2b0d4628dcb668b048a232cec70b8b9c88eb2cfc6008c05074714fc146c47b1d55052659e8bff180a2fbc8298465224d045e51b8a8115062a1423d920b2cdd028603880a1022e052411fd18d246252bc9ad95f9014505761b9930c8293220c054829d070a1c0c9ad817f23d24aac23092310a9e158c0a491b9091a02dc0ae83731842355429a82ad0d123374a928d4282bb2a1c5d18be31e1a48020a4d2310a9e052444180a9070a0dcc05b8d848293220c054829d08c2301c5438ba3020a48048f98be30f0a56343ef8bf30a92566208bc071022e028208fc48d019e4ebc9514117a2d20524146823f023e045c2a691b9254e12341c6815d05bb02dc1b694d482bb15644cb89dd140227dc367815c823f045c08f82dd14ba0dcc3d342ddadaa2eac154854912fd047e4cb96d513b9045e440854d02fe1b0c853811f022e144436190a701fa0b74547899705520c6216ec6c30ef2429a11fc149051a0b7444083a3071a0e1411f86a3224908fe2a691b90a0e429c6ee9191245a200484490550b6657443738345055a08fc34743a38a9a46e40bf85070d865c34853926109d6047c08b847485bb0a3445396d92cfe0a7c4ca4149a2d20a341d18519150a220c0558373064a04c416e8ba1020a06143bf8783219e1f948bf87bb274e39740a48391098e2f8403180d92b0217eca968bf085bb0a341d18519150a141c2bf8be10b7e123c8dc833911aa0bac16e8385239115fe0988325110611e403491b10ef61dac4314519adb215241b9917707920c6c11d8a468747220c146854901560e8c60282a912a50e8e4e383a288b30e14067950508b10e8eb6c8a82851b45a4146430f8ed61462146c28d061e1534b6883a31526152c9f68a91254e118424680ab14fe108439886a3283d0e8e14683a3061e1534b68857f23721d445d78beb020a0cac3a247518a9a4a9c230878a8aff5b442bf8c11175e0aa4082832b07364b843dd457fada215fa3a2c0ab213515fe1928745020a15fc9f680ab030a1dfc3c190cf0fca45fc3dd814922a20e6c485806301b2131c5bd95810c0254b45fd47458a961d7c5d6457f82620c949f6857f17d10e8e2a6888102fe1b0c853811f022e0e8c288d1b92e1a48b427584758b1631721d1c30f2da20e8c54993ed15210e8e3618ddd0786429c07e83250746304415480ab08fe4b54af543a38d86429c07e854b01560614312957e861f5b444cc830f13be285c2a683a3254e46e424689f91406504c27d83dd020a15348a885110eee1b34938905d0d4648b21d1d6d1061e285cb688a151332277c1958710865f04142a591d522a2148c8a2430f8d86429c08f8ddd2da226642a68507061e4a9c8dc92f52502022c1d189cf0dce0ba4961430f864a285c3888a14851b5b44604828d174604947868a87110647ec9f68c071c5a02ac2478cfd17c64af4640428dada22a1cb688131064a220c05593ab06722dcc03382a312160cbc3de87bf017a45fc3b591b128fa2f8c23480f317e5071688f92148143028403881c5051a04ec381830f040e463408a811b08a50c661b98319072d0c3e146888313020c3cb7480bd08ea11f4b6f447586e62e745f6829d0eda0562146c38d08ea081c8c687d9004257e48788047051911d61b9838d037a220c23a851f8a261d1440a447595020c941b9838d070a546c0678ea117da0a746378eaf1cfa2ffc1b482ad06890716050807108ea071428f87688e8f144c4488f1310160f0c07e90fb26a2130a28fc74706e614fc4c096e90ea221cca5d80bd00ae0dcc1c6892d17320f3c238856d101220543f291170f86444490a851f16aa4adcac38b8e90e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59ec8898e17055242fc4ef419f8a9a5b840cf82a52de61d42152c90111fe1b4c384815b22721cfa0cfd0bf033e5bcc2a696e1169a2c641b9964d0a461454ad682e6833f42fc2a696e10e1e4fb4173415bad12545208bc0ff011a02841c683ba81ff023407f80a100e2045c4418dbb11062cf4154815b16820dcc9ad8b132c9a148c28a80ab2b81056e47b88f90dfa056a08bc0a1011a03fc1c6908481ff028403880ff217e59f40cf81171809067eb3e9259180e045e154888281ff2cf459f90bf01222d02060cdaf2be90236050808d01fe045c15c853f0182463407e86bb033e13049988149054a0c7418c96d312110c663ec86bb077a055e28091ef0aa2465c0ab918c854b05248c680fd16360a9457f42b98572463407e8549216d0ae60cf84c102921aec998918d01fa2c1c5a382a586e612ba0cfc7d9077a140435d91ef0aa2465c8c6921d2bf2055e77487030d89045e04680ff014201c40ab8117033e484c70b853f1746538c23e8882833f2c4c18e819f1682440c1b986c6833f23dc47c93272d2644bca24411782ae2cec1b8819f022e2584387893928ad067e59d8b9d150215244184157ac2a045c909915d015e14fc582829712a62d0208bcb3b0f2e2db207fc0a1011a01c407f811702ae067c15240c181824632152d18d01fa0a9415c9625162d0ae68c680fd053e0c62152c14916362d2c18e918d01fa1114ad7428da19e065e057818482af05248c680fd02ae05244318371231a03f40ba90b70a2a58b20abcb152c4a2d1a0a4c7d9077a463435d85510a0212842b086d321764c9c37e9663242e4174372872b0c16435c1a385b50b3a57e41a181570802174208bc0ff022e144429f828d16820dcc0a4411781fe42ec1b78117029214fc14641498a7e2cf4589847b268e597a08bc0ff21760dbc0a4850f0e1e24e45ce8bff167625840ba8837054a2db41a1909e81ff03fc08b8197033f463407e8a04832f463407e84c1032e0f4451d4197a31a03f43ec83c3098214fc1e8847b0ada202cb9792d4822f045c07f853f032e067c0ba8371106a0e8c5b792151105067e59e8b41160a11ec1b993472431065e07f81170a7e065c1b89211033e0e8c60394e308c20ff475d8b68833f2a1c2b98a82832f14fc59e8b4108f60dcc2b688150f8657c208bc6d30dfa045c8c690ad05d246ba08bc38d29e206dc85d836f01fe14fc08b819702ea14fc9088835150648645234197967a2c1451b847b2432447c9374117a9e214fc35e83392df2485c5b484ef0ad22024841905325f228da07fc0ff022e065c2608710832f13048c680fd168e132451c411781fe2ffc59d83712c62300a07fc6fd01fe46348d782e9215d03fea788bff16762a04829832521061ee485d836f053e0e42046c0a100e203fc0cf8117011a4e5c1eb8e1713be42d44ee4117811a194c9cb88630cae065c89d408d822e0ae4046939705ce4e5c1978b19169a0c740e9c37303a50cbe9cb850f065e0c7414e971707350cbe3a38b1a85734e5c32a419f80e2028407f8117033e0cbc1eb853f071a414c70b8797216e420c4ed89c301fa2024ac382b913a50cbe07f80a1033e385c4588ba4833f067c85f87510a7e0b9c104967905520dcc18e835a85cf27044df964f1365067e4dd8b4327da2d1208bc1170292067c263853f02ea0e342ab92dd05ce0dbc90888352cbe226a173c5010ac21b4caea96370f9e0b9a0cfc149022e067c9cb87a6833f14041c6819f11f623f436995d52c6e0b9e3df82e6829305245898a3710062cea08bc11707f1050e1b88924822f045c0a1832f07af14fc0ba90530f1a433c0c59083101256f4b3e432f86e2385c90889888287131c08bc117028614fc1978a3b1e9228c2197c53f064a0f44b3c8105162d050e4c288031365045e5a1832f033d03fe050838d037201c407f8117079a220c0a1873307ae29bc2ef43d7967e2cec2e691128287050c5378c0312c6258442a4143aabe2d0208bc11702860f5c29f90b52e1e538c23e899687af1ccc3984143822e1ccc0cf877b02861404b6c8733033e1d1c4c241438cfe28da08bc11702920f5c29f814302ea36bc689899882871b0c28084a1296a1b4c3e787bf23de1da4009801d028632c432693250a5603048ad43d787ae36ec50843d78d861404a5a86d324ba1f3c3df849f23de1de43b48887115a25440978e5320a505260ba88831a2636bc5404117871a06e408b814907ae1bd44e043d78d86140425094b50da649743e787bf093e47bc045805d0eda1da20a4c6c30a02067c47d88fd0da61efc8f78768822f42fc5a040ff81420e340dc8071022e03fc1e68883114e11d207fc0ff06ea0fa4388921b0a7e210caf88a8e81ff1ccc07f819e822f02841c681b900e2045c287833b079a220c6dd8148879b0cec28786c3023a4bdc0b383e508a105265a081491675045e0508071079a045c38883e907ae486c54943d7a96a0f5c2be43e98e2216bc08b83e90e21045e6d78116879b028403888a90a32138c1e68b4c89c70f3427148a9910611d49f68b3c90e7152c85b48639c2e2ea23dfc5010d7e17cc372428f8c960a3a3dec463256d155e2ab84c68f4f1e9c3bd964f2c4d1e9e51f8803163510f631280af2b92500c290843c8f170cec1eac6c307a915f690d857c8ef707ec51e4779864a2922398c73102ea) (ReplayFast.packedGroup 6 0x63c057844f8c4636520c7c18f1425060605b926924b6394422781811ba9113e24d86f32776182c279884500ee27ba1f4c6fd016e5cbc6bf844f05fe049408683e8889f30b4283855d0a9a0cbc883944d1a660eac6b982c11ab6358c9a5834d2ba242621adc35b28ee141cb7a83670c910fa6b97844e86b70d6c84e83e90bbe196c3118631015e02dc6ca45df83620d043a18b1724b602bca1780b71ca2362a1f4d09d05fe04341f4865b0c6202bc3118d951e2e38da1f4d09d05fe06c41f483410af62d2492d80af016e2cbc72893d087d3427417f810d0a8a06c4305884f0f0e4a2c23080af0c4a1db21adc3e905fe04942ef863106b63b643b4c6230c4a2a3a2efc0b72e5e33f40868a5d14621bcc0d789e52806496c93480bd108a294c9448a5486b706bc51e835b13090fa6b979107210206bc2308a3d0a9618941f485de85bb05f411e82dc8ec743cc74c47478a96519a1ebd25917110b760be807105ba0f5c39f90dd035a26d45868b21015204340c287850fbe20b43a38b25054202dc6ad8623245252a41598b1d236e2c7a3a3c0712486243c58e473f86da17d2321c6230c4a2f522fac0b7015e35fa1ebd6f306da0f5c03894db13690f5e2a6902285bb01c45198a5105ba049482680710f56262a16ec23f00e20b744c5418d878a2dfa0bec74702fa2a340c6807117a60d9ca6d8a10831b303c0388bd30682143c508838b0f122144054897512e605d42d495a90c4a54cc5fc8c0d07ae1a8c23084790dd21b9c5f385f507a105f60be818d03622b644ef81b128ee190c318873e831f02bc0c7862507ad1cfe50b86f9815e41c2321d28b08c2441c17f925b142e02bc4fc86a70c4a4d9a0c6c17d14be0634549856186ce190a0c6c17d015e297c0ba854b0ac20bfc786818c8ac305f42838a5f0a9a15843518ddd289649e439f45618df226642b08a9082fb05d40388a6d171602bc3b196f325562f3423089ed0a8a062c3c2876b0ed22f5c20a80c3178a12240be8bba8ed327b49558461129a252c92194571776489c5b24763815e01c45c5817517b2152c3b18bcd021a0636353818d0f122144a99476380e22f6403889ed0ea302a41c583e98c4a0fa23a3c0710e8e297c5c5874316351d1e0388747168e2a343a18bd28e8f1d1c3b187510a961da417f810d0ef606c43bc928a8ef7152c51f96fb0ef31184057862507ae1db68de818e8ed3441c84e81af147d1d8ea3b8cf9147d1d465a6874315251d1e0388b2922d229b239fd3f1289a3a62398c12f02ea21048a4851524711c4689d8a0e8e1703f40ba870525961dfc8ff431585960b4418a470586ee58b237ed25914b91be64cc9081091a16a453f46f593d6243c5dc46d58daa271403689e08dab01a40338b588d8f27b40338b648d8b1aec09246a187563ab232ac54b0caa1d7c58b4655828a195492d91b90b7e15341d4867f85fe04949754655828a2c3c034865505fe041c487465789fa02cc63a4655936613f4059923c8ca713ec9d3464d88ce1f6a324ca310c875a04302460b8d4e4942302cc5b05fd177e8de95ba8ba304fc8f042c79f320b1c78845cd82fe3172085c98100ae5ba42818551079e456a02cc0a90216061201ac03500b116d6390872523e116be31d95088afb12343024573a04a4cf46c845618c42472c1c5416b8e0635fc69987211b2a095ca148d4c80c301840b544fd900233ea059c4fd0a9a510405990f10f99106623284188aaf05d46484213806a084a28cc6c11ecd14460678f8e89df0e9c92644e3989e132612f8d1e898f16946d644b5905e24120f4c3bf03d112be384927488eb1c2c35044518da216d2222c4eb204110062a28d1687fb0bfc56643f98c92190c32680570b39029e01280a687d3151cabf424babae092a1ebc54726910f4636a8db28793170425a43a38b4e20f21c8c43f0e510e2e2a5894e86b7152c3af8a3a865f49e4a28430f87160302173c2e905cd0bae66b8cd885cf0bac85342b9901659ba152c4210f7907a62c485970df1067e192881082b70efc1e0952a82af1c0c22940ff86e61bcc8ac40c18e0a4702050c6bb02ad0236ab88fc480e301c4050808d01fe03040ad819f03d205c4683832f0d46438c1ba81750d761e2c4ee89cd052e20da0f4c19f065e1afc35986bb0d464204246805708c215348dc878b03d205c41b991252caa2cbc584806b05461d8a11dc371106d067e8ae819e83d30b9c43686d30e121ffa0cfd081091a11842a691b902e24e5c4e08b3116722c2c055806b0546241c901876701fa1f747a794e882e315348dc878b220e141c2fe834326620ab497e928d02be391c122415b82b61d540ad8549018223e447b837302e22c141a18d0104762cfa0b8c3730182220c1e482a320be2cfc8dc81e916562c4c187890682b7220c6dd9397168103061c68507245614ac90483bb210a056c0608a372db22cfa0adc38d0a0e48ac2959209077645745a04117a0fa05c42ce40ff811a03fc0508071022e067c15282b90fae056c1ad81752de6340c608435bade6284a0adc54d2dc21b4c0a4870902b61cfc4bb913885730a94829879510be1534b7091130572385c5d642b9854a21cc07e90a729d20ef436987090e7e36ec4459138854b0a94b7982b8865f5a2468c42b98a9a5b8470b94d313b90a96829879510be04d41b8854d2dc2)) (q (ReplayFast.packedGroup 6 0x16f4435899d0cf607e480c86110b4218cc805956124f2209417082ed2c81170e6688faf016e35fc06980f10b7a42248058431202619ec80c85a18cca1eaa218c0d30d0a522c10242e18b7a071c35040f1816e521a069d017016e35fc21880b71afe405c06980f11e6a529c3d240f1816e35fc130901681a71f6c05b8d7f19a21f5c80b873f07d603c46d484332016101c80980d303de18d2069c5a101a600944ce82191eba188c65440f199a21f5c35b901301e2080c32440f18fae173c2b2868320321adc80990170b421cfc1f587db19a202dc6bf87bf10421d6c219900b0b8601240f181df043208a47ae8fe9009a03c41848e1f05c23f5239fc0b71afe1cfc80b46b78fae02dc6bf90170b9e1a2c35b84070f491f6e05b877b9afe1dec80b47d7816e35fc80b825f1f5d1f3ea44945e8cf719ec91d477988fa1de23e6c26b1eb91efe32e94c087470e8c7ae47bd9e6a334412a80411f064064308826f210e167c6d4865b20264b0c2d385c7270a509c2f240c58b7a326a047c42f201d013e0478f23009e03123d5c21501be09447c1802507ea1694a618ca910423d743ad938504fe36a23bcc47b13e91cfe219900b21121dea35bc565093210c6218900e8d43167435b86328c1710c421790172296402a2e7c6a10b9e3ebc30580b71afe19dc102948704be00ec80b93ef291618442de863324864d5490e89a30ef2402a305c5cf1f5e334405b8d7f01be0814a43825f202e16f4a4586110c66490c4d1860b21121cfa3d0c6f30f2f440c18d85be8ef30f1444145cf8b9e1a8405b8d7f0f421e5c8dc848f0a9a403c3bc90171e161e9e217900a8ef302dc3bc8d7e8f4b10cc80547a1816e35fc35085cf19a21e5c92191b9091e14b4807843101c2405c33e868720324d3420b89a50b76110c3198da904f25a423cbc0b71afe1a842e78797202e1a243054797816e35fc2e782ad0866402c31a877b84c23cd23bcc4310866403c204900a8b9f173c350464984ea3d722e7c649016e153c381872b1afe1cb42dc90871f06095479a955527f6326c7f48e1f19a2051cb97951f056607bc84585cf06b11db64ce8a1b00d22ab202ec6df00b9182e840860b201d1d5e4d58add00d228a22e7c27904f609cc1368da920323d747c181e78c1252fc04987a480a7173c02981e68c1710c4217860a8e7f1a1439f4751abfa2b5239fd6a920251416282956888cf119c23b8bda8ac307d47ae40e5931629840358a4281c7038c06e80e50ac11cc6570846315d11c4654d83c5153d1c2e1e28ae08dfb26840618aca8d4326a433bc0b7015a35fa32ace27201519263188527202d182e80b9597201517ae2a3963a8bbf1b544c545619b5246a46bf45278c46189457c41118cd6168408844d1801e3b52127cc3926be093c9b543e988ce13421cec5090276491a111ce7b1a16096c721418f9d6a17ac721410b807e17d206cc2ad1aa500fe0858071007e03641b38b8b170a0514038818f024a2e0c08387ab13a1063e038823f231a1c2c58640d986da0e7417f85450216041c01f80d9175213d45d393e90d461bcc0a2812513b219dc6e68ba507524cbc70a832716a503661b682ff020e151427a8145024a0fa40988dcd0756088c700817503121dfc3c1908322fe4a940a580d9031e277a1f4c1af1b990e7601f810b073a0fa456c89d887d30db45d383a90a022764054854b124e24a405b8d730c4a1d7c1938955174a2d4c230929e873b0db488381af044605d41ce8d03031d0e765d7875113bd088e58c8655136506061a59472807f042c01f8321044500fe0858145007e04940c0810507523732111c10b028a00fc0928f62807f042c19083e90a0212840858181020a051411183a9067e504489893fd22620e741d48feb007e30d407c85d72b6d088e08281451c2a149c79482230d423e9a293d3c927f61b9a111c25b044513be12f8d0887d3042c19081810216051408283e9285a00fc75643e9875202bc1f4403f9b9a13bc17981211c9e00fc12d8d1a87d33854111d1631ae50606085810500e206045e9832104462c8c190813100e2250449f836d020a279c05481850f0645fc8d580a3178d088e1bb873083030db4082814521ba06cc11f8125016e1e820bed37f03b601140b3416b8b0e49fa085c10b030205ac0be836729b627620bec10b02d65a0417f810d06ce02bc1f4416b82fa08f40c0816b0216088c3a18b44844702bc05b822302d6042c1a086252aa218c46ca435b82ea4f5a111c17d0302042c0b581ab0e2205f40c0810b02d6341c0d58b1513762d14054854b0de6149c17f85030c4a572421e875f237a0f0c5a1847908d22cb41118b3482d7060452c810b0ac206040be8a8b0de6264ca01884f0fc221d453d86250a9202a421e875f2b920f0c54491bd0ee22232085c181015e02dc08581b91a35042e0c0807114ce05f40858bc700e22e1408680af10a606145da877f0f0a1f943b587df00e2279c28780af0a9201c4b74898106b602f45df8bcf08d217ec07480631b1d042e038818114ce1cfc2b185031e8a154425080b700e202bc49f810b130205aa1f4cd7f1e2e387a1adc07113ce5ba44c080bd05bb1d5c5df418182fa0b740c083670be906061ad83e903622b640c0818fa4b227720c0c1b12516118488382ff20fe14dc1a0810d15b205d405b81810c62) (q (ReplayFast.packedGroup 6 0x51416b42e985d20db21cec14500ce1db2174c2e9028a06cc05b8d1b015a02dc68d87d700be0dd41a48ec085d302dc17480ad117202dc174829d015a356c0a282d7073a420417386c308271a2c373439d853a0e74b3f8aee873b02b414e967f11350ba6b6c89ac85af141c6e491b9091e16fc2fd852b06720ba416b91ed250a13ac27396b30d32104a02ac33b13ae0e740b4805505ee4cbca6444a985ee104491a43e3895201c408383e291cf18c405b87692e5e3652227c631089d235e99c95aa91ab3c2469495d127251aae6e686ab1db5234656f95bf00d211e42f28d87091a2b9a45dc0b714562a940d780ad1136496c45cc6310a4e365244dc89b15bd13561ee93692b121fac26a885b252922c63e589d702d2123c24680bd00c62eec0958bc488e70dc4239488b80e2222c43146ef8a4e1bba456c3c500d202b444d92bd267a3352454c0b7015a346a44dc069078a31d49598d8a907b2b4441e8aca911b151c564875f176d1bbe318957688e70aa423986ee91172b9c7408872910f2b9c0388bc290e72f540388af890c72c9c0388aa490bf04c436791732571215e1908e5a90ab159401f4577821215da420c0bd13c91d463a88ad0907b108431d89fe85eb0bd4a7348378c62554a2e7c6a70b9e42e241ad6d9143120c6098882589ea041c52b8184903b03f40838e9b179920468b487d6811b01c40469169154d0236889808d10ad200e30f85470d29023623f808c8dc71b8c55348018a9a5b823ffc6f32b251fde5908071153d1f5e4da807113351efe58e807115351ef64f0807113451ebe0578d148f57017c68a47a78202193444147a586422ae23cdd25916491e6615080a91b7239bc6824773936a27b44f588832342150ca2c4759817a4afa37ec6fd257d1d065368741165110760bd841c8e8304bc0ba95de8e7f04c4395c10728e246aa1f4c67b0c760fa442246af86e21aba371c371026a1abe310829f2be21abc89f46ddac9e267a35bd64f14391abe28b87ae811b43ec04686ae8d4318c405b96ce8d07187c23f82a90d6e43ec35086831f8a2bc425587408d6f215c3dd8071064a444c8d689ae8d5f01c433d8fc5158e1a9c57846a180e243ec046867b08fe26ba34ad465135d023630f90fb011a1a0a342c3c30d071f7487d924e86a30d449ba467b8c3e17aa33bc3dd093613cc9b0447388e6588a324c4732d4105a60d681688c1b340c4f5460ba5962112304d259146517b66c18cba8bcb15043b945d589e64e6a2e7c7f72875170eac991d72b6514262e18c6a82d314240b482e92625170e6628cb48b633194639825718cd168656584691341163e0078c94849301c455b967f156900b6025802c812718240498248898f160c263458d89b640ea2adc8991419131e2c68632805700ac2634485890a235a276cbdd17ca118c5fa4493aa6244d2233c47b08cd1216038893e877f0efc1e086dc890316c430881cb0bfa17b48be94630b3a44d423a444399e635dc2558d7c824f002c00e812687231ac41c844418b72428a218d4470e5510164d5807113d10fde01d9540806317d40184025809a00921f9cc9b29ae170437343f19a6e35940ff8c6c87c7413452843cb80e228a2188c4930d190b865b0807115650a0e5e7807115e508762428e72842b085480383f7199508561f883f3199907d6287834481af035c77140e39e56400c1308d7481af035c0fb82031941035e7978ccd03ea3d62069c4a11f0d0316516806915c1023e359879a80df3544376405d8b1e1b9a029d297035101469be8944804b0094037404f818604aa020c5d50dc60172018c0d3011e00c4062803101a602dc6bf8f35009e403c02882551f0609bc6d480d7085e402c2dd80412032102c22189a480a3023c05b860b1afd013e79a80d3011e00c405b8d7f052a173c2b284610d12126424b84050c6219dc4d582551f0609bc84385b9239a220c9c6880f105a120431b855a8063173c7d78215202600c480780e30cde26ac23286950ca22692018c2152026023c078803b01a616f47d785cf18a2315423094a72016169405b8d7f0062013c1f5867b03be40640f7821d045e19942e385e51eba3fa440e881f21261f24a5e80530796014418884f12bee4e32027c0d301e216f47d7808f0076077c10e8f5d042a404c11780b71afe173c2b28493088219dc128804f1f0636a48cc8283200a268210ac0f129ae023a0fcc1630379023e66881f9042a02dc6bf82e1201e038421883eb011e402c31a822d0432404c2768f5c85c3034c0fc82150b7a1a24318862f0c1a0b84ab091af24f10b860fc80d30d1208542de85cf0aca18c42ec96a70e1e08b4301920503be18d41f582bf0d7a0114805901b0d5e387a10ac1f901a63cd405b8d7f042a0b84809421599a2085480780b71afe07e406983f7085e402c2dd87bc85c31a1c2d8908728f108566688f35005207e40698689016e35fc10a83eb04aa1ef421f8f830b7216c4137901b20264b0c6d493850eb21e64b5b96b9057e4fc48208e1e842b07e406986890b9e159424c41f981a63ebc07880b71afe085480784310b42105c1de956109fe106c1f182e10c2207e22d0ccd101e202dc6bf8215201e10c47d780df01a616f42e7842f08f6402c4d580490bfe077a218d0890f4d08566688faf01e202dc6bf80df0b8610c4809821501a6) (ReplayFast.packedGroup 6 0x1a642a480710a0e0fb45e5888312762ecc37980ab08f211cc5ae85fd25ea0ce435186c10d6a1bb4269848d177a1084156864b0d1e186c8ef44d38bfa01c449d893d055a3212239c4fb02621b3c2ac80710d521dd43bb90cf023e50245de851d237d0fb61f686a3085733bc3fc8789020e065a1f6d2f500e21b5408383ed121e4b4419389c487db1ef40558830847f01c437a423b864a0c7450e4171821238a20acd18d15d902fe2938ed8811b173c50e406d89e61792027c04f00da02fc4d78ad515f6023491896f3154e2bc42a0837105520da4563823b02b21484aba87ba811b02fc56a8a2d009e01b457d90dd03660c9409889af055202340b891e509ea08fc578417181fa4634aec40bf817e01b402792ab02e25bcc1fe854115a2268405b80ad0c4620f46ca84892b2e4f44564417180da02fc4d0804f21ba287c0b881b283cf03f48c6904c82e3231c46492ab02e2028c24483fd0a8220f205fc06d009e079c20283ed246202fc3eb43eda1ba06cc4c1886910d60da4051899f053e220c27a857683cf01b40f342a38fde50ea0f3c0b7015a0a746ad82b303de0dcc6c2834904f209ec1398d4d19c6365c0f38d38811b4d6c027406d809e4aac24682a3135e2b54574806d145a48c40468aa68547013c955848d00ae153c283806d054626844c18869246211cc3eb9583133d0c5609a9526854701b402792ab091a015c92190dd0a9e141c1518a1f118e15bc5648acb2de611cc9b483fd15721f9c3f485e90f6a50ec9f586cf06ee04d418a43518186588c3b284d28547013c0368351054648c4955848d248611842a78703016e02b414e8d5b0d121a2c3938d951b261aec9ac83731b160e5c38883c508560fb43dc8ae30fca553a1a8d0dd03660a8c955848d0a9e157411f817f016e2894b9783c5185a362c1a895610c990a8e955848d00ae490c2308a2115ae48c454d83752c461ee415144d3815a585a151c8cb072e0a8ca2b8aac88e71af419d919e80db013c86e81450366490c03689a102e32b240a2823f115a0ff2036c04f21ba05140d9924302e21ef4955848d134a10840a284610a9e15741b4823f02fe267c05b8883024a1d741e2810900da30cc7148969133a0d44ab082ad09c505c602790dd028a05c40d943fb8fca5734347420f815a31d20b8c145255612342a7855d06d21c0c11f817f024a02dc056829d185a356c67e83510d1219347789525045231d40a38e1c811b030c35b850724b6123c2df85fb02c60dc420d813507b65622027c171009e26b44d089af01221012027c171009e29e457e404f811a05c402783fb041e229c568949d1531083e1078a1f012228a21fdcad315f228ac154820f2db62a92107c0cf13ad02360b8804f011a2b545168afb15d245a42398aa6811b05c4027820f011a0fec568875115962a6433d8a0910890fee046804f02e2134c107408d809e05c41078191011a287c5688acb0ade04ec23f8e770cf502360c8804f02e2083c2e187cb204612542a684a9011a2b0c1fd8aec89531f2c0b484a924ad170e5118e7f1451083e5698af914562b9c44590a513ae0dbc05e86ac82e3013c0b889ad130626bc10789a524d206b43eb82e98c161ffa107c9ad1342083c24787bd05d21f5c33b88830d321b72174c1911021083e37989a121021f2c3eb87971106126c2ea87bc82e3013c0b88ad3143e2b54107848d0e36420456483fd08f20f142e7902515724d648c99234841f2b4c565820f091e2b248b48a9926d21fac42d91a0841f2b4c379928b0dfa15ba0b8c04f05d212348408171145a2bc438d8ae10e1611e481293592ac2464c95993311e7e40b466c820f156d05c628382e9091a15d4294908124d205c437984ad03661c4c38d85c30eb24a8a38dc48d24d2141c2df85fb02c643f2389c48d067616fc389837510511c4e8408a9b0e2211e40568572895b141c08f42e982e2013c2568a2d15d211a4174836c8d6f2b849b487ed0f2a579a174c69906762bc42df80b70e1602b417485728b9f151c2e744ad82e212b426945c395362a5c3fb871108f21a9c81293592069134e37984d306ea170a269c4d3153912b60278171095a123c2a3871322d21ada389c6f300aa43fc88183230d464bd450d44ad8de61f2c2698a2282e3013c2838afd145605c424690810aea14a4a90865115be56fc22b847909ce389c812417195ce11a48b48aa506ea030c94396230bd21ee41cb839505460c6c55a85bf02e24cc456f8aef2b7e1a8c27984ac886b151c38d84348d330b9c3618d188d0717943e983fd0786256a321c6310c8655da326c0ad053a34ec6998d4d0d122132174c0ad053a0b6c3448d5a85b702b4389407788663eca027c36d00ee26bc57e814505b606cc553804f24ca2bea027d10715e2496c93480c515c2013c57442db80ee2b544d78afd05b61a0c57d42db80ee2b544d78afd02620c9434c8ae108f246c43bb87dd21f6568a03bc1450a0e157417489a115a601dc55c810107fa4204883854d036605fc42f8ad105b6187c3268acb09122b2427e8db090bf05145698ab902020ff484089a10ab2123c2468ac909fa2b2c27d806918320f7442f407785d226840a28077036622a203bcad3134201dc377c0b70ddd01de4d08699159211e43798547134202dc0568625185646f46c8963b091a211403b8aca8d33)))) (q (q (ReplayFast.packedGroup 6 0x31428388bf117a2a6c034847901aa2a742469081047e4a7c388812b8116334a06ac04f018a01e40688547153601a427d824107560ea40d880d509fa02cc10740d5952e2a6c27d806905fe1c440798125021204ac2f280d51bed090602780c5153611e41c68699016e1c4405686831b0e123454e40d1809e0eac1b3807901a20b5c57c40d1809e0d9c56f8479018a2a941f483ab03620344562885715ce1234840823f05fe56fc09281091c4503460278adf09f61a6405b82ff015a234203cc04f0a0e1594082824100f2034494590dd02160cd417b88e681a30904082804f03620d9c473407980f20904082804f018a266c4c189ab28ee547c4d685370c3e1a5203cc3e1048203141f6870f0de610ac945850508c201e433d8845222e45848d08a9c80f3013c883850525160414062850714522a8c572834100f25b9406182f71c120344082804f239e02dc293891a85ef5b9417b92350dd2104498b442b87da1bcc1208105009e06c4514847f0cf6187c4229161144612248e7903087db090408280c507d24a2c83f90dd0a0a118429b8aa515f22b9c21080c30c76508caba87e687d3013c0d88367145509061f0824085af02dc41b4241809e041412080bfa1ba473c05f4241809e09041f4958d0a9a0bfc16b810106ca267a1f4c2410de6041416b89a507d226aa16bc241009e0d9c0828a788483013c1d48367028a04140628aa515f226b4097847f04822b9cac684890a9a0bfc0658125158a0424707424188fe1084061863b2b9e145c3f14105809e496c1d485be818b013ca0082d708560314120804f035e441c17f96fb08c212541f681050af6266453b954914fe297c05584f30d4e4d921f6c507009e031412096f50af62a4a16bc42b018a090402781af220e0bfc28396f524b60fb44cc80ab06ca129409282d688570314120804f035e41fc296920f14590fb62bd804e818b10ac062804f04820fb428396f5035e02dc31886250f5d10ae0628565020a00fa203c0ad1b110316027824107da141c0a289af018a2bec30f96f5035e1a82062c1af220e0bfc735925b15d22b84062884102550fb60d7907f0a6e441c17f85072dea2bf450b8131020e13d4055890f030a1cac5f5878306360c9c3f98b7d0962180492a424184820f862b280cb007d0b5e05b86310ed233da120c04f04825bec16b940109290b5e12080cb0ab2013c0d7910705fe126c28396f51cd615ec16b899f135a26944d1898325de0f74367813109e64a0a1adc559093628acadf8adf15ce13d409880690d9e135a16bc04f019606bc88385071cd615ec120907f0a5a5bd4b7d819113ca0dec05e8761067e0b5a16dc39d0eda01ac51042d785fe22ec16b8a1d0b9e288216bc101073a2aec0958abc8483032c02781af0a0e5bd4b7d925b091215ec120899f135a26944d587a71305090602781af24b6141cb7a86ee82d318c4293936d15be0b6c4d14105809e06bc4f840f3a6b2464c37340cb86ca013a02ac5a91619013e027805526b6215202ac04f00e2152402a8bd901962e2c0828b2901e62eec4f6817500e202ac2d4847903162f1492587850f122f343ef8851210212345eb861f11ae10e2079c0711652141c0b4824106862d944f680f30b5204345e2958b179903ce03889ed015616a45e2850501e64d341f08489051209f40b181612d6a33a20b4c071165229b4709854d20d22f32082c071171645a40388a6d020a0b5c5e6908113da05a405587830f0a45fc3ef835b0ca62eea1adc461091e12245eb922f17890b5e0388a6d020a4bbc3fc878902d301c48f989ec8197013c038805517b21a645e680cb165205a419d8241177627b41e28071165205d4a0484790f0a0a9e3ef971c848301c42df8bd70c3e27b40ba8071015611fc2269409178a1e148db80f30ed62d9405e82a701d505a60388b2902ea29b43a0881d1b3e0c6c12086a317761b9c300832716c9032e027807100aa1a645e6894b129a141c16b835b0f96275c0d6816924ae12a406595a686b7013c038805514da20744f680ab121e06142158bbb0f061a8c09887f3104a1cac20080630d8e0c6c98542d7809e01c402a869913da2f344588a6d020e243c16b8bba80ab013c2b28055007d08fe8c995970d2d066e239886280ab013c11f805503361524057835b00e22c9c4da875f1649066e19d88010b7e101c1f684730de605d424d855900e21b3c09a83771a0648fc3de878d0f1e13cc7c087f10ffa278c20f83db033511ce0ba80710c190fb62a48071164e01c44da833b0b7e1efc23c8801299e3e1442782e78de6500a02ac7cb13ae12a402a90b2847f013c173823f077601c40d9925b080e0fb45198d071315101e3aa87f685cf11cc11fc04f00e208fc4c580b70c8508fe027854900e2138c203823f0a82141c2a682e724c216cc373423f809e138c2038107015e01c411f8853111a1ef2271c54900e21a8c361842b0a81101e027854900e2138c20385419796220c3af8bc8880f42041738ddd080e1b9a271c04f015e041c038873f030a0c6c3c486e710a21804269867b2a5d134e1938b6288e7013c2a480710a0e1a6416b847314c222844528a6513160f1427980ab08f2134c2fe92f506721a8c36086ed26ca298c24683d089a729844c5847914ca13cc1e2808b148601ac3e98a63091a31c499e8cd288e7) (ReplayFast.packedGroup 6 0x505ca3644079a76376c9e743fb89e2220a1f6c8451dee213a197cd4d04c23c0207fc53d2212003ca6e4091809e03fc04880cb86ca032a048c0ff217e013c048836517a60b760388af6812303fc0278365050603fc1b2862101220b740d2878b0e8e1bcc0278aeb0a8643a216ec0ff01220d940d2804f24b20b7409786af159d0b760278a26834b013c04ecb2300e22a82048c0ff009e0244141804f01fe02440d2896b12da0272048c04f06ca069407f96e9130202f40488acf05ba279a0d2c36501fe06940f5c04f159e5b6451341a5809e03fc1b28283298a213c3f08845222e01c437986cf263e41d496c836f177e18dcac780cf08ba13a4230845f083e02bc53840ffa17e03fc1b282f703d606941b280ff10e6218c19783e986ea0a7c1cb83cb8f72210c84191170a2e1454a85432f95a61e2ca1c8bca83d706941b280ff03d601c419141eb90c62b4c0f58a6a834b42fc1b280ff034a0bde5ec807115f906961b280ff10e606941b280ff0f160bdc0388aef0a72506c4d642f7add2260405e832e834b013c1b280ff05ee01c4535958f221213ac407882d0796127c0d28b630bba11ecaab43cba21220348bf812d00e22f2c095883323550bde1b280ff05ee2b4a197cbcb229a2f0a191c1fb145508fe0678a00833f0f2c53440ff847e067c07f86f3222221748aa81fb00e20cbc514419f847e01c485f8afb217e08fc038829f033e28b43c58af10dc6143c07d807111ca14f409d89af2cf20a8c19186f1156e0f8619b8452865f1e2c8248aec847f0d9485f832f047e0f84592925915a10f8685f823f0de60cbc29e83e10c4258ec4229117221a2a621f0d0bf065e0f843c590bf0c42030c3b943e1a17e08fc197860922120e7640590fb298908fe1978bd716522b540ba823e865f0cbc1ce8943128a05fc56883e10a1e0cec09d878b01f62f244f484f12b4a202c40a90cf0ede5ba462e80bd066e4d3c02c43e1873a2b44b098a68873b1bcc29e839d0c4258ec422911720ea0f844c08aca87c314f4310963b109e4554b108a1e873b0e743c594c50186213c8aa904911050e76a6280c3109e4554884898a865f0cbc5eb435bac262b52197cad5018627b2104c53904110bde038838d145621cc27c8325053e0e6c3e0915528bd067e27c819f2b490b5e27894c6854f1b4c2bf86b50ce10a8e29c86212c124122120c53d21a908fe31080af08f6572a0f5d1090f22202a0d2c6c30a021b920b4c1cd038e0c02095d1090522202c082d067179503560f5953c81a314642bf40cb97a201c457a40c58a2641b4289847d10161f74ad140c38a96596a060c4ff034902fe0078ed88167193c1c0914f0c9e47d41c09353018214ac2c6408d84a23e2a03cc4ff0a4901de6b98fa704be3fea039cd5b00ee3f1a027d0bf07c201cc4d7804f011a441c17f807300f22bf40658ac70d4e02cc570943b0fea1f7c385928b08c25c72059c0c500e62a9c4d7808d0a0a2ba4061842100f22bf40828afb0a8e1f8a046c073009e01e457e80c5154e06c41d58a2d135e032c563808d05fe420405f80b315c2215c574848d106e2bea05fc04f00e601e457e81b1135e031455380cb158e023417f90810a8e041457d848915d2108406187e2811b439c516407387c201ca03cc367009d01ce03c8073018a013c1b389ad1336200c4d5407980e601e42ac80c5009e268c4cd808d130642740d8834105fe4a2c934849b09e611844d286cf026a58641ee87fb0d460a8a046c04f00e6023488390dd05fe26b41b290e7133d02360278073018a266c03c814506ce0ea41d583a1135a032c4cf90e705fe02cc2a6899f0a0e0cbc1bb832111aa3c7c12d8f9c80e701e4062804f01a24a2c883907f08c20bfc29b80bf00e604ac06a8169078a090404641699536519c56e40d580e60352095c073017e013c068910721ba01e451595bf0682394405b86310a4e101a039c0bf009e034488382ff2516118403c80c524d204ac0398169078a08fc120c3412c321a8ca1d82a70fe908fe16b8a2282d3013c03c80d1017e53ac51040738de649a488382ff2516118450c8a9b153a1c441a084212c321a8ca1d8073086a1fbc2ee861b055e0fea095d269093643742ac8adf154a2b9c27983dd26d239943f440d5809e034488382ff21ba01e419a80f3016e05a205fc0d5009e034405f40d5809e034488382ff00f249a406a812f025608fc56b8069078a49f455e833501e602dc0568d0e8257013c03c80d1220e0bfc934814521ba0d6a06ac04f018a01e4068910705fe13d4934907f0a6e2a6c54e871100d202b43e940d180f2013c0d883670756034406a8a21019628741208a290c3e173c17f84fd016604aa120c04f01aa06c406880791442031450c82d71446564412042d798c64da2120c04f036203540658a1d00f2288406885cf05fd04ae31888b91f8e037c66d40d581aa04ac068861f009e0eac1b380b70c625012095c0d501a2013c1d58367036201e40628aa30eae04bc0658ac324fa0bfc27e80b30c62149c19785ec81ab034402783a9036201e406a812f019608fc095908109fa02cc2468ad700d2083a095c50705fe03cc120806908f20f1493e8abd11862314246929f0255090628388cd11962b5c55d848d24fa4a7c1ce423f815a18942a386f308d246f426640d5809e0eac1d481b100f2)) (q (ReplayFast.packedGroup 6 0xb9e025823d03d613e450995a5101643ec1738a14847b07ac11e422588d20d42020c225008101762f8805c861b097c1864035859600d221cc03321410bf601982fc81670abc059423b80e208ea016c0db005910d623384ec807f00cc01f4401806620121fdc2ff0fed023e368808e860700cc181430580660c1217dc03305f50db6019836c83d3166c0f443ef8dfe11421e6c0331de10f2e0279686876f00cca98436b806642521b4c03318ad0d9629d929883cb00cc0f2435b88d2363a147c04f2e090a2e145828e86630cfc94f43238a2e46f2189c4e525410c3667584c8840f0d0c37d40a3840e028a180c36b076d0bde6a58c4685eb152cad8423d86fe08f4243804b221220543b78335034a105405e90cb25890ba6280833500660dfc0bf82632bae0b74275917d258a507419842dd88ea20fc375423d809608f4b098a16847f033c02b932a847b012c019837f02fe098caeb9109101643ec23d8809298a08f496284dd09d6223c19a81a50dd611d42ee883f047e2732131c70d26f508fe884880f105a555a11ec0bd0b5e08fa025c1eb009626545a88a8e809707ac0254185817a1052025c37f00660cd4a42820b030a56d440a876f10161f744049117090e00ccaeb817f0a7e030c45b8a4d0152105491380bd14ea4b1428584e909d61114376804b0bde1bc49bd89fa830b030c54940c78bde17da025c6cf20ea1cd453e863708be107c9f34027809614fc0c2818b004e031a105c37f132e266437994c50d9e2114427911722aa41d496c898f0c6e033c22e84612cdd07ae019837b02fe1c0c9f9835e822702f408941a58d461b0c14882fe822714fc054848724d500ce1b4803280c304ecb02811302324cac030419b89822f22065c5fb246d024624d810708021fec1f7814a8067013c01980cb012200cc85f836505ed05e61ba83ca812300cc0488071135a0dcc28f4091806602441b28ad3047a2c9a048c09100660d940bf80fb13025ba41c28ad313d6221c05e80a908e2252409d8947265a046401e96ed2a1a2f2a095c8091016445c86797070e6d0246048807100660c8a048c03306ca2b4c0cd803306ca2b4c29f8a6b0122013c1c2958f01da2d8c4f5891526e6033c238888681db541c35186c30255039e5528107147900ce85f804f0066039c16e80e7217e013c019836517a5039e019836501ce0ba40d240e781da0d94019804f01ce01c4b3f829d1351039e19d850f009e12140bb813b02fe03ec56789e70a9602a4b74898118ba02f45df8119066e05b45af806300fe0a645da80e708da1d94ab5876682ef2364038894081db0d94076803303d503b61b28033009e01c453380ed0d461b0c38e8bc681db013c03886f301da2f1c28080ff8a9602bca01843d109e0f0c3c396fe81db013c0388a670de6041c3a6403382f201c41c690bf006603fc0bb80ed0a7a013c1b881b9135e0f3431c84f115e105e685f803301fe05dc1b28ad501da013c4f681b907160f3486790f7179905de1b2817681db03fc01990bf06ca05dc07680712c6628b2076d0bf06ca03fc0764177954e01c459440ff81fe05a629e8b9281ff03fc379837307da564a07fc0ff00660d9454c86f30a7a05dc0b487f682ef4bdc1e1843c82d30d944158a9881ff00cc07f804f071a06dc29e816906ea3ce41f6963b04ba097c00783491a1a4f0c722416980e220d207fc03306ca03fc54c9057143d03fe01983652c261822019d0bf006603fc03880c5135d03fe1b28033217e2b545a889ec81db0d6c5364033806603b407d817f13020e1402b80ff007b0cec09d86c3023a4bdcb768169007a4cb207fc3732cfe50cc14e83fa81db00cc1c686f30a7a0244027958f2d8a01c487f967f0d460a5ca838a1a806700cc28086c302fe03b409d833b01f6047497b816d02d20ef445740ed86ca00cc3618091009e06f407689a1143e1b3c27c89a72b4a0dbc406905122fe541c3548aaa81db013c1b281bd0d86140429e80ed221203fc405834921f6245482880b72c76541c30d84b504de23a2076c36516a2262a032c4f900b3082cad24033812200cc02c8b7107f9016603280fb02fe143c09d804f09e2412440a876f02ee016446388c928660dbc48a898118ba02f45658119066e11c4b768aab00c60a64076405980ca05dc29e9049101643ecb1d861b102a1dbc8678809222e1bcc27882410d46143c19d813b0152061407e96ed00b20dbc1a391a506021b3417a405982760194054818501fa5bb4031850f0676013c48a9249017a11842418059052a0a6436787350c6e1a442fe85fb16b105de29e9049101643ecb1d861b0de613c412086a31012126c07d817f067604ec027887910fa1b3ca19836f122a260462e89e302325bb4a4f807f00762784180940f06960c34792406586764dc2019c6f30122013c1b281bd0066287c1fe89a109f24124a198241101a0dbc351917f20a21d4ca838aaa80672dc4379853d093613c482482411012202c40688150d461a9486787a921f645fc3b7963b0c3a003c123834906964144a1b812d09d6541c05e827f050e00cc08393cd030a052c18d80a9223a177a019c6f3048214f42aa898b113e228c52180a92b620a643678313030a098c0bb817901ce1fec2e580650065082e40590fb0c4a58ea0f8c1f12996082a215d46d26964f849944411a696) (q (ReplayFast.packedGroup 6 0x1b3c01e84f10aca453431d846f017a103c1b78914820b0dbc98f4079940e081c998400380060084287802700e2008c03c8bd917164c8c5e6807f8a7e1c5a03cc023000601ec010850f004e14fc03896e9130202f403c8bc308e215b440488150fca1dbc03f8027004226040388bc32dd202f41528bb880f300840f496e900f20f3c2878513101643ecb0686a309860f0c448407f8bf602ac074806306c901e6013807100f22e2497f8bca80f30084b7480bd13020e142878027027614fc0388079177a11c428980ab1012202c40a87e5219e1f743b782a524922ecc03185fb06b501e601096e9017a2604013807126462e0403c932309e21bcc12086a51e26084c4484079a092202c86788090fca529429082f48047009c010807113d6008c01ec98113c5008e29f84650ded000e001807b00420cec09d8023023a1b0c97b81052c0a18d41824023804e008409d853f00e203ecb7481e91302173405e81192dda018c03f82d701fe3692001c0710042009c19d807b027614fc2b2855510fa27ac4f6887b10ee1bcc07d817f0d9e01e498f873506de245405e80cf047e00f44f180230232220c31f96ed093613c4824806300fe00ec404880d0f7a0bec18287e5294a3ceca0782b50d46108c1e38133093a000a03cc87d027621748aa912d1106047420686c325ee0414b768079081215b423283d113c501ee013807100f605045eb93ed17b105060108981004e1594038849702822f04238814f86da403a0a0c0212dd202f44c0802700e256d4243880910165a8487d94c5178504de5e48b8726462f5203dc02700e2008429f96e9130202f44f189ed00f627a2096c11d06760eda082c11d06761b0c97b9089060903fe23596108183007c1de87d90251020629f848329ca204a02ed4691d3901267568e9d0612398a021c65d1f71009e3a18021804213e4a9d805c8043009c038898b0042451c8f48a6927da29aa010c05d2c0e01742b28071004e06f401088a114da010c53581e7014639b2021c02700e2262c789802700e201742b2932314ca14044c588a1037a14fc07e847d2cde2024405911721f64c7c85c836f0d460b4c48a817b098608fc0218049015633fa02ec081272e0172040c021004e15940de807100ba0e247af88170512030405e856709d218dc4e88a51221220348bf8753169e20243f2891d034e14cc5c084972e3602045bf40c180e22944098812517060f8c9e6951d1b8101761c28021004e01c42b281bd13a229448848809171601745c3880d22fe1d4c5a785fd02fe04c448e891f0346137427587b1170602841b680b71e4d0176a8d80bd019e19245c0402787060084013836701825a0433f4027818213e4884880d22fe4e9c07f80c1221220348bf802113ba1d4c5aa802705560cfc49689312212202c3ee90cf0a7e17f4997805d0d460a4405482ff03161afc35985210c9631dc34784612b29009e8848baf125e24ac40a876f1016433c0c88027175503feb0980c081db0cfc9a8932e81830dec96e80c0800718f4001813707be1ff2060c02101820d9cb40860501820dec1b3817f0e060d74b4082ff0042262482488150ede03b452d9399055e02dc2f0948681db008432d8487030a0e44a4c40c181822a4c0768a8f0d9e265c29f82af015203fc2b688091016445c86787dd2b62148429187350c6e02dc21d8d5b0c360a6434785fd149903fe23084710a2229f2076c997116a22cc54981912b6a202c40a90cf0ede009e24380a90542105401380ee81a304348f940c196a203044cc86f30cb20bfc105899500620abc280886510ce0dec05b972f0c4a03fcae48d950d7e1acc19184c701760a2c0f984610662016a060c0210a7e262452f8a5d0de61b3c0688a5b0a2620244058815222e43ec3b787350c6e0302068c02101862622060c2af2dde1a4c34784610bf617f4529874b148101ee31d846f19c1012e0198eb88043012c8a3802080970084038804b006615940f483852b1e1744aeb84dd025a0504068807b09f24424076880b101a45fc08286c303d621240a780fd22b614ac12580c10da90416884880b00e207ac9e6810483d701c483384d280f700840f48033070a575c2b2804b2b1e1374068807114da01ec53540d180661af433991ef0b0101ee038804b0aca563c26e86f31056299436180fe8043012c019856500420e14ac795d709ba13ac03d8e390576034203dc0210aca012cac784eb09d2137401983852bae17440bf826300e201ec1e0800d00ae22944a68945047e116422f86cf2212118431b88091016445c3ee8d5680f70ce416e86b500f502462969184804307ac025870302fe00cc1c2835f048e0d7415a85652b1e13ac09684dd0e7a47a401086bd01220832063d3bf2af90246019817f070a098c11e9109101a45fc40585e9101213e42aa807112262d945ae86cf279a024418d80c716b108f6884880d22fe47ac3a981071105031e06386ea841b01c45348a4314da299414d86cf20922024405880f0f661ea4416847b0c4602bcaab8265041a07dc18b41eb80960acc025807103d62d8c5ea829b00663eba0f5c04b0566584c038804b006629ac5348a430c420a6c3188faa834b041c8f9404baa020e0c0f582e700964424406917f047a1d4c0d2880b219e0d448f980fd020e0bfc28082e9077a130a1a8cb5116f1) (ReplayFast.packedGroup 6 0x3f0a021c0431f6d061665c86670cda40da0bdc6650cde40ba0a9cc1d186d0546824906d0de6583415186a71585050647493d31c8104de12c8f6e826709c4137815a823b393c76c82611a3504660858ac0822705d4980940a81cf039c3bc89f308ee2832082c5f12c8103fe2a792ad27c61252076c8e5004225d2075c021133d03a656380031751039e23e821d08f22f92065c0691c19031e2f8964880a7014c27483e7104d014e213845f0a62014a050d66f2b4a121c27c8a2881230084085407b8006042a030c587057900f623784871349009e38a86a301fa1a14261402381fa494a010c03d00c20d9c33a85650006018401e802105fe009c01e80610aca000c010936305fe000c2b28023020e028451840218966008201ec06105fe1c0c1b3803d057e043403d834106f220e41c888191c3e1d1435180c7049a0242063c00d018101ee17f80cb007b00f417f84f100f605d429f87810ad50246b4786e7277e45f203dc06106ce0bfc1bc839100f603f40409041103247249c4408186f20d9c35e93c12a2e0244063407b80c20d9c03d834106f20ebc155829507220ec441c8003007a1c0c17f84f10a7e039c4768b170e8a2bfc2b5848701520934040880b102a2c3c2f4876f01de018c83c81532376432a073c3670d7a545c0a883052916511a03dc06106ce0bfc0018565036a01ec19a911a8197043415f80ca80f7000c2b28a31020e008a030c2ff0a7e0184278803d25d215aa030c0e700c20bfc27880030a7e0df403d80e9163101ee17f84f10a7e00f42b5880b219e0e2c07382af06fa0bfc278853f007a15ac40590fb00c201ec0018b1b0a1e0d04076939119122bfc05481f105320dac6ad40e7a1be0184073800316320bfc278853f01d351545d740e7a1be0bfc278853f00c2039c0749455175903a617f803d02ea03a2073c0610006039c58b406180f60ccc9d8806102ea344c01e406180c200f40018b49015202dc22740e9890e13c429f856b10161f74055861f267213c429f856b101643ec055861f18263dac40d40e7818600f2069c36f25b901ee06982ff209213c401e80e701d2437c03d40e985fe00f4824880b219e0e2a073c80d22fe202c8678809210605d4083812f254a54e40c340d3800600f417f84f10a7e15ac40590cf01a6069451840d38aca000c0da83352aa21594001803d036a0bfc29f80d3147a039c5a487992c5e0aac58440d385fe13c429f803d0ad6202c86781a50006030c51d403d85fe034c9db82ff01a6437c01e84f10a7e51544ef40d385fe00f400189b3021a437c4e0886d10de13c49dd89bf06ce032c287834106f22064351872901221ba4b48844122f9032e00185650045028627893ad094901ee9d68a92807b4ecc86f803305fe13c401e817500c24eb450b912b2782545c0a8836f277e421ca23406190560bfa01ec033000600f44df86bd2782545c04893bf25e100f686f8003138226f4278853f073a15aa013c10d004704940da8dcc804306d41804003807a009c0108071004601848a3894d1296000c25980a117164bfc5e6406180460084287813b004e158c2b2807100c201ec8f486d31ebe450406980bd0c6e0f6c22a80cb00fe2f52065c071090e56d440487e508964fb45e1407b80c212840bf80230042143c2b1807b0aa21c0c29a841f01950186013856500e201848f48f5f01d204dc03080270aca008c7af80bd090e56d440a876f082903a636980e881a31b041824061804600f4013853f00e22f345eb84f1090e15a440590cf00c203445c54061804e00f40388bd709e2252c4a680eb0046009c01096e9070a01849a7811281d700f4013807100f600840118bd7090e14fc2788569101a1f54381850f177603ac4c08bc481d703ec4a6813b01d60f845b240eb80d6543a011c03d004e01c401191e913d903a60198daa8197154429f851308fa02ac40587dd086e0f0ca5884be807b008401e81330e0605fc1c289812a22047201ec021130200f401080eb0a1a009c29f807101962ef423884210a2602acb7488091016205405e87e50fba1dbc9f394ff01d22f2414c806316ba17fc1ad40cb807a412440590cf00ae03fc381802101d614340bf813b004e158c03881050bf6032cb748385016e02f406695110152515c6c98c2d0bae34e40688b4f03fa5a72082c03d209220543b7880b0fba20243f2802101d61434013853f00e25ba405e80a908fa5a7420a8d1126862f04031860106b503fe399802700e2000c49d90491012445c2788733004e01c400189470de643e448e8033020a575a075c02113020464038802701fe04cc29f856d102a1dbc05480212dd202f4075829910121f941c281411016433c02b817f02f606148d994a4830b1c0ca88807128ae2d620bdc11900e2009c07f81330a7e15b440a876f01520084b7480bd01d60a640bf8703070a54440a0805728ae2d6a08ec021023a04ca0a0c119004e01c407f853f0ada20543b7880b219e20243f280212dd202f420a8bc1176e558ca5241338e66009c001838506da575a08cc0211302008409d805702321c0c099800b003a114a099c03d0232008408ec05702761f648c68047022a173208cc02700e21ccc43c8002807b1ccc013807110f200f40138071110627440869049051a202a01ec0030e1e009c010853f00e221f4b0594a313d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1241b980c18216231a05cc74f1139027e0248485009e3c6404f40b18092121204fc1cb038e4ffa043c5990b1643743654085834a012641c80491e32071c0e5840680930e9c1d581c9039a0122037c08500de2c5c02b8ba5035e441c02b8ba500de2c5c0d7808714b6015c5d2804f024a1e7c6df408780de2c5c02b8ba5158601c42bd8b8680df021402b8ba51586276c037854d010e2e34ac68402810f01bc02b8ba5158605d40438a5b13b604bc1f584fb00d20a3a037cac3010e296c4ed80a900de2eb45cf879f0a8a0ddc089408780ae2e94a3b81b1175618c431291a713b501be56192dd00e20e045c3405780de015c58b406f80062b0a02bc9db010a01bc5d5853d15860e2c86794d900ad01be9b18bad20ae015e52d806f1756015c5c393630e862eb458b9681274a2e7a037ca5b00de021602b8b8680df1d0c58b90df175a4964561405780e22b0a028c00d0396027a025cb8500e22b0200fc0ad0c4a18c405b8d7a803710ac1d5811c802b1f3c224400d810a00340378176801b007c025800d002a006c058808700a201bc02b83bd091a420405c893729de032a05cc071119a11e4a35401f80de007a042c01b00a201bc05c80c110fa02140f4886e8183006c0f4801b016201bc0608565009606ec1ff40c1817201bc2b2804b001a005400d80b1010e014404281e90376557447940b980de0304449801b0162255c02885650096003400a808701725572060c01b03c2015a05cc1e9037502c602b83bd0ee1021627c8375248a462442e87390c6e523c0ad8461017a133c15b405180de012c4528071112d007e435807110f9006e037804b001a007c05c8123018201c444b801b037a02c444b886b00a2003400a80850566559446040b1818201c40258897003e003405c886b00de048c00d8ec311ba05dc9ee88150ede121c02880b1015a03ba058c0c100e2012c44b801f001a02e4435806f0246006c1de806300d22334285820a80372374435800d003602c42ca8589009e18bc076822b0c4602b41598229193633dc6b6814718e5030605c804b001a007c091801b016201bc0288057002a21f445288c9127a02a40838ced19ca0acc0de9435047e12240438c60817316542c483bd0fb218b403780510096003400d80b111020db40de902b1d0604cc767406f8182003400d80b100ae16542c480b9019e0dfca1b92c502ce01bc10483670c5e08aa104c5950b2e1624316822b00660ea4982406f82ce02e402b80cf06fe006c006806f258a137409980c10162012c2ca8589262a18ac215822a81db21acaa988dc80df03042ca85890c5e003400d80b10b1201ba05cc00d003602c42c480ed041201be03782ab0171082606085950b1218ba076c0c1009616542c4813302ce18bc0764167801a16240f1899103bd03b6006801b016208ac02781b511d10306006801b0162012c02b85950b120abc32881e9291e12340da83790c0e218431981e311d102e60ef822b0756471a037c00d0b123504690803303c5012e076804b00de02e41a080ed001a165c00f82bd01820f940b39683044e012205cc0b900de0d040769550817303b405c800d0b2a16243168eb90066078c8e3813311d10786384884a80df165c2cd858903c20824106807110d6238418e806f1d8605dcb3c964f11ba23941fc95d4841b078407680b900ae16542c4887d11922524106804f24d22514315936e841b23242cb859b0b1205dc00188f102ea45ec106894c8413078407680b9077a082443e88c9123e252497b893d047a05dc00188f1222a25342cd8589054d08f64a48057077a16542c49269128a18ac055847f0c3e36346c48489259908260f080ed00ae16542c4807111c22314104926911ba18ac9314209803e01c400a800d00360ef497b80750b3616240bb9049047a202445f92cb054e23920f0c0ed21ba0ef43ec81770482082403888f1127a07849578056841303b486e824102ee1c3c02b886b119222fc4918371274a2394369927704122372120c98100ad03b602b898101d908f6006801b002a007c001931911ca0dcc1de94332c9e13c411e92f700e903b612081b11d8602e41de800d21be091c3ec836705fe03b412580c104ca222446c892901525a12125c5950b12545c259862e848f09040d880b9048e3b0c1de92f705fe03b41258265804213c4a2a88be849723f446c925912e1091e2c485950c6600340f1822b075610aa120c06f037108ae77a81331e0d07869d2894c80df02e402b85950b1208fc246862f00dd022628790a9295501be02b80b9047e1224246804f0a1e003400f801b0b22005412081331dea180c044822b03c201bc19d923509d60be40b6422b801a16241a186e72956078c17c84eb2dd90226006801504560222120c0b9009e090440384a28483015c11f848d205601447e3423f809e015c2ca8589077e523c9558651050e09f43158d4080a30144150829f10f908f649480031189087672b8e55058238f2109c371108d0836369857e83e305e490641d7ad5a393a068c1d701a10356300850b03e245f406a420b8c024c1a0f8c339006645f424981f0840f0c84a1541f186720b720f5c1af220d079e3dc87c10fca4554a5c417b852a05ec0c241a78006231a0d2c91d00e2230a0d1cb01030f01c454a404380863ed47de865f1f7d010e02186690cc6) (ReplayFast.packedGroup 6 0x12f489e42dd809e1aec3ec8cab24590b5e0858ad085432f5c0388afa85070a94559829903a20cb4b1e4075850601d4027945a850702dc1418af3015e001c6bf426985560a920cac135032a0ddc6088b51142905661a0815884cb3c1c9ff86112562375c182806e82b30f5417f8159004213c429c945515f5071626182a082b32bcc6069259181503ee0388aa300e206b4579838d080a144c40a87c30a1e04ec3818159038a015c07d833704c9071614e826882b30e34202829d0a1e01c40d68af302760acc17081c500ae0ca41cd87c105ae45540b0904902b10b5e19481d1053a3e6c782882f26fe05b20e2c07109822bb4824837303890b3e7aa8cc91ffe40041109002814b0d9c05282b5a90e0a9615286bd28e90a9e153938e854b0a9c31a8367056a0b3c2de948303be0bf402284c505ae0ebc17f835305490b5e31a82cf0b7a077c02284c506ce1c0c17f82d71d6e0e9421842d7859e16f415382b505fa0d9c1aa826d23a255f2167d51705690aee22d93c700923aca15ac3670bc10a9e1b386d9054e518c39442a78db20b641b38379239245d2152cf7f1be6110c1288de709563df2150c2a105fd0a8e4e4800313390a866f9844304be386c80484ab20290a7e50e8a5d14be000ca2740d58d661afc144400d801a0352029c00d00a502ce00680b28523003420e428f801a1202146c00d2861060e0068182851700341874289801a0a2a08bc00d022d0996006845284ab003495a424b801a3ff2123c00d27950906006917c847f0034949423d801a3bca115c00d062508a600685cc844f003436b4213801a1f12106c00d0f59082e006913884130034a5141e9801a49020f0c00d2269073600690d0839300342ce41b1a902583c12b832e834f0c7c7e841678932039c976415b90322ac2046d0411d3101760dc805d1d59021618e831f155501760dc805c803b001c1b6401b8fa2007404282d1059e4104046801b1ba104ce0998d7105923572099c2c1059e3582083c021007d03b68208e3a811b410415e8de51bd6002416793ef1b9d006e1288ce6800f069c099808d01da001c1b38769067a0ed41a4800e800f041c1908007003605140199163279203b40d38133011a49e40ad822f04363b4c64c8ec90442398a0adc4ef1cf1001e019801b24f2001c0ad82ff011a1aaa0adc007026602340838033003649e40d88321001e4f0c0b340ed8266023400d836b02b603b20d8c4c50986140c3b440ed803600cc099808d02fa03b41b3876881db0234019801b02fa076c1b595ed034e001c0998107001e0d2c1b3812101d9069e00d8033000e06961d38181a40a1b9a0bbc17703020b0c1868de283033bfc69e41779dc2094c12c82c31a9d001e006808d00364fecb958007190e00cc00580091f9e4e74099810706ce1da419081679d5a056e1d38e8904be346a0abcc7504be32f2091cd4902860b0c09141138226055c7e682cb1ff1055e08982d105863f7a0a1cf931abe09447b84133811a473c76c412f9c6e0b0c7f0408d820e006c8e78033075204bc9948ffb011a38dc9fd883b207a161c16290411fc1023601982d1058640f47f0939d069602346ca412f87560ea41d08107028602dc099812e8287096412f81811edd04ce6ad8d8504a60c1c6a6834b1ac504be6b9825f1f4d049e1618d5e82473b846f441139c6a381c1628e1081db03b419081128243140434d411390fe097c6f84107822600cc03786230036473c0838123190e5cac19f803b024e36547fd82511f16048481c824305025a92093c6232651048e8e7801b006601bc0898623020e3f1c6ca82511f163b641d48ffb0dce048601993871ec20d2c1848fe08227003400d836b00664e749c185850b0e002c949410d9e063e4c12d8d5e820f0a54994401ba39e02dc00d40ef85a23d0a076c7690212540a060cf031bbe0b0c2d640b1875223a2043c3a71d3102166638eec80eb02b4746404993fa012423489fd0ab501265fa847d113100f60279142803b0bdc6ac8f0e8033003c765400b809200640e581cd00160e1c1b683588017012400580870032251c0d388ef1296496446340198016012448e8087118e000c4778135016224ec0868019129642ec1b781948033231c2788003275a23ba005c019010e002c29e8085007a01c418e88bd026a4f6cb27821309ee238c351925d119500660e681cb095e002c04280712c9e238a005c00b01dd004e73a8e4f04aa346a005c0850182021c0a28071038e00740058019039a004c058812700ea04247058ddf05922062060c071018222f40068071003a002c44a813b02ad03060588087010a01c446984f127b502c604281c7039a1aec8c6876301d900f602481a50162021c29e807111b600f444a832b2cf221a201ec0710396073406088bd095e5ba44c088e3017a233c01e9578816302c4077c07111bd03b60e381cd0197393c74e82c91db502c6058807111b602140388087117a0306038831d028621a2058c1cb039a05fc77e409f84063272043d0bf0092030407680cb0162027c0438049034a0a540778049034a013c0e381cd2d564fc435d8f6481df01c445e88df0de60c741c9910c810f01240d2804f038e007400581cd010e06b409096aa810f441c02781c7003a002c0e68129010e3812076c04901d9032e02480cb01db252c03888e28197)) (q (ReplayFast.packedGroup 6 0x5ee37381f50dc905e669182c51a6105ce74c801482b3311400a41519e0237b41698f8c82973c4470082d31f91052654a8023155504fe00a8033094e30fc1648c5e82571a7cb464101858e3802074c0b902c2032a05cc0b91e3603a47f140fb9f963c841648fee81d30b4c70540dd83ae0052068c0d11df609846a340d184ae096469640c39eee3fcc12c8d6a815306ec72f407f865257fa025d049223e012a02ccebf0029012eb2e801480470e3401190bd06d9008e00a831d004607c409a837100e20e34019800b06da43141ca91230a2e1f045789155063215b423d800c804f01c40278af68047009c0118071009e42f457b4027871a0db2011c6cf062a005600a804f0066012c00a8033009e2b0486f810a802b00cc00a8059004e2e2c054800300fe008ca1c8b82804f02a4001807f02ea14fc02c801500661b4c06180271705030e054800300fe05d4b3b805921760db2011c0230da602a4001807f02ea14fc02c80150066009e0a48b89272e01bc0138189219e202cb37966108de2e02013c0590066052400a8b890a0201bc23d82b921f611ec30f8026804702a4001807f00b200540198b8b01860344011918c81a3005402c803317062e2c05484f100064eb403f40c38066005402c8b8b0152000c1eb807e815300cc00a8ab900b3437c02c807f06ce00cc0548ac5158e05644cf40a980b201fc1b3803302ea02a44ef917b13b902a602c807f02ea14fc09a8367006602a40c5877f219e420c405923f03264ddc8198baf017a2e6c5c880c3091601ba02cc3670066013c0018743158a287429e84f921be016407440a18066321c0c040478c9e083200ac38d06da00540c88033001602842a8918d0d761f6402380d10276045411440d1806600540c880a10a020e340278707027e563a00ac03301a201bc0388015158e01fc0bc8375072e0a540f8831b00160374562823d052e2aa206ec03301a201bc0388015158e01fc0bc8375072e0a5429e86f307da1c6430d80dd0c6e4e8cad2966f09ee1184a9b8aba81bb01c40198015158e01fc379817906ea0e5cb29873910122174ad2966f0f26132c0cc80dd133d03460198071002a2b1c1f4807e802b00cc03f80710da6034418d90bd158a14f49cb96572cc201bc31b8abd08de59bc223880910161f9487d80fb157e13c430f801524e61c641c78523292503ee9cb806f0c6e1b4c005850104161bac2ee927a81a300cc03880d1158a42ec1b7814922462afa068c03300e21b4c03f93972cc201bc55e846f292a59ba050c07f0006034407d80a10a7213c4019804f15722b1486f874301d22874367899f20920544404880b101a445c87d917f055e4b64b1d86a90c6e186c86d8aa881f714e427880030066013c1c6836d23d203a41b98639133d03460018033157d02860198367157101fe01980a10066437c58d8367163201fc518804f162a18942f5884f22aa442454b407f80660284019804f162a0d9c58c89b321be0344281807f152d03460198091152d02865868071152d020611d87a5143d010e021817b0cd6061203ac2ed05b24a12033cd6319fa0b2c6cc40579c023e641658fc880a7014c54890df033d014e399800d81f601d40958afb02e60bfc0068743274a2a8a006c0fb02e60bfc0958afb00ea28a40408af9001a040402b400d825603ec0b98afb00ea020451482ff15f2019c1938ab3066a00cc88a8aa3026213c424d86cf11b615541bf82ab13560284404880d222e1fec8bf817f04c64b641ed8637032a018c0a580fd01a2003456e92bd281e099457281d5019e014a0cac9ab11b6159408281e1032a2b7424c91a2832b5bf44dc926680cf0cd40198a29222a2a8c098853909e21b3c46d837f135602849fb877d15ba018c033817f04c62acc1558601020a07840f2408181f604ac0ca80811585065607d812b02e60bfc15f8125145204241908e1513560cfc141417381f65a0407d8075025605cc5518afb15f21d0c51480658a7a01920b9c0fb00ea04ac57d89ab2d022be40acc53d08fa538a095c0fb00ea14fc010812b02ea05640b98a91287a5b04405417386ee415c92c8919243e2a3a0acc12b032a01bc07d8075004215942608158825703ec03a80030256066c51d412b80ea442440590cf025603f40cb412b81f601d4884880b219e000c5a586cf032a01bc019853f004202bc095818b06de05cc8338b490aa21b2439795472af9065607d8075000606540cd96071475066e0108503137a02a403f92c71691065607d80750042081c0ca819b18222a44281807f1429066e0ba853f259649643bf95b11425065607d8075032a4634010419581f601d4010968100ea03f4001819516922d444de4195832a01d207dc0fb03362b4408580fb15a2074c5ea82a100061e6a0e9c0fb03362e1c56882a103a6000c5928175208e0ddc3c690cf1242282c5e441d381f60b5c0cdc0fb15a20a840e98b2505d201d40ba905706ee44ac0cd8a6885d303ec56881d3164a0a84174944510b90ba615080fb17aa1bcc0e9910d1649074e07d8ad1000601d207dc40500ea074c07d831d00ad03ee150837303a601d41508071064a28a43c58aed09e24e94a198aa315f203ec8b541d38542074c03a401f8e1e007a173d081220e377485381b302360584b7842e18a9a013c8c686bb0fb200f439480470e02) (q (ReplayFast.packedGroup 6 0x844ee801f13a201bc4ec94771312277c1bb8015001619044cf85ab05fd01be01089dd003e274400a800b0c8203aa01ec341048d008600f89d106fa267c085899f003e274401092590166277a00fd0bf003e00f4062806f00e22b1c54b899f27460dd49f2403d80e22b1c01e8ac5018a01bc864899e807b01c4062806f158e007c54b803d157a3a044cf403d80e22b0438180c500e2007c54b854f158e0b84ac6803d157e2aec3518fa928750316038801f152e2b1c1ba838d018a2b0407980d30afa089455e40d381e601c408f8abb08f2007c54b8375002a2b1426a8abd091a403a062c071158e007c0388a9706ea002c00a80c51012412455f80d901a602f40c0864115890606ad2918109964aa206cd049157e18dc3288abd01b22b14379841881b3002c00a864081a701c400f80c51012412455f8a9700160c6456295a509ee2aec8ed8abd2cda267a062c071003e4b2c54b401f80e2267c0698ac1053a007c03780710a265a740628815017a2b143e19233158e0dcc1cc96e90475034e038899f053a007c0378015016e02b406c8071003e01bc1c6939722d22b1c08f815c803f0e340388181143a007c56084f908f60adc40a87c3010256ba00fc01f00e211fc4cf401f80e2007c55e899f03020aa40388a1d0322122455d905b0f6e034c5634191871a01c40408a1d1f763fc41a28237046a54b466c80691575007e0388181143a196c00a899f18de2b1c0c8801f15890646384800b002a153c1e5872d0b720a2a0c0c071002a5ba41c2898122d202f44cf8abd158256145638ee7050e418205ac0b523cd04460fe811082ef0624885412d825a002a0b8c3b70015055eacb9561267a3c1a0a3c11f01e60e340a3815702bb049c04580b7041d055e1c682ad1d120dcc0d983851f61051e14e80f2823f1e84247924301e601c402791d915ce11a480740f3871a047c24787bd00e221a402780f31306051c4d682dd2ab6055c44186bd078a267c0928170828f01c407996d9130503ce038811f091a26941c6848f0f7a0f74079833b133e051c0a7d64f1359051e3de923105ba1f5c441813509e6051a079c38d023e123c3de8071009e053c4cf8801110603cc3a4414f809e407a08fc071255626b437990811106141c0bb87cb023e260c4d29029029e267c2df8339133a0a5c0ae417780e24aac94592a70a5242044418507071a013c0d981770f7a053c1e289a50ca2115c273865482ef01c495589ad0b7e0cec36e414f871a1ef4231814e82d716f42db868c82af141c027803d0e5247bc37f8212828f051c28e851b0e09051e2ac86cf0ffa21620a1c6890ef504be2958360825749644c2412781ca01c416d40e58daa0392091c5bd290d02a62ba85d30af1025623c8b5880ef0cec0c14053a016403c2178d7e8077000c5554001a7f61704019972b273a00ec0548105259e04ac02991190d3a000404a807718fe30540ab812e812b05ac6fd4077a7f600cc054810500a60b8c88c80010286164c03b831b273a005404a8f4b02460d241838e20812b0004082803300a6446417180a900ee0c6c64381ef2e5600ec93c939d002a4fec32d85fd048605ac09381231c4a38bc06f827f012a366a0a1c16b1c0d0006082803300a6446434e859305c604ac2e092cf015201dc9ce8015058600047a5814318960d3c29a804f0aa500069fd8c87006649e4054810500a60b8c88c801500ee0b0c0bb8181028e07bc9ce865b0bfa05ac0938fd91fae037c000418182d63e4a0bbc10500a60b8cb95803b02ee32da029c10506da001c019927927f653dc2968191015201dc18d972b00764e7464380150bfa090c8458053024505de09580330b82041496780a92e5600ec9ce82e32232330460b8c690d3a09446598157869e064429a412b820a14a41e4816b025504be63d825118c104ae08285290b824fec0199279025602a403b812f0029014e18d821f0502022434781810642014a082c0a900ee0c6cb95803b00664e74643801527f6071c39081572116048c30b810482af1c8c38f8721015201dc019939d27f6422c18d80150246055c1a7853518960b0c618415798920b0c6174127824e33da054c0a90c3601dc019939d002a4fec2e0908b02ed02a61a5807700664e749fd801502ae097c0544157863651cc00a40a99ac60b0c67e4077815200cc9ce972b0076321c03b821b0462055c7e3819b00664e74b95803b190e02a403b821b0462055c93c8fc1032e3eca0cdc033273a5cac01d8c87015201dc10d8231197a055e0cd815719b5066e01992790336365406f8f6120720844813419b84be364c6c5825f0333088469c419784423d320cacd4d04a636520c9c077075200cc9ce80a91a363b6412f8e8880ef00cc9ce80a900ed041608281cc832306546438199032502a639080a9032e06440ccc7210a560db41d080bb21160d8a0cbc1950326321a0cac7210c61064e21c833f2aa102a629680a90e4206460b583c8815300cc9ce8c8703220d0c19f817f009e0d3c054419180664e741a78d48831308bc9bf4097812e154478b418586363a620bcc13302f106060c081851f423e4c1618dfa830b06140c482c31bfa19746fc41899f3e19747d141859f2a19747c84181830219843358e311fb60b0c7fa41819fee06041618e2f0cca38ca0c0cfd90cca3f72000c3f50001) (ReplayFast.packedGroup 6 0x481400a804f055e0094135834b0226012c0dc817c809706ec7538ea31cae0884646403fa42600fa01bc1b9238e33fc7258e4d1c9209bc1358d9d006e38f2013c2af014e009c025801503a2393c02cc04f03710136005824102f5012e05b8027002a029c19481d11e520abc02780a7002a07440138385122a09bc13a80cf00960db40bf80c900660ab402c83450e0649b40b1804d0c4e1c94214811880b30e7c0d8404b8c3606c2024c04d0092034412c809f1db9009e156803f0c6a321c41784c5004e029c02588832e2e016201fc2af06d9009e0278023004e0abc04e40278156009c027803e804f00540538329055e0ab4013806b028a00cc02781bd070a0d141b98ea080d7005405382ad00d6028403f406b855e0db4381838502fe013c48a826f06c609d40388a2722d6009c05382ad03f200540e880710066013c03083731dca328c101806b1e6e17ec56d4027804e02ae157923306d9029e038804f055a2ac402782ad052a029c05e80ab2d3a0a8a055c2ad0046061a053c071055e0ab402789170291024e03289ed00e226ba026ceeb1e82080c65340499a5a347410185b080573be412c8d2a804b3c940618d49004a00ac28483cd1aca09647b9402b804a00ac6a48f25009210cc69a8d3f04323594643882f1ae233c42d182750f8e09dc66f87a3012635ba024c025044200ae792802b04b23dd40248f7280573c946b48d3f009202aa012cd491e4a3de46b681c31fca00541e680490a123fb41fa80251ff2321c9fd81ef043238447a8804d03821e7405387c9020600aa012cfe500923fb42d2801500661a8c012882f00c2044a012c3f503de08647a885c90bce0fd4410875b015a009206cc2711de9034eaea828525b9019606c80d301be0d9c0328983132e000c095406581be00540988321002a0d9c06993d500ca26b206fc0df01a6000c4d080d301be000c06c81fb1305037e06f80d901a626d40fd898481bf0364069802320ae262a06cc0d3002a036406f800301d603c43eb89eb276e0ddc490888281e3034c06f80eb000614fc1b389bf259605d43bf8055031503ae06980df01d6000c92c87d681d7037c01086f881bf036406989a106ce1d0c4d68169133503660388015029e034c011838d0fae01c4019800b002a1ccc1b9831d13025ba44d280bd072a448c0f3846f11060c6400640d3809e1ccc01fc03f13510316275822881770d04047812d266217f415886bf0c96008434740a598b2308c613842d184901a612681c880bf01340884049806649e201ec0df0421008602480c50042012405b803d075609a4a3d4049809200f402f836700d1017e0108049007a02dc31880690752101ca318001265d012605b803d0066081201ec021016e184402f80a5007a18c431985bd00920abc0914049802a0ea41a581790266349201ec367007a0dfc02483af016e0cfc15a404980420d9c052852f00be00f40d780b7055e09bc02440a58c2216e431782af0c2216e431980bb007a0dfc1d780d3017603c202fc61100be18cc2de8021016e02941d6810a814b184402f84410c65017e010803d06ce0dfc02f9399055e029202fc611039610fc2ec862f039a110411f83ad014900f601e80d900be18c206cc04f016e03642838611039616f4147863304820a9419f86ec80bf153c308862f0b7245d201ec611004202dc01e83a906ce02ec1d586330b7a017a01ec0eb01fe18442de8633004206d40e5803c81d703ac07f4119987e310429a40ff804206d430880ff0c5d012613893c700923642085c3a9290d017ea43801506963a62010c05f0c22008431985b90b7a042c00a834b0195042e02f8611004218cc2de80b70446008406240ff86821102010c05f0c0e001c05b948b02160ecc07f826f004209c415d40ff84de001c01090cd01fe1364138845e821709b4a4340eb816e0366157948680bf02dc02f40d3867e0a9202fc05f1a350316157863081670c0c702801e81573f9412c8d6480931184024840b01cd02466668cc3040232b2037cc8f1d3d01b62de804503bd015605780ad13590086318860f0a5e16e4317401f803e0de400f8021002a01b402a83af067e02dc2838f0724f251d4af681c480db007c1578015003e02dc1d79487067e518a030c1db03ba0024030406980de526a02ac2af003d0086010801f068200549c8801e8043007c010833f00d200540da95448043008400f806900aa01b414c82af002a06d473d406d96a62bfc6978a4080d301a400f8015264101a6034801f067e0ac400a8e3e80d3007c05b81ab002a0abc02a9487003e0a9ca3a81db0242007c010811901220a7c6c08aa880ab0df400fc01f157201545c280030372005475c4055803e2ae401080ab00aa12343289081269a2e0c5bf818d08f215ca02ac01f157200845c0806d00d205fc02a406d803e00842348ab9002a46e4247854d170616a458687cb024a0f8c70c4069803e2e0455c801516fe01a40368b0d204606b480e89d70a9a09e45c18157031a3ac2036c3dd004204d42ab4069803e2dfc5c08ab9004202ac528806900da195c5c1406fa8a650fc1024021803e00544e88021136601bc0f581af133e02dc441925b015e274c1e280b313ba18946bd95971aed02ce44189d3078a02bc00a955b1aed01be01089b313b2000c4cf4021803e274401089dd26c6)))) (q (q (ReplayFast.packedGroup 6 0x141c02481b30771012615682af006a0d1402083bb004e1b042f9827b04da003c346848f00924cfc77a4049806a0ab402082af068a141c136800f05b204bc9154041855e00d40dd800f1d7100d605b826d001e0ab419d947b28c64aea017c027001e160c2c3858b0426161412a402da02e3f5480d900b006a387a014cd7f28f63cd4137826b005e169c6d481bf1eb9006600c802c804f009c02c836900aa00a40208059004e0212014c02900d6016401382ad055e2444024807716c627145af800f00c63dec52140638a7a04c493793f70136202c5ac80630fba142c2fd93df10ea2d6a03bc00f055e0ab435e90f50c4e0824344824124be027a014c06b00aa01640138077001e3dec0e782bf001e0ab4044947b2d86196c343867d2032404c2e385a7016a178c668881f00525792044c071055e0ab4138826d20c22adc0de910e80ef01640138077010b0cec016407780aa01641b480270083003c7f4800f039e0ab432d8c530082022c1f585fb202601dc0fb87cd28f501dea4f93a1074636a2020c1cf25863344020856080d701540e78059001e0214035406f855e0ab40ae899c80ab0164013800f055e0ab403b80551ef6022404891b9091e17ec796854d016e4f6403785a0812303940458ca0811318d462194cd03be5144022808901ca31f46658c6d19860bbcb988cce8113123cb15405580ee0164013800f055e0ab4038805501123fa419d8146811342fc05b89af015a02246938d650d1218d4a66833b2c56049c6364089815a18947988c431af50156038800f010a42fc57e800f010a0abc15680f3023e02dc02a815d067635ca042d2ab0d1243d203bc059001e0abc1568f35299a077c02292e306764b6cb764059855a077402c806c80df02bc693406d801e02dc0a1900e80b30ab4007801f03ba0164035c0b728f64e4c3bd4059801e0ab479a81d100b201c44ce807108c24aac156847d1561016623092ab00930abc1568b5f08fa2712016c00f1fd1009e00782ad0636006401381dd005a09b4b61402d804e0c6c15681dd0032003cb61802706360ab4157801f03ba0064007826b016e038c04280af061634da013c31b004e141c02c81c7009209340c140278636009c15781bd06360064007802d04da0124b61402d8636009c00c800f00d6326c0af80b705f63bd41aa802c80d70c6c01382af055a01640ef804525a65bb202cc31b0032012e00787da805b0c6c0b8800f04c600b2024c2ad03be0114a6681c7004e0064157804b0a1e05b4275813b037200b4a5586470d160124953404b855a077c00294cd1886071c0138019001e0abc0de90bf0a0e16fc0c18c890c8e07b402492a70d16012c02c814705a9016655580e50121012e03880af01ca31b2024c5290c31009e00c82ad004e310c04e82ad299a003c0e3826d04de09ac1138eaf001e0abc156951b00de00de0d1837106ee2d92013c019001e02dc0c74019855e0ab400c81cb04d6184433e8687273e110496b8241006e176c0f0801e803302dc0138019001e0abc156868725ae1104344867d052a131c319828d0c8a51ec31a83f300da077cb598089000a07b40248d791c325ccc66c4049807e08541f8809101c21ef201fc03f00e22ad4b3f8730807f02544e24037834e0904a55402d8a1e01da013c00f1e32071ca3d4019801e00647f44025870a511a00cc00f055e0ab400c8401003d00662fa8084801f0abc1568033002a002c012831b001e0f3400c836d034e091c1268627009500661578027009e0ab40168015063e0092007c025001e0c7c00a400f801e009418d82af004e00fc035804f055a2d7c00c80370d1201240168b5f20ee3b345ac40498636290c96b91a32d662d6200cc2ad055e009400a826d04d600640d3831b002a00cc0be8058806f02fc00cc2ad055e009c024400f804a0abc013803f0066013c15686870d021a2c8ca8037001e09bc01680be801f01ac00c80150092003c136805986960c6c10e830b1d0d0126027802d807606e200cc26b04ea00b2007c019001e163c06d8da6805b013c01d81b90032003c2c78e7109a200b46d34037855a00cc8ca868b0d021a1c00a804f055e0744024827504e6245401b4049855a00cc8ca88ab004b009c00a804f055e0ab401280590076074479482ad055e013c013802500760e140bf891504de0324067827500b2158c01f806b0066029c0fc81bd02ca02f405580a10bf600540e8836d0e06106c26f80b70b6a012205ec01503a21a2434580b7009102ae15682af00660094053804f037a05941c28915033a07e400a80270076074406780cd04ea01642b18c3b05d61b8436f8cb0814f45ac1a2403b80762d7a04fc08b01ca336202cc2af004a05fc1568027006648146438059013e02f401f806b009e0a5403d969d159d027e01981dd0b06076c002804f03da027c1368914813f0e141494059855e0ab413e827b035213ac0bd4037816e00da012c015055a0abc013803f004a027c05381d100d6016405b80ad19fd029e5ae804f16be01ac00a92ff0291027e157809e81433ccc2418bb0813f00cc005831906d9012e05b91c6804b012c012409d801e1eaa02cc2af00b101fe7f082cb1c6d012e15682af009600cc417937f009e0d140dc934080d701944f6404b8066321c902817a804b00cc156836b28c6321c417937f0c6a) (ReplayFast.packedGroup 6 0x5407680330dce46540b9400d86da00cc012800d21220dac1b39463007a009c039400d804a0d9c00a80330e0604fc00b81d1188200341a383490172009c04b8406801b005400b81d1003600941b392dd001a0a6c0138f10802f006c00b831b004a0d9c00a804f0052007c96e802b0292068c03893b729c224845ae402b80664b740128367009e00a400580a300f600ec557934f1851007e00a834701d1006e019800b0a1e47bc01283670036189c3148213009a0fbc33c859f06960d1cae9401b8066002c18c801b002a007c78b80b90696054477780190295007e00d80190821006e012801500660daca3180612bda00f400c8056802f00942878033002a5a3c37390cb0da2005c7e9808c802f0d9c00a803302da4b24657834b057a005c00f802700360122012c50f002a0d0c01580250dce432c0b682331c75009601b8025007200cc1b681770e4202dc2084039804a00ac1a1801500664c6c09c94a100023112012c0370056013c01c802525a64c6a012c02b004a0d0c04183cd002a013c0b34039868608e410b4037800e00960158343002a00cc99d93330bfa1b4401283670756000405d963f28fe348461e824f28860b0c15e8e02804b009403c933309c21394015804f267606e42fe803300160db40bf8723039a1c8438f85350c26109402c402b806e0aac01c802b06d900e601b8343002a00ccb4786e70da208b4046402b8066013c35d802b01ee0d3409480450072099c0299333000e01ac24c805480d700ac35d803301ee04a4022803900a64ccc133804f01cd01561a1817f00a9014e133834d006e0d0c0279317075600640bf849901ce0152015c0370e461aec38f805300661c84012800b039a013c30a8267005608b42fe806b0abe109429a8499014901ae133804f092210d4438402b84ce1c8c1a186bb0a1e1c7c02986b90e420094019800b039a013c37684e109ca08ac29a8617084a016424884352c8600aa02cc04f062100de1a1806b00da00dc02c86db020a091202cc03306861b9c300800b00d6009403685f903d2208c70486d3266200dc1b3804f207e024c24c80e726f100de036806b0da200cc820802506860054041807d006e4cc43738233030a016201bc6d309ca1384019800b009e1b6c35d8723039a1c8409480f70c261a3c24c803680db0d0c037815f00d901be0379331003901be1a1806b0db64fec122406d99260db2035c06b26660072035ca070a1e0d0c374931d00661f64704903f0066143c1a186e9004a002c0e68721020a0934690406583fe3b7a031c0631b8a36d463c82211b85018e032806b059639840318c9680d7322c72a82211d21019e74b8dc705963b5a011d04d00e2008a032ced105963a52031c2211d8d008e0118a1902120fea001ca1f0006299a02fc01518360d2c0a9404980be30f2021c1130086097c0248f5280bf03bc127404b80960b32021c04310fd016600a804f0932039c07d4055802a013c0dc8e9280a700cc78b403d852a4d2c01e81951b2a35fc0198015000249e46cc805500a6362c0f185b70696364c6b182c51ae6062410d819918e900f614a825f04a2405c7c58015000240f401e8045069601fa01ec25f202e00cc93c9027052a000481e801504a23e2c0f181db0b6e0d2c81c8fe1058a3fec0c4821b19b600f47b04053802a01140294055802a20bc029c34b00cd012e060825b04ba35b4160810c8093012416882c31f2d01266ff82c51bdd010e0218d61058635c2021c2d105963572020c231232900ae79e804104c200aa020cd2b1b1a095c6a240378086003201ac065135d00be017872105e24fec01a8161006e3c5c08e403f80323eb201bc6bb005d00d601782f10d8900be1b683a70636064c1d48021028100b67448ed91da6398c02f8c9880532d7c0388ab0804f006415940258a1e0d0c063401f89d6136c8e1903f02d900669cb8019003e00940d68f690069009601380250b8216dc373801f055a009401385b70b8200642c582af068a01d40ec8507018a1b92012c027055a012c3448025212e022a012c04b0d12007c00c800f005200949534029804e012c2dd86890d0e105c00c801f095a00bc00782af055a0a5413580d700de00fc038809e803f00b400c802f001e0abc1568295008200a4a8c801e80530abc00c800f005a0afc01496c304da09bc48a4029801e1a1c33e9013203202dc014402d855a003c01385bd0b8216dc01680368083092401d402d828a18d491a80612bda00b201bc037055e06f201bc2ad055e003c01380190b6e17042de858b006e45b426e84eb0dd60d140ec829104da043a01bd16b003100d609d81a104f249b200cc019001e0abca9a4019806a0064013800f055e00dc0b58271288e02a201bc00f016e00dc343877a806f009c01a80b7006e003c2dd8052806f003c06c868c806b00d4345868908c200640138583001e0abc1568041009218d447a8055003e01849bf81db000a07b4167803700b23d74809820318fa0b2c65f4059a022333c1018f5a80ab141c19d82d9239248aa024c5070dca13842e2848d091e157417380b707a63bd40598cdd06ae0d5429a8571031d010601385c100d900d63448027001e104c2e087da8033009c007826d04f600d400c80410092104a020c027001e010434640498b825b0a020c5b72d8500d615780350082)) (q (ReplayFast.packedGroup 5 0x400780068003000c010800d000a00040588005000200340048033001600541b3834b06920d3c02f804b024a0074250808f0972140435f8c89022d0036002801100020d2c04c800c802300041d4802f06960372006c015207e3112002c003006600440d280030022005c1a58015000a1b9c9e48042800b0d2c0018011006605dc93c801500820ea419f81dd03b620bc2c1800503da003200bc03306d63c54a46401180060d2c00a801101724f4c2084011810e0052006c06300cd000e069800d0066002c00180a306d9000e00680090066013c03d80170006006418d801b003e0044578401f806601ec02784f5003e0b7c57b401f89ea013c824880d22fe22140a6401b944e289439d8a2c803300240198125002e003403d80811c29000e019800d00f6002400a804f00060ff497d8ace802f0054004904d0066003403d804f002e289c5128a2d01021cea00bc03300f6005402781092bb200460fd8aea801b002400a8033009e06dc006812500463732006c019001a004400b400d801a005e8c6836c801b013c00481b70a020054019800d0fb20db2008c04f001206dc01982f3008a03e474e93f9238a00540198edb00220b147568017043608bc0164019809e00240db836d0a02002400a80330d7615443ec944b2122032a00bc0451e3900461169602801b12ec25b944b01950026008800d004a00cca5080092a82005c006802500660044a5080092a8204e41a582e506da53d4a2183ab0042348200bc3670e4200cca50834b004e510c69040118066003400885c1004a0772008c00d00221b841a080250066002c00c87210d721ac400d8161007e005a00dc00d00321c8401280110682009c474800d00321c8401280110682009c00a93a9207e075a00cc01106820db200bc027002a4d3c0804011803600a4287801719120034012803300320de400f81ed00b604f40b680d50021007e00d801706f20064019800d004a51d4014801f0a1e3224351800b006a04f40b6802b0d661afc03481f2806b006c00b8033001a0094a3a8029003e00546228379003200cc006802528ea143c64486a3001600ac35986bf022a046c144805103e500ae07e8015009e0bfc083803502b60a640e88f0500ca327a00dc0290a1e005c644800d004a00cc005804f25be00641b686bb0e461ae4358824b00360044325824d070a55ea014c033001a00941fb81590066003401283f7002e0054027815502be45b4aa8805c803f005c019800b008d006e00687210d760094027850f25be556401981b902de03d4a30802711d1005e0128015000e009c9a79472801b00cc006802506821b9c8ca968f0da2) (q (ReplayFast.packedGroup 1 0x2dc003800100660db41ec80bf240a009c3909602800f000401983d9017e004ca3182b1000d001602780090379000e000803d1f8e04dc6ad40018006) (ReplayFast.packedGroup 0 0x6202dc0008005075600840014005800a000605b80010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34028 : (runProg 6 (evenMask 217) (s34028,get4 s34028 0) p34028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h38 h64 h72 h78 h87 h91 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R Z7771 u30 30),(R u1 Z3 1)⟩,⟨Z998,(R Z4887 u72 72),Z998,Z998⟩,⟨Z1866,Z5855,Z1866,Z1866⟩,⟨(R u124 Z2674 124),(R (R Z7237 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z183,(R Z4024 u72 72),Z183,Z183⟩,⟨(R u87 Z1187 87),Z5042,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2066,(R (R Z6763 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2873,(R Z7338 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z466,Z4240,Z466,Z466⟩,⟨Z1357,Z5198,Z1357,Z1357⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6918 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3139 109),(R (R Z7422 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4732,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u87 Z1607 87),Z5610,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),Z7010,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R Z7603 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R (R Z7811 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1021,(R Z4912 u78 78),Z1021,Z1021⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6070,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u22 Z2749 22),Z7268,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z233 65),Z4082,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1217 22),(R Z5068 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6784 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R Z7354 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),Z4436,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1416 27),Z5271,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2310 45),Z6934,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3202,Z7447,Z3202,Z3202⟩⟩,⟨⟨Z772,(R (R Z4758 u72 72) u78 78),Z772,Z772⟩,⟨Z1654,Z5641,Z1654,Z1654⟩,⟨(R u49 Z2523 49),(R Z7055 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z7648,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z4939,Z1039,Z1039⟩,⟨Z1996,(R (R Z6348 u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2810 u23 23),(R Z7295 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z307,(R Z4128 u78 78),Z307,Z307⟩,⟨Z1309,(R Z5122 u78 78),Z1309,Z1309⟩,⟨Z2204,Z6835,Z2204,Z2204⟩,⟨(R u124 Z2987 124),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),Z5302,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6962 u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R Z3260 u128 128),Z7479,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5770,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7180 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R (R Z7681 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,(R Z3902 u78 78),Z139,Z139⟩,⟨(R u22 Z1114 22),Z5012,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2049,Z6714,Z2049,Z2049⟩,⟨Z2844,(R Z7318 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z366,(R Z4184 u78 78),Z366,Z366⟩,⟨Z1341,(R Z5164 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6897,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3093 124),Z7401,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z603,Z4674,Z603,Z603⟩,⟨(R u93 Z1517 93),Z5378,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6990,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3388,(R (R Z7563 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z933,(R Z4859 u72 72),Z933,Z933⟩,⟨(R u107 Z1815 107),Z5805,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u60 60),Z7209,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3677,(R (R Z7729 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7778 u30 30),(R u65 Z21 65)⟩,⟨Z1002,(R Z4892 u72 72),Z1002,Z1002⟩,⟨Z1876,Z5862,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7246,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4032 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1193 87),Z5047,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,(R Z6767 u16 16),Z2080,Z2080⟩,⟨Z2882,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z475,Z4250,Z475,Z475⟩,⟨(R u27 Z1362 27),Z5206,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2275 107),(R Z6922 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7426,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4738 u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u93 Z1614 93),Z5615,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2509 113),Z7018,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z7628,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7833,(R u1 Z38 1)⟩,⟨Z1026,(R Z4917 u78 78),Z1026,Z1026⟩,⟨(R Z1939 u102 102),Z6088,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2771,(R (R Z7277 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u22 Z261 22),Z4096,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1221,(R Z5075 u78 78),Z1221,Z1221⟩,⟨Z2155,(R (R Z6792 u64 64) u128 128),Z2155,Z2155⟩,⟨(R Z2968 u60 60),(R Z7358 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4452,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1424,Z5276,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z6938,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z776,(R (R Z4763 u72 72) u78 78),Z776,Z776⟩,⟨Z1663,Z5646,Z1663,Z1663⟩,⟨(R u49 Z2527 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,(R Z7653 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4947,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2018,Z6518,Z2018,Z2018⟩,⟨Z2818,(R Z7301 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),(R Z4152 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1316,(R Z5148 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R Z6848 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2991,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z586 u16 16),Z4584,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1494 93),Z5308,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6967,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3317,Z7502,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4794 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1748 38),Z5775,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u49 Z2579 49),(R Z7185 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R (R Z7687 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3978 u72 72) u78 78),Z159,Z159⟩,⟨(R (R u22 Z1121 22) u30 30),Z5017,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u38 Z2053 38),Z6720,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2852,(R Z7322 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z375 u16 16),Z4192,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1345,(R Z5177 u78 78),Z1345,Z1345⟩,⟨(R u107 Z2239 107),Z6903,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7406,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z613,Z4692,Z613,Z613⟩,⟨(R u93 Z1552 93),Z5397,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2457 u16 16),Z6994,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3394,Z7570,Z3394,Z3394⟩⟩,⟨⟨(R u87 Z968 87),(R Z4864 u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1833,Z5813,Z1833,Z1833⟩,⟨(R Z2653 u60 60),Z7223,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3683,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7789 u30 30),(R u65 Z25 65)⟩,⟨Z1006,(R Z4897 u72 72),Z1006,Z1006⟩,⟨Z1882,Z5871,Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7253,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4046 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1199 87),Z5053,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2096 u102 102),(R Z6772 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2889,(R Z7346 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z484,Z4274,Z484,Z484⟩,⟨(R u27 Z1369 27),Z5240,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2298 45),(R Z6926 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3163,(R (R Z7433 u64 64) u128 128),Z3163,Z3163⟩⟩,⟨⟨Z724,(R Z4745 u72 72),Z724,Z724⟩,⟨(R (R Z1646 u16 16) u30 30),Z5624,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2513 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,Z7638,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R (R Z7839 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1030,Z4924,Z1030,Z1030⟩,⟨(R u38 Z1959 38),Z6220,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R (R Z2784 u86 86) u102 102),Z7284,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4108,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1245,(R Z5083 u78 78),Z1245,Z1245⟩,⟨Z2178,(R (R Z6805 u64 64) u128 128),Z2178,Z2178⟩,⟨(R u124 Z2973 124),(R (R Z7363 u16 16) u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4464,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1450,Z5284,Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6944,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3210 u128 128),(R Z7457 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z822,(R Z4768 u72 72),Z822,Z822⟩,⟨(R Z1674 u128 128),Z5754,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R (R Z7666 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1098 22),Z4981,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2032,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2032,Z2032⟩,⟨(R u87 Z2823 87),(R Z7307 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4164 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1323,(R Z5153 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2222 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7390 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4602,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1501 93),Z5346,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2361 109),Z6972,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,Z7527,Z3325,Z3325⟩⟩,⟨⟨(R u22 Z894 22),(R Z4828 u72 72),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1778 u102 102),Z5781,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2602 113),Z7190,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3652,(R (R Z7696 u64 64) u128 128),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z165,(R Z3988 u72 72),Z165,Z165⟩,⟨(R u87 Z1178 87),Z5024,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2058,Z6725,Z2058,Z2058⟩,⟨(R Z2861 u64 64),(R Z7328 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,(R Z5182 u78 78),Z1349,Z1349⟩,⟨(R u43 Z2243 43),Z6907,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z7412,Z3105,Z3105⟩⟩,⟨⟨Z617,Z4704,Z617,Z617⟩,⟨(R u27 Z1578 27),Z5406,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2476,Z6999,Z2476,Z2476⟩,⟨Z3401,Z7584,Z3401,Z3401⟩⟩,⟨⟨Z990,(R Z4870 u72 72),Z990,Z990⟩,⟨Z1849,Z5841,Z1849,Z1849⟩,⟨(R u124 Z2663 124),Z7228,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3708,(R (R Z7758 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1016,(R Z4904 u78 78),Z1016,Z1016⟩,⟨Z1887,(R (R Z6025 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2731,(R Z7259 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1213 22),(R Z5063 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u49 Z2902 49),(R Z7350 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,Z4296,Z499,Z499⟩,⟨(R u27 Z1385 27),Z5245,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2306 45),(R Z6930 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7442,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4750 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5636,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R (R Z7642 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R (R Z7845 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1034,Z4932,Z1034,Z1034⟩,⟨(R u38 Z1966 38),Z6304,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2793,(R (R Z7291 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4118,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u93 Z1286 93),(R Z5117 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2200,Z6824,Z2200,Z2200⟩,⟨(R u124 Z2983 124),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4564,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1454 124),Z5297,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2330 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),Z7464,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4778 u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1678,Z5759,Z1678,Z1678⟩,⟨(R u113 Z2553 113),(R Z7176 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,Z7675,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1105 22),Z4986,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2044,Z6630,Z2044,Z2044⟩,⟨Z2834,(R (R Z7311 u16 16) u30 30),Z2834,Z2834⟩⟩,⟨⟨Z359,(R Z4172 u78 78),Z359,Z359⟩,⟨Z1335,(R Z5159 u78 78),Z1335,Z1335⟩,⟨(R u107 Z2228 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z596,Z4652,Z596,Z596⟩,⟨(R u93 Z1513 93),Z5373,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6980,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3352,(R Z7534 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z929,(R Z4833 u72 72),Z929,Z929⟩,⟨(R Z1782 u102 102),Z5788,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),Z7194,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3660,Z7723,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z176,(R Z4010 u72 72),Z176,Z176⟩,⟨(R u87 Z1182 87),Z5036,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u38 Z2062 38),(R Z6748 u16 16),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2867,(R Z7333 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5188 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2249 43),Z6914,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3117 45),Z7417,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4716,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5413,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R Z2485 u128 128),(R Z7003 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3434,Z7593,Z3434,Z3434⟩⟩,⟨⟨Z994,(R Z4875 u72 72),Z994,Z994⟩,⟨Z1858,Z5846,Z1858,Z1858⟩,⟨(R u124 Z2669 124),Z7233,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3715,Z7764,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7772 u30 30),(R u1 Z18 1)⟩,⟨Z999,(R Z4888 u72 72),Z999,Z999⟩,⟨Z1869,Z5856,Z1869,Z1869⟩,⟨Z2677,Z7238,Z2677,Z2677⟩⟩,⟨⟨Z187,(R Z4026 u72 72),Z187,Z187⟩,⟨(R u87 Z1188 87),Z5043,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2067,(R Z6764 u16 16),Z2067,Z2067⟩,⟨Z2876,(R Z7339 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z469,Z4246,Z469,Z469⟩,⟨Z1358,Z5199,Z1358,Z1358⟩,⟨(R u107 Z2272 107),(R Z6919 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7423,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4733 u72 72) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1608,Z5611,Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z7012,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R (R Z7816 u64 64) u128 128),Z35⟩,⟨Z1023,(R Z4914 u78 78),Z1023,Z1023⟩,⟨(R u45 Z1905 45),Z6074,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u38 (R u22 Z2750 22) 38),Z7272,(R u38 (R u22 Z2750 22) 38),(R u38 (R u22 Z2750 22) 38)⟩⟩,⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1218,(R Z5069 u78 78),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6785,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7355 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),Z4444,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1418 27),Z5272,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2311 45),Z6935,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3203,Z7448,Z3203,Z3203⟩⟩,⟨⟨Z773,(R (R Z4759 u72 72) u78 78),Z773,Z773⟩,⟨Z1657,Z5642,Z1657,Z1657⟩,⟨(R u49 Z2524 49),(R Z7056 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,Z7649,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,Z4942,Z1040,Z1040⟩,⟨Z2006,Z6436,Z2006,Z2006⟩,⟨Z2815,(R (R Z7298 u16 16) u30 30),Z2815,Z2815⟩⟩,⟨⟨Z309,(R Z4138 u78 78),Z309,Z309⟩,⟨Z1310,(R Z5123 u78 78),Z1310,Z1310⟩,⟨Z2205,(R Z6839 u30 30),Z2205,Z2205⟩,⟨(R u124 Z2988 124),(R Z7379 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4574,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u124 Z1459 124),Z5303,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2335 45),Z6963,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3261 u128 128),Z7484,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4786 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5772,Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z7181 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z7682,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,⟨(R (R u22 Z1116 22) u30 30),Z5014,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨(R u38 Z2050 38),(R Z6715 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2846,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z369,(R Z4186 u78 78),Z369,Z369⟩,⟨Z1342,(R Z5172 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3098 124),(R Z7402 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z608,Z4676,Z608,Z608⟩,⟨(R u93 Z1518 93),Z5380,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3390,Z7567,Z3390,Z3390⟩⟩,⟨⟨(R Z934 u86 86),(R Z4861 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u107 Z1818 107),Z5806,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),Z7215,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3679,(R (R Z7732 u64 64) u128 128),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1003,(R Z4893 u72 72),Z1003,Z1003⟩,⟨Z1877,Z5864,Z1877,Z1877⟩,⟨(R u113 Z2708 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4034 u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1195 87),Z5049,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2081,(R Z6768 u16 16),Z2081,Z2081⟩,⟨Z2885,(R Z7343 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z477,Z4251,Z477,Z477⟩,⟨(R u27 Z1365 27),Z5207,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6923 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7429,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4741 u72 72),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z5616,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R (R Z7629 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z7834,(R u1 Z39 1)⟩,⟨Z1027,(R Z4919 u78 78),Z1027,Z1027⟩,⟨(R u38 Z1949 38),(R (R Z6097 u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2781 u102 102),Z7278,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),Z4100,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u87 Z1232 87),(R Z5078 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2175,Z6794,Z2175,Z2175⟩,⟨(R Z2970 u60 60),(R Z7360 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4461,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6940,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),(R Z7453 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z809,(R (R Z4764 u72 72) u78 78),Z809,Z809⟩,⟨Z1665,Z5648,Z1665,Z1665⟩,⟨(R u49 Z2528 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7656 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4948,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2020,Z6520,Z2020,Z2020⟩,⟨(R u87 Z2820 87),(R Z7303 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z341,(R Z4154 u78 78),Z341,Z341⟩,⟨Z1317,(R Z5150 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R Z6849 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2997,(R Z7384 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z587 u16 16),Z4586,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1497 93),Z5309,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6969,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3319,Z7507,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z7186 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,Z7691,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3980 u72 72) u78 78),Z160,Z160⟩,⟨(R u87 Z1175 87),Z5019,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2054,Z6721,Z2054,Z2054⟩,⟨Z2853,(R (R Z7323 u16 16) u30 30),Z2853,Z2853⟩⟩,⟨⟨(R Z377 u16 16),Z4202,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1346,(R Z5178 u78 78),Z1346,Z1346⟩,⟨(R u107 Z2240 107),Z6904,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3102 124),Z7407,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z614,Z4694,Z614,Z614⟩,⟨Z1558,Z5402,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),Z6996,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,Z7574,Z3395,Z3395⟩⟩,⟨⟨(R u87 Z969 87),(R Z4866 u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1837,Z5816,Z1837,Z1837⟩,⟨(R Z2654 u60 60),Z7225,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3684,(R (R Z7747 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1007,(R Z4899 u72 72),Z1007,Z1007⟩,⟨Z1884,Z5953,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z7255,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4048 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),Z5056,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6774 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R Z2890 u128 128),(R Z7347 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z488,Z4276,Z488,Z488⟩,⟨(R u27 Z1371 27),Z5241,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2299 45),(R Z6927 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3179 u64 64),Z7434,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4746 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5632,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,Z7639,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R (R Z7841 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1031,Z4927,Z1031,Z1031⟩,⟨(R u38 Z1962 38),(R (R Z6230 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R Z2785 u86 86) u102 102),Z7287,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4113,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5084 u78 78),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2180,Z6807,Z2180,Z2180⟩,⟨(R u124 Z2975 124),(R (R Z7364 u16 16) u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4466,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1451,Z5292,Z1451,Z1451⟩,⟨(R u109 Z2327 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3211,(R Z7459 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4771 u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1675 u128 128),Z5755,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2550 113),(R Z7173 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R (R Z7672 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1099 22),Z4982,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2038,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2038,Z2038⟩,⟨(R u87 Z2828 87),(R Z7308 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z354,(R Z4166 u78 78),Z354,Z354⟩,⟨Z1327,(R Z5155 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2223 43),Z6863,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z592,Z4604,Z592,Z592⟩,⟨(R u93 Z1503 93),Z5347,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6973 u30 30),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3326,(R (R Z7530 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z907,(R Z4829 u72 72),Z907,Z907⟩,⟨(R Z1779 u102 102),Z5782,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2603 113),Z7191,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3653,(R Z7703 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z166,(R Z3998 u72 72),Z166,Z166⟩,⟨(R u87 Z1179 87),Z5025,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2059,Z6727,Z2059,Z2059⟩,⟨(R Z2864 u64 64),(R Z7330 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z429,Z4220,Z429,Z429⟩,⟨Z1350,(R Z5183 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2244 43),(R Z6908 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),Z7413,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨(R u27 Z1579 27),Z5407,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2479,(R (R Z7000 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3418,(R Z7588 u30 30),Z3418,Z3418⟩⟩,⟨⟨Z991,(R Z4871 u72 72),Z991,Z991⟩,⟨Z1850,Z5842,Z1850,Z1850⟩,⟨(R u124 Z2665 124),(R Z7229 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3710,Z7759,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1017,(R Z4905 u78 78),Z1017,Z1017⟩,⟨Z1888,Z6044,Z1888,Z1888⟩,⟨Z2734,(R Z7261 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1214 22),(R Z5064 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2916,(R Z7351 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z500,Z4308,Z500,Z500⟩,⟨Z1413,Z5246,Z1413,Z1413⟩,⟨(R u45 Z2307 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3183 u30 30),(R (R Z7443 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z750,(R (R Z4751 u72 72) u78 78),Z750,Z750⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5637,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),Z7049,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,(R Z7643 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R (R Z7850 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1036,Z4933,Z1036,Z1036⟩,⟨(R u38 Z1967 38),Z6326,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2795,(R (R Z7292 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z4120,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u93 Z1287 93),(R Z5118 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2201,Z6825,Z2201,Z2201⟩,⟨(R u124 Z2984 124),(R Z7372 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4566,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1455 124),Z5298,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6959,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3236 u64 64),Z7474,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4779 u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5760,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7177 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,(R (R Z7677 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1107 22),Z4987,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2046,Z6638,Z2046,Z2046⟩,⟨Z2840,(R Z7315 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z360,(R Z4174 u78 78),Z360,Z360⟩,⟨Z1336,(R Z5160 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2229 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3080 124),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z597,Z4656,Z597,Z597⟩,⟨(R u93 Z1514 93),Z5375,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3357,(R Z7537 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R Z930 u86 86),(R Z4834 u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1784,Z5797,Z1784,Z1784⟩,⟨Z2626,Z7198,Z2626,Z2626⟩,⟨Z3671,Z7724,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z177,(R Z4011 u72 72),Z177,Z177⟩,⟨(R u87 Z1183 87),Z5037,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u38 Z2063 38),Z6751,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2869,(R (R Z7334 u16 16) u30 30),Z2869,Z2869⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨Z1354,(R Z5189 u78 78),Z1354,Z1354⟩,⟨(R u43 Z2251 43),Z6915,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3119 45),Z7418,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4718,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1601 93),Z5414,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2486 u128 128),(R Z7005 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3436,(R (R Z7596 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z995,(R Z4883 u72 72),Z995,Z995⟩,⟨Z1859,Z5849,Z1859,Z1859⟩,⟨(R u124 Z2671 124),Z7234,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3716,(R (R Z7765 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1000,(R Z4889 u72 72),Z1000,Z1000⟩,⟨Z1870,Z5858,Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R Z7239 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4028 u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1189 87),Z5045,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2068,(R Z6765 u16 16),Z2068,Z2068⟩,⟨Z2878,(R Z7340 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z471,Z4248,Z471,Z471⟩,⟨Z1359,Z5202,Z1359,Z1359⟩,⟨(R u107 Z2273 107),(R Z6920 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3143 109),Z7424,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4734 u72 72),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5612,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2507 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z7608,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R (R Z7822 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1024,(R Z4915 u78 78),Z1024,Z1024⟩,⟨(R u109 Z1930 109),Z6078,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u38 (R u22 Z2754 22) 38),Z7274,(R u38 (R u22 Z2754 22) 38),(R u38 (R u22 Z2754 22) 38)⟩⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,⟨Z1219,(R Z5071 u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,(R Z7356 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z508 u78 78),Z4448,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1419 27),Z5273,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2312 45),Z6936,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3204,Z7449,Z3204,Z3204⟩⟩,⟨⟨Z774,(R (R Z4761 u72 72) u78 78),Z774,Z774⟩,⟨Z1659,Z5643,Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z7062 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3519,Z7650,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z4943,Z1041,Z1041⟩,⟨Z2015,Z6452,Z2015,Z2015⟩,⟨Z2816,(R Z7299 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z323 u23 23),(R Z4140 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1311,(R Z5125 u78 78),Z1311,Z1311⟩,⟨Z2206,Z6844,Z2206,Z2206⟩,⟨Z2989,(R Z7380 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨(R Z1460 u91 91),Z5305,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2336 45),Z6965,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3262 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4789 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u38 Z1742 38),Z5773,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2574,(R Z7183 u16 16),Z2574,Z2574⟩,⟨Z3620,Z7683,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z147,(R Z3974 u72 72),Z147,Z147⟩,⟨(R u22 Z1118 22),Z5015,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u38 Z2051 38),Z6716,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2847,(R Z7320 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z372,(R Z4188 u78 78),Z372,Z372⟩,⟨Z1343,(R Z5174 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2236 107),(R Z6901 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7403,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z610,Z4680,Z610,Z610⟩,⟨(R u93 Z1546 93),Z5381,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨Z2435,(R Z6992 u30 30),Z2435,Z2435⟩,⟨Z3392,Z7568,Z3392,Z3392⟩⟩,⟨⟨Z936,(R Z4862 u72 72),Z936,Z936⟩,⟨(R u107 Z1819 107),Z5807,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z7217,Z2651,Z2651⟩,⟨Z3680,(R Z7737 u30 30),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7782 u30 30),(R u65 Z23 65)⟩,⟨Z1004,(R Z4894 u72 72),Z1004,Z1004⟩,⟨Z1879,Z5865,Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z7248 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4036 u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1196 87),Z5050,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2083,(R Z6769 u16 16),Z2083,Z2083⟩,⟨(R Z2887 u128 128),(R (R Z7344 u16 16) u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z478,Z4252,Z478,Z478⟩,⟨(R u27 Z1366 27),Z5237,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2277 107),(R Z6924 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7430,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4742 u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1625,Z5621,Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z7023,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R (R Z7632 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R (R Z7836 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1028,(R Z4920 u78 78),Z1028,Z1028⟩,⟨(R u38 Z1955 38),(R (R Z6098 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R Z2782 u86 86),(R (R Z7282 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4102,(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u87 Z1234 87),(R Z5079 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2176,(R Z6797 u30 30),Z2176,Z2176⟩,⟨Z2971,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨Z1427,Z5280,Z1427,Z1427⟩,⟨(R u109 Z2317 109),Z6941,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),(R Z7455 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z810,(R (R Z4766 u72 72) u78 78),Z810,Z810⟩,⟨Z1668,Z5649,Z1668,Z1668⟩,⟨(R u49 Z2530 49),Z7159,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,(R Z7658 u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4950,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2021,(R (R Z6530 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2821,(R Z7304 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),(R Z4156 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1321,(R Z5151 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2216 43),(R Z6851 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4588,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1498 93),Z5312,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,(R (R Z7511 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4797 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,Z5778,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7693,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z161,(R Z3982 u72 72),Z161,Z161⟩,⟨(R u87 Z1176 87),Z5020,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2056,(R Z6722 u30 30),Z2056,Z2056⟩,⟨Z2856,(R Z7325 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z378 u16 16),Z4204,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1347,(R Z5179 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2241 107),Z6905,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7410 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z615,Z4696,Z615,Z615⟩,⟨(R (R Z1571 u78 78) u86 86),Z5403,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6997,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3397,Z7576,Z3397,Z3397⟩⟩,⟨⟨(R Z986 u91 91),(R Z4867 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1840,Z5838,Z1840,Z1840⟩,⟨(R u124 Z2659 124),(R (R Z7226 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3688,Z7750,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7792 u30 30),(R u65 Z27 65)⟩,⟨Z1008,(R Z4900 u72 72),Z1008,Z1008⟩,⟨Z1885,Z5964,Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4050 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,(R Z5057 u78 78),Z1201,Z1201⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6775 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R Z2891 u128 128),(R Z7348 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z489,Z4280,Z489,Z489⟩,⟨(R u27 Z1383 27),Z5242,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2300 45),(R Z6928 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7435 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4747 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5633,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,Z7640,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R (R Z7842 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1032,Z4930,Z1032,Z1032⟩,⟨(R u38 Z1964 38),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R (R Z2786 u86 86) u102 102),Z7288,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4115,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1254,(R Z5086 u78 78),Z1254,Z1254⟩,⟨Z2195,Z6808,Z2195,Z2195⟩,⟨(R u124 Z2976 124),(R (R Z7366 u16 16) u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4468,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u124 Z1452 124),Z5293,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z6949,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4774 u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1676 u128 128),Z5756,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2551 113),(R Z7174 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1101 22),Z4984,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2041,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2041,Z2041⟩,⟨(R u87 Z2831 87),(R Z7309 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z356,(R Z4168 u78 78),Z356,Z356⟩,⟨(R Z1333 u30 30),(R Z5156 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2224 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7392 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z593,Z4616,Z593,Z593⟩,⟨(R u93 Z1509 93),Z5350,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6974,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3339,(R Z7531 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z923,(R Z4831 u72 72),Z923,Z923⟩,⟨(R Z1780 u102 102),Z5784,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2605 113),Z7192,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3654,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z167,(R Z4000 u72 72),Z167,Z167⟩,⟨(R u87 Z1180 87),Z5027,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u38 Z2060 38),(R (R Z6730 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2865 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4228,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R Z5185 u78 78),Z1351,Z1351⟩,⟨(R u43 Z2246 43),Z6910,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3111 45),(R Z7414 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4708,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1582,Z5410,Z1582,Z1582⟩,⟨(R Z2482 u128 128),(R Z7001 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,Z7590,Z3432,Z3432⟩⟩,⟨⟨Z992,(R Z4872 u72 72),Z992,Z992⟩,⟨Z1853,Z5843,Z1853,Z1853⟩,⟨Z2666,Z7230,Z2666,Z2666⟩,⟨Z3712,Z7760,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R (R Z7802 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1018,(R Z4908 u78 78),Z1018,Z1018⟩,⟨Z1889,Z6052,Z1889,Z1889⟩,⟨(R u22 Z2743 22),(R Z7263 u30 30),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u65 Z231 65),Z4072,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1215 22),(R Z5066 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6780,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2924 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z501,Z4430,Z501,Z501⟩,⟨(R u27 Z1414 27),Z5268,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2308 45),Z6932,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7444 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z755,(R (R Z4752 u72 72) u78 78),Z755,Z755⟩,⟨Z1652,Z5638,Z1652,Z1652⟩,⟨(R u113 Z2521 113),(R Z7053 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7644,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R (R Z7851 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1037,Z4935,Z1037,Z1037⟩,⟨(R u38 Z1968 38),Z6336,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨Z2801,(R Z7293 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z300,(R Z4122 u78 78),Z300,Z300⟩,⟨(R Z1304 u91 91),(R Z5120 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2202,(R (R Z6828 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u124 Z2985 124),(R Z7374 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1456,Z5299,Z1456,Z1456⟩,⟨(R u45 Z2332 45),Z6960,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z7475,Z3237,Z3237⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4780 u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5768,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7178 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,Z7678,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1108 22),Z4989,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,⟨Z2841,(R Z7316 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z363,(R Z4176 u78 78),Z363,Z363⟩,⟨Z1337,(R Z5161 u78 78),Z1337,Z1337⟩,⟨(R u107 Z2230 107),(R Z6885 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3082 124),Z7398,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z599,Z4668,Z599,Z599⟩,⟨(R u93 Z1515 93),Z5376,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6982,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3359,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z931 u86 86),(R Z4836 u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u43 Z1789 43),Z5798,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z7200,Z2628,Z2628⟩,⟨Z3672,Z7727,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z181,(R Z4012 u72 72),Z181,Z181⟩,⟨(R u87 Z1184 87),Z5040,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u38 Z2064 38),(R Z6755 u30 30),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2870,(R Z7335 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1355,(R Z5192 u78 78),Z1355,Z1355⟩,⟨(R u107 Z2269 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3134 109),Z7419,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4720,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1602 93),Z5417,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2490 49),(R Z7007 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3439,(R Z7598 u30 30),Z3439,Z3439⟩⟩,⟨⟨Z996,(R Z4884 u72 72),Z996,Z996⟩,⟨Z1862,Z5852,Z1862,Z1862⟩,⟨(R u124 Z2672 124),Z7235,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3718,(R (R Z7768 u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7777 u30 30),(R u65 Z20 65)⟩,⟨Z1001,(R Z4890 u72 72),Z1001,Z1001⟩,⟨Z1875,Z5859,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7244,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4030 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1190 87),Z5046,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2069,(R Z6766 u16 16),Z2069,Z2069⟩,⟨Z2879,(R Z7341 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z472,Z4249,Z472,Z472⟩,⟨(R u27 Z1361 27),Z5203,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6921 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3145 109),(R Z7425 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4735 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5613,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2508 113),Z7016,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z7619,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R (R Z7829 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1025,(R Z4916 u78 78),Z1025,Z1025⟩,⟨(R u109 Z1931 109),Z6086,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2762,Z7276,Z2762,Z2762⟩⟩,⟨⟨(R u38 Z251 38),Z4088,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1220,(R Z5072 u78 78),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6789,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R Z7357 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z509,Z4450,Z509,Z509⟩,⟨(R u27 Z1421 27),Z5275,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2314 109),(R Z6937 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),Z7451,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z775,(R (R Z4762 u72 72) u78 78),Z775,Z775⟩,⟨Z1662,Z5645,Z1662,Z1662⟩,⟨(R u49 Z2526 49),(R Z7064 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3524,(R (R Z7651 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z4946,Z1042,Z1042⟩,⟨Z2017,Z6456,Z2017,Z2017⟩,⟨(R u87 Z2817 87),(R Z7300 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4150 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1315,(R Z5126 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2990,(R Z7381 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z579,Z4582,Z579,Z579⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6966,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3263,(R (R Z7488 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4793 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1745,Z5774,Z1745,Z1745⟩,⟨(R u49 Z2576 49),(R Z7184 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3632,(R (R Z7684 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,(R Z3976 u72 72),Z158,Z158⟩,⟨(R (R u22 Z1119 22) u30 30),Z5016,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u38 Z2052 38),Z6718,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2850,(R Z7321 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R Z374 u16 16),Z4190,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1344,(R Z5176 u78 78),Z1344,Z1344⟩,⟨(R u107 Z2238 107),Z6902,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7405,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z612,Z4690,Z612,Z612⟩,⟨(R u93 Z1549 93),Z5384,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2456 u64 64),Z6993,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3393,(R Z7569 u30 30),Z3393,Z3393⟩⟩,⟨⟨(R Z959 u23 23),(R Z4863 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z5810,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2652 u60 60),(R Z7218 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3682,(R Z7739 u30 30),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1005,(R Z4896 u72 72),Z1005,Z1005⟩,⟨Z1880,Z5868,Z1880,Z1880⟩,⟨(R u113 Z2713 113),Z7251,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4044 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1198 87),Z5052,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2092,(R (R Z6770 u16 16) u30 30),Z2092,Z2092⟩,⟨(R Z2888 u128 128),(R Z7345 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z483,Z4264,Z483,Z483⟩,⟨(R u27 Z1367 27),Z5238,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6925 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4744 u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1630,Z5623,Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z7024,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z7633,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7837,(R u1 Z41 1)⟩,⟨Z1029,Z4921,Z1029,Z1029⟩,⟨(R u38 Z1956 38),Z6218,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R (R Z2783 u86 86) u102 102),Z7283,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z4104,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u87 Z1236 87),(R Z5082 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,⟨(R Z2972 u60 60),(R (R Z7362 u16 16) u30 30),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4463,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,Z5283,Z1430,Z1430⟩,⟨(R u109 Z2325 109),Z6942,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R Z7456 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z813,(R (R Z4767 u72 72) u78 78),Z813,Z813⟩,⟨(R Z1673 u128 128),Z5652,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3555,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),Z4951,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2022,Z6556,Z2022,Z2022⟩,⟨(R u87 Z2822 87),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4162 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1322,(R Z5152 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2221 43),(R Z6854 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7388 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4600,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1500 93),Z5342,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2358 109),Z6971,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3324,Z7526,Z3324,Z3324⟩⟩,⟨⟨Z883,(R Z4798 u72 72),Z883,Z883⟩,⟨Z1772,Z5779,Z1772,Z1772⟩,⟨(R u49 Z2591 49),Z7189,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,Z7695,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,(R Z3984 u72 72),Z164,Z164⟩,⟨(R u87 Z1177 87),Z5023,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2057,Z6724,Z2057,Z2057⟩,⟨Z2859,(R Z7327 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z379 u16 16),Z4214,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1348,(R Z5181 u78 78),Z1348,Z1348⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,⟨(R (R u124 Z3104 124) u128 128),Z7411,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z616,Z4702,Z616,Z616⟩,⟨Z1572,Z5404,Z1572,Z1572⟩,⟨(R (R Z2460 u16 16) u64 64),Z6998,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,(R (R Z7577 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z989,(R Z4869 u72 72),Z989,Z989⟩,⟨Z1841,Z5839,Z1841,Z1841⟩,⟨(R u124 Z2662 124),Z7227,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3707,Z7757,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1009,(R Z4903 u72 72),Z1009,Z1009⟩,⟨Z1886,Z5988,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7257 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1212 22),(R Z5060 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6777 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2892 u128 128),(R Z7349 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z495,Z4292,Z495,Z495⟩,⟨(R u27 Z1384 27),Z5243,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2301 45),(R Z6929 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7440,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4749 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5634,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,Z7843,(R u65 Z62 65)⟩,⟨Z1033,Z4931,Z1033,Z1033⟩,⟨(R u38 Z1965 38),Z6300,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2787,(R (R Z7289 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z4116,(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R Z1279 u29 29),(R Z5087 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2199,Z6818,Z2199,Z2199⟩,⟨Z2978,(R (R Z7368 u16 16) u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4556,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1453,Z5296,Z1453,Z1453⟩,⟨Z2329,(R Z6950 u30 30),Z2329,Z2329⟩,⟨(R Z3234 u64 64),Z7463,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4775 u72 72),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1677 u128 128),Z5757,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2552 113),(R Z7175 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7674,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1102 22),Z4985,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2043,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2043,Z2043⟩,⟨(R u87 Z2833 87),(R Z7310 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z357,(R Z4170 u78 78),Z357,Z357⟩,⟨Z1334,(R Z5158 u78 78),Z1334,Z1334⟩,⟨(R u43 Z2225 43),Z6869,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3037 107),(R Z7393 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z594,Z4620,Z594,Z594⟩,⟨(R u93 Z1510 93),Z5351,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6978,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3351,(R Z7533 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z924,(R Z4832 u72 72),Z924,Z924⟩,⟨Z1781,Z5785,Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z7193 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3656,Z7714,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z175,(R Z4009 u72 72),Z175,Z175⟩,⟨(R u87 Z1181 87),Z5028,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u38 Z2061 38),(R Z6732 u16 16),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R Z2866 u64 64),(R Z7332 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4230,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1352,(R Z5186 u78 78),Z1352,Z1352⟩,⟨(R u43 Z2247 43),Z6913,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3113 45),Z7415,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4714,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1591 27),Z5411,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2484 u128 128),(R Z7002 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3433,Z7592,Z3433,Z3433⟩⟩,⟨⟨Z993,(R Z4874 u72 72),Z993,Z993⟩,⟨Z1856,Z5845,Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z7231,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3713,Z7763,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,Z7803,(R u65 Z32 65)⟩,⟨Z1019,(R Z4911 u78 78),Z1019,Z1019⟩,⟨Z1890,Z6062,Z1890,Z1890⟩,⟨(R u38 Z2748 38),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4081,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1216 22),(R Z5067 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6781,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4432,Z505,Z505⟩,⟨(R u27 Z1415 27),Z5270,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2309 45),Z6933,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3191,Z7445,Z3191,Z3191⟩⟩,⟨⟨Z756,(R (R Z4755 u72 72) u78 78),Z756,Z756⟩,⟨Z1653,Z5639,Z1653,Z1653⟩,⟨Z2522,(R Z7054 u16 16),Z2522,Z2522⟩,⟨Z3505,Z7647,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z4936,Z1038,Z1038⟩,⟨(R u38 Z1969 38),(R (R Z6346 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2804,(R Z7294 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z304,(R Z4124 u78 78),Z304,Z304⟩,⟨Z1307,(R Z5121 u78 78),Z1307,Z1307⟩,⟨Z2203,(R Z6830 u30 30),Z2203,Z2203⟩,⟨(R u124 Z2986 124),(R Z7375 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4570,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1457 124),Z5301,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2333 45),Z6961,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3258 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4782 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5769,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,Z7679,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1111 22),Z4990,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2048,(R (R Z6710 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2843,(R Z7317 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z365,(R Z4182 u78 78),Z365,Z365⟩,⟨Z1338,(R Z5163 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2232 107),Z6891,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3087 124),Z7399,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z602,Z4672,Z602,Z602⟩,⟨(R u93 Z1516 93),Z5377,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6988,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3384,Z7552,Z3384,Z3384⟩⟩,⟨⟨(R Z932 u86 86),(R Z4837 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u43 Z1802 43),Z5803,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2647,(R (R Z7201 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3675,Z7728,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z182,(R Z4016 u72 72),Z182,Z182⟩,⟨(R u87 Z1186 87),Z5041,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u38 Z2065 38),Z6760,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨Z2872,(R Z7336 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z460,Z4238,Z460,Z460⟩,⟨Z1356,Z5195,Z1356,Z1356⟩,⟨(R u107 Z2270 107),(R Z6917 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3137 109),Z7421,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4730,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u87 Z1606 87),Z5608,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2496 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,(R Z7601 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z997,(R Z4885 u72 72),Z997,Z997⟩,⟨Z1863,Z5853,Z1863,Z1863⟩,⟨Z2673,Z7236,Z2673,Z2673⟩,⟨Z3719,(R Z7769 u30 30),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34028 ok34028)
