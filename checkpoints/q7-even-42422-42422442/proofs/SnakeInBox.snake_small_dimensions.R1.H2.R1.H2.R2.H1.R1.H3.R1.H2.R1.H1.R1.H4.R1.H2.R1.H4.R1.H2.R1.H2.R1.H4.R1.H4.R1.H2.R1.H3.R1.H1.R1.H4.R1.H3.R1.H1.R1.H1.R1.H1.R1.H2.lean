import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 1098971778305130538) (lf 57349)) (node (lf 11289920815357025861650) (lf 1008906378532012056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855446076609772716176) (lf 7527172407557188288576) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946225) (lf 1062965522482430002) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 1116999920575774750) (lf 1044925280483147812) (lf 1171471)) (node (lf 34638710399003) (lf 7084369466302363254814) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728667) (lf 13825114190) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164280) (lf 74770012012552) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282383) (lf 1008919579315667022) (lf 17180360752) (lf 105014166282383)) (node (lf 1663171) (lf 100066832859176) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 14160461836) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 1062924286098374664) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999397) (lf 1008908580776837178) (lf 1062977062656868412) (lf 57728185999397)) (node (lf 59928551710733) (lf 837769591886659638) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 116009617195046) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 140750239547404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 101165807665208) (lf 4630618117)) (node (lf 1499191) (lf 105558753935384) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 113262583201856) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347177) (lf 1071972722139840568) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 1409187) (lf 8781587017975575740452) (lf 13892706439)) (node (lf 855786745484361882) (lf 7379562407478526738462) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 9150666047623862812768) (lf 1810637) (lf 1810637)) (node (lf 9445854497302812360888) (lf 87970057420808) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 1135043458626453624) (lf 1071986461069115440) (lf 303139)) (node (lf 13490512007) (lf 8855337967672552390696) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1004392886386851854) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 1153035862943596552) (lf 3326221) (lf 3326221))) (node (node (lf 828755251310133384) (lf 927853683088670796) (lf 1153051259730493502) (lf 828755251310133384)) (node (lf 1062970472097464516) (lf 8265042165009354391606) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 116009885630506) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 140748226936846) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852209159) (lf 89620802043934) (lf 936853186835775550) (lf 40133852209159)) (node (lf 7010591510958326464662) (lf 1080976068271767576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8855355999663247949896) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 129757338239036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080563207) (lf 1008908582051905594) (lf 1062940778772791334) (lf 2080563207)) (node (lf 12953575611) (lf 9150503881753393463326) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441489) (lf 1004393985495842824) (lf 141302345441489) (lf 141302345441489)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701))) (node (node (lf 15369347237) (lf 864777999537930270) (lf 8560145035292481929272) (lf 15369347237)) (node (lf 99135754527527676485877768) (lf 123156577386536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 140752454795278) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 17181179916) (lf 3195173) (lf 3195173))) (node (node (lf 8633913990596238000266) (lf 16912613500) (lf 1153051260938453072) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 9298239977124063477814) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 1071972721200316458) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 1044913185855340558) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1138699) (lf 112163272884248) (lf 140753058922600) (lf 1138699)) (node (lf 66524279021593) (lf 1117024657037197336) (lf 66524279021593) (lf 66524279021593)) (node (lf 761939) (lf 138551887888456) (lf 761939) (lf 761939)) (node (lf 1135043461982863588) (lf 1062965524495695952) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959676955) (lf 927851487487967304) (lf 7674728333653995716650) (lf 3959676955)) (node (lf 1441187619047702584) (lf 131951999451166) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1004417075240370184) (lf 1990885) (lf 1990885)) (node (lf 141304224686273) (lf 1071931485487235080) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8486322021408760414342) (lf 1134999474738790440) (lf 1153052358839484472) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 1080976072298594380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1004393987374891044) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 101159096745996) (lf 3326251) (lf 3326251))) (node (node (lf 16040583311) (lf 1008898681950502936) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 112162668904506) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 122609505796144) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 90170691289124) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155655) (lf 3342703) (lf 107762877497392) (lf 155655)) (node (lf 133603213631667) (lf 12214255640) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 8855337980866691924032) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 116010825252920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1216014781350232070) (lf 878301994170105896) (lf 8560118002699601379364) (lf 1216014781350232070)) (node (lf 67624059232307) (lf 8264961087021922041886) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956932425629850) (lf 131955220676686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496542763149099064) (lf 936823494652559368) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843072142) (lf 131954482479188) (lf 936856480001851440) (lf 8191210140627843072142)) (node (lf 55531042086981) (lf 9150422822457658785832) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 116011630624780) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 7231979435594699227144) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128457) (lf 900825488254632000) (lf 1099008059235991612) (lf 57727649128457)) (node (lf 51132458639373) (lf 102266795671606) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 950360687585460262) (lf 7449976939) (lf 7449976939)) (node (lf 3195197) (lf 1044949469739221004) (lf 3195197) (lf 3195197)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 1044936279357980728) (lf 2617319431)) (node (lf 34638441930775) (lf 1135012667535654936) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023641) (lf 12885590080) (lf 2023641) (lf 2023641)) (node (lf 1153054011731837160) (lf 140751649833016) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697059465) (lf 837769590745808950) (lf 1153052357497307172) (lf 114908697059465)) (node (lf 1126002723126591642) (lf 8265006123018195828766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778319) (lf 138553498501216) (lf 778319) (lf 778319)) (node (lf 9445854496202495295672) (lf 936836692550746120) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351843) (lf 102264245534744) (lf 1062947375842558002) (lf 1351843)) (node (lf 57729259987013) (lf 8855355982071061905448) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 950357387439915022) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 738668406630367244) (lf 3408153) (lf 3408153))) (node (node (lf 1044936279962452104) (lf 1135019265948090444) (lf 1153035866970128452) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 8265060179407863906358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 950360687853895722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 8781388847497343172622) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152082650513412) (lf 107214598701110) (lf 1098982773421408318) (lf 9740205152082650513412)) (node (lf 9076653869361651826838) (lf 113255335444504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 8855365006862502707272) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 17180549180) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282159239) (lf 13087752250) (lf 9002866883166711824422) (lf 12282159239)) (node (lf 12953575583) (lf 8265069173412979130398) (lf 12953575583) (lf 12953575583)) (node (lf 8302034753247350751392) (lf 122604673695752) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050138345532) (lf 1153012773199069192) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912192706764834) (lf 1116979578671136798) (lf 7674728341350577111096) (lf 10847144912192706764834)) (node (lf 128106595147913) (lf 918834391085056054) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 122606956314666) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326245) (lf 1044925280483049484) (lf 3326245) (lf 3326245))) (node (node (lf 15839109290) (lf 918821190502694936) (lf 1153051262549065832) (lf 15839109290)) (node (lf 53331750395977) (lf 138550679928886) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 140751649718314) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473749) (lf 1153025967741452302) (lf 3473749) (lf 3473749)))) (node (node (node (lf 5033271307) (lf 123158389325848) (lf 140753864228980) (lf 5033271307)) (node (lf 12416639145) (lf 16643981336) (lf 12416639145) (lf 12416639145)) (node (lf 614427) (lf 1008918473160163404) (lf 614427) (lf 614427)) (node (lf 7986798647) (lf 1071984269629177960) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579275) (lf 1117002671837872200) (lf 1153035865225297962) (lf 10671579275)) (node (lf 106115691389089) (lf 864785697729937448) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990887) (lf 140752454746120) (lf 1990887) (lf 1990887)) (node (lf 141303956119745) (lf 7010591485112017682440) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 22542605918217) (lf 109962706681928) (lf 1044939574134423612) (lf 22542605918217)) (node (lf 5302231115) (lf 131952938975316) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 122606552743972) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260721) (lf 1044936275599491084) (lf 3260721) (lf 3260721))) (node (node (lf 130854635782286) (lf 11274616856) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724066449) (lf 1080966172667183162) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503521126143666995278) (lf 130856044576816) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3539297) (lf 882795697656070180) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 130852622024752) (lf 1335431)) (node (lf 1466533) (lf 927843783054671896) (lf 1466533) (lf 1466533)) (node (lf 12544308436063486623812) (lf 8855355995265201438784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510992464) (lf 1004410481391730744) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 87420906365063) (lf 1116985077504344104) (lf 140748494700580) (lf 87420906365063)) (node (lf 34638576050203) (lf 100066161770526) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389402717) (lf 1135030259721961556) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283625) (lf 6124958618387998687240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15100813471) (lf 1080987068958376032) (lf 140750642249776) (lf 15100813471)) (node (lf 97926681115943859833552900) (lf 7527136365566029725736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 127558314950668) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 1153025967338799112) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 1135012668878323776) (lf 7674728344649111994430) (lf 128104447402149)) (node (lf 130306155323595) (lf 864791189650931766) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255266859) (lf 1004407181648838694) (lf 8255266859) (lf 8255266859)) (node (lf 3326269) (lf 140753326931980) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 104464342564924) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 109956800512024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 123158187999296) (lf 1728663) (lf 1728663)) (node (lf 1153054011597586640) (lf 116011630624828) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114358941237384) (lf 107214598209590) (lf 1044926379994775590) (lf 114358941237384)) (node (lf 173731159187514) (lf 7527172388865490616350) (lf 173731159187514) (lf 173731159187514)) (node (lf 1826975) (lf 116009886015530) (lf 1826975) (lf 1826975)) (node (lf 8255332411) (lf 6789140484234552836104) (lf 8255332411) (lf 8255332411))) (node (node (lf 1351717) (lf 9664364568) (lf 855785088431390776) (lf 1351717)) (node (lf 57729796874309) (lf 8265069178910537269288) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 116008006680590) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 936826793187459084) (lf 3522841) (lf 3522841))) (node (node (lf 1342130965958639626) (lf 1179732) (lf 1153051260133146692) (lf 1342130965958639626)) (node (lf 8781650092566125297862) (lf 1008906378532257846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408012) (lf 950363986388828202) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3457353) (lf 1153012773601722382) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110510650499207) (lf 136350381768824) (lf 1062957274937262148) (lf 110510650499207)) (node (lf 35737953558553) (lf 131948912214040) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 1117002666804412488) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250566740) (lf 1044957721847988286) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1261056275853262856) (lf 107215269298240) (lf 828755793683021866) (lf 1261056275853262856)) (node (lf 12819292319) (lf 1080950779504394270) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 950360685572194312) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 7674611221371986198536) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11342766215) (lf 837761899331797032) (lf 1153029269094957112) (lf 11342766215)) (node (lf 128106595131529) (lf 12483657786) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 10738098236) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260711) (lf 140748628738060) (lf 3260711) (lf 3260711))) (node (node (lf 11476983951) (lf 1134993975837704216) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 8855301948771138011194) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 116010825220144) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424599) (lf 8560226076996030562318) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624500363) (lf 1335320) (lf 7231871364596804927524) (lf 13624500363)) (node (lf 136901614297257) (lf 7527028273677414498334) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810635) (lf 123158993305676) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 140753059438696) (lf 16577880247) (lf 16577880247))) (node (node (lf 1810593) (lf 927853686511222860) (lf 936849882931986480) (lf 1810593)) (node (lf 106115624272032) (lf 6863008542915004121128) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925315) (lf 122606686879756) (lf 1925315) (lf 1925315)) (node (lf 1157563659344150720) (lf 8707691939896383438856) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 57727649128487) (lf 131952939237488) (lf 1044942872669356092) (lf 57727649128487)) (node (lf 13758980235) (lf 15033794656) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 1004407181514620964) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227955) (lf 104457765879820) (lf 3227955) (lf 3227955))) (node (node (lf 1369155863667154984) (lf 131952938975256) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132506252353737) (lf 9150593969139103825978) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 17181597744) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 140748495519780) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 872488965) (lf 3277173) (lf 1044932980823097394) (lf 872488965)) (node (lf 16443187365) (lf 1116994970222805016) (lf 16443187365) (lf 16443187365)) (node (lf 679959) (lf 927847081992372288) (lf 679959) (lf 679959)) (node (lf 132507192107217) (lf 1044951124375568440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892722831) (lf 13087604776) (lf 8560172045895129923620) (lf 13892722831)) (node (lf 105015911276715) (lf 8264979101420431556638) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 16107044948) (lf 15101305037) (lf 15101305037)) (node (lf 141303956185273) (lf 7674485120582419595272) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100813457) (lf 15033983072) (lf 140751447654448) (lf 15100813457)) (node (lf 125358017388738) (lf 9150449844055423057960) (lf 125358017388738) (lf 125358017388738)) (node (lf 15638241445) (lf 134155384815628) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 8560226073697495678984) (lf 3178765) (lf 3178765))) (node (node (lf 101716168319113) (lf 1008916277358231624) (lf 1153035866567475262) (lf 101716168319113)) (node (lf 8707854109071898132676) (lf 9298023804341949300790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1062972118746890278) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 882793497424855054) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 129753110380604) (lf 11208417415)) (node (lf 105015777091751) (lf 1135017065582231576) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 136352327729216) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 127558314950716) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 12215148598) (lf 8560118003799113007142) (lf 1237015)) (node (lf 35738356244511) (lf 9298059819944828796958) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 1004380791356112904) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980598971) (lf 8560027915313891016712) (lf 16980598971) (lf 16980598971))) (node (node (lf 1315106069256880132) (lf 1179672) (lf 1071957873766400056) (lf 1315106069256880132)) (node (lf 57729796874249) (lf 1116985074618368040) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 936826794194632718) (lf 16577847527) (lf 16577847527)) (node (lf 3473695) (lf 101165807632396) (lf 3473695) (lf 3473695))) (node (node (lf 15772000427) (lf 15033565280) (lf 8781695128555888640080) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 8855446061760190873654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 1044951123436044330) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391821) (lf 1044913185855242254) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109960827576454) (lf 1597584) (lf 1098992669026058320) (lf 109960827576454)) (node (lf 66524279136281) (lf 1080987063388209176) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 9150666034429723279432) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028069) (lf 1044951125180874820) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1261056277933662216) (lf 12886237248) (lf 1153022671085568042) (lf 1261056277933662216)) (node (lf 35738356260913) (lf 9298167906335885885470) (lf 35738356260913) (lf 35738356260913)) (node (lf 942187) (lf 122604673794056) (lf 942187) (lf 942187)) (node (lf 141304224751857) (lf 855758700152225800) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12282290311) (lf 927833891879370792) (lf 1153035866164822072) (lf 12282290311)) (node (lf 128107668906121) (lf 1008916279237279816) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 129757338665068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195179) (lf 127550328537100) (lf 3195179) (lf 3195179))) (node (node (lf 16040419471) (lf 864783491727163416) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 9150485882748046737466) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855504637150434525356) (lf 122608297689136) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3440987) (lf 1153049057485979662) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1207006482449645572) (lf 878301993499017246) (lf 828752495148138532) (lf 1207006482449645572)) (node (lf 1116998273120780456) (lf 9297915704756752678942) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056415) (lf 9298276018015710412876) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 140753864646772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960982613777399830) (lf 1080976073842098252) (lf 114354578489392) (lf 10551960982613777399830)) (node (lf 1597507) (lf 819747496795750440) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 14965669900) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 855758700152324104) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061861) (lf 1135007171320184886) (lf 1044949469739221052) (lf 31339370061861)) (node (lf 1679437) (lf 16912842876) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 1071979317867429924) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506487) (lf 129749620326412) (lf 3506487) (lf 3506487))) (node (node (lf 1466419) (lf 864791188308672536) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 131953878499386) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1080995317913796814) (lf 122607492366386) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3178861) (lf 936839992696242214) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 101165807632432) (lf 90117)) (node (lf 12550856883) (lf 1080963973643681816) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 7600959383852160712768) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 1071972721737187378) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43432789794827) (lf 10940039198) (lf 1071946878650023972) (lf 43432789794827)) (node (lf 67624193466427) (lf 7379517371482252951582) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056395) (lf 9150593980134220103758) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466033208) (lf 828737101985054728) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191075032088930599054) (lf 13826023502) (lf 882809985133166640) (lf 8191075032088930599054)) (node (lf 1613893) (lf 7084387486198430908456) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 14965768204) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 1071931485487333384) (lf 3285391) (lf 3285391))) (node (node (lf 57727112224777) (lf 1116994971833925690) (lf 1071984262045827132) (lf 57727112224777)) (node (lf 59928820162629) (lf 8264979114614571089974) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 122606686961702) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 936856480001851404) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 855785095008075832) (lf 4630814725)) (node (lf 34638441930803) (lf 1008911876090232856) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 1008911876090396736) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 1071979319209607224) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892837519) (lf 1597612) (lf 9002947946860493013028) (lf 13892837519)) (node (lf 1126004372998078634) (lf 7527136360068471586846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2072797) (lf 131956428636256) (lf 2072797) (lf 2072797)) (node (lf 9445854497302812229816) (lf 828750301493657608) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 16644595832) (lf 140753326932016) (lf 319523)) (node (lf 13893165191) (lf 9150485872852442087464) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1004393985898496014) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 1153049057083326472) (lf 3162383) (lf 3162383))) (node (node (lf 1044936279962468516) (lf 1008918476381487180) (lf 1153055657777070142) (lf 1044936279962468516)) (node (lf 1062970472298815684) (lf 9298059833138968330294) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15772246187) (lf 122606955397162) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 6125057700878335901710) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 92369916657704) (lf 1044939577892864062) (lf 40134926082057)) (node (lf 9076653869361651925158) (lf 1117004865827602456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 9150503904843137646664) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 130856044576828) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691241495) (lf 1008913531397734458) (lf 1071947978161750054) (lf 3691241495)) (node (lf 106115691405471) (lf 9298077834343338311710) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 950352988990685192) (lf 123709622460577) (lf 123709622460577)) (node (lf 68727329366077) (lf 747672308961034248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284316102818) (lf 918821195066474526) (lf 8707718987882426777656) (lf 1026915284316102818)) (node (lf 99135754527527676485861384) (lf 131952670539816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 122606553661476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 747687700647411724) (lf 3227941) (lf 3227941))) (node (node (lf 130303739125925) (lf 756691601501437976) (lf 1153052360450097232) (lf 130303739125925)) (node (lf 53331750412361) (lf 131953610063926) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 1071979318270083114) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375445) (lf 1062927584633257998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006739467) (lf 10939432984) (lf 1071986464424575084) (lf 1006739467)) (node (lf 11511308769138242404392) (lf 1135039055815114776) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761883) (lf 8855365009061525962828) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 140752455336016) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 109964249694280) (lf 8560172049193664806954) (lf 1302683)) (node (lf 1441187619047702576) (lf 9298275992726942973982) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 1044957718224109576) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 140746615554056) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1384489) (lf 11275468840) (lf 1153055657374416952) (lf 1384489)) (node (lf 8560262142083443769480) (lf 13691617356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 950352990869733412) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178801) (lf 855785088431357964) (lf 3178801) (lf 3178801))) (node (node (lf 104465014505614) (lf 1080956277062172696) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178595473) (lf 8855364999165921312826) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856929871) (lf 127558314950704) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473761) (lf 828752502127525924) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 114359947362352) (lf 155659)) (node (lf 1089973376620322978) (lf 864793387331960856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 109964048269376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 122607895019576) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87420906365067) (lf 878307491728326696) (lf 1153022670682914852) (lf 87420906365067)) (node (lf 33539064422427) (lf 8855256897381701435422) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 138552290541646) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 1071931485486940168) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8191210140077751713934) (lf 136352529055828) (lf 1044942872669356080) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 9297996775047603634216) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 122608700391436) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 7674701293364533772296) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999369) (lf 918839886764146752) (lf 140753326932028) (lf 57728185999369)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795)) (node (lf 3244349) (lf 1071971067906097164) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 1062950677867495480) (lf 4764803079)) (node (lf 65425170178103) (lf 12885426200) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777815) (lf 8855446067257749012544) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587536) (lf 140752455139384) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817679) (lf 864791194952532022) (lf 828753594659766310) (lf 114909770817679)) (node (lf 68723839311931) (lf 9150449838557864919070) (lf 68723839311931) (lf 68723839311931)) (node (lf 778271) (lf 136355548954736) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 140748226887688) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 109960827043864) (lf 1071954575231516722) (lf 1368227)) (node (lf 40136939708425) (lf 9150503887250951602216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1004400582968360974) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 747675606019325964) (lf 3424537) (lf 3424537))) (node (node (lf 1400875) (lf 13691387980) (lf 8781695121958818873412) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9298077847537477845046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 1004403883382341674) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 747675607495917582) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083657170950) (lf 112163273441356) (lf 140750240350270) (lf 9740205152083657170950)) (node (lf 9076653868811560468630) (lf 1135020364117164056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 9150512912042392404040) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 17181597756) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 100066162565254) (lf 900827140743299136) (lf 1153035864956862502) (lf 100066162565254)) (node (lf 12819325111) (lf 8855364983772758523934) (lf 12819325111) (lf 12819325111)) (node (lf 9445746397716005191840) (lf 950357387037261832) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224768237) (lf 6789167505832317108232) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10847144904496058220550) (lf 1134993977180651550) (lf 8560172056890246201400) (lf 10847144904496058220550)) (node (lf 128107132035269) (lf 1116992774689718326) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 14966587440) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 1071946878649925644) (lf 3162407) (lf 3162407))) (node (node (lf 129753983303844) (lf 86867055984664) (lf 1153052362060709992) (lf 129753983303844)) (node (lf 62127843418185) (lf 7600923351756606799930) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 140752455024682) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490133) (lf 7674728318260832927758) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2885804043) (lf 131954482479128) (lf 747687701318516772) (lf 2885804043)) (node (lf 16711622839) (lf 16912449560) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608356753915930) (lf 13690896460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130803) (lf 1099005866588143720) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550660251) (lf 1135017070347386952) (lf 97860561813552) (lf 12550660251)) (node (lf 141300197744825) (lf 1080958479844114472) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 122605076070412) (lf 1892547) (lf 1892547)) (node (lf 141303419248833) (lf 7231952413996934955016) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727112241189) (lf 112161729937484) (lf 1062953972912341052) (lf 57727112241189)) (node (lf 7181279307) (lf 1409108) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 1004400584444756004) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309873) (lf 1062950674377408524) (lf 3309873) (lf 3309873))) (node (node (lf 130854635749518) (lf 100067101294616) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353741) (lf 1116994970223018042) (lf 132506252353741) (lf 132506252353741)) (node (lf 1648379043718709326) (lf 130856849883184) (lf 1648379043718709326) (lf 1648379043718709326)) (node (lf 3162467) (lf 936838893184614436) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 17181179952) (lf 1597575)) (node (lf 16443138213) (lf 102260219002904) (lf 16443138213) (lf 16443138213)) (node (lf 778329) (lf 9150503900445091135552) (lf 778329) (lf 778329)) (node (lf 13577312604388730732592) (lf 950373882933149752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731956871) (lf 1116999921246863400) (lf 8560145024297365651492) (lf 9731956871)) (node (lf 94905178124558541550665754) (lf 7084387480700872769566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 15033172052) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283577) (lf 639585917098639368) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 106113677910161) (lf 1117015865977405536) (lf 1044949469739221040) (lf 106113677910161)) (node (lf 112163609419970) (lf 7600923341861002149928) (lf 112163609419970) (lf 112163609419970)) (node (lf 15906709733) (lf 129757338238988) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 7674728314962298044424) (lf 3227913) (lf 3227913))) (node (node (lf 101716168335497) (lf 12886081600) (lf 8560172060188781084734) (lf 101716168335497)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 7181262891) (lf 1044951123167608870) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 140753461166092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 107762877497404) (lf 11208302727)) (node (lf 93696104730989123407757334) (lf 1008916274136809496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 9150666030031676768320) (lf 1827015) (lf 1827015)) (node (lf 7986913395) (lf 122608700391484) (lf 7986913395) (lf 7986913395))) (node (node (lf 114359947894926) (lf 1008906383028650038) (lf 140748628820006) (lf 114359947894926)) (node (lf 173731159212093) (lf 900806792530427934) (lf 173731159212093) (lf 173731159212093)) (node (lf 1843297) (lf 17181696083) (lf 1843297) (lf 1843297)) (node (lf 8255266875) (lf 738665109706276872) (lf 8255266875) (lf 8255266875))) (node (node (lf 1315073083908046852) (lf 131951059927064) (lf 882806686598266936) (lf 1315073083908046852)) (node (lf 44535120437257) (lf 8855364989270316662824) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 122605076447246) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 1071934784021839884) (lf 3359007) (lf 3359007))) (node (node (lf 10994736881380117200906) (lf 1080987065535823968) (lf 1153052359644790852) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 1080963973643927606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590604) (lf 1004407181917274154) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490121) (lf 828740400520232974) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261111943) (lf 136352529252472) (lf 140750643003460) (lf 110512261111943)) (node (lf 66524816023607) (lf 136347495596056) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 13422461000) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 1099000917376532542) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1261056277933662230) (lf 1008911880586788928) (lf 936842186350526506) (lf 1261056277933662230)) (node (lf 864796144299327646) (lf 1134993975838146590) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 876645) (lf 828737104602660872) (lf 876645) (lf 876645)) (node (lf 1153060609606910172) (lf 8560054936911655288840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15503532199) (lf 864783497096069160) (lf 8560226100085774745656) (lf 15503532199)) (node (lf 128107668971721) (lf 12886310976) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 14966587452) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 93462515236876) (lf 3309863) (lf 3309863))) (node (node (lf 16040419495) (lf 10603446296) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 9298023806540972556346) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 122607894986800) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473751) (lf 9002947934765865107470) (lf 3473751) (lf 3473751)))) (node (node (node (lf 909820593553129611) (lf 548888) (lf 7674593222366639472676) (lf 909820593553129611)) (node (lf 12953526441) (lf 7600815249972386922526) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 9150666036628746534988) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 140753327775852) (lf 16577781943) (lf 16577781943))) (node (node (lf 14765260954) (lf 112161125466188) (lf 1044936275599491120) (lf 14765260954)) (node (lf 140750441922744) (lf 7084369471799921393704) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 116009885581324) (lf 1925283) (lf 1925283)) (node (lf 1157563658807279808) (lf 8781478916191355863048) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 31338833174537) (lf 1409168) (lf 1062957271447273532) (lf 31338833174537)) (node (lf 15772278987) (lf 1117024660526923888) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 1004410480049553444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277107) (lf 107756703416332) (lf 3277107) (lf 3277107))) (node (node (lf 167133284016168) (lf 136350985551896) (lf 167133284016168) (lf 167133284016168)) (node (lf 123709085524113) (lf 9298167921729048674362) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 17181696048) (lf 16175194319) (lf 16175194319)) (node (lf 3228009) (lf 828753601639153702) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 2483101701) (lf 3342709) (lf 1062947379332612146) (lf 2483101701)) (node (lf 2007225) (lf 1135009369000722456) (lf 2007225) (lf 2007225)) (node (lf 974919) (lf 8265069192104676802624) (lf 974919) (lf 974919)) (node (lf 141303419363561) (lf 1044957721445335096) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480971) (lf 107214598930486) (lf 8781532974780047196196) (lf 10671480971)) (node (lf 105015911211163) (lf 9150422816960100646942) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980386013) (lf 1135043453861691476) (lf 16980386013) (lf 16980386013)) (node (lf 141303956054201) (lf 8781289765007005958152) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 1062977062656868400) (lf 15101075617)) (node (lf 5302198343) (lf 9298023796645367906344) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 17181597708) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 8707800026287440527368) (lf 3195149) (lf 3195149))) (node (node (lf 128105521160357) (lf 1080973871396290632) (lf 8707908142365311565886) (lf 128105521160357)) (node (lf 990906280989769924) (lf 105565330604086) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726059) (lf 1098994318696153126) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1062937482520002574) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 134151156957244) (lf 13356032135)) (node (lf 101717107859607) (lf 13422362648) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 138551351017536) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 129749620514876) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 13087719478) (lf 1153022670817132582) (lf 2080579607)) (node (lf 35738356211743) (lf 109961766567966) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 122606285029384) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16846315707) (lf 8781388844198808289288) (lf 16846315707) (lf 16846315707))) (node (node (lf 11611218085) (lf 756691608480841758) (lf 140749836877880) (lf 11611218085)) (node (lf 57730333745161) (lf 11274977320) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 1044957718626762766) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 104464342564876) (lf 3490079) (lf 3490079))) (node (node (lf 102815948431499) (lf 1117024658647875696) (lf 9003056057440805912656) (lf 102815948431499)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 1044957720505810986) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440973) (lf 828740400788733966) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900812294115631238) (lf 100066497314840) (lf 140751448309840) (lf 900812294115631238)) (node (lf 35737953443865) (lf 1117015860944044056) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885001) (lf 131954818023496) (lf 16711885001) (lf 16711885001)) (node (lf 16980582645) (lf 1062965523690389572) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 12885450816) (lf 936842186350624810) (lf 1269787)) (node (lf 35738356228145) (lf 123155906297886) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 1004407179635572744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751841) (lf 882780298319101960) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503646887) (lf 1008898685172187176) (lf 8781695115361749106744) (lf 15503646887)) (node (lf 8560262142083443769540) (lf 13423181896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 130856850292846) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 129749620228108) (lf 3244331) (lf 3244331))) (node (node (lf 12819161231) (lf 900812289282998296) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 109963645616186) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368015970476) (lf 116011630624816) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3318163) (lf 1153051256509267982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 147339658502154) (lf 918823944785068062) (lf 90163980402724) (lf 147339658502154)) (node (lf 1531963) (lf 92369580261406) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 136353133035596) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 140753864745076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399822) (lf 1117004870861127756) (lf 127550328635440) (lf 10551960982613777399822)) (node (lf 565315) (lf 8264961092519480180776) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 122607492284428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 882780298319200264) (lf 3187075) (lf 3187075))) (node (node (lf 26940786647049) (lf 12214992950) (lf 1062963868517138492) (lf 26940786647049)) (node (lf 59928820162635) (lf 7084387493895012302902) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063176) (lf 140752454975524) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178809) (lf 130849266171916) (lf 3178809) (lf 3178809))) (node (node (lf 11289668611578869858322) (lf 900819985864507416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8265082710607389065360) (lf 9298276008120105762874) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 1004407182454145074) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 1062940782262845478) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 10737909808) (lf 155653)) (node (lf 16308953267) (lf 1116992771199516696) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 900825484228100160) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1098994319501459506) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43432789794823) (lf 13087522846) (lf 140748494602276) (lf 43432789794823)) (node (lf 33539064487979) (lf 7527091324072197799966) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 9298167932724164952142) (lf 1663131) (lf 1663131)) (node (lf 113643491687329514818043960) (lf 74770817318920) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843104918) (lf 123156241842260) (lf 1044939574134423600) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 837761895305265192) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 116011227922444) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1098953083654209544) (lf 3293443) (lf 3293443))) (node (node (lf 31339370061833) (lf 1135009370343440442) (lf 140753058463804) (lf 31339370061833)) (node (lf 44535388872717) (lf 9150422830154240180278) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 950357389050527782) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506491) (lf 1071964470836232204) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3449251) (lf 882806692772347960) (lf 1105927)) (node (lf 31339772796967) (lf 1080969471201902616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 1116998268757901376) (lf 1827033) (lf 1827033)) (node (lf 141303419347153) (lf 1098994319904112696) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7600770206283894702214) (lf 837769590141796387) (lf 1153035864822644772) (lf 7600770206283894702214)) (node (lf 1126004372998078618) (lf 7600923336363444011038) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 87970057519112) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 16912769148) (lf 140753461166128) (lf 352291)) (node (lf 15503777927) (lf 109962437656616) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 116008006582286) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 1153051256106614792) (lf 3293455) (lf 3293455))) (node (node (lf 1044928033423917192) (lf 1080976070419546188) (lf 8560226106682844512324) (lf 1044928033423917192)) (node (lf 1695823) (lf 109963377180726) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 950357389318963242) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 7231862345302922264590) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061028098481635332) (lf 107213659177000) (lf 1062953976402378814) (lf 9740061028098481635332)) (node (lf 9076653869361651925142) (lf 1135019264605519896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 9298077857433082495048) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 130856849883196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 1080971125435793466) (lf 140748628918310) (lf 10671546503)) (node (lf 12953575607) (lf 112160789856286) (lf 12953575607) (lf 12953575607)) (node (lf 141302345375905) (lf 1004396184519131144) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050675347548) (lf 7674593206973476683784) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 1008893187614048286) (lf 8781505964177399201848) (lf 1368103)) (node (lf 128107132035271) (lf 136350717116456) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 122606687879206) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 882795691481792524) (lf 3260709) (lf 3260709))) (node (node (lf 11611226276) (lf 819741997224149016) (lf 1153055658985029712) (lf 11611226276)) (node (lf 62127843434569) (lf 9298276005921082507318) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 1098994318964588586) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391829) (lf 140747018305550) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1812045835) (lf 13086916632) (lf 1099008062188847212) (lf 1812045835)) (node (lf 11511308765289750265880) (lf 16107044888) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 680011) (lf 9150512914241415659596) (lf 680011) (lf 680011)) (node (lf 8121147507) (lf 1062977069569114216) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269899) (lf 1008916280780783688) (lf 1153029268155433002) (lf 1269899)) (node (lf 1441187619047669808) (lf 136350046027806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 1071972718918615048) (lf 1876131) (lf 1876131)) (node (lf 141303956250849) (lf 7674647250169005228040) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 26940786663461) (lf 100067102031926) (lf 882809985133166652) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 1008919577772163150) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 1004396186398179364) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211569) (lf 882806686598234124) (lf 3211569) (lf 3211569))) (node (node (lf 130854635782310) (lf 1116985074618007576) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085556937) (lf 113262180548666) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897103) (lf 129756532932656) (lf 62129856897103) (lf 62129856897103)) (node (lf 3490145) (lf 90170691387428) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 127554087092272) (lf 77978150488493595035746308)) (node (lf 12416606373) (lf 900822184887795736) (lf 12416606373) (lf 12416606373)) (node (lf 12544200349672429731908) (lf 918839882737614912) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 62129722499121) (lf 1004407182856798264) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956875) (lf 107213658685480) (lf 1044925280483246116) (lf 9731956875)) (node (lf 67624059232299) (lf 9150404802561591132190) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 1080987063388209236) (lf 6510321749) (lf 6510321749)) (node (lf 141303956299961) (lf 140746615259144) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805829777) (lf 138551552344148) (lf 1062957271447273520) (lf 10805829777)) (node (lf 97926681079912863791333380) (lf 102265856147496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 116012436029452) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 8560145008904202862600) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 1080969473349779520) (lf 140753461166140) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 116009617293350) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 140751447654412) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 1098979474886524984) (lf 2617368583)) (node (lf 65424767508519) (lf 918844280247222296) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728711) (lf 9150593972437638709312) (lf 1728711) (lf 1728711)) (node (lf 1153054011731837136) (lf 116011227922492) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817673) (lf 900819991971561526) (lf 91263492030502) (lf 114909770817673)) (node (lf 173727132655674) (lf 9298023791147809767454) (lf 173727132655674) (lf 173727132655674)) (node (lf 1843423) (lf 138554572243056) (lf 1843423) (lf 1843423)) (node (lf 8389615731) (lf 6125057697579801018376) (lf 8389615731) (lf 8389615731))) (node (node (lf 1400995) (lf 112159850332184) (lf 140749434224690) (lf 1400995)) (node (lf 57729796874311) (lf 9298077839840896450600) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 950360685974847502) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 78068546912268) (lf 3473689) (lf 3473689))) (node (node (lf 1342104577679573002) (lf 1080977169931173966) (lf 9003056050843736145988) (lf 1342104577679573002)) (node (lf 100949364644900102929465358) (lf 112162400469046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 116009885728810) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408201) (lf 7231871352502177021966) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205152083657170948) (lf 123158389719136) (lf 936856485370658884) (lf 9740205152083657170948)) (node (lf 1515577) (lf 13825064984) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 113263120072776) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 17180647484) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 48932092846089) (lf 918841539252813888) (lf 1153049059096592422) (lf 48932092846089)) (node (lf 105015911309471) (lf 113260301500446) (lf 105015911309471) (lf 105015911309471)) (node (lf 9445746397716005126304) (lf 1004400582565707784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224719085) (lf 765686707470549000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811120682653817520134) (lf 10604380190) (lf 8707746009480191049784) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 12215222326) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 116010826072120) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 91263491948556) (lf 3211559) (lf 3211559))) (node (node (lf 15839109284) (lf 1008893184392282136) (lf 1153055660595642472) (lf 15839109284)) (node (lf 62128917192781) (lf 864793388674187322) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 116010422517808) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539285) (lf 8781532962685419290638) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10403045515) (lf 138551552344088) (lf 6789149506826970382372) (lf 10403045515)) (node (lf 106115288719529) (lf 6862945487022662680606) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 9150593979034708475980) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 1099005867393450088) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 13423108168) (lf 101159096746032) (lf 12550627467)) (node (lf 141300197744801) (lf 1135001675372658728) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892515) (lf 14966587404) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281824) (lf 7674674271766769500168) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 31339370061863) (lf 113261241565262) (lf 140750239547452) (lf 31339370061863)) (node (lf 13893214411) (lf 1080987067414872160) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 1004403882979688484) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162419) (lf 1071957873766367244) (lf 3162419) (lf 3162419))) (node (node (lf 62126769446953) (lf 112161729380376) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556881) (lf 1135009369000935482) (lf 123709085556881) (lf 123709085556881)) (node (lf 1648379043718676558) (lf 134154579509296) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 3228003) (lf 1062939682751217700) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597579) (lf 3195253) (lf 855781796473192498) (lf 1597579)) (node (lf 2007219) (lf 1008908577555300376) (lf 2007219) (lf 2007219)) (node (lf 974937) (lf 9298077853035035983936) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 1004417078461595704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113809185431687) (lf 1134999476013858856) (lf 1153025969217847332) (lf 113809185431687)) (node (lf 94905178124558541550600218) (lf 7527109338470707314718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 1117024657037197396) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 6789041405042750504968) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123705863954577) (lf 1135030264486920288) (lf 1062963868517138480) (lf 123705863954577)) (node (lf 1026932878649893058) (lf 864783493069537320) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 130856849883148) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 8560172030501967134728) (lf 3293449) (lf 3293449))) (node (node (lf 128105521160359) (lf 918844284810657864) (lf 1153029269497610302) (lf 128105521160359)) (node (lf 130306155323589) (lf 8855301946572114755638) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1044957720237375526) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 738678309348737038) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 114359947362364) (lf 13355786375)) (node (lf 105015777091763) (lf 1080973869248479256) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 131954281152576) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 122609505796156) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 1008913531129298998) (lf 828753594928267302) (lf 936836693155233928)) (node (lf 1564735) (lf 8855337962174994251806) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 116007603634184) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 7231862342004387381256) (lf 16980599027) (lf 16980599027))) (node (node (lf 1315106069458231330) (lf 136349106503704) (lf 1044936275599523896) (lf 1315106069458231330)) (node (lf 57730333745221) (lf 1008898681950863400) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1004407180038225934) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 90170691190796) (lf 3408159) (lf 3408159))) (node (node (lf 12550774955) (lf 1117015862554853472) (lf 1153055658179723332) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1135007169977679926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358860) (lf 950367284923760682) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3539273) (lf 882783596853985294) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261177481) (lf 138551552508028) (lf 1044949473497514064) (lf 110512261177481)) (node (lf 31339772715033) (lf 138546787287064) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 9150593976835685220424) (lf 8120901657) (lf 8120901657)) (node (lf 16712114419) (lf 140752455188542) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573028832560988168) (lf 1008913531800387648) (lf 140748897255466) (lf 10330573028832560988168)) (node (lf 1581121) (lf 10603888670) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1004403881100640264) (lf 876647) (lf 876647)) (node (lf 1139548161054703836) (lf 828737101985349640) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 100616656707719) (lf 900812294115098664) (lf 8707800052675719594040) (lf 100616656707719)) (node (lf 119311039013001) (lf 918844286689706056) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820872) (lf 122608298491966) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 107756703318028) (lf 3326247) (lf 3326247))) (node (node (lf 12819193999) (lf 819747494782369816) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 105565599039546) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 14160461872) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359067) (lf 1153035863346249742) (lf 3359067) (lf 3359067)))) (node (node (node (lf 147335430619140) (lf 1597464) (lf 8560036937906308562980) (lf 147335430619140)) (node (lf 16711688377) (lf 756691604454309918) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 9298239989218691383372) (lf 1810587) (lf 1810587)) (node (lf 1117028513516142774) (lf 140753327874156) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1302559) (lf 112163272949836) (lf 1071957873766367280) (lf 1302559)) (node (lf 140750441922720) (lf 7379517376979811090472) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 122606955347980) (lf 1990851) (lf 1990851)) (node (lf 1157561459784024256) (lf 9002839845076273135624) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 57728185999399) (lf 837769595913191478) (lf 1071964470836232252) (lf 57728185999399)) (node (lf 13893197963) (lf 16107536496) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 1004417077119418404) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 114354578489356) (lf 3359031) (lf 3359031))) (node (node (lf 167133284139057) (lf 1409048) (lf 167133284139057) (lf 167133284139057)) (node (lf 132505178546321) (lf 123157785346106) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040943823) (lf 950360688390766642) (lf 16040943823) (lf 16040943823)) (node (lf 3309929) (lf 91270203015206) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 1098976176351641650) (lf 4630585349)) (node (lf 2007205) (lf 12482723864) (lf 2007205) (lf 2007205)) (node (lf 581655) (lf 8855365002464456196160) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 1062965522885083192) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892706443) (lf 112163273670732) (lf 8560226089090658467876) (lf 13892706443)) (node (lf 138001528610987) (lf 9297996769550045495326) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 16643981396) (lf 1843421) (lf 1843421)) (node (lf 136904835801273) (lf 9002650693891923230728) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123708011454609) (lf 1135039060579942512) (lf 1071984262045827120) (lf 123708011454609)) (node (lf 13893181639) (lf 105564391079976) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 17181696012) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 8781587002582412951560) (lf 3244301) (lf 3244301))) (node (node (lf 128104447385737) (lf 1117002668415320136) (lf 9003056047545201262654) (lf 128104447385737)) (node (lf 1062963875027697860) (lf 7527172402059630149686) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846282987) (lf 1099000915765919782) (lf 16846282987) (lf 16846282987)) (node (lf 3522881) (lf 1071944681774759950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 136352529055779) (lf 17181179964) (lf 7305658333200028598407)) (node (lf 135802102669479) (lf 112155823800344) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 7600977402648716738632) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 129756532932668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 864793387533336634) (lf 936839987327369254) (lf 3691192343)) (node (lf 34638576148511) (lf 8265060166213724373022) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 1004392885984198664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16846250171) (lf 1153011673687425032) (lf 16846250171) (lf 16846250171))) (node (node (lf 125905692598437) (lf 94568604368926) (lf 7231979461982978293816) (lf 125905692598437)) (node (lf 99135754527527676485877828) (lf 9150593959243499175976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1071979316391034894) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 114359947362316) (lf 3522847) (lf 3522847))) (node (node (lf 12550758539) (lf 16107307120) (lf 1153049061915164752) (lf 12550758539)) (node (lf 44535523156041) (lf 9298167919530025418806) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 1062965521945559082) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 7010591488410552565774) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109962438189190) (lf 102265520603160) (lf 1062977066146562152) (lf 109962438189190)) (node (lf 66524816023593) (lf 1135030259721961496) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354476007624) (lf 9298276015816687157320) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712114405) (lf 1098994320709419076) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595987) (lf 13087801408) (lf 1062942977796046890) (lf 2080595987)) (node (lf 35738222010417) (lf 9150666011339979096094) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 950367282642059272) (lf 1892581) (lf 1892581)) (node (lf 141304224751809) (lf 936823494652854280) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503515783) (lf 1080956279210246184) (lf 1153049060304551992) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 927853684967718988) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205353373736) (lf 17181179987) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260715) (lf 130849266073612) (lf 3260715) (lf 3260715))) (node (node (lf 16040583335) (lf 918826688060915736) (lf 16040583335) (lf 16040583335)) (node (lf 114912858284177) (lf 8265060181606887161914) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298226494919463764140) (lf 122608700391472) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375457) (lf 1153052356020912142) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1207006482449645572) (lf 107212987596830) (lf 882795691481890852) (lf 1207006482449645572)) (node (lf 34638710399027) (lf 11544018974) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 138552156323916) (lf 1728715) (lf 1728715)) (node (lf 66528305946681) (lf 639585914816921608) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10551960982613777367054) (lf 13691543628) (lf 129749620326448) (lf 10551960982613777367054)) (node (lf 1614019) (lf 9150404808059149271080) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 116010825220108) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 936823494652952584) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128485) (lf 900822189719748666) (lf 1071971067906097212) (lf 57727649128485)) (node (lf 59928551710789) (lf 7379535399074901999670) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 950352991003951142) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277113) (lf 17180360716) (lf 3277113) (lf 3277113))) (node (node (lf 11289920815357227327522) (lf 918834384642424856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8855446076609906966672) (lf 136351925076026) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946281) (lf 1044951123972915250) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 140748629737510) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 104464342564912) (lf 90119)) (node (lf 16308986035) (lf 1135007169977434136) (lf 16308986035) (lf 16308986035)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 140752455090226) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1215988393071165446) (lf 819747502097350696) (lf 828752495416639524) (lf 1215988393071165446)) (node (lf 33539064487963) (lf 819741999237611550) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056347) (lf 123159127523406) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 882780298318807048) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140627843104910) (lf 123158389325908) (lf 140750239547440) (lf 8191210140627843104910)) (node (lf 42336097181701) (lf 8264979106917989695528) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 122608297689100) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 140746615652360) (lf 3350935) (lf 3350935))) (node (node (lf 57728186064937) (lf 12483428410) (lf 1071986461069115452) (lf 57728186064937)) (node (lf 59928820162573) (lf 9297996782744185028662) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 140750642249740) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 936849888300892216) (lf 1006706695)) (node (lf 34638441930791) (lf 1116998268757737496) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 1135012667535818816) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 1099000916973879352) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417992841) (lf 837769597188259894) (lf 1153049058962374692) (lf 88520417992841)) (node (lf 1126004372998013082) (lf 864777995511398430) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794719) (lf 136354475212896) (lf 794719) (lf 794719)) (node (lf 9445854497302006923448) (lf 855771899257929736) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 16913031292) (lf 1153022671622438962) (lf 417827)) (node (lf 1646665) (lf 8265060171711282511912) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 122605076348942) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 87970459795468) (lf 3375385) (lf 3375385))) (node (node (lf 1044936279962468488) (lf 1117004867438575692) (lf 8781587035567761784900) (lf 1044936279962468488)) (node (lf 61028331806735) (lf 7600977392753112088630) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1004400584847409194) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 7674584203072756809742) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205143286557491204) (lf 13087637648) (lf 1071961175657136190) (lf 9740205143286557491204)) (node (lf 9076626847213796245654) (lf 13690830872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 112163608428616) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 134155384815676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282224791) (lf 12483584058) (lf 8707718977986822127654) (lf 12282224791)) (node (lf 106115691372703) (lf 927828390294700062) (lf 106115691372703) (lf 106115691372703)) (node (lf 9445746397716005191888) (lf 116007603929096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050675216444) (lf 8560036922513145774088) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846928731713944436742) (lf 1080950781652107294) (lf 9002866893062316474424) (lf 10846928731713944436742)) (node (lf 114912455614601) (lf 138549740404776) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243913) (lf 116009886548010) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309861) (lf 936838887815544844) (lf 3309861) (lf 3309861))) (node (node (lf 129753983303844) (lf 864777994168942616) (lf 8781713156148537688168) (lf 129753983303844)) (node (lf 62128917192783) (lf 136351656640566) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 1099000916034355242) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424597) (lf 8560145012202737745934) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2885787659) (lf 123156241842200) (lf 140753327358060) (lf 2885787659)) (node (lf 12953526455) (lf 1135043453861691416) (lf 12953526455) (lf 12953526455)) (node (lf 1007691) (lf 9298086866831360507980) (lf 1007691) (lf 1007691)) (node (lf 8121147447) (lf 1062977070374420584) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 1080973874818842696) (lf 8560226092389193351210) (lf 1532059)) (node (lf 1441187618913452080) (lf 138549069316126) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 1098994316682887176) (lf 1925351) (lf 1925351)) (node (lf 141303956250817) (lf 828737102253850632) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 31338833174565) (lf 105564660170816) (lf 936853181466918972) (lf 31338833174565)) (node (lf 1663051) (lf 13825835086) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 116009482977316) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244337) (lf 936849882931986444) (lf 3244337) (lf 3244337))) (node (node (lf 130853293572238) (lf 1134999473395925016) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178579145) (lf 1008908577555513402) (lf 132505178579145) (lf 132505178579145)) (node (lf 1648379043718709350) (lf 129757338239024) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 3514795) (lf 855774099891798052) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 129753110380592) (lf 1138823)) (node (lf 1515699) (lf 918836583665713176) (lf 1515699) (lf 1515699)) (node (lf 12544308438262711230546) (lf 8265060184905422045248) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129454063665) (lf 950367285863284792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113809185431691) (lf 1008898686447255592) (lf 1062939679261163556) (lf 113809185431691)) (node (lf 34638576115755) (lf 9297978755151535980574) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 1117015860944044116) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456441) (lf 6051171642093026263048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12953329823) (lf 1597524) (lf 1071964470836232240) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 7379562412976084877352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 127557509644300) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 8781505937789120135176) (lf 3178761) (lf 3178761))) (node (node (lf 92919941079177) (lf 1116998270368809024) (lf 140753863868476) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 7600923349557583544374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 122606687060006) (lf 7449960491) (lf 7449960491)) (node (lf 3309885) (lf 140753058463756) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 140749837697080) (lf 9597689991)) (node (lf 34638307680295) (lf 927851479636181016) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 9298167925027583557696) (lf 2023635) (lf 2023635)) (node (lf 1153054011731804368) (lf 122608297689148) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 87970662170760) (lf 100066497560630) (lf 936839987327270950) (lf 87970662170760)) (node (lf 1423205656265465914) (lf 105563719991326) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827023) (lf 138555109113976) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 738665108900970504) (lf 8389615675) (lf 8389615675))) (node (node (lf 1466531) (lf 113259361976344) (lf 1153035865762168882) (lf 1466531)) (node (lf 57729259986953) (lf 112161460944936) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1004403881503293454) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 78069352218636) (lf 3490073) (lf 3490073))) (node (node (lf 1342130966965346338) (lf 13825605710) (lf 1153049061109858372) (lf 1342130966965346338)) (node (lf 131405666967695) (lf 927841584434233398) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144652) (lf 122606955495466) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424585) (lf 7674593210272011567118) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454791) (lf 131954482741360) (lf 1044942876427747396) (lf 92918464454791)) (node (lf 35737953558569) (lf 123151745450008) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 1008916274136907848) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798484) (lf 17181696060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1261038683667218440) (lf 105564055699520) (lf 1153051258119880742) (lf 1261038683667218440)) (node (lf 12819325087) (lf 1008893184392724510) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397715736690848) (lf 828737103797354504) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1153060609606975724) (lf 7231889363602151653384) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282306727) (lf 819747500822282280) (lf 8781532985775163473976) (lf 12282306727)) (node (lf 119310502109321) (lf 102266124795962) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 122607895838776) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 855775192826560524) (lf 3227943) (lf 3227943))) (node (node (lf 12819194023) (lf 1116979577059786776) (lf 1153052362329145452) (lf 12819194023)) (node (lf 62128917192777) (lf 8265006138411358617658) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 122607492284464) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359063) (lf 1153029266276384782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476787339) (lf 286744) (lf 747687702123823140) (lf 11476787339)) (node (lf 136902151184567) (lf 7084306415907579953182) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 9298167931624653324364) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 140753058463827) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319067) (lf 13423370312) (lf 855785088431358000) (lf 1319067)) (node (lf 141300197695649) (lf 11544100904) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990891) (lf 122606552645644) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281792) (lf 8560117987306438590472) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 26940786663433) (lf 123156846215264) (lf 936856480001851452) (lf 26940786663433)) (node (lf 15772262603) (lf 1135030262943416416) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 122606552842276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195187) (lf 140749836845068) (lf 3195187) (lf 3195187))) (node (node (lf 167130062790696) (lf 123156845821976) (lf 167130062790696) (lf 167130062790696)) (node (lf 132505178579089) (lf 12482936890) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194347) (lf 134155384815664) (lf 16175194347) (lf 16175194347)) (node (lf 3309923) (lf 1071946882005975076) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 106663500660870) (lf 3228021) (lf 936846589766008882) (lf 106663500660870)) (node (lf 1515685) (lf 1080966172666970136) (lf 1515685) (lf 1515685)) (node (lf 729111) (lf 112163071557696) (lf 729111) (lf 729111)) (node (lf 141303419363565) (lf 1044936275599712312) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671497359) (lf 1135014319756378152) (lf 7674728330355460833316) (lf 10671497359)) (node (lf 94905178124557991190806554) (lf 837756397747126302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 1135039055815114836) (lf 8389369933) (lf 8389369933)) (node (lf 141303956185305) (lf 7231763262812585050120) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12953329809) (lf 15033720928) (lf 1071971067906097200) (lf 12953329809)) (node (lf 125357748953282) (lf 8265006128515753967656) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638241477) (lf 134154579509260) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 1153029265873731592) (lf 3326217) (lf 3326217))) (node (node (lf 128104447402121) (lf 927851484065415240) (lf 8560226103384309628990) (lf 128104447402121)) (node (lf 130306960662733) (lf 9150449851752004452406) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 1062965521677123622) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 87970460073998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 127554087092284) (lf 11208351879)) (node (lf 101717107957927) (lf 1117002666804314136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 9298276011418640646208) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 127557509644348) (lf 16443662515) (lf 16443662515))) (node (node (lf 114359947894920) (lf 1135007172595253302) (lf 7010591501604692099110) (lf 114359947894920)) (node (lf 35738356244535) (lf 9150485867354883948574) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 122604673400840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599019) (lf 7674584199774221926408) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348921001831055364) (lf 138548129792024) (lf 1062950674377441336) (lf 10773348921001831055364)) (node (lf 57729259970569) (lf 1080956277062533160) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 936826793389326350) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 10737811468) (lf 3440927) (lf 3440927))) (node (node (lf 11611234443) (lf 1135030261064368224) (lf 8707908152260916215888) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 12214501430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 950373881993625642) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375437) (lf 936826793187737614) (lf 3375437) (lf 3375437)))) (node (node (node (lf 92368641532038) (lf 1335440) (lf 1071971071261786192) (lf 92368641532038)) (node (lf 66524279136297) (lf 688152) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 123158724870216) (lf 15101272265) (lf 15101272265)) (node (lf 16980549875) (lf 950373883738456132) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560988168) (lf 12885426211) (lf 828755793951522858) (lf 10330573028832560988168)) (node (lf 35738356260921) (lf 9150593953745941037086) (lf 35738356260921) (lf 35738356260921)) (node (lf 843843) (lf 116007604027400) (lf 843843) (lf 843843)) (node (lf 1153060609204256988) (lf 74770817613832) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 127005875314855) (lf 918826692624613416) (lf 8781587028970692018232) (lf 127005875314855)) (node (lf 128107132035209) (lf 927851485944463432) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 127558315409512) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 114354578391052) (lf 3162411) (lf 3162411))) (node (node (lf 16040583339) (lf 837761893560287256) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 8265042167208377647162) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167084) (lf 14965768240) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391835) (lf 8781695092272004923406) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1207006482449645572) (lf 819744752982736926) (lf 1153012775078117412) (lf 1207006482449645572)) (node (lf 16711622825) (lf 8264898036627138740254) (lf 16711622825) (lf 16711622825)) (node (lf 1827019) (lf 131955086458956) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 140753462091886) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 140749836845104) (lf 10551960965571011592206)) (node (lf 140750441873568) (lf 7527091329569755938856) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990819) (lf 14160363532) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 1153022668803866632) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 57727112241161) (lf 1116992772810670134) (lf 140750642249788) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 16644407416) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 1044957720103157796) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424567) (lf 127550328635404) (lf 3424567) (lf 3424567))) (node (node (lf 1369155863667154984) (lf 837769590141796376) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132506252353681) (lf 9298239979323086733370) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 1004403883919212594) (lf 16040911055) (lf 16040911055)) (node (lf 3342697) (lf 855775199403425830) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 2483134469) (lf 3375481) (lf 140749435043890) (lf 2483134469)) (node (lf 134152768077988) (lf 918839882200645656) (lf 134152768077988) (lf 134152768077988)) (node (lf 974871) (lf 9298086860234290741312) (lf 974871) (lf 974871)) (node (lf 141303419363537) (lf 1062972119954849848) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480967) (lf 136352529481848) (lf 8707800041680603316260) (lf 10671480967)) (node (lf 138001260109995) (lf 102265185058846) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353229) (lf 16912449620) (lf 16980353229) (lf 16980353229)) (node (lf 9445854497302812360920) (lf 1152999579059339272) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1008911880453079184) (lf 16107724912) (lf 140753058463792) (lf 1008911880453079184)) (node (lf 15503794375) (lf 7527172394363048755240) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 122606285078542) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 9002947931467330224136) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160329) (lf 13422952520) (lf 1153049060707205182) (lf 128105521160329)) (node (lf 1062970472298815690) (lf 7600959378354602573878) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943819) (lf 140752454991910) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1098966279539032078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 13087408152) (lf 882809991307231294) (lf 1122313)) (node (lf 105015642841255) (lf 1008918473160097816) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 8265060189303468556360) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 129749620613180) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 878307492936286266) (lf 1044926379994873894) (lf 2080563219)) (node (lf 106115691405495) (lf 8855355976573503766558) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709890896033) (lf 950350789967396872) (lf 123709890896033) (lf 123709890896033)) (node (lf 1135045111048913082) (lf 747672308155727880) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 15369314469) (lf 819742003264143390) (lf 7674701319752812838968) (lf 15369314469)) (node (lf 99135164195684672269221896) (lf 9298167911833444024360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1099000914155307022) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 130852622024716) (lf 3178789) (lf 3178789))) (node (node (lf 15772115115) (lf 16644178040) (lf 8781713142954398154832) (lf 15772115115)) (node (lf 53331750412365) (lf 123157516910646) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 1062972119015325738) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359055) (lf 1153022669206519822) (lf 3359055) (lf 3359055)))) (node (node (node (lf 109962438246537) (lf 107214866432024) (lf 1071984265401319528) (lf 109962438246537)) (node (lf 66524816023577) (lf 15033171992) (lf 66524816023577) (lf 66524816023577)) (node (lf 778333) (lf 136352864600136) (lf 778333) (lf 778333)) (node (lf 16980549861) (lf 140751649931332) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595979) (lf 918844288233209928) (lf 140748897353770) (lf 2080595979)) (node (lf 11806208975238779568176) (lf 9298239963929923944478) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 950373879711924232) (lf 1925349) (lf 1925349)) (node (lf 141304224686305) (lf 1044909887320358920) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 127005875298439) (lf 1116985076229275688) (lf 1153051259327840312) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 1008918478260535372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 17181696160) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 17180262412) (lf 3309867) (lf 3309867))) (node (node (lf 16040386703) (lf 92364614205464) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 9150503897146556252218) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007367613317292) (lf 116012436029488) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408225) (lf 747687708834709540) (lf 3408225) (lf 3408225)))) (node (node (node (lf 147339658502148) (lf 1080971123556745246) (lf 936838887815643172) (lf 147339658502148)) (node (lf 34638710399019) (lf 6863008537417445982238) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 1117005965339295822) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164312) (lf 738665108095467528) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86441664369572064459407374) (lf 13691805772) (lf 130849266171952) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 9297978760649094119464) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 122607894986764) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 1044909887320457224) (lf 3227907) (lf 3227907))) (node (node (lf 31338833158153) (lf 918836588229263418) (lf 140751447654460) (lf 31338833158153)) (node (lf 42336231399437) (lf 7527109351664846848054) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 1004396186532397094) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 1044939574134423564) (lf 3359035) (lf 3359035))) (node (node (lf 11289920813158002606098) (lf 100061195714584) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8855446076609906933904) (lf 138550948364346) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 1044957721042681906) (lf 62129856946257) (lf 62129856946257)) (node (lf 3260781) (lf 936842191719497770) (lf 3260781) (lf 3260781)))))))
set_option maxRecDepth 524288 in
private def p33581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b740a4818d1dda0b740c88f190bbe3b440928163035e1d5c37d87630f0e07c415785fb0c0a182c3608f1d1e3616542eb40ed81da005a0a4c701041a052237ec12504fe0b6491a41499dca3b142d981630bbe3b44092870103363c6429688170eb21bf43a68149045e3c2c4d68e990eae1bec3b18edd03c23c7430281f2902f3b142d9870103363c6429685df1da2058c40b82851df9205e09281af035a1364003800b0296489c10047fb824a1d2c3ab814b000e06c238dc82f0e351c062d9813b1dfa3b7477682dd0bbe3b44754870124763c8478582ed16a51c0676e82dd0bbe3b4409292368df31be400645df9dba085c77685df05ba3bf22efc5df1e16205c2ef8f0b24c2085c77685b302c63b740948701044a3b9414c82131dfa3c7c4b281c103ae161c2cd8f1b23aa141c36187fa92cb085c77681230b66058c76e806f1d3207bc92387a68e03177c78592610e0201bc0588967058a2592380c1230bbe3c2c10b8eed0b66058c76e81d703aa3a643d3874b0df61d8c3c381f10bf649948ea45df842e3bb42d9816324ce1bec3a585df19be3b122efc5df03a216cc0c88f1924c23b74058897103a6181478e45dfa4c2177c03780b112e5177e93386fb0e9649a42fd85b3027e498410b8eed02c63b7409481c104f6337c0f88ec50eca1d9c0c88151029e074c37e87011e3218ac3c487f324d6088c77282131dfa3c7c15785010bbd49ae44d8016a4d3085c77685b302c6166c2d08f1d0c5606447628123044e14bc0a452678ec6499a932c5b3027e4984094859b0382175c13d86c124c9499e2d9816303de3b72932c2af1df9498e091822503f9498609d85b28f4f337c0168f0b0f4e052a921c74b105a1d8c0f74f138a3e175a670c81d0f151e9e29787a699bf048c1138149028e14bc0168f1d03b23a62574c5290c0a155a2efc6c10bae3c842fd86170c423c7478c867b0bbd205e0e78ec4902b205441787f08fff491c0fb476d905a1db2398c0d70e1b1c3439847a783ae3c72381c483073d1b5e3b8881d0eb516ce2d982171dd91b3e36784730dad16ce77e821d1e3e3c842d9851f1dba0b740948cdf19c22ba40e18ed1024a08447728635050a490c3ab875b0df61c043b1877103fa08841128ec50e061e9c78c818703dd1e9e29b81610afa00e401d86970d1610fa3d2c7570df64962381c5fb0c4207c40c38f1886330bf418c45b38f4a0bf457481410b660de418c45b39dba3bf416e821d1e3e3c6c3618ae90282141c159878b0f1a1c0438188170ffe16cc2da84d924c11e9676e8efd043a3c7c78d86c315d205042838e891e260bec010838b04223b9431a87a5061a0c9c3d387030ffe16d42fd860b23aa3c6440cc5310afd1e9e78982fb1d12008478d838b043a3c7c2838edd1dfa0b743618ae90282084477286350f4a0c34193839d0f1a2064157864b04fa19dc33d8f0b1d523c64790858105da14dc588816d1d891e9610e8f1f1dfa3c6c36185071dba1e943d387010e061ff440c85b524c3192c2fd860b23aa19dc78c8aed8a6215f2575c80710311fee2d681f124ba1fea574cedd1dfa0b7410e8f1f0252050c28c851f1e323c6c30581870d862bac5748aed0dc218c292fc71b24bb20bc3b2525b8252050a92cc71900e9495e78e81e11d31200e3838802a4ab20b43a5525383be18aa928c5310d2215f2927c37900f9493630b8f208e9f1c043a7524b8b1a06ba924c5d50b2f165c2cc8488a48f1d2c416876282bf13ec00b815f09f6005c33980c9049149163b181f2a4873a24920c067035948fe3a6923d905e1d6291dc27f1df948e63c382ac8ee71c0c3b952379d1248d603382ad035a48a43c352338eda20b43bd5231a4521c62917c2fd0a4a0c52916c2fd0a4a0c5a915c123029148a64168756a44f1d343b7c82f0edd00260938009004a07fc1108160874719bc123842b0d490e761d1847107394896400871f8fb61c7a911c71d244320743d2521f825214940a1521d8ffa486e40e8742a4331c6403e47ed8e021fb426d52178b5e1d5c41687f88bbf14a42ab45db8bb6137c2ef49ad824a00b40a549a190761cca4cbc99713420f2c1de89ac932f26844cd83c1132d485612e825304be2752909c25704c227e24d0c9a1134a0f144ca5211805214b40a5520f834e068428c857a904f039403884888f63046c13982f68e17208c41287988e13209c41487090e161ec43978341241b107406a520b904e482640887b0a40f12b422b83f30991161604892008b07161426e8582a40b05c40b28eb8a40712b422c86e509950f4e25683d306da0eca900c0e30205479e25791e6a3ff37746ed843e9a0b3414683843ea3ef47dc2fc51fd8d7a1aec27d51fb82160d96074801686bf0d94213835ea3f30bf42908318a3ef167c2ce8488a3eb039400b51f38fbe157641a87c48ab71574268855aa3e303a403951ef906a1f7a1c7c369071d47b6257831d06da0f441d951eb8d7247a60da82a6a3cf0c741db51e58d721b528f1cebf1daa05d476f42a38e6620ec39342a18546121c15051e18a52163c2f451df8b7a173c27d51dd81d604128ebc45504b21a0a22fc2bb23ad104e202841308be103a8edc4a70886123425c51d981c604128ebc0c301f1475678e8f1b0c023b728e9c44f0969474609081369d0f474400f801b1d0d47467a280191d69) (ReplayFast.packedGroup 6 0x25c07582cf096204340835327815a017a274c5150cc213a42be40e9896203a2992c349087d2036256849907ca13223d7c80d0f5d4c2e3e58838a55f12b495752698a3215fa3f2c7ad06791cae25392690fca1f843f3882510521cac98540918116024400b530b88aa09840218553261512e625384b8a647115413080430aa6035c74c8686a64312ac05d80f8a63f0f0c97e531d8e160b7a98dc65b0d454c6620b8732a62f1adc35a84faa62b11d4989c4870da94c4641287aea61f4a94067530d88a6035a976c49b25d94c2e98080d6a6130ef45af4771903a1dc2983cf1b0d0d4a2e337865b25154c1612b93038cce1a1a206c40508194b4e25592d28e6712ac17287950f3220ec4128733104603e4980c41f0d0d4bfe18291aea5fb0c6c1a052fb90462036412880ca5f31ccc41d881f0d0d4bde12781ed05c9050e0a1821e8e0b00343ed87048e7b12ac39e52f58176034a92ec2cb24b9103e202840ea5e7482439647cb8fce1f2a978c58320c11efe41d87bea5df1ae432d86d092e314c42fc40d983da25c2067c0d9082e033a976c6df25894bae06992a30f314ba63ce82e6901f204440752e78a9e1a1a8f1c1691da93c66858818b23c520ce2558f188487090c4194ec5857202ec1708ec524ad4b7622a92dca5cb4b3c34152e38962031c075810aa5c31b8417952df81ce497296ec0d31d321a0a121c83510410906120843d04854b6e05d924aa5b30afc92ec6b924f11d663ac925d03dd4b5e2028645081d477625891dca5ab0aac17052d381f23b1417252d1895a1bac95f52cf8aba2082966c6e105ed1e0641a8780a5971014182840a8eeb20ec3ba52c990421a0a949c31b0f9f20ec3e784208f3f0aec3cf9292a58f1e1c1585275a4ea0b92962c4ad07e2115c263526781ce0b4a3cfc7330556499a3cec79f0f3949ce3f282ab24e51f0640887c0a58712842e392c187de0e7a95fc3f709994af6371849b09954aee22892b98a9a1a1a959c4ad02224aca95bc2bf05e10b1e07182c6896b112c1e784b4841347f4104526b88121222104c2cb054a0a9c104926aa56b14dc2bf52b3818e0b448ec52b18d6a1b42957c49907d6131a956c41d01a14aae04c91eca5031e543cd883b0fce1ccc3f2928101f11cf693480bb0fd203e43cf873ca553121c3684777904a1dda953c0d3254b1f84951c8250e554a86336866b09f54a7e251929e9e333c6407c5273a4e60b8294fc6b90da14a763ca879b10761f9c39987e501f2118c25c529b817a0af494c45858b0a1cca94cc44f094e038494380f8a52f144c2bf529589420f5c1b6839aa527030c92b52918922129c3ca87dd10620b8c25d860d0d91401e81182dd200d4a3e3f387e4a51b0464265528b84d61a8a944c44901a54a1e15180d2a50b02ec92b5283821a47622d9c5310a2616ca940c417097149fe32a865d09f549f610182a0a4f71abc15586c6a4f3080c152458590761f72163c4b1058e031c0824103818a1612074c0e90116040a925c449080a492a93bd1db05c249d63f292738fce1e6a938c45b0ae61a9a3e2c4ad08b21f12937c49f0b8e1b4a936c66f018e080c1358244a4d706fc27d51dd859a031c8ee47c582361f12934c44f0971499e41d879505c13c7e2568f1ea4cb12b424e84caa4c320d4419525789560ae407080f88f8b127437484ca86870d0c3d6c7c5106a1eb23e3c8250f8d49362028443081e47cc8ed524b881e034c91dc7c5106a1ca278fc4591e3d47be8f78832a46f080c12251d58ca6196427d473b8fce1cea78fc49b0db6132a78dc7e50fce20a278cc2e11d8b1ccc41d8794826f008c09b474b84be115406b454180921d2c416870e8a7f150429f843e807704ac2a0803a9d6f06e427d4e9990521cbe3f3872e8f4f1a642be47578a2615f2347c68f0d3a10fa380c121051e492a37dc1491d6e04841078eed1dba05e4380873f105a1d2c3ab8ec51e363c2c37d8ed103aa1e9c74c46fb9e363c2c3ab8ec50e021cfc416820f1dda052475b8edd02f21bec75492568eaf3c6c78587010e7e20b43ab81491d6e04840e781dd03b63c647684f1b8e021d044178765041e3bb40a48eb71dba05e416d81ee99c307bc92e87408e03083c77681491d6e3b740bc87008e8733843a14f199e3a3a64772c58f1d111c060a48eb702421c02754c02d02423aa40a584d109aa04d440d8e889d5304843a5874d105a20bc39f8759026a134c74447018e0204ca3c6c8070f193a2603581b099bf19bc22d85790d49259e25186d086230bec1c58310903748a439f47a98fb61ea240bd2550e7d04e609081388ff714cc27d47918642005a383c12100d606b43ad881d0e8604e2380c1491d6e007c74446fb8a5e163c3fd46a980c601d22efc5fb0ba916ce30a857e807700ec0b041498b6604ec77e85df1da21aa42c68f1b0a3e163c78e858709b2134c2d9814903223c640c68eed1dba0b7437d8f0b04fe49342eb8f210d821b341578f1f0f2219ec325870710351bee0a485df1da21aa42c781dd1e391aa62d9814903223c6438085291e3a3bf437d88171e151a8635084290d511c0677e85b30292064478c818d1dda058c76e82dd0e02084c78f85010cf61bec78588171e3a18140f8855712cb1d9c3f9c81d0fe5205e0ee81488df7177c768923b0df51c062ef8ed11dca0a1437dc5b3027e)) (q (ReplayFast.packedGroup 6 0xaa2a1dc4470c8a12549cd543987d61332a1bc457099548f691e8764a86b0aec061881d05c150ce1f480b0a863090410881a0a85f200c2d7542d8abe1a822c2c585280950ae3228682a853116c2b9835aa84f0fbc058426d84da0bcaa12d2610e69508e2229356a84301bc00b541f80a6005aa0ec5130d9d506e05183b8a83309f41574f138b363c4aa0bc66f04de48dc10186a50482087c28c819124b5505695180d0a5c30b149705413a7422d42a08c4a325dd503e1808488a81b0ca434251d7a3ae3c6c8ed540b86060e6aa04c27505e5501e16082f2a80b123425b54038b0a476aa00c565262d4ffe36e92eea7fb26849d053fb837a4fe60ac8016a7db099c9f653f7a3b60af49fac0e10fba268499f5237885610a415f9236a7e7053c0d1457181a200fc0d045678ace15c427d52d981ce4b629f8c15103414fbe2ca84faa7db0afc17953eba4460bea9f4c2610a9e1a229f3c1bf054d4f963f092a327c702f406953e196a64f7e08b8972a7bb0b14179493d822e043c49e53db82f643da9ecc27315dd4f5e2ba86a0a7ab147418a47bd90621b121c7c493071e1ef4205467fa59e19fa9e9c6af0fa54f4618183a0a79f148418a53cd86e20e829e5d28f09714f262e385c106294f1e18e83b0a78b1f6c988929ca71b16ac9c6838ca78720e494784baa7830da43e953bf8cd618f29dec485073d4eee2908316a5030c6c94053b9891a110c1e4830526a94ede04a8016a6b34d6420753b589424a541b693b3862e14741cf53b18216027e04d809f002d4ebe2a99304a75b4e2c36a53ab8b0a12da9d4c56f09f54e9e2bb83f506be06a49d2c52506311f063e087e2a7470efc94053a1857a038499f539f8fae179a39cd2090e714e76182834389260d0c206539ba5ca103a9ccd30b0d894e5e2f983b0a72b1274079539387e2127422b84c8a723038c06382d102094d0e9a1840ea71f031c90052ada55a0d029c6c4670d894e2e24183a0a713055c3398542a703039c35c9380a70f196c3505385805e01629c1c305062646c29c0c6d30da2122428d85990bb14dfe31f840ea6fb107c341537b88721a9a9bcd23b019d4dde33882050c791086210920906814976073925c9d334db474c9302a6eb03ac08547ad8f5a102a9b9c30307394c0e12c9302a6e30c741d9536f86e20e6a9b6c0bd04b2035a9b5c51b0bad4da622c86e5099d4d9e0648016a6cb116437284c6a6c7026405a536193424d7e3ee84b8a6bb18fc36a51f3a3e6102a9adc40d26b315743ef84b8a6af0c14206838d0f7b1ef43e45355881a15743ef84b68fcb124c18287e508194d4e22781fea6a3116c2bc9213a4260d829a7c073002d4d36967840aa59311243228495081e492c2ae841f25914d2e22c849d09914d2628291d0a68f123432291fb896e47cc207428985121f4a3eac30523f51bee38287d482931bec0a4821ea68b0cbc3e75343a476034294ed29d0cfd4b8e3b581eea3af19148eb529d88360cf2946c9a10fba07fa940c369075149361088191048d49060a7923584060902909c4390d49484604b92e2a40b169c1cf51fba4761032744c14f048120ee28b8314906b04fc18c482f81ba4c82416c7470e3e01fa412c66f0d49208e01a843e8f6f0e341d487bf0f6d11a62548468903b129c94e4811894e4a02384c4530e11002609580089013049491a4807896247ea402c48d249904de28881368fef12b494647ef82463a22188c50906211fae12e92128fcf05bc90244bd82ee4842186c125248103ee25580fa828f048c0a341ff894e12f2093c12703fd07f609381fc8403049c10041fb824e07ea0a5c123029506c609281b0835b04940d641af824a06ba0d9c12503650bee17d830c861f0bec1874411880a104209ac12102690eae25483aa8817101420544bb894e12ea07fc4ab01fd03de25580f681fb12ac07e43a989520ea21d6c4a9075904ce09081328f671f9c3d9400d903a0032389c81d0e251e8e41787a28f1320bc3c44741905e1d023dec8110f791bfe41286fe8fb7209441147d1906a1f423dcc8350f711f4e41d87d28eff20ec3bf47938f2620223ecc7930fed1eae3c987aa8e4b1f6c39247158fb61c523bec8070ef9136e41684da8df320b437c47d7905a2012391c82d0e45136e3f584da8fab1fbc26d446b8fb211aa3e9c7d508d51f463eb846a88431f4c21046ff8fa21082006c6ff00194d06296814d8246053225ac4a709694cfe06180f9895603e299ec44f096f129c25b51d78cce475a22fc4ab08bd4b4608e92d0a57b12b495e4ee5824a3b9266fc27119bd040e2588102a40312c4900431785fa0c5a31ec4090c7905860958160899b12b426644cb895a132a264c4ad0991131e25684c686ef0c041bb431385fa0c4a18ac2fd06290ece25783b2899f12b426741c1825a07021dac4af07690ec625783b0876f12bc1db43b9895e0ee2105c12f041504262588108a3b312c48ec410589620412083c4b1020d203622b880ca5c70b3497142c7821e0b1a95fc49d095a046495f410b8962042a941c4b1018e0b44941533b89624a0a99cc4a308b6196c35186a10da219b42b69316a66f038415a9320a66b0c1419f446981ee11a41d5533386d20e328e9c44f094e035c95291d2a663113c99691daa65f0db41cf532d8e621fa294cc0bb25314cae0748016a653) (ReplayFast.packedGroup 6 0x1bd2aa7cd531a960b746a7554d802613eaaa5c71f00e955267228deb05ba388aaa3d54708f611e4108943caa8f04ec58e813b2a8e04a423d8477086a10dc10b8211048a091caa181cf02b201cc44c8016aa8f04ecaa284b105a638bc10b8e0d05ba3762aa2cb0d163a12c415c8a7aaa8710d421b84b105a6076c12355418052545aa91c4b105a6073c11095231b0554fe15e8bd4aa7b1a94378553b844e48aaa9cc7410eca07caa8fc06b0361344e23c84ad08da1bcc37a865b0da933c616c81ee95d3344c0e28ae92a3e54e468a951d1a22141409a873f24aa54ec0e98cf0aa7714b40a5802d03b233aaa9ccd13039954de6c781cf1c5d54d616c82db1c1554ce2c781b0a93f17ec0f954198a0a1814294949f0269346630285290ab1341e30381f299f7001c0244ae999f2547c68981cd038a2ba42fd81f30ece486c6854ae99a0610cc21a84ad086e12c42128cfb026a2ba43a087651a3a07bc16a82d905ba1bd46828cff04d60a641694cfb895a14142878d111a32347434886cd0dd92ba609a87450e921e3457587d91a3a33ec68184ad15d2346410f86352a621b0432586770dea0b5417594191a0d54c625686ed04ea1bca574c4ad0d9a1bb433b869115d23442754d5311bd607740f08d831d52349aa98c58f1dca06c4693800703b6545c6c1552f8e7e49540ea81cf03ae349c6c18deb2a5b00b4a8b552b8066005aa94c2ed1a95549e6a582ed1be5549625882bd056e29ec1398aaeaa4748ac0a3852f005a37ac0ec8d269a17048409b8133026a006c2828d111a16536c65b5521805a052aa8fcd1319dd547629884af0b2a18542fc5247800e491aa8dc74f0295546625682dd1ada35ec34c86210de9545e297814aaa2b17eca7055138b7e13eaa88c5c90de9543e13493f2aa1b00b4296814aaa1300b4a754d13886a10dc258813b2a12070c67c8d032a1a29ec6898d1503ae074c68382bd05b22c0458e82670491344e6898d030b121804a878cf1039e341c13e821119f5543e29785e70fae4912a85c02d2a155436a84813b036a2c32a85c52f0c0253aaa84ccf5027611ec23c8d0304220aa467d8285161950162219404a757123c9d555078e261d9aa82c7d90ea9540e01780a4aa0301aca78d4f103dd53fe00f8132a9fb53f470d8dd302fa35b2a7ed4fd1bc606046b454fd82f2061c6bb54fb82fa060c76a522388b6017203bc02105f6488c03b54f98036474290ec50b29ee48742d754f380ce53caa7bc01f23a153d61a6922ea9e7163c0f994f1a47a06c2a76c02d29d953be0f9925f00f153b629694eb83e6491e923814aa9d3134426a85aea9cf01243d58716a9cb019c0d84c638592318a98dc6dd2635538e18d83c3075523ce47a88f3002d318e08994869893312462083c318c530f61e683c7079e30f2624c3bf07923122a70c5950ba9537e0548400a9bb00c402e54db86a2145c18b521388b6484aa6cc31906b9535e22583c3096d01b60368016a96f112ca5b54d5889607fa831c51706a20c5282fc59b0a3e070c2ec5011a0c64044305905ea9a7096494354d1815a0e6aa67c80f0fc55316193857a8a43147429086ce9d7f3afc0be817103123ab275fd4c5030605ac75f54c5a98a3abaa66c6150ead532e489854d11c953260778488a98f531ca6488e7079a237aa64c3cf079223e2a63c91111ca0f1448051fb888647ea2c2c4430b094c1e12b93069e373c6c34354c582ee41aa983c44d0a9e4c1c25c54c3a8ee4742a60c10f021152fe22684b8a97b123c25b54bb891e0f3425b54b98c620ebc31454b7892212daa5ac45501a552ce07380f2a963477c36954af88e611d415354ad836a071aa55c375002d52a60278365812602ba084c0e301e5024604880c58212041c0628364a94f02340498016a94b013c00b46c78d5e1b1aa51c3e9016d528622784b8816b015405a549f8ab21f643a45403a8064cfaa4ec323012a0ecaa4dc50523a2205c0a5547580aa51d29acc48d26b152663f084b8a92f045c17a5495836a0722a49c49f0ba61b4aa48c5590092523e38a87f487fb0ebc1fe43ad877e0da41d6548d8b921b4aa45c1b50541511605e9444a913031400b5487812e041aa40c49929014a4e0619292a90b111c2288a30a5cb19149725439893250e2210c4a906361082a41c5a70d9152061f684cca8ff16ac35786c8899f115c1f884cea8fb0c1482952e5a5ca102aa3dc37709114a1e0619287267d51e6333943aa8ef486c38e54758aee0fd41af546d8b92073296dc48d25b51a16226946c8827101420987c30f9a15743e7870d104203541978684a8e717240e35471934202bc04080fea81b02ec943932088271014209841128e20354393870d0f9e20aca06547186560cdc3e7881f0d0951be06180bd139d51b62238455149d51ae249840e868b0d4c1a2843ea8d314d4299843ea8b7516c1d95467891a103aa32c3cb2739517ea2f945d28c71134a30c45508a228caa2fc44308921114519545d94a6113c647545b83c20ec2a2cc1d70771507628a941ca8af1d0c15954558cce25ea9cdc48d2735514e2499356a8a339d43618e7aa89f0c14206544d8cce2edaa25c6831e373c6c25b54498cce2efaa23c6452735107e22a87db25461a1c20f80d2a88b02ec546544380d606b23fbc49d0fed510616091e8a87f06d40e2543d836a))) (q (q (ReplayFast.packedGroup 6 0x38340bf8cdaaafb10d421b952f2af70844123550b82c612c41698dd91c1a05b40c2950a9b2b36546c581711c3536560b681871b2955e670681871ca148f691e8d4aaaef32ec0bd8d42aaeb13ac0ae8016aae735a466481831bc555c6a8e956503ce55be29b8160aadb10cc21285370c460d742c0556b895a1bc46f9556988f211ec0da82a92acf08440e25565806600bc0f3555baab6393aab1c47b08f20ad48f495352aca192c135824d056a558c10d929710ea248c49392c9121d5596a9a82b5086a10dc46e95630492091409581590422005c0db81c4aac710d421b8217041e0714125812d2abf06dc9fc529788f212b423686d12a221b528ffc47708da0e6c1d0835707de4a5a6bacd7523fe05e46f0838519f147fe67f83851c2935d667783851ae935ce2198435086e10946b991ff02f23842aaac94d2a8f0ae44c355358962557ca9a9545aa7e2abaa9ad55f1735206e6b48da31a4e37ac00f850f1dca206c09c552faa5e374c6b481671b0554bea978d6102f2362aa97c16d02ca35b2a92c1651b3d548e36b8126aa17364466d94f18a6e39a601981609c4739a40c38e22a9a31bc46af5451831232f29fbcd4b05de37ca93cc2e91a951e3e15980750e3e1e3a91ecd4502da353a6cece2702da36728f0c6c31bcd39b63108df29ab739b46ad8ce29cdb06240c28e1a9c0f381c0b2816f1979381e660817b1ac1372e2c485ae9ad70e9c8f04d5b830e062466a4d5388f611e493c4cb385da353a574cd990d86367240bce670d8639b23c4d23d03e91d0ea288e4e85130a243a18d6102fa36523a1c17102ca35da144cd691bc605ac6c14235846a0b54574828919661d0c3c48dd91b4609fc404478995d208d423c847b28820a240e281c9027632cc6a98743028204a416a81ef0ec648a43c48d5b12c60234049881709e2005a6adc1ef0ec648a46d9830d050a08446fd47898f1208346d98dfb050a0c326a9c4af03c607a42ca853d0bf2185c10b82f28e8732cc57482350512071409d8141025211e423d944105aa375c7178daf0f12019c23d847729e2258c2c38743102d32ce11a8cb31ab60bb46a94d5b9c9e32ce11a8289038a32cc23d846d01e60bb41088e0699672ba411a828905aa32cc6acc0671a3f0a140d682ad8eba1e341564cb39b960bb46a44743811a01ca144c23505aa2ba41448cb3027609cc3a181d5039e075c68f8d691a4e360ca688dea8e871d0c6ec4cb3851208d416a8ae9196635046ec82170e85350617482eb1abd32ce144823515d232cc6a08d691bb254bca7f4d4185aa1d0c68fcd411a3d1d0e3a18d709a830b540ea81cf03ae0bb46a04d3da43653fa68fc2f11a8607540e781d729fe347c6a28d3d1ab532ce23c847b046a510416a81c3196607540e781d71ad60bb46a58d1f1ab23514a858d5a9ad737cc6a0ce771a82367c921952c996732cc1088435095a10dc1228b3b16822c349fb8b00996712c453d4289836e06e423c847b046a51041448d6b196607326b5c289096229eca918235056a11e423d944105121e2417981b9025a10d42568437084a0af444c8d6b1601548e11a847908f651041448b0c9ad70914124820502b6477c27d851b0b8a144c35286ec996704b411a81410f12205e2588b0d14f60ad421a8437057a22645808245040a057a3c4c267161a54945804289856a06dc23c847b046a510416a813b039a09cc1788cb30512205c6b481ef0eca1e246b782ad02a209f46b54cb3895e12c40e881a1014e540a40bcae9046a0b54a7f87410eca1d1c38f801f0d5207bc69344a5864e0fe2144c1a32a3a07aa11ad547094a0a240e282350c9606d4134955e851311ec23c8235056a47a4aa24235894a0a24aa38ae9096207140da8cb305a6073c0eb81d5046a5524a75881705ba35bc69994d12a6d205e6b49523102e53faa75cd6d1a5e362ca68d4ff1a7b205ca964cb3894a0a246ec8e2f05ba083c706464baa6a375c16b8dd2894b2c74144812f2a8e2ba423b846d039a07140da81b72aa6555c107815103460684a8e80a700aa013ca6d801729a234f446888cb119a0c146b94151825e053c0a8820b09ea005a144c64b163a192caa38ae9039a07142cd812d051253ac25688d504ee087c93f8565055f054c0d1428995d2551caa99557038a04b40e6859b0c9612bc2528c212ac630ec2e98c17091e0da4aaa95511872113425c8e071c9e32cc15787dd050e0a22ab1c64b095e308457495472aa6555c0e2812d039a166c248955529d75544a75555591ba09dc10f863f24fe30a42b291fb03520f0c02a8c0aa9d737cc6bd874399c253fa157ce4f1af60abc3a194fe8c97551c574847b08f212b4a759555054a0734aaf8dfb1ae23764a7f8e550e8a1d04575876503e617ecaac86f50de6394c33b86c10a1e18d4325555f8962557c5c482b91521557e25882b705762a7aa75d55f04d22ba4aa394eaaac351dc03a54eb838a073421a8437036a5514a758d710496007ca7f81d10e8e34d4a8cc71f0d5153ae11c81d703aa34f46b08d691af23484297802d29d618146b795191aed34f600f94ff0e7e1d1c92a871f00ea1aa40038d232a2e34f2aafd547086a10dc12282472abb073c0e2555b9c560b746f95559895a1b343795557895a12c408f555588f611e4258943d05a5554e236847b01e5554625686f128da) (ReplayFast.packedGroup 6 0x1c1c052826702c6205c09681b71a220a24019816109d6005a688c2170149205e052821703890ab638380a504ce11e423d94411aee38e4728881703860ab2666d4770d51205e23c846d102e1b5494b4cb7846a1c1c052826702621da417785268ed3058c6a1816502fa3514a788d568dfb18840e6452782c635ec0b2817d1b3e53c473841f58436029621a8425014a33340fa821d0d490ab637e8dba83eb34443b4823502c61c1c15682c50a6e058401981cf1c16333405282d5086a109465b852705da1a8c10981f51bee35646d54cb799fe061465b4d118ed208d40b18707055a0b1429b81610066076c0ee81cf1992368c6f58d2700d63b943af871f19f22ba600c80748ed31da438382ad2a5237cc3b4c2350e0e1da4156cccd0e0e10d421280a5263611e423d9441046a10dc1798691055a0924705886b10fe2ba494b8e0d02da364243fcdd91bde347c6f3486b838654740f242ad8e0e02941798691199a05040948435084a4c6c23c847b28820b5411a81630a6e21fc6888e0b02c2004c01b82110c7a13ec2c381b903d254746ad929710d609fc1564d5b9bb238340c28cda9a3f1b0c94b4d119b7e333243fc23502c6333429b8435086e00cc43f8160999b1c1c11a816329fa54bc3c485370066058416282f1022e015a052c707046a058c05294fd2a5e14dc3c4803302c20b1417981cd196718843ab47898f1232cc6b4817f199132ce0c2817919791e266e98d6d02f63352052c70705aa08d40b18dc7014a070c68f8ccd1b5633fc0338cb31b2a356c70d803302c214f4711858f0c0a1e240d84cb39a2232cc7154d8786ae016a688cd8705e51bf637e8d109b0f547431081e50a6e1d5a666c2351a3e05b40c28187014a070c6e38e0b08f211ec38394410422361c1308257199a27dc13f827d1b4d333623c847b0e0e510411a81631b3a333414289f69b0f371c5e3823504aa29a2666cdfb199a37fc6cc8d869b3b36cc6628d7f1b7636660ed95709a3f02940e182351b8e382c38382d51b4633e403382111a3e373a156c2ad035d07d60c28ce8814b087411a87070282371c052847908da1b54705952703ea36645e48d9d196608d423c846d0daa38ac6cec257195d07d60b181f50afa36547348d5a83eb058c0fa81610ed348f4176876883eb382c16a852705da07d23b4ce2b02da367a0fac7430bf60acc3c6876903e9149e6a7923d030a00cc65d40a588f211b436a8e0b08f6510425682f305e21bb429380a51b3a4a5c6ec8e0d02da47fc6c84d9d9b3a47846f74d9da3fe2ba66ce8ae90d8605b470f51ff82c611dc219846d084a00cc6ad86270b020d741cf83188a4f17ec29385f123fe4e7c94b8d99a9a21b0c70f818702da205c29b8d98a9a3389c6ce81870a6e205a94bd29717fd4e7e706957902da14dc6c8529789622f2415e8ae6a3ff37bc6f38deb0d86141c2d6c5890b5a39b69cf87f8814b058c0b080a51b2a374c6c181751bc502962578477086612c423684250c36189c2c081e503d606dc052839f014e5362705c1631bae382c0c3818502da38e466c94f11b1d371e38382c51b7f10d421b887f84220912435cdc70d8636fa404c27f101233e2383c2352ac655a443f87071bb221ac8ff821d23fe12c4169816329fa54bc28a815b039e15f473681c690d755a425895630e0e3764169887f046a5494a7e952f047e087c3488df28e0f21fcab49563046a542c383952529a11c1ea9b82352ac655a443f950b10d6058c94b94fd2a5e056c0e781db047e071c10f87570b9647e46b987071a854a5e435821d252d54deab1886b1aa9542e25882d32a1655e2a92c86b10fe553cab195372a4a3552a9bc86b10fe48f411a5525828204a423c8435084a056c0e781dd043a1a8c9bb88dd08f211dc25684fb0b4a16e48ef86f2a9a321fcab182352a5e5574a68470782f214440118e0b1b5634bc6fb82850e0d534670681791ae121fe43595692ac621fca929297a52e12b4a685525896209aca9b487f90fe55a4ab1823509620864a92826b0d2a0b4c728817d1ae1549610c886b10fe558ca928234aa6f0b4c6aa552582c609e49a7d34f047235529a7cd4502ca350a43fcd4b10d755a4ab184b110d621fc6ec82d304d6086c8ffd2972ad521fe43f886b2ac610cc21a8437084a085c10d81c5039e07446b88e531a0a34d4722c50f1b5f007c462c063117f558409c487f90d655a4ab18235096221fc169826b042e5544a928d7a90ff08d46c88165042e35c2435d5692ac608d4258886b2afa0b4ca8595791bb121ae25895692ac608d423d8477025621ac6eb8dd91ba60b4c11f81cf03b605646e78da300e60a1400b885f04b622fa435c12b095a12c408f95692ac608d423d8477086a10dc6d78d5b2a160564abf82452a86073c05881c900e6188c00b88dd03da5604435887f118a4a644884daf846a558c25684b11b5e04ac08f816308f611dc21984252b0a02b4019805d1c8a55e41ad81cf05fa4d3a722c0330256558c11a81630a6e536c8ff8e45036e073c00b8e0d05ba2372722c23508f611dc0e48073002e2374aad81ed05ba188467f8e151c220e1447c4daf828a382c71795371a06061c0c281db03ba36bc71c8cd91a66391477294db0ebe38cc38f958780421aa2ac2c0a72aad560ea8e861b1a25560616e818519b155fe108823f1ae2)) (q (ReplayFast.packedGroup 6 0x16da212c21705120b5405284b1084a09a421b8d530b6f29f423bc2b916a110de6aa8d712b0a336c577817b1bb11096144847b08f2109421ac20f0549109610b828905aa02942198435095a10dc21295351aaa34146b89585003e336c6ec817b1caa2bbc09982770e821bd43b2949e8513085c144446d83aa0aa2144c14305aa12c42368ced19d633e467782890b6e0b4c68581d503c209ec39f8cf51a2a48a42c781ae88db11b400f84771a96349cac28cc90b8205a40ed8d828b8304cc39f9255245207547548da288ef007c05284b108ee1704577813304d21cfc3a382d30eda1c7c13d8075041e002c10d8d2b1a7e18d410045c182fa05ec0b28d3b197220246914477856a11dc0bd85b7269e1da465d45b7ab0a076c7034477803e02942588aef026609a439f82d324aa48a40ea81e103b609ec1868d491afe370cac29541198911b62588d431a4235a414482d303aa07840ed827b1aca35e46b0830d0eb61d3cac28cbd1c0e5502144c0a5095a12c411c826915de047c0538e0682870b54052847b08f212b40a1887f05121bc413b826b0d321a4c236820f042e0a9415481cf118911b625882d32a6a085c23b428990fe050caa9808105aa029423d8479086a12b421b846d0512086c10782170c7a1b5415284772a6a09ac125815b0dea04ac2db86170b8213ec0f48015038111de2198435086e10946828e531c8a35c2144d557049a11ec23c8477086610d425684b108da109410d820f042e18f436a85a719660b4c154812d039e075c0de81bf051209dc37a8621258618942e08543034a0c641ad84fb007e517c4728875019e4a8c3f088f58972476c24788f491cb12bc25688f711ca24044838369077a514a144c24d086610d4256843704f21a6414485431982138c2e68017007a014401f8b4109622bd453d8b3b13d2030c9984af595ee2be49dc8af49983226427d4cb388f211b410d86d5042e0294256823904d609a437a8621118b0a2457748bf803e22fa43fc143042e35ec68e821b1c8a39ea404c2391135050e0a1955a8e871c4c3ad470781c24c82293c5191011050eaa9852701020b540528435086e12c443f80630e0e1d0c094851f118a330466695830c425524aac8def0422373c0a1863502c606449268d8305a632cca964ccd8a3e555c0528de3199a02b46f0925b00aa087418b8def19aa3772660c8c50102149c383851f10fe018c16a9557014a0b746608e39199a02b471a925b00aa087418b8e471c6633562808385066201da666d557086a12b421280b10c4a087435286f49983231416e80810a4e1c1c28f812905aa029421a84370962560c31095492ab2391c4048cd92b02009c10881431bf2064492686351b1e0b4ca8b8cb384f61d343b79262918b020429387070a3e21fc16a9557014a12b44628cb32b061884aa486f5101221fc0318081014a02c466a802724b612bc2568163032215e46c583f92a2e0de465bc74d00f31c6c03c4cb39ba6147c0408435095a109470d8cb30162189437a95590d4932ce0568e1524b6183c0b1818f29da362a462d557014a0064010925b19aa384402a83168e870204aa985270e0e21fc3a18d6d003e2314a7e881a918b35b400f82d50c425564713850f11891d0e04085270e0e21fc3a18d6f1bae007c0bc881b999a53fa3a1c06301020b5416e8d69003e1d0c40d94fd2ac253fa40dd5830c4255646f781cf10351d0e6b482d5014a54bc6c18aef29fe068c39f958324aa54b4aa4470790fe0b543a1870690ff33fc67c82dd1a051d0e6899557014a1d0c3138519016220260ce925a8e87087423c8435095a11b421286d52a791c1e16a8d132aae029438380ad0e862024101829910fe0774315889b832e53c243fd52f03ce2bbc30d81a29013344c0528479095a12c423682d3047e54bc577950f0aea1bc410a86d48e8711dc23682d52aae02946898707015a0e7c23d8435086e12c410f91f90e860b4c123812b029e05640e78aef00e635cc00b8d7511391d0e10f82d51a26029423d8479055204b43a195490c561a440e782cb037a54bca758aef009e005c44f825311351d0e23c847b03ae0aa2383c0b10f12189c0d48aee8a4f192c156cdd91c1a0b747174235809207d638a8746814b08d438380a503ea0ab410c85272aee0bbc674817b1af50ab60fa8707014a09d4133847908f6510416a8235055a1d0c6eb8cb31a8221fc6ec81c31012368a659ccc902c635a4ab981691b0649e46eb887f102e37ca3a1c1f50e0e029413a823502c634440e68e070e8614dc289857d2ada172c18c486b837206dcaba954d02c11d0e3a18ce302f635da3a1c17d28a10ab6052870708da11e436882ef05d61b540fa8275046a058c6a58743102e0ab40c48cba855b07d411a82ad02f6338a40bc53719651d0e052870708da11e436882eb0daa07d411a8e07026221ac15681710312330237ec1e30a7a17e20fac1f50a4f1c1c9fb80a483eb07d438380a504ce08d40b1881729e232dc37e87430a4e351443546fd996e1b0405288172a62085c37e4cb7846a058c38380a504ce205ca788cb703ea11e42368d5705d60bbc6ac86d510d6350a6acc707014a099c23c847b28824a5c6aa4d578e0e029413381f508f211eca20846d0da24a5c6af82e91ca935060528d410e0d35161748d5e9a3f14f40b04817846a) (q (ReplayFast.packedGroup 6 0x4bd4130824d057e080c1508241248204b444693faa46f113474c87e125464bd43ee89a126aa4d7c91b82b526c71c1c5c4523797921b8491b535f9d3211343f092a325ea093416282f305e21b8408b89c0a6ab113474c87df0aba123c96b8bb71d321f7c2ae844d091e4b5c05d87e12546034401f92f504c209343ee89a116762fbc38382b523fd4c6e52f931b14b14d3e96e863f24694d1e08b80e7296611cca20531ba6364d1c4dc534d84ce2efa9a3cbbf19520b143709496a63726e422a8497268e0934133944926354d1e89c8bbea637511c5d853198c4a02ca989c72f25e94c2e1609496a60f146c330530385d240f2972c1b503d14b0606b8339204d4ae6629932316754aa6226848f26be26849d08a1ca52f16e427d5279858a0bc2931c1eb2abe07a2928c13b2a1d48f60408dbea46f093417952358dc24a7a8fdc3bf1839296652c8c3518c626f252cca59186947ce28e8318a39b00cc02d50c3a4c2157424b84470c8a102c8e6868897670f2418291f3096d29665708bb314b2099c89c89b2991b0ed41dc831d0801296652c90c3177209649648c8c976747ec5d951ff829e50c28fdc9bd23c3099c89c51cd86fa1b125d9d0c3092e113425c87e125461f7c2ae92d714a22ecc8dcc25925e9430e8618caca36f0f244cd5139858a40ca899d1f519e9430e5708a65218602ec6518bc3225f3a6412c87e1254652d2861d2d914ca328c74c87dd1342099c5fc8707056a26f4819c11705e1401e02883629d53045c4de4e99891e528273dd2a52941375e3228dd69cab295c51d830520660b7480449558a9a153c4aa4e5385760ae45c44e519b2a2a7a723c2ab1d89391681884c522cd38e681184c5227d38d607082b9263238ba06cc0d915dd38ce07386b9287938be07082b925a5389e81c8e23a31613148bd474b857202ec38382a30e95387e16592349c370e2c884424384861b1270ac3df0be6132421383b69c231f4c4054e0d81ce47a2705c0e501e5381e134813b034137fe17f8407087d374e2238dd29bbb024c0ac8ddc9bf745448af838b1edd37e61f193629bef0c142a991ae9bdf45447b7838522b137ae072837500e5379e097812b048d378e24380f29bbb0c8401e4d9585723652697c36306ba145c18c4d2da1d244bc142917e8f5b34bc696843e8d13101424987d08d03114424b83050c8a01363d6833c8097012c000804c882b1a0420a86889bb30f2c2a68d729baf124c223854d060a374e9a686889b9f03849e94cdb888e336a6e3c1ed15dd21e643b8879002d370e04c8dbf87ba4dc26ddc4a3255233d26d3c3c106d216ac2a68da69b67125c18292e49b570144190835f06c20f74211947a9b4f114424b8645060a4f143dd838c9b47125c322830524f64c2c2054d9f8c8a26c26cccd99130d02d61fa80b49b3b124ca274d99856e25ea4edc54f0a9a276a6cac2b7152136462518cf50b924c4a6c7c17d2831362e0b894ec9b07199c9834d7f892e51fa6bdc44528c935e622a93e89aef112c95c4d7588aa3a626b9c44527391f9622287e4989304acaba4c3d987a31226b8c51524a135be0c094fa9adb12348fd4d658d0a51726b0c4552605357e25092c09ab711549b648c5893a23126acc5312999355e01880ca9aab128ca594d5388aa52126a5c267246d04de250936e8243048409b431180420c426a4c443091a4d526a0c49d1a81040e08681029a8b0edc1da8323295512d625a83cf0fc6203c30943a987860c6c1d44d43934212ac357925701c210643e94d418232481a3dbc3690f6d34fe155947e9a77401c16b82d9200534d689b8f61071644ca699c10d01c6521a631c0e318c523d608b84a301e6530406d8d2b11ea335666a85d311451ebe02187ae9a571b8c17b4d2381320fe2690c3b907f1347636e8d158cb61b3a689cc63110923d617882b5110a21d499089a11a261f7447a89189a27113c22489069a23045c6814d0b894203ca682c11705ed340e16082f08baf13c42718cd50bae33fe17e830109420fbc1cd4cf5894603ca66ac4a119a933be18082ff07c202641d9439985fa0c0424c83ed073133b617e82ff09d6138c22b83f306b60d7402a857c99d719148e64ce987da0e6a671c6bf0911336e322887e99ab0bf418083a0999b12bc4704cc9a36e444c30091b8998b0fa41cd44138cce09642094cbba99624423f3cebf19761f9c83a817b1d8d33062518117259a03cc10d88f1890e259a14dc29b091123862518301080e039c35c848891bf237c1df83c911c1237e47883c311bd32f61fa805699773afc76f908102d242c22c2c2fd05fe50a207cc58501f132e689c8225218532ce47f88ef060a243a57ac25f2969240609d821e8f5f0f1497e87af0c2523960478375076523161f08119099921fe24a9399081d20260da814103891e262b293a88b3b14c42ce84fa8ed311349a346938be217bc27d464b829e091a2e0c6f50da116de0a782d28b4b2c6458a8645163512f64c382bd12f5050e0a180a516a511e6097812d055111b62d284fa886f048c25e44258066015a156c81d05c90a2615c8a1c82870a24aa784250512050c16a8437055a11ec23c85b7042211b4aa145b7ab0a02943c48aef03b6068221bcd2f1a660b7469344258c960a260a182d508f611e414484251a6a10dc21a9534886f34d40528d530962) (ReplayFast.packedGroup 6 0x46c3d88cad168e1bac9b647b19ed232b437587b09ed3046c6954b6f94be26e411f81171ed235549a38b6e9ed33da4342901b17e9414610d8dbaa03741440708267203541960728cf4a0a30af49a64f6994be3da44dc502b86ae160a7b4cf69022e0bc415a868519ea036c89c901ba9a62efa7b4c2d5054608fc7b489b69fdb082c10f4f69822e17ec33b84e89c2f137c27086be9af319cc33891de95f318148ab42e995f2468c174906895f30bbc1759048911b115405d80d48f53013c0aa81a08f0704a409681c48cfb2fd415e8bbe8ae304ec0e24243885210ac123423f848608fc6bc44efa7d2098412c8af8847f3e6c11f4297893a52ca11fcd9f09de08fc2b88297042e07349d4429786f23504189829689df367c2b885fb06f21b042ed849d0236382c11f86451a8250c414b824d042e099c0e2812d0b3617542718017012602cc05783bb007e513452b8b3b18a6223495d42979a8219143d48d5317de295c05d86770bf6160c24b8b3b18a6153c0218e171ed2452c06a837f1b9e1c9a11fc11b0c8a18fc2b885ab04e608fc9d4813b05e2087c0e381f90356073c0d0803f2056295c33e82b50c8a09642778297058a2e0214bc0e10d5e0a5a277c0bb282a1e0a11fc273093a046c31f85710bf61b041bc86770bb613bc705823f05e135e61218645192513a637682f688cf0d2c41d44358a9e1a1c9898828848710d47cd84e9049a15c42d584971af235046a9846704ce336ca2682429af309344d88cdb25921abc50e44e98ae213a46bc849d023652cc08d85ab205a1ea466d86af26de098450e47a99676098452b44e99af2127408d85710bf61b041bc867723f24c1c274821d296616ac8288fed20ba15342a787a926de336a6bcc11b0ae216ac6bc90650ae209cc6bc849d02360bc4a59849d0bf60de436085db1c1613bc33b823f8276087c097820b047e06840d185130baa139c278941f0af53fee22392d69af315c42fd86c106f219dc8fc9307042a08746bc8f9b893a046ca594d798b56046c6bc827302c6458c0e3902b20a2406c7f681d5039e04847cd8ffb0e7e00b41129255028d458e8b192419a8225ca8b1c5ab1aa6119c66d8b6a88cf16ac24b84670d5e2fbc5ed83cb26ad35e613982f0886b15c42d58497248203bc95c93990d561abc6bc916305d210d28b1c4970b564e643578d790d5603bc2fd86c126aa19dc3768b4114be09848b15355842a0a941769406a573490416a92b927c24b3e09d81cca57315c492092b90b5617ec24b86c106f219dc2ed86ed04e60bcc9aa813b12020a640e252b98bf61b0416a83790cee4c1c10e81cd27c149062b89241257135e63428be7142a2c1c96b92cf1af14e6666d86c5149e2cd441b87db1af14ae62fd92b8a6e31abc66d52b98d8219dc3769068a48315c42d585fb0d820de4920512f8d5e336c5d847a98046144418787a90e8e4742861c59b0ba9280e27385d48ae315c4501824d04ce4dc2501c57104e6430c16a80f5225e127408d86eb27264b4483482670c8a24e4a2680bb257115c616a80f5225e046c9db90c30ae24e7c9fb45718ae20b5407a912f02364edc95b93988ae30b5407a912f02364edc9cf82d501ea44bc08d93d3276e430c9fb857104c2095c93c8a028ae3125c16a80f5225e046c9db941927ee169c5a1813b0ae14f4e9e98b74a863350418a922f0a3a07329fbc2d501ea44bc08d902ca7d3277c12b89fea18719dc360821b043a18fc16a80f5225e127408d837927d24c1c5ba94b321854e66532825917854dc69b8943b1931430e24b90c30ae34e6417881c7039e4fdc53280bb04c215c45a150c3a4f2430aa14c42908560912a0cd35f19b632629fbc7290aba4b5c64c50c3a6e2430ca1d80e117d14fa610d93d385aa03d4897811b276f1bac17b53a98c8a2daa9d3c02f00ad4e7e3228c98a73b199c58050c3a73212ac9af93710d0620848618c98a733111c22a8a50a6e3199c5e1536f8d5e2c329b6c261205d490633b93072482419a983c4ef260d4d7e3578bf8a6ab0ad49aa47bd8d5e373c3de5355a6aa03845fa5355a6aa20c436286af17e94d564d0932114bd458687b91610c0a457298dd2a91402095c4f044ef89c213bc2ea52a984b2098457d52418cee1b043764dcf8956373a897ca5905462b6c897894d15ce33063708cc0a25f253408b888511062b549dc876915760eec1df8acd063a02cc47293b6911b154c38442a394b22234151912f26364aa449c912f248229aa954c88d054644bc954534f877e52f298dd12f127244bc333837914ae4ee4a1d8a3b049a095c4f492dd80aa4e9a897c0c3225d0a8e52f8a59111a4b74061866704b20a8c9a78ca88547223412c80c317ea4e8415194b4a5bb297c33382592876324a91bc25901864b72446ca592636223491b8a08a4831b849855235889a123c91a523794b24c6c4469241246d090e1218682a483099c92052e1877602da920c2bf206624e291bc88d246e099c9708a6aa46f223491b408f811e4eda91bc44d091e12ac50e8a5701c21abc91ac4050ed24b5c66d837b0f8e11aa446c44d091e3a643ef855d246e22349208bc9176e4dfc91a5241889a3a643f092a325ea098412682bf04064b641508241248204b444b93fa911b48dc2268e990fbe157424792d7176e3a643ef855d089a123c96b87e12546))))) (q (q (q (ReplayFast.packedGroup 6 0x30c1188779251e1cec6d34db381ce342a341c683103e20a44d0928f1b4f117c23184b89b47172c1cf4d53892212e251ac491089a512a415d2e9105528be20b937c8daf1b5c0d84a178cce094c15d80c304661a1c1728d8b01f928462598084941b02ec07b42e783da0b9a499c3cb0b4524c62268253286924be12e8253129d168e24983050a9a168a495c30517612406165814f03d51f262e48b528f771bdc73c465f83da153c12e8e348b4711442d1423f892e49ea0aac65f0cae13ea042c23f02aa1eec1bd808512711ef63a7871c810b35041bd8a3b06f602143de81191a821f241bc83131ca91f261e584510f9123160a781a48f934d3452b47bd9bae29923ddc23f1b660552340c45707b2131a042c08506f629aa2d1c40b0f921574904882125390eae2a78414871f168c1bb4085810a0dec6a089388703080c4804085892e36cc1bd838f0b560e0404283ab146228bc202864506d21ef48128a0c875704646a983ab204a284c6d38a108757153424b8d3f1b464b0452443819aa6125c498892b060a19142a683cb278a0e02042c0850cee1bbc462438f810a36cc1bd8933146a29442288da3204a285a042c4971b660dec3dd8d53209a24c4495892f060a19141b4831b077a0e3c20586810f861f242a987bf24120eac19f8083010a006403a8e150089413608c83f7204a0de49b68a13141a28441828645077a41349e790588f770dec49c849d02321eea9b6cd531476368c52b52c186360da41e5883110721efc3d983ab25fa37be040803f015d36ce1bd8a2a8fab0eec6f7437ba50e0dec3ea936d2582350492e897b1b6607b49ccc97312c64e3609d943ea5831f54960936d8faa4db49434f6985963da23c8c2ff0f214db66a0825f1382367e96489b08fab367c1bd87d5250e097c073845526da267c4d8936f87964d326cfc37b0faa039c35c8d9f093a4db44de86df29194db608c8cf49b3f2dd46eb89728fab4a1c1bd80bb26da367c22a8c9f18c2124c3ea8af49b3f12747c18d9ea6db097c05d936d193e124c925536d84be125c812924b13614d5e35c82a723d606fc2ec5355807e4d0a9a6c4930a9a513c3f2855d0836208495d5287a50e0dea978cb1525db09a40a78e1ea50f264c812c49d1f070464a59437b86f63e0c94390251a82261a812c98725da097c1bc8119062617ec07a867717b62fbc2a68305209e40942c1826905a6394c81f52ed930e375c5fc52c1a5da35044de5287a5723e0e1bd899306f2350408c8dd7062630d46148c0b060a15341e5904d07c2308418d87e49c2b1c6c3884dd78dbe4afa6d9c25f0176375a1bdcdb306f64ae45ff4db39b660dea6ebc2bb23ce374e3cc82e49b67097c7238bef1b662fe46eb8e149b67374c12f8e4717b636cc1fb84129c2b2f6c6e9cd41082536ce322825f1c8e125c05d8455060a36cc2058dd30cce1f342a98b890e1a2c3413492c10232104a3ddc0991c29104e12f8e47130d0dee61d837b13250e063dd883727190dee08c8d41092e02ec22a84ab1852302c32293430826010c1bd437d8fa21cd21bdcd41092e127425583790cee4a1c5a98e0b062603cc06d934d080a336c7fd87c30fa60df41c0837b1f064bc47c3534d91a2233c58a8b910f52005a9a3c3e129394bc61fb86eea50f1abc5ea46838cce094c3414e6f83da153c71a47a984d204ec3d4415582aa297a344c3690d11055611f86771cde128c0aa8b711c6608548f29511253d0556978815519c62fd412f845501c24a1c5df5313886e00a42a04ce38572338a97fd47702654bc6737815524ba2fd495cc0bb24ae1cdc8f3d2a315e9406e0a78e069cdf26e480d8e6f047e055412f80bb16e2512433b86f1036a0de440481c5027609e45a083191bde43dc99181ed18ae0fd46514e6f82aa097c80d91571cdd458e1fa80b0a2af0aec5df501b9952406c8a5c20305960a840da8b70a037055412f8e4717e93da6101948a9cdf02eca5a872713421c1c5f992c917cd025604a80169b23364437a8dba86470f748f34155847e30c204ad36702aa013c04a8323007937de5fa82b91861338e15d8b8296df013c05b4b258086035a501c25f1c8d276e23e83b8924b137450147b189d613d433a8dfe8af713d4278830119c5108627184eb0af50ace27284ed025604a42bd81a2847f08fc5b787b105661084371811b257a115c2fd8677124a276c978492584e63da2210c23f16de29ac159c7b102360acc21092bd0dc6115c7b4827300be19dc2fd858312c6406c4cf442193820ace6a087b10bf6127408d82d506f219dc49286e31ed20c4c26682f5118a09cc1dd8583084237dc592854f230a46bc185830905661e2c90d8139042e429a210c6770bf6160c62980bb0a9a39bc2a68455167632040218421058a51326fbc54d25fd24961bc811b1a820c4c33b85fb124a160c64f8c610a9a0c148274925893a046c493892501e6278ea5491f48f631ec44f1893896870c1450949e3893a0de433b92d11a8229445318a350dc63da4834827313c6160c6fb47b182360de43d882731686455c95e86e308ae017c834827312c626c48a5899ea2af2d0c4e0514b860a010c78b501b8aa6010c7914b438f6209cc24e837925a2350480d86e320d22d0a235c6ff08d52d0e33b85831686316c6fb8c98a0d3148418a501b893a4b4465647b19ed2) (ReplayFast.packedGroup 6 0x12146854a11810a36cc61f485f81c20ae4a064297889a1154519425784ae0a5c42f8a28901b482c95d4257852e284412b83ed101a12749f48b5294230a5c5088c1696df0c6c1de833e9423284412b49ef806e0582446c0d525e64bf242fc85f04ae22344f786770dde520259ac5a7259e2d4a4f7c29704ae27b69438c1693c7021460848d3a84a1b2245ac13b2959223612b80bb052e0fdc22a8c29092a19149aa80b690bf0a5c61d485d857a1cf241bc4851abd1f1e24280f289df00fca5380ae89d30144057425789d2095c6d98a470f8e093414b8677283213a414b8a2a84af13a43e382970cee20dc5dc8257147e28543578a4f13de336c5e785a7259e4c6a12bc7c709d220dc45a885d0d5e095c2508d0b090a22344328d0b10c6278c27742578d5e27f451e825719b627742d392cf13d9217642e8a1310be27dc507876904ae342c1dd89d716de47d245ac2970f8e13a441b8b35177122363b48cdb0776481241bc4e90f8e093414b8677283248d2274c7c704b209842748db3116a20dc4468bac906f36cc14b8c0f171a1244a5087df0aba20da45ac4e90f8e093414b86772832021474c87df0aba098412c8297106e39e45c84837852e39e497844e98f8e02ec12c824d09d220dc4698b3517522e0c9548bb1116622d468580e11cf247d417887c3009e0ad4a384b35849a44e2469c259049a1244a5087dd134244e44698d0b01b61cf415a82f091a7234c3838b7e8e7b124439e48d3856a40ca41bc26104b20a5c41b8c0f1726234c46a8b1727a62d4a41bc49129421f7c2ae82971cf230a2274c7c704b2093414b8677010a3a643ee89a1106e0a8c2fd83cd0ed213a41789337170120de042829718523a643ef881f8aba39e23e3c81f0f8e36cc52387c70d0a207c14b8497010a28ac151888d079a1da4a2547c7903e0a5c33b8b3517721f1c5278a3f287627bc3338bcf14011f1e40f8b350d0a12446278c690942342c2428a570c8a1da49cd8e790776199c3e3839f13ee20dc2d386af0d8931a651e947913f9313e14b881f166a47845dc4bcf9a161214a0384e89773288c50f844d09422884a158b5327d20eec3b44b35903e0a5c33b8497010a113491a82a30bf60f3425b87690fba1f844d087db1426038427489ff0cce030c15e86871aee03fc2a78a310102277c482c055015d13a613384e8903f0a5c40f8db326fa305c9d48c69111b0afc43fc2672065207e22a8d4b26fa2f3c9d4941f18d21abc2508d0b090a039440f86451cf250ec43f855d0cce169c4108d5f073e10545dc83e90a9a2e8240fd41f01c202ec5d882bd120a207c41489a10e5e03fc6f7888c920b241c4828017176235842a294a9166a313c1f48791200d2f3e14b93a923c22f3aa03c5cb1abd2f3e22a8bcf181e308ca0386af080a12543228c071cf221fc3e1855d0b4e373c4108367082a357c2a68c2aa6fb1154a0a4d4b852e352c9be94311b66291c14b8d4b26fa110424b8085289628ac15183cd0ed1512e04282970cee28844ff82a30cce17ec1e684b70fc21f6c343854f13be09cc27454318cee117422094312896293ca3c8a00a8971244a2584050c8a4e6c3b48e790cce0eec3e187c713ee27f46e788370d5e12841b392050d89512e51e886510c6511e68591f5287b0144a5154318cee11742208497010a48d415183cd096e1da43ee8a1313fe268407080c3057a03fc04080b306aa02ba9becd4b0cee1174220937d273e50c4634cba928f231a2a0fcb8328f22f9a9bec4412829352e14b937d283e352c515541fa6fa507c33b845d148e50c625083e91a1612141cd834f294550ae5058a1f14421abc25083e90c8a21fc2d393bd1a15507e9be8677052e48d41339419854617ec2745235810a12ac5058a2101c21abc91a537d88820a5c9be8db31a96305ca0ad39f01094df633b845d08820a5c9be91e1280f4e7c6078bcf184612841f486af080a12543228e7910fe1f0c2d38dcf06ce0e7a9bec441010a4df474c53f7816602dc046802f002d4ebe223942a926719144994c4fa8c22ec49d78c4ea7d303cc242839f0736174418b4dc79b8e27c29e9c7a923ea342a9e2c0bb0186281a9d9c80d093a4ae61f68d0b090a1e7e9d9839a852f0a5c94092b914d50a5e3cf9281052e2ffa3cfd2810f3e32a240ac8152603476c64f48158fc24db4535464f8c9e20542ac52278fb64c0492b479f889a4a04535825f193e19069be91da84031b5c2268d530fd21e743f087db0fba1dd44d0866704a60aec06182310d06117c119868705ca03f432080dd005a14b40b88201244e052a36bc79f0dad4ea6226939ea6db02ec8f35281a6da097c22a9281273f354c9bec7e125464bd2940c25f25024b2464946d7889a354c3ef92610fba1dfc4d0849101c20ae415586d6a6db4a0452f844d0922354c3ef855d1ff6295a9a6c36d07ae0e7a6a1c25f017652d236bc6af24f6350c92b829501f60a4c36486410b1602fc03586d7024d4ba624c83eb099124b6042892ca5034a04974825f1c8e4b245f752e994ae2874960c4950c8a49ec41c87cb1ff54a066d99280a53b144409c528194224166523825f259231aa82ac3bd250141362268d529cf312547fd4e558e9e545a71ac49524f5310671a8c410aa62ca271ac54f0a9a2c7a6d3c25f1d891e7e129879e8ef3067c82a42318cce)) (q (ReplayFast.packedGroup 6 0xcac6a987dd022e09b480cc4bd200509b61958117089a19dc25986c10dda09b44b18261273d0cae195811712710cae1959018a06f26849b15019822e26c42269358a00f1f748ed89b0a007268438389869fcf174c25093d11a913cee21c803c8657045c4d88f3b0906476c3ef855d091a113419583bb0cf31284323d40b08190cae8ed87e125461f741bc802b8c8e101405d844d09564bd40688d4904c219e400e87cf065600aca7382fa9e7718fc250811705aa270436a85d327c13a9e0ad81ea8fe3124422692d68f471e8c3f84e6fa6ce09226fcd3a1079a4eaa6eec4a10ba2073429283a084db0b1413643d389060e7c1f3848307a5338e27d91fd24d510d6226826108692bde130825915ed2f0657f854f1781300e1e78ce28cff19fc20749ed878e300a4f1c4ab17364a4c6104835879a47ea3fec5450c2115262a793048193174c96740b5816a032414b8a2b052e27b414b87fd182e0f3433b85fb0dea095c6148d6d0c7e36ea05ac0b50193095c14b8548816b032405a829713c6095a05ac2971772377402a9475016a15dc1fa883523e6494c0d24ddd852e37743fe8c17277230a26eec297181536460a781a099c70f0c60e4bb994b23042064cbb904ae128c14b80c9096602146278c16819317ec14b8677019209e443386f5205d032612b82970192152668584870a922d4a064c685052e03225dcc2971772219c33b8279052e364414b82571b6630344f1c4b319c6278a606c6850ffa28ac97a92a30fc20acc8ed8c0c9b2303d416990231aef54fc5cd4bb9852e30d412b829719c62ee434280c994560a5c43480c89a974b7c15a8dc6819302ec14b87fd04ae305c2478e990fc24a8c06b803f11b2237458e91330e5603246054c4f9a824ae2434c2611639219e3f589d904b22bca3fec085181d15262a483e91b211ea67f881651ff91cce00d86418a1647422dbcddd205d16b61828a4e8aa70eec0594549894633d42e984850daa0f4e9dd83a085673a6404242979a9615242a9825f0512094c12683d3052e0c9c12b867701ea377437a84b3010a4ecc1598c6910c227f42db906522664d9c0278093241e0c9401e45538a920f4c14b82570cee154c37a84b3064e128c04285ad148e0fb46858485073e0e6c2e683168b5b12cc22893b30e66313a2a9c0f5205e09a46bb42e390220b8a2a5c3cf03fd152612b8ce307a61524129825f049a357c2a5886910ce52a4899454b84ae0a5c2a98db324ba152a2a9c3d304ae31a407a82d310e221d489987a913e9152612b8d550a91152e4ff93b913f91526320825719c60a5c2288e530a92313c52f45498c8203d416983d3052e095c7299023209617ec36085530a9615243fe90410c3e189482385ad2089154e3608553208519061e992ed0c8137be3ee94d49b8f503497a84631cf535d60ec862a8c830a5c320854907a617ec6ba47fd8bf6058c19386c106620ce41e4903f1d4e06649e48fe7208a16d43fe921b29ee3cea6bac22102c609a4801814f1fe648ac5b3d2552489190612b8ce307a60a5c22882691cde40bc81486270c8237dc627464187a609a4813825719c60a5c22883c30c821d2c01f8df920362d9a5ebc2b91619283e18d94d50fba1efc9d148c7810a2c9a3fcc2cb25c91cce15c808517c119969e5879a8aa717ec82586270c36188482090470ff2411220dc49f0ba64d321e9c3d313d219dc14b832704ae2f5c671858304ba154c814827907a6497412e8553064e19dc671858308a20a2450783ed1a16364406d8dc70e650f4e1e98257052e352c12f84511bdd0f4e12f80bb052e0c9c33b825717ae338c2c184510aa6010c99190290e96035c6ba841b0cca09e4396920906821b041e98203206e40640fe876d258d0f4e24d83bb0992109c6718bf9118e23241e583c522662f845f2809307a52f5e5eb825d04be27a25ebc29704ae2f5c80347f987860f242c485b10ff21f5c2f5500793d211442a98d551cdf297c51eca57143a476c51e92270fc12f5e14b825708a239bc6f78bd7168137be6f78b0c9cdf11442a980430e9635d43208e6f24ba2efa737c45117ad19063208bf49bdf0ae46274b4387ae4ed2507c553064e0c4c8278a0f1cde29441828a40941f2d0c5074ddda07a0b748094d91894633d42e993bc9aef0b4c729904a99c7126c36f83f709990a5e671829704ae126c9038a3a99c70a5c12b8ce30936481c25980851b66311a671c29704ae126c9038ce304be11546274ce385722f6a461c5770de90a5e6a5829690bf05bcaa0429790be0a5c12b88c310ce21a40429133287a28fa461c25f08aa095c4618c4f99ea036ca0648c38572338c46188c1189e44ca42fcd4b10bd357e16b82db2009352e6aa8256920b1e6c40e928f0186476c4ff485f852e217c4824a3d93421f746af4905889a352c12e89050fba476c25c89df091e0154a518a3c920b0a244d08a1d01c203ec4f480811209352e6a58d5fa3b6295a6a5c2570cee1f743f08d4b0fb628bc31f8d9113e9352e4d09257143931a669d9030989f0144064c0c91bb930fe097812d0541217e42f825f089a2f5a290c52106312f5e6d992f525461f8474c91db18d5284622f936d0e6d217e12f844d0c82097c5e746418c822fba14bc297187e28cc12f885f14222f5a61fc2971476097c3208c52979f0ae494c4bb9a586) (q (ReplayFast.packedGroup 6 0x3ec04088670fa61ac4359887510e2495c05f80c1083a1f7c2ae867706060c2c1848083149a0c741ee8dbf06462394242859f28ce005c04a863f1b56356436a408390de21cc226848f09721f743df808327461bec29485e5147a299412e947513d1219e1b383691b7e293240acd4314390a2622682888fe31134015852b0d061e3c24784b90fba268440a87c927721fc240ac02b0a561a0c226878f0513123c25c87e12546350c14447f194761c1c5ed47c994ae1c1c5f7478f98d6476c3ee89a10eea2f843838a468eeb0ae45f046d78d0614ac0158e53089a08045d6848f09721f7481b8a088d070a8c92e852b096609b410082a3094600ac2268677175a123c25c87df0fc215749518d43176e1a0ca3586f50c7e47942e489ea8ad74c8499f89f88a5714ac151802b04da113425984ab01ea047c60b848f09721f743f092a30dae1aac2418c2927721014605856b014e01546df8c2106d21f4c0708a0b10d24bd22b5c4b3182e113424784b90fba30a43ef855d081a0c2c18193b91816101435588dd11b21b0433b84ab0ad62ee437a83cd0eea0f7461083690fa603845ea4775895645fc7c6837f0fa6037c3c7456b87ea0d7c2b58561262d1b5e136844d096600ac60b848f097219dc1518c290fbe1574251946b0c7e1b4437a87c90da917062b587748a570a8c136802b096603d408f86b924ba30a48ed87df0aba305c251844d0cee12cc60693b928ce09344338c0b0c7e4b742e042a384da0a8c40a8c3a854714ac3f886d705451fc6248844d1aa61f7c2ae92d704da30a2295c52b0f1711346a987e12546350c24887df0aba4b5c52b452b892211346a987df0aba4b5c1368a2104f611346a987e1254609b48dc8491089a1f7c2ae92d70a562e423bbc81105c91dd62b084fa8dff0dc4039464f880e503a151c44d0922354c3ef87e10aba4a8c96b8d43142508c612e83aa805700ac136844d0cee12cc11886f50c9e0a8c5328a5723b61f7c2ae8683143a27d4064865f13d11a0e94f863f28cd0a8e01580f5096609b408f8231089a1a0c15191db0a963262151c2a300551a0e22682a323b607fc64c8c53078e4aac640464f8c9e1f7c2ae868314d61fc452b46838546193e226840b9aa64c02151d36d0fc108c60158231089a0a8c6a991db193e295c12f8d4b179e2fba151c0f5096609b408f83ef0056128422687df0fc2157495182a32586171c241839d0606350c52b935d08150a8e3f087df254600ac6a18a6b0546295a22fc3a1073a0db41ff432d82b2387a015c26d089a12cc07a811f08be00ac8ed81ff0a96233c4688c0507760f1c60c836d063a52744728016805709b422f87dd0fbe1f842ae92a3065a28ac1e7837918521134246802a865b09b451587dd065a03843f092a3134209b407a84b3023e113405d80f70102034401f943318150cb6136823101ea12cc08f845f0a560cb45ea402b8056103a196c7e125461f7c2ae87dd0bf60de4226867709661bd4196848d081e103431f8303253e4a545148c1f078e00aa295c4910fbe157422692d7065911861b683b488bf09b45ca826d01ea12cc08f8c350fbe1574250844d185212341518c3b0b8e4b0c80c840e865b1f84951844d14422f3497a826125e108ce2e986d4846328446b682018462094c22680c30576207417289310402199c0f68233097207fc231860f25f2117a119c66701861f743f089a10eea1f6c9d080fd04661a1c158802d0a5a546c3c54231889a1a0c12982bb046218d4061881d05ca080433384ab142e12e48ed81ff08c6118422f87370fb61ddc37f868704660cb4280852b02e2193a50bc7dd0fc226843ba87db142d35b6508826d1456113412c92f525461f845cad1db185128468018a1104da11348218b951ff641143ef87e10aba4a8c6a18a0713fe174c6b6848d07764dcc2065043a00628441369043208b476c5db5043972a1f849518d4313d53fee2268ffb04be4e7a5cac379089a2e544fc8b91091a476c3ee87df0fc21574951840f081a00ac18183c7252a2e3a7f3c6af0922354c8f786c89adb174c2508fe71ada4066241935c881712342054b898812082a508c4a104da113425980f51422171c80c8b890d0618fc36a84832586047a5c4d019142225ec81f8e531712282412f9298a07f4b0c1b884850906171c1f7839d19fe128436a93bb08f2085400b82a9054a01440ea80b0a0332844136901920064b0c24186670b8e128436a8a2b0c7e48da80cc26d173528461368a1114d640647fdc201089a354c3ef855d09223fec4ff501987a62882801c0f5096609b408f4a1184da284241bc5cb106d2846801844d20324a8c3f084b923b6118c6138a111769406605d8af525ea09645cc5003889a0f4c9cf825f04b22e422bbc57706b509b608b826d12710f4e226832b9aa61f7c151c55d0fe109b625982d504da17ec15181171356128419586e10b8e49bc1e986ce8657045c4e0832b12f6475c4d8432b858a099c1954ea9a7f60a82195c44d1382354c3f092a3065509b6754811704da24e2159d17f0d864702136c26d022e11344d891db022e25ec12c93e484db09b433b84b325b21bb49f6426d822e24e4136811713560f34159900320321f72801c117089a07fc3ee9003056a1f849518267065702ec22692f501a2098401f91ff12c509b608b8939089a) (ReplayFast.packedGroup 6 0x34521efc3df26c93fee13b813b0f12068a7fac6db09364bba78dc2cf23d53aa608891dc8fe3127408884ca8ccb124422786650fe13a9e9d086af055626849484e538db24bba728c4590db64a2a051c2d1014536fe22583cf0c26204c947854a9b571b4435086a30a664c5a6afc0bd04b2034a69dc65d0a261a82434c3bf297a21a43ee4c6998d234ec6af90209b3b0d5c02f446d880e102423e847f08d9364e2c6951e9ae3139c2bf4d6d8a6e00e26a5c5cb073900e601d8161007210fa6a1c1c30a4d34fe80281651fe9003e0078056993718046e54c818bfe372a60fc35900bd0d4e34e83530b05049e31a812683eb00740fa8048983306dc92d4c0d8eaa1d84604c14b000e06c23f8c2510fe1301612893e280db02dc05980f300a201b2601c55d0d61028e06380a301c6042a5f2d3790d612f860b4817b21652f3e783833722ed2ee622d845908010dce1b983b8972b181430591ce966b24943ab4a3d8a9e2c12518d507009507d60fa8120942f113478d4a119422447c30191189423181c30291bc81ff038406182bd01fd0f56250836d07aa368a4f6c02713c700640244341882e10741a0493182da54ea327c4b101c6193a482d137044a44a2472c44d03fd236e88c915902f2429246bc17d29ed233e019818f00b921ce83c908902e241b2083c0e3020d21c635c86d290df038c0868cf490d71a4c31448698952123c9e04867893a046c26548638222476240ac33705f51fc615b92d48f930fdc9b440fb81c20ae407d4233894208ca3c7cbe50572308237dd28d0e0d1b5e7298e508d67045c6d946b1888a367234dc61b1ae11a3e095886a8d1b114c9564683864e4e0a33cc4a3270119a601092188bc711249a145d7892e34fa2e6c62f072a18a22e1c42726f509be13793dc8b77172c1d0459f8b960f9c1cf456f8b965252295c5f7077111e695381fe88c715d435341bd8ac61a9a064d2a501a1010607a84b300820b5408f802b037a032215fc51903224ad2064c4a1019229ac534865b23ca174c4fa40c9889e0c2c23191db0fc24a8c97a824d04b60afc5808bc901922d32231cc9f24ba2eda185c44f04a20aec6e342bfa4ba14aa0dec0f50966010416a811f037a0c2c15f440b84d615ba185c6c10816167c5328a571412110c15d890508c60b940f6830a88c71b042cf8a09049e0c2e18589e888171b04227939f049a096c128852b16024e345a642bf81ea12cc02082d5023e00ac53486c1089e4e7c12682510a562f1a0dec1bd00810a969478d528533113c1289434837b03d425982d5023e40fc07a84b305aa047c0a1802b0532102c0de8a6714aa110c24691db0fbe157415241bd81ea12cc16a811f0532102c0a1849119fe039c0de8d530fbe15742318a57054b33fc1f780e728ce103433c863f060611f4241837106de0e7423c80170b86172c15f8031009e00d492d85bb041e0a9415481d70d1e18ba2ddc21f0d42081c2af84fa88c700ac534429981ea12cc16a811f081629ac07a84b305aa047c20586f1028633fc0738299037b0fbc225844310c628c415f94a700a2005c1b881bd00e50a662488cff07de039c6a987df0aba295ca33840d0cf218fc181847d09060dc41ce8479002e170c2e58617057e529c0278033006a00c4ab2925b03d60a6410f868d0d3610fa0a9c727254626843f081528817113c05d840b08c5167e135852a88c7034c068824d04b60944231440b889e4a8c3f0840a88c700fc67f83ef057e14ac09581290342221a184c30918063022184c3cf13d908b6248848d1935054ea50846326410106020802b0612045c61c8a2b185202ec227848d23b61f743ef87e10aba4a8c20692f501a20c0c94a803f049a128432d91e50b76173461484050286238407386b908f24974a538b9b04aa2c749a880b118160e4419b89e30912338c116856502a6364a184c04101ea12cc08f84a127fe0a8e01589be80830a8c08b802b00820c24295456f8cde087c35086a30a3210ac22d8247249a4ad22b5c57306bd14ae1018f690596387c2eb8c3f1d510c26126826b144e30dc0dfc44f273d010608b802b187228ac05d844f0a561f8495180d1007e4bd412687e3101e1f7c2ae87dd1342039c25983090de630ec46d88d711ba30a45cd8c3509221014a33840d04aa18fc28686430606007458e86a1252a06fc59a93510a8a308415a8c0b078e15ac02089e30c22037c06e86690bc61bea184c3ef19fe02ec227852b0fc24a8c46c830901a114ae8ed8d53184d0c2601f82bfa94e02c2151c2a301ea12cc08f8309057e039c10182a50d7a120c1508267048230fc2508f6902b206f417986ed002e505c17e936b07410c2649c89c112f614ac18489628a57113c12a939e837f30fc0df430ba71a27d2184d38d27c106fe2b2856f23fa0a9c15281bf040e1e22151c0f50966047c01582a281fb02ec07e42a3858208244df4289889e354a104c6e7281103061658ea70411025607393568107454419b915c80571a0c295802b04da113425984ab01ea047c3c7848f09721f743f089a125461fc414487c9080a020c355881501c21c1c07d87d30102219a041c52b0d0612cc136802b05461b5c07a811f089a1e3c24784b90fba26843f882890f921f7c2ae8143081a11343c7848f09721f744d087e125460a243e484a3102a12ac20280e10e0e)))) (q (q (ReplayFast.packedGroup 6 0x15de2bb88588b530f1c427457799d2494c2bb810d110915de6749253272222122a3c90311ba33a42a3857710b233fc226887511fa4d3c3ee89a1250a4a0c44245778aee0a5a2a3c2970a8e15de48c83f19a820fc22a3cce9052e237448188bb10b20fd467f844d002a004c2a391db269e23ca2a3c2530cce0bf43f087db25461a1c2a2835f007e356c43a43f185fa0bfc00984570aee0fc499f44db856e4c6a17cc08511ed0a5e47d829705f20e64a6383f905fa1bd465991a885f3335417c433d878e50143f093110fbe1ee4246844b06360da4182833d141d0be647d8399052e108446e890305f21bdc47388e3122620f4474822d1242242c1e394b70d5e0aac3ef926124f61b2432486430b52227c6eb85510a8e182c44984db02761cfc09a908491c713d427188fb07320a5c37b86610842238c65d891519d6241a471c8fb12060e6446e829711ce0f1c47188eb121a1534a0287e110da097c20f48e392060e6446e829711f61bdc47383c728c610841558491096e1f7c930927b0c8a238c2a6918491cf239c48d8911123a24241e194050c8a38d43ef4dd78556461247dc4ad04f6101c24e88fb01c64c8c2bd4ce98732248a47dc399124622149728858908f127417e830109e2138c67485d4852f23741cc884710b212b413d8407093a04646eb857b01c60a5c491484791de2464423890308964d3c3ef8c03121d0a5e14b8884908f23741cc88fb10960e6446e88fb0b76211a47dccff11fa23ea6a5c3ef1a954cfe02b835c9bff038c99f45bb89420bf418085ba8aef0bf417f845707e215da689c5d31a392ece2218bb28c9f24242c288e2873321641cc8dff1206045c43a8919089e09d447a89271a0a0bc437382b51a26193c202890e9a27045c9188d0b110a036c39e464f924e124448f83c7096e1f7432788ff06d221a46e780db1a250e661cc88dc998b0bf418084a119894cfe0868d0aa66f124c483531fa80626c24cdc3c7133537fe1cc87c511b90e661cc88748c9f1abc49342df849e07b416f4399a63e193c1cc46bf88b21b94957439985561abc44282b9250a0384723873d0e6a094412d891924c222ec44c890f08c6125448f86c90bae169c47f839910b1193e27a827b09e24c7c36086bf0c9e12742508919121e23fc33288bb1bfe116c9dc88ee8b0b0fd42c2531fa63e221499189269a6734cc42c532390de216298fd28513421f7498f891923b6243a98fc92720b2216298dc0e128050b9e12d82e69c6b498471a48e1895a23826ffc66f0962031c6ff45ed88964c7a2f5c5eb09aa17b2987c2b917f14a5e2e29296a61b1e4c3b053098cde1bd2982c58d29c92d662228b590d61071e0e386150fcd4a9605e8259296a4a94a5f53018dd64afa979c54f25e54be6096812b012e0b240f150b382f242ca979c3c7142d4bbe9778b7896932de45a4897325df228445191b890c710ac164886293e7094412989f296934bcc5a451e7a3ce1e626e9cdd301ad2d269778b7912e629f45a48f1f16ed2d2692084b3016a1b8ca408b49018627d4333825926464f648174b49810a2d22977cb7925664bbc7288b76a5df4bbc53e92f1a5e24bce08c8972a5e32d4c14b8972a5df1b8c08d82c505e949b60b390f28caf195c93644638cde09c423152ed8cde15d413886a6a5cb046405a4d61817a199c6b093451ab5118e22c86e508c5499622c9264a5bf0d5c3525241a4822d6a901c49d24054b6613392b6822b04543e452d7825604a40d1404d888a0c141de831b009925a64b583c912d14b5676a8ec102ca3ac240ac01d10294b1e00980cb1bfd4b0e85c817d21554aee8ec8ec2a5730fa41cf523b80864c3278ac3051e292d6691d80d496ab2d541e1930896ab2d641df8b54a55b4a9460252a9810e1c943a94ff382ee3fca0a6c0290a5a05dc0a652a7804a052a870c52d005a438234fc4390d3d4a6600c838510294a4e1c289948f471e8c2ad505982323c7a47ec9ab11fa2b1416a929301693916722916c91fb26ac82c8c7d11fe23f48dc4807813e201a949c02b023231c2946cf1d066e469a3e1c7c30d614a2e370948ca50f025c9c74d819ba237341128d80a4df37543618deca4db1ad49bb4871893e174c43847c38f861efc82a4af582260bc2517c25f145e2bd2935c6e30999494e01580b4a49b196c36789671a7650043505237808236ca91ac4590ddd374e9518dd2a467038439e4bb997720eca918c4a1298148ae24f85d32759489e25087c707413026097812b048120562818814935b14bc2c78c088fdf495491489ad09aa1fba870c14b2a0a155a7ebcfd71f9a0cdc74d4ed1a1c20cdc7684e87803a3a1a90cc02b0109483e28985d4a4174c3c25c4a8b8cb609dc9eb498b80fa48c40d845a3950e2a0c5478a8b0c8a168a19ec38d0bfa0cf206cc0d916a525064a08085131548162a8899ca3ff0e2c03b51fb825604b40f342cd859a49b28f0d13b2122059c86251dda31e19ec8c251d982fe05cc837465589f615f48fe8655040e4efa132c2652466049a8dcc10d020644ca823c49d02321322082c49d298101be0758105020e5224079806f295d41161e684ba854b0a9441c44cf8dd6133a821c26705e140fe16482f48dd3116437482750936347432d8d3b1b5540de3759438a0330b2408782f0a00b1f7474c4f1b81d63c6a801c5c90db2) (ReplayFast.packedGroup 6 0x37042288dc50aae1b0436a8b490c2e1bd22abcdc916f21bbc36186171b79114613e821b1b510ba60ca8db902fa141413e8da915de09cc5a981350e921f6430285291b1e155c134821b1b5a36a4240847f1b8a0ba45bc82ab0c8a2d3c201c20f05510ba62288dc9196211fc201846f0d821b545a488e513e22da45e18b6d017a476c99887dd065e0ba2472c3270b8e18949ea8db7066236d20cacdc904fa36a434c81951afa0594577819f04e6330c00d88e51b8204ce42f874d0e8204ca472c61b0dde1bd43608b48832b36b413e8da9032a2bbc0bd8cc3113608e46d882d904ce2d4a13ecdad1b420b740bc8ce104f90b5e20484070a264fba13ecda102f22392111cdb105ae093421784311b4a091413e822316f523a630781f291cf009c02448e5a9fe33ca471d52d11c31d4c392808891bf21fc60b48bb8716395a458c3871cb5227e22292ca91334864607479f89421e7a445c88b1f0e46a41c391b091270ccc949488d88fa0ec2445c88b23820e147c8488b87060e2c7c6487f91fa31ea439cf671ed60e0c7b24867864e4f5214ec58f2a8248fc0d8429b853a0a6a431c6f50de61a4436a47fb8ce21fea430c49d286d2156a2b8138909b11546af404d892601322ecc4990bb1212e2478bb29093070c7894845891e4cda41fc03f1d0d20f60cf8c1e8fe333bc00a438f80e20e3a060d1fb01811d668fd926282bf30240af467f88a62232223c4470cfd1ace25093e88d07111c9b74675821a02ca327c3790d05176608c8c4e8b53113c6e345858926508a2a5c44b0a9515ee22792f485c7038424882ab05c515de0ad82488a8f128418c44c38b1e1d640d7446982de05b496a4399873211a478c8187030a3b1a234c3991d8242ac0c490b887330e64234816f02e23bba234c3991daa05dc879439982da05d40b98ede830306041cc887302da05d4840418188d24b0c0bc8181216111a6836906b030e41d21ccc16502d649b2195d01106561804302905c8657403c2fe900c85f34744268952084db1c8c38c42578d160d1204acaad154e191455540598b1e0a140d74015802a095a020c6450829005604a8059002a01041cc82f90d662134359844d10aa0cac432904d0fc24a8c136844d06564e7c6af824d256e22c217cc041002a0be4136839900b2025448192d90b51108613692d885f30e6400a82f900810e667cd805884af0e6448c8399012a0054020808504ae005407a8059008219dc24e84ad09ea13ac4518f690cea4b1c4258db309860bf4180839a84af046412b4399808200540158420812b025400a804107320b54210c0b510b10e6646e80590d720b0470688a2812b0e643608059012a24621ccc0150056010217ac45710cd0ba633380bd0f9d005600a888511920b3c69940418082016204ac8e1204a2152020c041204a2162020c91910b2010499480588083010447f89230082216417a891f012a138c27884eb0bf2240c1df848f06d2005417e82ff1192237425d87df0fc61ee440783990b4e17641c681b51966071422d842106b60d8405482e8884315142bc861303da226204ac01511920e6416084f109c602542ea4399802a2324a4a88a285eb221448180151246010442c858511be0bd41cc88c908422374020892310b2161446f88ff11de22ec247844b096e1f849518c0510e910862c28875089e02ec210854711fe23bc9a7831b0fba26843df8469010224022a3c0bb11fe23bc44c848f0086096c8e944218176113c27180131196233418d848f269e1f743f089a10f7e4c44234808112021fe4445805d24b6010c97e91d307e3061c0c08eae87330e6446442f591fe161446f82f512050e66373930a85eb17ec17a87bf0fba4d3ca02844b0c9d0bd62f0858520aa23ba174c1b509d6004c3fc81e7031e0582020c8590082016600a88c88083016402042978aa24bf2020cdb30082221202cc10d1b6500561cc8923052e0e6400a82e90dd6046c27183f1257e13ac00982f704e6085c2c0826702c2004c02c87e710890ba648c801505ea0a5c48182e90dc2128c015844d01c23574451928b0b761aac43488fe85d30bd407082e9124e21d442e88ba85d30bd414b82e90fba413449342e9805626841748874802b247c17a8903002a0f1c21088e50fba26849d088ba884310844818015078e0bd447287dd134221d414b8707056a21fa210c903002a0f1c17a802b052e23943ee89a1107a20fc1e388e50fba2684174c707056a410a00ac919073213d427182e90cc200544878645124d0ba614b86e3052e046c1cc849d286e1084830891f0a9a23ba00ac29705ea12cc042811b04f613d400a901d041607e61339278802b40ec13d82fd09e200540fc827d050a0ba48249001205a087c0e081c3058a04ec9138af710c10bd644282f5052e240c2a38577058e038c258827b080e15ec25085a9924e22ec48c887511fe243c3338259077e191451a4577852e1b84087903e8a8f0a5c37588630fe10bd614b827b080e0bd4256849d02362214071857b10c64af217ac885052e151c14b8399021e1bb417a82c9052d151e25194c0852f0e6414b85470aee216467689188aef151c67488dd120615dc44985a8907b4e8442445a98b52113441e81fe912715dc674844d11ba151c14b8903198a20f4472934f078e23e241ec87511761f84951844d1809)) (q (ReplayFast.packedGroup 6 0x7b453c4e878716462a735c9fb060a27f2385c963203625ca349c69325d10b7e2a4870b05bd20ae28f94e0846307b412e882b04611b7e36f8ae085c70ae41714d4587623512659c6d91965248e27f8922946b097451a49f385aa27ca6b5c6031ad513d617f84f4923b006c48e49218716248248dc66b123523de16888f691af141446b4d6188aa3582037cc3f00dd398613b924c9b3b065c6ce4a3d8f220d8a349c5cb147910664d084a90832495a27ac4e309ea1a4a6bec2ff060235f26dbc04304b63a8a57dcafb1b6d396e16986d722d92a2e15d8bc8921f0c7448744bb8db22a2a1d6c3bf09760eb23e0c66f04d61a9225dc7c10975395e1d9801495f7094412d8afa9b4709ac0ac44998932368a71ac015294d0e061348380895312a49e04dd7a6fe087a6e5c66d0cd64a5a349c6930602506c00a4dc9a7723182025c55b291e012a6e3c251049e27a2403c1c9039a073cabd415985a209240ac880681d703ac16791e89af735ec5704dc58e4a021a6bdcac514f635ec55d4dc182ae068a6bdc5511af536f62e895128fcb0c6c1de87e49b7345b416d913a9b6f280412789e0852f0f1414b4da387d6368a51ec62b098a18a23dac29700861cc639887b4848b19c412248b5947a2fa2258c1b509624dd40f481e3085610f42f888b5007136d623884830da136c630190fa9b5b11cc241839a9b531b741374da58d0a12e26d0c2ef2061363e28c85230d4935f61dc80148bdb15442f64d658b7e06e40e44d638e6a498436348b5a52e22d26afc2d525c93566063933a9a8f126c935480d878a0984406829788a6010c14b4d33823640da67fc3c929a933ce1c3887299df113c9054ced88ea0aa2675c667142d1ffe0b887fe99d300a429694908fff1ffca864429884e10a42a14ce18d720aa266ac47108ea01ca666c96503ed244619b891093df064429b89ee82ff33340bf889b19aa43dc0b290ba99ab059c8594ccda11642140c2816d1d7a226c83b4cc382fe422c84281851d7905fe0bf8ef702f23b8a0bfc17f27b532ee392876a87630bfc18083b100292d9617f8301002a0f8c9cb469f884e1a7a5aec6930c5d2d5e13a9386913f124c44f4b5596aa2d945ae83c916ad1a4e2f980150d251a2625486889967196ca164cb182f6447a3d4c7a92025031604f80c4989f113425b4c1f8abe47525d9c431085e09125b4c3690b092d3e1129014854f039c1534b4b8a3215f224fc5d3093e117a57ecafd02fe06148404afda1e605ec84444cd899248d42664af78922175c1e693c295e744d487982d9228127ce48f9215146922c645889f3169528d612d824f1409204607082b910220b82507c4a323c927c606382d1276127ae0718cf49317055498b8966867f114c98892a3241a0cfa491c5fd1b952486284802105f5247e48f89d9242a279248fc91f15e6096458c491f84a2485457e407980f21c4248ec50503064742488c1771221246e329863c922b127c1cf491180324c4a487c45b06b91a166b286850886112452d428fa2da0a3c896490d825604b40f2428f851e437a47cc8f91d85242e2d58c2a9213010c998485d81c22172483d1ef0d8923e647c90be9207077c86249018aa219fa47dc2b905762e1a47cc18320dd23de0638097021522ee66680148ef71dec45d8e6091cb497c0f948b184be27cc4f5481b8c0216241c585ae8fdf1b0c73546f988fa11bc9d2922d06960e7a26bc1712a19048e016812324aa1be426b95208f5705c43de950c8f4b1fbc38c477b870a22c233dc50f0271179e00f881a8aaf1814a7945278b1e54cc30285290ec21e4c2f34451aa6654643af4407a45206b2143c6c319ad088e3d295328263163c4c540578332015a066c7ab0e4201fa004c1311ac6085c0988d63025200241118da9080e0724066827d044604c46b180090252120423780f311d623940f340cd9b52088c0988d63019a368421784231b72061c10e82871b89101e6d081311ac6149c57781871b71088e00480cd0262358c09d8273031e06746dc8d7d1b5204c46b1842f0862108c10e82111b8a1a946d282470cf608945a54009819a0b540988d63001204ec240846f27c203ca004ccf3198600646d080cd05aa04c46b1842f0846088c0e484511b52061410e82111b8a36940048db9050f1a9433d8d47022e257a004cda1030a04c46b1814102520a1c33b827d1b82155c6be85370262358c0948da1030a0a1c33b86350812101c94b857f064e0024387877b0092098c01282212add00263b6800900921c5497145579b42155c92a885e8aaf36840c281311ac61dec13182250aad0a1e6d081311ac604a46ac82871b8235f4921885e91e7217c0b79242850f10242038537252e15f2111cda10262358c57781891b72146492d40cd9b4236b40988d630252120423f846f0422085c6d282a91b5203cc16e822316a60ad409d88f311ca330c0c289d91606254c58a80cd050e04640868b1714de12349b0932091cb120423e840711c923ce6d48da51b4210bc2188d7d048e23be0b6822515e523ae05393a691cb00cc00b8057014e01ca2abc2111b49114609882171ac50ba631285d4832b14140b5852d0ab104c609881c503290b5e28986230afd09f629882d6832b368413e8da9032a36e40be8aef04ee36b413e8da9032a36e40be8aef04e6372423f846f05d2) (q (ReplayFast.packedGroup 6 0x12c400c807109660fe41d2899520be437c03380750e3248a43919533231a0ebc7e28a2d804e02224cacf7d1e0e0064880909102f6144480091d0931b3df400c9101212205ec28894c300fd224e8bf801900e212cc284838b00fe1c7438c872124421c8c4018815103646148c6861d07f20e941d78fc5004e1e8e0318088853312c47be8f070032440403883bb016202dc08b810d11260a648bb922f212205ec3d187470e3e1c5403f80750792001c4f147a3a9fe424214cc5fb22020ccc1c28c01156228b4015829918862e744c6918503121e8c94c498d8aea28cc58f4893813230f2258d1011efa3c1c03884b30962224c8bf84010c4618642fd9185231a06243fa9177245e42444b4d53911ad1fd60c494f321be006419b85031a3233a43fa90c50e2a27b40e88fc4912744047be889322ee48bc848817b125617ec0f98d3d0ecd24ae49583cd236d12c67be8f07220201c48c5898d0bf612c48bf896922ee48bc848817b2a721cca4b4c0711e0e263400c8303071614244ca807f179e1c848c288030c3a206c8c644b19efa462c1c38969132a073419984b095f70cc457d4b5d80fe48946404afb870a140c03b498d896610048bf8387125726941e789948d770e1c1c2918b27aa45da2edcb5d0e310dde1c3838b22fe03661a69176813f07647e24071813e263404f849d00e20ddc06c92c500be3c1c2ed91010d762bba2edc49d258a017c783827b036a440486f85db0d7705ec0c29091042e44ea2edc5fb248a49549149443035a06bc7e2800709aa163c0a58903231903662ed8f9b01b244022edc49d036a52542ed929f043a07122edc0e71c96393c924851f038916b629b9268896348bc8bb437780e24e344b9409f8b5a0ddc038809f1ed225ba04fc5db0b5a01c47258b71059e30fc27a80eb0d76027c25845ad80e2176c70b9101134630c42d682cb04d636e22d6cc31134626e457d8b5f27ae44ec32e92dd062a45dc49585ac96bf09dc57d4b5da4520c3257dcafb22762dc410b943e93472d7c56d492b84a22ea44958ba08bb701c413d85db1efa06d4a4a90df00ce0c343af871f00ea00848f99176931306d416082f30543083c1504679a2ae30c22edce4b1c9e19e42ed492d9b16431244ccbcf2309118e8bb8e871ef901c60388463022240f233ec1b719a9118e03889b906ef043481e42ed8796268a11fc2b7177d01c603882ed06ee127495f92c50cfa22644c4892d08b2118c337805f1e0e24e411f897d92fa010c4a8423f9d8a4a14126825b0e6a1a8c4ab92610c7e196c11f8960925b40f41bb867d1132262495f892d201e26fa4c4c49d258a4afc5ae846313112d7695f905491334afc4a6467d9cb635dc557464b85763c4a291c27922750dde81e8377113219f48808a33168219bc2ba827125da4f5c0a792d727e610ac0d385230c9602b431b8b5c946719bc135913b24e206140b68179202116b651f85ad1465226681e8adb20862db444c8ca6936b26d456d48c7918e2cf25afcc71010a329a33ece5b1aee2aa2176c071201a40b481e811704de44043e2867d05da36845af93d70c7e2fd46388a5f203a32a438384971ac52d7e5af8573230a061c5a0502d8f8a2b6a806cf9b20192d7e02f8f07030a256a4dac9b5122f02144d1407180e22d7c48b902d206e41ac7288d7785a635dc8b6506b955e40de7288e5aa05b01c45af8917206e40f408c902ca0bb021443f5055931e41260428c16a06f40dc08c894ca06f126ca1b9069206e45da807cda7243225fa496c92d1269245e8068adb14be30c45fa8ec504b6245c48c900ea01b2b6c806903ca0872f740428bf09133369c44c4b6d96da28fa5afcf9b16bd40de5628ad5060a2aea816c9bf1ecb02144d54b5f80e23d946d48f6516be19f4176901d922e246452f8bbf04aa403e7308b4096bf2d7c81e4f65a07a045c7b2500d994e48646384f65928a26d490c89a296bf045c4a245db8bb62d7c8c548d38bae5094942407180e2234c4c6c1192079251e7b28ad491a7403c03888d3128755544c948d3928626344a38c7714ca32b45fc870726be125c469498d929a26344d589c1130e24e42eb94250e0d263660b8bd5145630ec80687069313017c4c48f06928726344a19012a02b2a8c2d58aac931b44048b682d3202a251c4c68c7714ca32b45fc80851d8a1c1c655824d0e6a116433786a324c218fc11f501585a60884300918d03c207740eb8fc5218a437c0168d930eb61d3c0a381ed132526264c48a2aa0272b849878c349287404c4a185ab1295404e3ba85ab13811dd63ba8c16a0233c1c84888cf2189403e7cd8070a01b50946bf4f9b823640f2038c0711c2f26e408b903c86fb03841be4b5f96be2de2038c07106ef047c81e40719f363df48f99177004240f42ed91011efa392c72780ef01e249242cb8e170a26147c2449185038a4244038837711ae400604c87472a323f12111d05f0a3e437ca708067044646327cdd18b1952328c2d58c709217242c6074f6b947e27345b6c08514b52d7e5b685ab16bd3d967b28ae4986f30dc05a8aac9ecf05bc83b45778ce615da176cda105d9023e04780b29b433684175930285db408489d82ed226126264a98043131136866d0916c95eb0b2457a4f6595ce2b84562893315753c660b290909e2702f412f91e705c133861098ce09d8f) (ReplayFast.packedGroup 6 0x4e439f87470e9248a438f88030e0203763548c9b0ac101e600c806300f227b204fc09f07b63c1c880805306f203748bf8f7d003201fc38e87190e9e1c4c9148123029646140c4833913c6088c188414b80a60f6c04f91011e0e03747be801906f201fc38e874f0e3248a4091834b21be539426a83d1218a00a40b7814a87a31854298859503be06442d983c3a3da17e21a5c09f00a60f6c8808f0701ba3df400c837922fe01fc38e874f0e3248a409186150e46070c0ec88491f8a02c40e986c1004e018c8628b4902de25bc11183c30111048e7be8f072202463442f90c50be646348bf81c303a23f140588461074e25b206ec05306f20e548bb8f7d003a01fc38e87190e3e1d3c910871324521dac40a918502464314014816f10be463406e90df05af539426a814a8247188c7be839522ee04a41bc853703220b5c3ab832707a20bec00a84d30a1a53948c790df0b3649fa04fc3db1e0e4404029837923163df400c807f0e3a1c64390871f0e9e1c4c91488030ed64c1486f812306963df400c805306f201fc39088030e321c743a787130e3e1dac914930521be048c8bf860d29d2074c862816f2a42027a1a5d17f231646346408507043a463a091c3790696463406ec723003207647e2802700c6074c862816f028e048c02281ef010e02f406e8251057620ca1a5cc9b12461424283918522ee463c1a593ba87fb44046dc82f316a50f6e783910100a60de4848801b02f60f6c7be898d22ee01fc1ca871d0e321c7c8bf921b0e9e48a43b594f909a2134c683918d0fea07640e98fc52a4243121edcf07220242440bd801b00a60de48c586410e8e1c7c03f8f7c86ef006cab0891c868f14248ff430f869648ba14cc61d09610a4600e850311ce523c68c40719a3225940f9405380a645dc8f9807084470064066c6a91c2a239a038c05322ee0a647be918b00e20d348318377274a46148c5917f0c1207343188b6080e3462c029917705323df49d28f0700320c9c848910102f61ccc3a3871f0e2a33ec03a40538532088c19380cd1efa44043d1918b11260d5c8c283bb00e212cc02990df00ce0a447e280a907fa149c8c642918a06019c03b837f091e00847248e4d0d521c7438c874f244248a426b830f036254cca2190c5280a16448c687dd03ba1f4c148916c80a70d5c1a3851f0252166c82f81c30bba0f6c30c925b094612ec00a80530332262c8fa913b271203cc45893e091273df48bf884f870a00841fd807f09a6140c38c91852452350c3fad4e521bd1e8e19383a88b5f018c57d4561a31a027c86f40cd84463df40108299064e01c425990910a2203348c5910107f645fc1ab918511ae05f43a387490e3e1f643548d191f8a463405483fd8c320ff21fdc021075f0e149f5807e819b008419383770199088e7be8299064e44047838021044646140c48503075e1c7435480751f8a001c033804921be1c5c0ec87d91a3246321d7c1890fe61c4c68c804911ce4634188c02912063f12111cf7d05320c9c7838311075e0eec1d4918b0a3e04a401080711c9639247268e4f0a8a188c82f822321be128c03380750e3a1c64910922929ca54cc26985910b26463417d830f0a62123c22194050fba1f7c3f187d30aba203c06d8611081e18fc368931723ee0f7442743af864e0ea48c5851f02520084181917f06be0e1403f871d0e32488491482fb09a614348c794e521be166c82f81c30bba158444e8154875300841c580cd819a2482188cf7d22020084848817b024207d43a380072a950a661d7829922023df418883a907f616ba35dc06309ae00b447043fb8bf60fec8bf86230c3246148c686bb0e321c7c914876b0f463f1401787f5103702a402d47f582c607ca3d1c51f1dca437c0f981c302c6496a35dc52900421aa47e2802f0152016c0b1818f218a01d492381f287f7008435d83fb0e3a1c6491092290f464614281833105f51e8e30a8d43231a17ce86f80672a6516be1d485fb06223df401091012122162c3a387410e3e1d941fd917f0c4646140be81f28b174244288802102710ea61888f7d053201c425983a920be437c2c5917f12d610022c5c06700420fec57d8719230a48a4258953323190ea67be8021220201c4259909107521d1c38f86a91f8a0feca6f917e87f71aec03f43a98242235c0b18165230a431428992b486233df40108299220201c48c5850907161e8c8bf87f50bf6224c1fd80a907c601fc7e2871d0e42018c910880300ee0c4440d85b50b5e112c2469405231a1da42c587dd0fbe18743df855d0752103c632863f042e1a821fdd18b0a124404010807109660fec4ca8fc50d521c84401881b0be646324cac02f2972067402d48938f4645fc7be8299039a224c4b5c0ad2079224e8c5838b12d51fd63d1917f1efa462c1c585092202008414c807109661004054807f1f8a1c7438c8721243648a44018d931036437c8c687f5096246143058d8b03a64312258c53109611fd609c90908f473df48c5838b0a124404010829900e212cc3068b5d00fe463438e871924421c8c49083c30662461429887f51126067402e8025005e1e8c7e24893839a17cc5aa47f596c20734258c19d24d10a6614c83af862645da14cc29922fe3c1c8808f7d1126462c1d785fb0c4618648c287f523190ebe7be91011e0e0a64449918b22fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153450b4113a5f2044a122c2050489044e27a82c902260312491cbc904aa2d1a18dc3bd06351fae12d87ea92430064354407d831201f248dc6dd16ad240e0c7842489eb13e427a48f98d6a246a20cc0e1083105666f381588f6b114c3da40c19afa03023accd7d0eb105de0bb8ce8875b123c1d648e582e24382234c14508d11af635e93e691c325ec4df8d8312c503e605d80f891630fd49fb42a587c6026405942938f162ff205fc2b901c21abc248844323b6500c15287dd0fbe190c4d0877f24c2495c07d829505261b2405f95231b252276557802b1871224e51c8a452556292a427c26125cd105e24a948284cb0a4c20b80bf04ca0a9624882a48d8f010c1e785510d190a9615286c68f6f3d7c3db912286370c14249831a909344441c28f5e90774f3c41d86a090670954592473184b6010c398482d9cbe39cc1c58d1a809b151431f804c8e63114c3988b6e90473c5c746838b1e491ede1c5911086370c6c3db4749860a12a462546d78dae1d22320c4950c81206e2a88d729033379ca95807a8e071c0c5334815a1de450c30591408dfb06dc6f541e98dfa07a2400ca250dca289a3fbc9d3010a291a3f5c7eb04aa2e5a3facb19016a29ba3ebc9c7016a289a2f9c5f318711e8e0e887e68f1f010c5ac47579282263a3a4d54517351cce1688bc28e472b7c0428c748e07291404289d086e30dc424c4701810203f2320c49718d518f63f5891e8be7412455745eb9d463fcc81445dd933a010c49a42358036060c19c8235123916d619385808b63070c90f434b869645e477e833722dd164698b863d23bd163607192668b170bfc1808e568b1305b40b891348ac300d41dc45279a7e3f92285c357264d036606c907b1dae060c87d44ff83220d5c8e644d1a61a35aa230c5b109a616d221ec43d1e750ff6018882287b700a44f143d188e61c0a1e1c47327150ec610e86a0872f146440c416982d24aec85a4169872e05a48ec9086872f3acc0b38ee686970d2c8b883391df50d2e19883331dfd0c4613586a085f323e417c816b02ee3aca17cd08d1dfe05a485f42f58d6a50742ce429f8a322bb214dc78f15490a46a44920082175224085428f840a091a11bc33711cd01fe14f863b041501ee9b3824680b7018c02d400380f6000c03f41c1823252020a5c4590fed04e617a805e8263040408f4123a45226b206cc0d91d66062484640d982fa05ec77f409f864e0c5203ec3370521016e00c807c80a7440402d917f0272461430781310246036404f805306f23df40a590df00ce01ec38c871f24521dac18681f302c605c40c390c5227600cc68f81dd046e0a3a0a5c51f0386076492d8fc5031e24b209cc1310246016c8bf80d9013e06742d98f7d064e0d444279176826342448808139230a014c1bc8130827342448808053013e0364091814b218a05941bc813921be3df400f807f0e3a1c6490d922923a2134ca72414b8c2a14c42ca81970b66077c1e141398246440402983791efa007c03f871d24361d3c0ec8fc503a643140b282f88247463402983790272016c8c68123029618bc06c851f013e04a48bf91010c0e0ec40e1884924b639840cc8b73227608748ee414b81b2027c02983791a8604e686f858f1efa539403383d10ebd04c60a58f7c82474244091918d22023f1402d917f074e181c02983791efa018c03d87190fae17aa091c05b22fe44048c6860700a60de409190c502ca3df400f88e500fd048e8c6805306f2074486f8f7d003e04c203eccb72a59016e06c8123013e014c7be839522ee008488083790272463430c85950532461428181c121be019c03e80770e3a0c9c3a7805b218a135c7e280a92709016e019818f0a7a016c1eb85f88383027c0918139231a0a648c280d90a3e014c7be839522ee008488081c303b2496c7e2818f0d521eac862413981b2048c28f809f00a63df41ca917700420e5c1c8910106f2392c727813121be166c6a181c3230a496c302816303320ff414d81c100c253ba098c0670261048e06c80531efa0e548bb81230e3a486c2c541238246463406c80531efa0e548bb802106f21aa403e8fc500ce0d2a091c0d900a642447be839522ee008488083790b161cfc3a392550e3e1aa403e8fc5000e019c86f81d1218a0594a8b40d9a202014c1bc918b0622461430584ff01b245fc7be83db231a048c09c43db89fe248c5ae880100060f4638f807a8697076486f41238246462a06ec17103e503668c58311230a13fc880860b01ba027c02983791efa03641a5918d119e04e686281710a5a04e486f81d91b163f121a5d18b00a60c4488091850c160de42c485290695036604f87a301b10d2e73689228623037404f805306220a641a54311813e014c8c683110697536c1ce4311a31644043008f7d013e03740ce851900a60de41ab8311218a14bc1a58fc500c6542403d816d0e4244ec40182191936141c8c7434b805e206a188c357006614dc02d83ef0afd0a661ab82988297007c41688d682731634a178c0c8247077c0e98fc521be163490b8d9281bb462c880909100a60de47be81cd01ba431409191850c1605f490e85890b1a46340e990de81bb007c880850b00a60de40b286410e7e1d1c3a492290e3e200c98280dc8247027c848801f2202142c02983791136065c5778179227608e411b916d225a) (ReplayFast.packedGroup 6 0x9cc020806d021e023c373903e811f01b408780c5011e12a2062c06d021e0b1c020808f020a221c44480c4820b043c81f84f5018a1bac448888f13d2475c59d408f808201b408784f505920314083812b025204b448693a7038d01b613a827300da2d1c12682a100820414980806d011e13bc10b88c7039a169c2678548820b09d4139810500da2582082c06d00820a841398267020a12cc699855314f5041653d8b41161a292c08282bd1601154e4af808512ad0416070904d0e7a1f749fe89d480db099c020810504ea01b4150824d09de2b9c9808bff164a29ac94d8bc880db099c1508217039a169c0368a9f0a931abc5728cdb15a901b60208105022e085c0e685a709de4c043c182a1049a01b42678a5f01762d544898c8f18da22c43c78c54899f06fc3578a6919b6295a036c06d037e286445a89f6820b09d44e08105137e046c25ec94d005626e2082c04109de099c08282a1097a25240b18a4b194e133c375813916d912f64a68267097a2b8c070873d127113be2e583ab842e0732082c2a1130d01b65f8806d1531010613a8040811f023c4eb40ff8922474a020c041021e03fc631885110a6031207fc041020a0eac020810f01fe09cc254c895112e031207fc3ab008248c416a80ff008248c41d58c630a9e0b1c1268979136226dc4d48667091a0f3450b43ab80820b1c12683ab04e64e74a1d8b3a87570104082804118c6010491882d50756124e52c89a48757010491882a10c82124c35792310c8209344d886450756208493086c50b5626aa249c54f058e09344ba898112fe0f34675404184ce010207fca5918e9035656c808518dd023e58381bf14d901b60428bdc80830a84126827300da01040478117042e073427780ff288a03545dd40ff89de51bc06a80ff15ad03563c1849d1a8217644238e0b01e6005c06d8485268e529c05780b3007e0eec06a8b3916462f9459540d58952035464a8c590f1e31ca06ac5a30892035439692090a92124c3c785530d5e31722d1cc51120231fa2a9c4050892035439387290e5a1574904840d0e9215266328297188512a65b98bea81ff13bc0e287830d0a323c59e8bf119423294202849501fe315402185510f1e0354636872d0d662d0c90483bb25fa320a07fcca50d5e244c59e944718da2cd407f872701aa00fc3d180ae81ff038425589a109521f4c07f8c8306ce48f2277c9e514c2294c52d8d410bb2160c51b8a43062615441e583051ae6442c0bd9098883f26c44d3899d12aa3c52047c9bf008301b41398041011e107c5e18aff177a281c5da8d410bb22e8c5d580431bb1107e047804100da093420f8379010a1c8c56c8ad31a821a0c55c441f8cce023c0208217039a1e0c08b806d04e6107c24e8d410bb2211c70580f3188a1c0c3918b2d002e1214406934718cd107e047806d1951023e0208217039a169c3c1811700da0a84126808f083e35042ec884709de529c04285530b4513be635937116fd107e8978b9c811f01040368273049a023c20f947914ea1154a3c8acf15a235042ec854f0a922acc635804307961c2220fc24d00da0104a3c808518d61764649408fa8f2272c52780850bb231aa020c08f008225e41268d9e80832f0c139824d140e27fc020881f1041023e047894b0cce0934116d43b1361023e047824d01c20af41168455281908b612689b128f224da047c667054209344d8943b130901b6150824d011e107c08b806d140a2f140df8a8c80db1a1c20f8783045a12cc342946f105222044e7806d0fc24a8c27780d480db2b7444084b729760eec55b8ac1094201b2414d29b1496299a343ca1917f606fc54d441f845a12cc34284b90fba26844c1897727422522047c2730542093434381170f06085c0e685a709661a140478829083e2a3c9b88a86883f21945038bc1176a107c246949890cb1abc0df8cdb13fd20a64fb8b81170e29fc32292da811f12cc3428a1310ca02f494d808f15a6265453c8adf091a20a42a7872f19d62c7c06a408f8cce1244a3c8ad114ea21f42a792f319d6023c56348658cce21944f38a6314aa153c2468ceb25e624b41e6889290cb199c248947914a2277c432854f25e633ac524808f8776023a509ca13153a51e454b4a138cce22d45858bf7086a286a45ac1bf28f2284a343c4b30d0a1a1c5e189791aa61f843ed89b125920102343c6670d0e22d44a580e1057a4c7a45ad47913611a1e4c28d530fc21f6c9d788b50d0d2e765f9941f17e12dce5ef878f17b12d7e04c8e3496b32d7c5ac8be11ecd2dbe367821903992db62ee8eaa96c34bec34347f78fee29a25afcb591d7a05947644b599dc62f8484242a1858206d41504b578892103a5aad449010a50ec6354b2595b231bc0428ca4918f231c53b457b9cf615ea58fc03f25c12c6662f8c9d277231ea57dc549148329645204ab795ba0f3c55b4ae39eca2532512c0e714492ac622780bb265a5282064c44f01760324a504a4b94d221745e34a338b2a17e2512c6b9288126b60e681c902823ada3fec63f0d861ff4352499595be2a3c571854914f1263e37693dc80832754503854f0081263609781291bad09b6136808892df466413f90e892db1a643f3496b825e04a410f40c5859203124b2d02f203e08947fe495592aa48124a0c5fd222d24d6056835a921f0f74487492d879e)) (q (ReplayFast.packedGroup 6 0x3564a09114814b3324303860d238d023e302860f237d022e551802b1825010649a8360802703fc020808f022e04740098d050dce0294660808b194a06f406a408b81fe023c020801320660ad43c18117023a33040e38113041604744938ae70412040c1fa8017011602ca089c86d14aa29149dc88b1147103fe02080132272023c0208013014a34143738117023a03fc08989a281ff01040478117023a19040099033056a1e0c0898d1101fd08b62298832823b20dc68540a5811e0104009811d276d023e052804100260a8402080a510de099c1168117011e268a133c04100260474695422d845a0294020801304ce341443786dd15c9099e1168267014a010400982a304e60ad4160870713421f748ed8d050dba3272160c04100260a845fe42a38082004c53482a18dba3412139c041002640ca116c041002644e422684b3014a010400982d511ea128c08b886f2066023c1168e0b0f060ad40e381e103ae005c05980af0ae20eec01f8051096e1f843ed82ef0416282457d89e884cf2894052c04100262bd4052420998fa372464f40a584121f140528267045b010408b826f0f062d7c05980af029235f411680170ac20fe2137c4710f8d099e05280410026045c17881d7039220ac0e2422d87ba014400a8016829319f470540a5814a010400981170f0608243e284a10292043c3598e0b07760f5c00b927916be52a4057803f14be328c56d8bbf18ae321c5a080bb0aa2095433f40a5845a02940208013022e0bc415a81c714d6082c573422d84e602940208013022e1e0c250810f1c16005c93c94a914d62ffc5738bc912464a6a052c0410026045c17882b50f0608242488273014a49e407fcb5f016602bc1dd822d041600fc5628a9115aa02f49dc80ff1576095402a8a7a845b02cc50e8a57148e274c35780e1080a110c9dc886914760f7452640a5808202942488013022e0bc415a878309420524685810f0d662d0c7058481090a005c1dd8ddd062e489c2df92a116be52a405794dd007e00d421f8441096e1f84988822d04162b8453d8abb052e2b32116ca65147629342f689e88417113c0a994a1017603443ee803f13421c0405742098082045c3c1820b041235043f8849d1c16005c2ec87f1294e52a405780b3007e0eec150420b80821e0c08b82090fe212747058017295201041048117093a03cc24280131a0a1fc43c18e0b002e4d1c24091391a8217643f884ad0966529c05780b31aae00d4260843f0cc6082c0428946841731046358b2f041631146338a45101a1c8a105c64104cd082602080130dda34120a4ccc5288d043e17e9295002903de495899905da26ca020c859008203dc32d86dd1b52262410489670d6a347400984a3021e082c0e1813b0b9e36d44b5891b2006344c17982d502be4ce42ce85350802017ca2d8997223245640a491c321d234b40c284c2841334742e780130cb625ac48d90030dba126c374810f09d6005409d86810afd057e98b94b0821f4ac47f640f781ee057c087894c82bf057c07b811b1371057e15180f68273115442740f781ee06f44a640f7808203dc36e813881ef004c93c804101ee004c02092cd137a26fc07a80130082340c04789b5089a25ec4c38df9135503de37181388083004c020822d023649e2062cc090189010616089b900822702062d3f91cdd010611680410cde124400989b1127202eca5087dd0fbe1f8c40780c5058a09bc104815f24c226842028491137a26ac4c385ab1afe0f3435780e11b9e1b1407b868906ce02044d78c8d0bc21ff42138bb882bf12444d8844329421f7c2ae898d0fc6203c3f092a3262249843ee89a10176101433789bd10b2261c35780e11b9e03dc1b3808102be169c36486c50eb21784164879f133e0eec36387fd12c61a5c92842c988b647b43fe83c7135d057e0e48759036e074c7374041808226fa062cf690459010611682c702be010406242c1858208b2020c22d008200ac160c2c71299057e11680130582172c2dd8783039a07241628d65036e05049fc815f26ce19c412442c18cee08b4009898e80830104116c97b045a2702150ccab18f6327462f881b1689099e3228446845b099c3e28939137e199c12c822c84cf25ec4dc81bd129a270449c826704e70b040da95672915099e42e8986837b004c80c413980260bda083c5ab120e52ea082c4ab06fa1c1a036c66d08b606f2020d279002709d413981070082045c828804100261b34036401380821b8c0838117020a21bc4d181070082045c3c18cf508f6120415093150b4e0414242886f04ce1b8c1758cc1022e093416a82c9002611746e180152266529c27440138272004c06587b0827344cca5380af007e355c0288035087e198c58c8139161a29ec94d8b0082730bbc21a813885df35ec56a42c990ea529c16480af01660d5422e42c98d0a44cca5380af0166355c0198035077607ac21f85e10cc629a44f48a410a9e2d843084107820e043c4f58040838f123c2468c6a820f010408386e10b92086c367410784ea09cc083413994b231da083c041020e12cc08d92bd1a8e1b8c082845706a604e4834896315c626ec2ee841e820f0b5408389b504ce26fc24989b1091a2382083c0410ba604141778b6e820b0104047c5d3011e342a062c9171289023e98a806d843a0732020c06d18c6) (ReplayFast.packedGroup 6 0x7fa052c42308121a02047c0d5011e182c05247f193e62bcc85b8fbd1b1643ba085c1d702151f2628c862a8f8f150c23a47b18a060cdc0bb47a3836e01ca0b9c17321591e7e251865b23c91e2600992528f0712cc0e0466d8cd619b426784770da91bf66088a59186501be37e806e82930524037411d823a01ba2cfc59f00dd1d66ab3806e8e934b3c037437186e201ba2c8c59100dd1cf63fc806e8e5b4e3403746938d2601ba2b8c57100dd17762ee806e8b9317240374381870201ba393c80700dd03ae075806e893312640374723a92601ba384cd6500dd106e20d806e893f127c037457f8afe01ba381cd4b00dd1c06915806e8ddb21c403745498a9201ba1eac3d500dd15be2b7806e8dd750fc03746e9a91601ba371d01b00dd1b86928806e8dbf1d6403744f189e201ba36ece3300dd1b26703806e8d8f2024037468f8d1e01ba2e9d46d00dd17468f5806e88ef11dc03745bf8b7e01ba2dec5bd00dd070e0e1806e837306e403741b7836e01ba09dc13b00dd16e62dc806e8b97172c03741cd839a01ba2e7c5d100dd17162e7806e827b04f4037449b8b8a01ba0a0c14100dd07160e2806e837706ec0374233846601ba160c5d300dd005600a806e8383004c65181c1186a29944de8459208e0f8482c8119276612746568c771912125c1b4810f15c252cc9af901305822fe20e0c9bd0382328c08c8ca30026126a331c66300dd126e655849b13d602d436f449b816a4ecc24d9207021e1b1c1898ab528fa2afa0e0c01319461bbc4de81c125ca043c57041c1838204646a0831318e63164a3e8c948d8f043c56846b39a76196c26789668d0f3c6c037468189d219fe2dd86a48cfb14dc5a5466789461b52091d2550245057e33784ef0491005600a815e818b00540624663802a26b232ac0151b45191e00a88188b2300542c842f5802a0bd22f6c01527f101ee00a807a85230054148410b802a042a2eec0151b95172600a8dbc82b300540ac45c7802a307a2e0c015131516ee00a92a08b4700544f8459d802a4ec22c5c0150ff515fe00a92968ad70054a524567802a39820aac01502a9158600a94888aa700548dc4549802a3fea29fc0150ca913ee00a886a89f300542e044f5802a338a278c0151af113be00a936689d700542ce44e9802a1e22076c01501d9024600a809089c700542b344cf802a4c5a261c01524fd12de00a91d4895300548fa4493802a47f223bc01523bd11d600a84fa802f005400b447183063f8a0dac1b500dd111e5e18b990b562e3221ac3270afd0c261848c0718360f1461544218a7e091a20fc1d1015d0f7e2e4806e87a751cc03743ab8f0601ba1bed09f21461b3485243559c1a01ba180c015025a508217fc0150d9e34ec24d84591b55054e22780bb057609440a980d685fb0c1417bd04f098a46ba087c0e302224e5200ac859021e0bdc27884f909c600542ea88bb10de0d545af858b07760bf200ac01310b213e400a810d03922d7c2c583bb11ba0bf617e82ff108a21d417e8919267a1f744d08885250a232217fc859021e23fa0e4d49500dd005642c806f03920d4c1aa8c69002a0c0427c82ff16be51621aac01310b2043c17e80150602235446688d12772370c4654353875601ba17ec7f110b10bde5b2885885e7400c03742f1893a0f7a177c3311e190bb67b4806e858f028c08f4013802601ba161c1c900dd0a8e242847507ca0e6a0e5c1cb00dd0a865af80ae84cf09c46c841f986061032060c4a107d209bc323406f93ea25cc13381f900de2ddc0608203859649f2060cb6b00de07e49088a7d054648dc5b18e990fbe1574247866f01ce113c101826b1bae0b2ca1482411b1e07440e980c084cf07e403782a304ce25cc929921114f9099e0fc806f058e0a8c2108a7c83f3099c5a98973022e07e4037426796a20b0c03782a304ce2de491988a3114225cc1508a7c84cf1b045a882a312e64bbc53e80bb24ae268413342eba4e6354a161c477056a01bc4b98d5914f9082e95691da80df01bc5a982a3169a082c151844f255909d61fa856a80df01bc5a68b6b0546476c3f092a3109901be5a680bd00de4f7c151844f16ee29f40718b6b091a476c3ef87e10aba4a8c13a82c304aa2bbc206880501a20c0c31f803f26a22d6c9dc8d0b16c50b0e15191db0fc24a8c22780d280df01bc5a68b6b0546476c3ee89a1282501be175893d05d6228c53e82c300dd0bae16a93e105d62de41768b4d0546113c6a987e12546124497a80c9049a09545778b7716d600fc151844f1aa61f7c2ae8491081a2014181863f26a22d6c9dc8db316c50bb615183d316d50bae9ef8d5485930f2499a42c584b62422083c443091a041a151cb7105462d4c08d82c516e20a8c5a9849d12e64b445b882a316a61f145b58b7716e249045a48b6312662dd2162d3b312e50b061558d5102090a8e4fa8b7105462ddc24e8b4905822d444b9811927661f245b18b7511a6042453e42c196e212747c1897285470b545b889f504be0a8c5a892f116e22dac5a48a7d1d5251e45a642a396e22dac9608b488543043408180c7265509ce4b68b5884cf1f74105d1db16d5082636c85c71a2906f624882ab1021023e04780a482cb284489291cb0c1e470a089d0a7223e059486640ff82b6091a06ac0d52226446c2ff911c81ab035430486032241))) (q (q (ReplayFast.packedGroup 6 0x6140b687ef106614dc23a81fd03b606e423641fd850e339a0edc89b03ba2eca03bc1b300b2011c09d8013043a0f9c03b8853162101de0d98327042e087402c8047035e169c16e82db1c6238b428482c310a6214403b806303aa34c20d9c32707ce085c09d8059008e06bc009832703660b7471883a91a0106ce2d38c151636061c0c281b31a12396466e83570ef506ce1c1838b1a1a343c1ab8cb4835f383c1d48cfc80b3084410e821708fe11bc36086d50386002402c8e091bea33f414280670562101c3c3405988fe084410e846f0daa04a420484770276085c02c842f0862091c00981af0ac60faa0d7c013024b10bc21186a507d5016623f821d08de1b540e18129081211dc21684230a6e21c2023c211042e10bc21880471766091c02c81cf001101662178431042e084402382470442050409d821d07ce0c9c09481ab036606bc7048e251c3a37d431a8285024a07f413e87731c421d7402c41b39bda376c6ea8dcd1bca18d42868285001607f467b87a10ee6019c01082fb0eba0e140d98df11bbe161c17441af842206ac2178431042e011c123813b043a0c9c094842d0846109471e8871035610bc21882471766120423e827d03b601cc32381ae884b10bc11080130252108c16e84251c0a380422886a51bfa061c2d24451835610bc21882471766120423e827d1c06076c2c780730c8e1792212c2dd050a002c91c4047884a011c0044425828204ec0098211042e070c71e8de51c3a380416e842511de365a212c4090d1d011e09d8211043a085c094842d085e10c421181ab058621ac0238cfd1c1e019c010812504fa27bc71084510f590496216842306c20d6c4278424808f04a410b821d042204ec43581ab05860504193842d0846011c438847f090206ac15480130252102413e853713de55bc44d857f08ea00942c381af05ba179414281251606061467345e5999634a40c29500835f38c46808cd71c8634c40108067030a54cc3a188e6824b11f421683b9024a06bc3ad875d0e261e342f28d0119ae06144f145e580260b741588bcb179a2c0c5e888bd0c92190c0c287ed0bca3392023c129042e0874108813b10d606ac16183271bda376c6ea8dcd19ee18d4010828510ea09f44f7956f113637a46928025198e211c3ad87710e2607f44f18255008d21d6108821d0252085c09d886b035610b4211887186c20d6c427890290d7004c217842310d61a941f5886d885e108c352847f090206ac1548e091ba2389470c8df51b120a140b88b0516161914584486b83560b0c13e829d0356120423781e710d323ac079429d90d621a46ea8d011b1a335c14e8e4290d733f46e88d8919a2388414ec06702de0a72434c01310d611fc24081ab05520a1443682dd1b0221a2436cb0316f636041128185197d21ae6e68ccb1b0a380c16e88f290d32bc45bd825b13ed2196311905e90b3364c0138dc50ebd214e428838b1cba1b0c71848519a021b0c68b484f890211f402880a900e6005a1f3c84f07ca0f9c1f4812908fa1024216842f086211bc211801307420b042e4813b042e0874108885306c21a94481885090a710bc21885370ac6214612386f707d638a2427c47d08de0e6a40dca4f139600ac52948018066005a0aec15d0a850fc60c583f08fe3014422e83fc8fd7450c8cd8175218d1ed61138b4e87ab10c421683d48857109c215803c8da712a468546598c460732329c3bf2665171e22792ad051113ee25186d907be1b3c36986590ca61adc2e384fa8bc718fc2f147b184b648ea084c10d02111afe2479044814b25ac052415f9812057a33fc96b0cfd0bfe36d82fe8acb159440d4637803a1ec21dec3bd16d108b605e822c813b008c94e406f813a01ba097c12f0c6e11d2359c4a909111a9e32d86d90d9e32cc4b586b28b2317142c84693878a1ed22f6c12b0bd9056606381588c7b0b6488c456f899e1b4a026c66f04d626c4351804d0d4d141e2bf8662893311cc67643eb8c7a27cc48f87eb144d05160a2813b109d0f5601e8016828b0fac0a28457109e0dc691682418b960e720a2c851028a0fac2e5839d109e085c108837107aa4ba408892af208e34cc35f85fb0ade0b0c24c94db2a061a4c0eb824110021b5c8a090ef1f7a1fc43ff449987d6172c1ce884f245a085c10e812909320dbc241837125d204449578d330d7e0de42fd850690a30fac2e5839d109e48b40948371002e085c10e821109320dbc24192e902224abc69986bf06f217ec2b782c310a2141e51e861b09f24ddc40082d30dae3d8c77491451c72450c8a380190a0e2d72428d2af0d7e17eca6d80330d26075c12088010dae42da427c5cb039921360eb862a9003247c4f9863d100120ce6cb8d9b0d8636323f7c47f08fa20cc3f78e3690031fac40047c9805e0c023b6c94d06f626fa26cc51f0f9107ee160839c801748a43b681fb03fa002c26c81b2908f163c03581b2908b00a42a0885e906f03b415448339cce3994244482b83b202ca414c02d11c5207e40f86070c1a473a40fd1c10c02470a40dc2711b812066193805c9023426c19b8eba82f305e476f480d8662140c1fd4809aac2474237dcafd0df6060c83c48079cee18147384669a45219a23feccbd00b91fee055811e8ff3348c20046fb83122bf2340cbc315120f3c54141ff889e1bea06ac613299e) (ReplayFast.packedGroup 6 0x4604097d1370d32108a08bc2c3000a461c0ca8fc3010e45ec05983a7022e30740da867517c60ae456540cb864e00142ce918121fa021c02a818d029e3c0489b8bc30097012c1298259146207da025c04b0ab609446664005800a05dc8604005a07206547e190fd005a032c05681cd05863c040b780050e1e49540a381d722d608bc1139129041a44da002c50101960b0c0e68f79015a3c0400c90fd02de14c40ca8fc3010e239c1938397033644dc2848004819714041748195010e38f472080b1039a0b0c258819d0a321684028834906b20a7c2dd843f036e158427780ca824f145409740058a3205bc0ca8fc3005a021c10e8211231244a411281470e9a1d443a9876f0efa1c540938263000a19dca6288e681bb43f406e91808a0340e48c085011e0243f40ca8fc309ae49543b18171015a23a48bd450985b6075c8b54501a1fa06547e184d70ea61c543a6871b02e23de40e6801900c627b4488832722e6493c91741958dbe40e40538f011ef20064161917b21fa06548b983330a11065681c80a71e023de400c82c321fa06541938508832b0b0c28090390586073491783791ef2029c780917b21fa1b64303801902de0652284c1d103b243048c3816f108914060ec9186810f14042a08509010d140628091730a823c043ab918b2302187c87e918700fa3f0c36fc0ab207114062a080870a02142628482c28a031b9c1fa85008a8315042acc0ad207115062a080870c56226c16181cf03a21b7a2a0c08702ef074c16140878dce43040bb8f01010e45cc831918121fa05c429685fb2a121d0a043d0c10df246040bb8f0121fa021c7e180a701521504161408782e2140c29681771e0217ec01684d70ffe23943a9875505aa1c943ec8559066245ec0568f79016a021a37cc1cd0eae430487e8f7922f617ec1c280212316186c8c381950c6f05b4236c217226d0656a7781f3000e39543b3417782ee05bc87e41778dce06540bb832708da45cc280d22f039911b62fd8637066646043ab917a832b00647bc4177805217ec02487170fb21be48c0819502ee11b484785012312086410989048df343f442286f88eaf189c8c547439f86029c81c470382c6066c0c6918121820c541ed46fb83be3f0a37cd1870c36462a18ac327066e0c548b946e78e061b9c37c94db23011be687e82c307de17ec2a2862b03b23f0c6c586d48dcf43f416183ef23163c04a138d750dce17ec30d81d1230e43045b3885e8dcf05bc36cc1d121811b560e990c088ff304c05a8aa2885f10bc23f468f8dce1b6461d86e50db232a436c8ae717fe2f2426d8c9e8cfb2f346118b91184e288442e8aa688d305ec234906c88df1bec2374471a05211c475146619de23bac1c58e8285af00a416b464980ce2ba2035c06b10b113462688ee48c87018c31a45ff8bfe472c8e48601223d18d600f88088bff2e5489185fd0c1644922f2c26b0986081410f45c9a1f236c487f44f389ca13cc2ea82e88b632a2c57345a387e60fb418a459fa362182c8d742ef85de3c2c8c88337232d0bbe1778f090672464a177c33305dd167687e91810c0a461a2aac6090c1e43f22a0c82b0c5514260e880b089eb21cc1c28cf32299138e28085290aa911e6227847888ff10b420487c688df3bbc6b78eb088a31144230446d805215040a6408780c6021a228d225000510c67b58a4300562722212c5791185011600c8044848f4c241234423832219f21d0c4a10741101e04a8aa315422a9c4258aa887cf15842ce43e5903e448c89285ff2231092e277824a873f001c0fa43518a1e14448d642e9825204b40e542b1831e39a214ec65708ed0a1e07185a284fb043c0a284b312721d5c3b6887e8117022c607424f995e00ac57342218256312427a41fd913a30c20edc93904b609444a741b392fa24a20b9d07923c642aa092ced702e643b207fc5a10b2a072a03bc6d928210166160826f1229011e24083fd0951002e32d896b0acd002610b800b0d82011c9d28129085e10c4211813b002601642d8800900ee0d4410e82110d4a03fc436824707d503fe240846f0066005c43486fe80ef04ec02380590b6200249d28129081217241ca842d08460d8c13e8537085e10c4108824705390166023801300161b049d2852508fa10bc23784230df20e7c2cf83e5043a1a9437b807700b2014a03bc4090cc21eea02cc6c31ce5002e10e82170422011c9d2848108fe002c1198059072a070c2e58009055201dc07f81251c3238246fa8e13050a183c5fb412580b201dc07f80130276049207fc1c30012011c9d28129081217242df94db04fa138c29b829c80ef011c9d28059025210242e4842f086203fa02cc05900ed06be0e782c280ef011c9d2847f0466004c02393a508fa10bc23784230df20e7c2cf86a507ca01da02cc047274a11fc1198013001611f4217846f08461be495c839f0b3e1a941f286f700a60b744c8400b808e01649d2848108fe004c1198dd11baa37346f281c300120aa41428bd3056204ec3c38b0b049e002a03bc6f71c5101662d3801308fe11bc36a8047274a11f421784231be21be41cf859f0d4a0f9437b4047864e0f9c10b821d002604ec02c8047035e01dc6ed926f03660e2c67b41b3982a2cb412d8a4480ef0c9c10b821d0422016402381af0b4e05040948481081211bc0d98077030e)) (q (ReplayFast.packedGroup 6 0x48dc0bb8a09175a123c2bd41958ada158c29f41779602096c5044159802603d445389f70dae096c22780bb103a0564172407780262e44009814d16f605b4580817700ee2f0a0bbc013246e2e344fc848f079a113c2bd80c9100a06140c5863f01aa169c507416d802605b20a6cb01002605340b6d253178d05360b68013173603d46ca80e1029905b600988b9173605660f684fb178505360098b9b176e2824246825b0eed024608680908293004c0a48679229637da0a4c013057203d40a48bfd24a6250a0a4c0e7056a03d40a4878b05da17442d8414985760bb45e3413da20a3b6419b910281f3004c07c8bd282630fe424287f90771002e13b800a825f507434a8563099e1b4207cc013145230bc55680e101f1046e8a49155071621ca08bc4731bc5042e26f8d7081ef14e42fc40dd978e00ac54840cba53e039c6704089960629bc4ec8b17061207fa03ccb1d17ae29ea02bc0e50dfd01365878b11162a0c6c58940458026011424e92c51272043c0a284b31326267c4d5894d0176015c1788459136226bc182873112c6013413b897b107609448a84057810e264a00ccf19220100161f585228003006402b82d5000200148c580458dca09f2000c001230e01e40224087937e41744a6407d80261bba022d16b008a0064002807d23161bbc81c81111286039c2e8407d80fa0062022c005008a00643e2808722d6250c61f84b3038206d437483550c76389c0009187039615548c0851909d5021e000918700f3075c1614045808a0062038c1490521015e002802d8026264a00cc013207243f400c8163231600b402b8001230e01c48c0869b00f23c040b7817b030a4304097908e80f34624002850b00be418c8bd832722e614341fd8f7880e30014044402d8002461c002861b21fa02248c04019800a047c002801901c6073448190c1058643f41748f7901ea00048c38071033a460401681d91f8500b6031802d2552135a038d3a7001e042a00cc1cd1ef23c0400c8001230e01c438e892100ea3f0c03381d921b901c602b87131e023de40028939231600048c382c300e2460430d8217226e01e40c890c107b60c9c20080f722f501e630d8953053e076c345815880e31c4c3a78f010002461c002807112a6256c4ab848f089e12e43f092a3180a053436a40718a8a3c040009187027a0c5438189ed0df6069a02bc001230e00141bc8087064e032c7bc80030e3a486c3a7871301ba01c4847811f00ae3c0403c83db1f86077c8604057800a240c860852d254e001402b913721fa54844988fc3020245aa06ec0cb000a43f4044c1cd031205c40448f008197032c00091872316460404380050942109430d895d12b626c48ed87e3101e18441dd83c7265e2562065c001230e462c8c0861b0a62021c0b1869b0942032c34c856d12d61bcc267886281971a6c30d86f715da145c3804087a31600048c380050942021c22f922d0399021e30f8371039901c600f93488097007c97f8002808b044481c40018002012c86040019ef201148bd808721fa181c0f987670eca1d3c38d95170002001c03a404b81ba3de4022917b010e07342f080051f86018c1d388292182012c78090fd0c0e07cc65d8a2c809704a40c7804a808b01c47808f7900320b0c87e80cb226e021c0098005008a254c16d916b039e07548608fc310be1ef43544045802600144c980cb226e40e400980711e0243f41dd81cd0bc20b6c713916b008a16740c890c110be1d3438d8f79000a24840988fc2808b43f4065913705b645ac1dd90391c4e462c00980711e02021c0e68005022e189c0c890c110be00a43a987151ef201141288733023d045e87e80cb226e0b6c8b58071035e069a06ec1d10585032e0388f0121fa07342f080cb033606342ce90c110be49543b180dc8197021c002896280e30b0c04381cd1ef201c4860852f022e046c7e1952100c61d3438d80ca82370014017805680e3073487e80870bc200140c791cd09fe0c9c1a691810b3a45cc2818070822f3de408b874d0e36046c7e180630195046e0e6811724aa1d8c87e9137010e1784002802f03aa45ac16d81f10b3a06746c34117a1fa14bc89b8087126254b48b581d51f85032e0e68075000600841bc94f522e5021e87e81cd000a021c7808353226e05b4044c9032181021e87e81cd030a11b203ec11b2071012e6a28958800b073487e804b218218dc0ca8fc3005a43f400291872a5a1d343a9871b0e2a1c9403e860722f61564780917b032a3f0c0438f79015e018c00c89ed1c46022419383a5249e0fe203ec1951f8600148c3852f2a1243f2025c1951f8643f40438f7900c6045c11180cb00962c842d6918102ee006419b9173245e0de4a77404b822e088c16181cf22d606547e190fd000a461c0438e3b1c7e06340c8818f029e44dc8c08f0101622f0c03e83bb045608a4025917306760cbc29285a30f9e37bc65140cb822e088c0fb8191019507de0ca800506460c9c7bc8fc3230e021c59983a722f615640fb42239ef206547e190fd000a461c04386070b3a45ec0c885ad064e0d5c0fbc2231e01045e002918721fa021c0b181170c0e16748bd918b084616b434c8357226e0614780411782c643f404381170b5a46040c48177919e3c0208bc2c3039e45ac00290fd032a021c1918117231615647808189030a) (q (ReplayFast.packedGroup 6 0x6bc074899f1abe416462f40e9a5662aea051c1af05561b040fc8abb002617ec07192b3272223dc05182c707fe03a20fcc1af0572267c51d88d32466311c2ec8c5683ef16ac00041bd85c60ae407082ab0d5e06f40f69233252226843bf826524ad07ce15c81fe83b7106c62641bf818e379c0df41c9823224e206ac2cb187e0352051cc571336028c62641bf85a215dc12285068377196c4b582fe835f004c60541958cb609dc17f415d85822452097c2ed025e057462b418b8aea05de13b816d827606a20aecba5029728ec2e38c6081d70b3c61f82cf01ce03ac241807707cd04be09784a31ca6317a097c677133e317c994801318ae494c55d40d584d6080c19680d4822b45fc7be838522ed040e31e919881d3004c8bf86f30026127408884cc81bb004c37b805281231884311809081a73bec1c58e848183130c35040b9864a057204dc1b7038902468bb8f07066645fa03bc09b036e47c2020ca5515a64a145f6401180822f240098b01002209e403b8a09012202e412681be8173004c5c9824d1c8e03045c14091849a35042ec81190296480c9a583130d322f0c1f08091175e2e7c2a882f7060a2e9a048cd41174a02ec3494077802601dc4e28dff13fa004442d8091056a27fc4fc824d160202e45e181ed05ca1e5c3cd8c03251e27ec8ed8d41140102e6009801100ee271442d8091056a27fc0208a0713f20934069844305d603744fb40778026004413c8b01017201dc069816d1511034e009801104f2043408a88b301a501de5e180e9021a01da074ca87151235042ec811902964d2c5418313150a1a642a882fc80ef04bc03b40b981720042069c103012e19d415083f500b902e6227824d152237fc0e384b90fc24a8c08681030756034c00b80b901d1037608681032966083c1d5849901ab06ec00b40c1842e1baa008c01101ba2a42008c011141102fe15580be802303740208b010022030406a815980262e6a06ac01304b605642488289037a2ac43ee803f008626845be86d704b6113c05d80d482b3113c5da88fb170e12349b08706818300445809237038e05dc06040d5855a03f40f6808122c62f0a060c013002248dc0e380c100822c045cc8b9101aa169c0e440d58026113c25c87df0aba48dc5c680d50d622e2a06ac013089e12e43f1880f0fbe157491b8b8d00562e5c009844f037e0324206803f030a062c1818275121e2f0c41a8612802300445df40c18026004406e804102b22e645408b9313f22e4424a844f24a602ec5cb819529421f7c3f0855d254606bc5c580c1171a03541e683bf17860a945c740d5802627e42278041173212540608b0101a2103401f818503160c0c13a8bc3088e03520d7c01313f201045cc84951602010c064419580262e645c98013172212542bd4159802203740208b0102b200fc0ca8a8f15122a1c4e28495089e0a2412d8043205e1f7c3f08d4d1a9e2a0c2ae92a301822a1479c92c9081e034c2068a8d0c7e02e418183852426095c8134195832a06bc5038bbd04b6072e246857a835f065401f81af10b60a820d7c495007e096c05d924b0c7e25ac150419597622ed44ff849102ef096c2bd4159802203740208b0102b205dc5d88bb513fe124412d8ab082ef2c0402080dd002205640bb93c5140e2ef412d933082ef2c0402080dd002205640ca8a0102ee110c24a8d530fbe15742069281140a216c13781cb1d4a02fc4fb80e7246e39ac0d78051002d072e22184951aa61f7c2ae840d060620143f1880f10b60aac16e86c313ee039c91b8e6b08b606bc00b879100a234bc1b08275077615143098bc2835f216c0dd8b5f00e505de0098011032a28042218d530fbe157424a80411d4606f481789f7246e27f479c840d070a05dc73541958026125400880411602096c05d84491d46408406b82ab0e524a8c2ae87e11e720a245c1840d1b662ea4817878f070a2e840bbd02700a21ff43794159951e2a244e2849104b633ba008c0dd1602004401f815900260464634858d272905b6009811924062a4405a8bc682b3004c08c85d91a822a045c589f908a62e440b6920302b105b60098b8d060a2f0c2a883cb068500466a081190022053608c82a08023004c58080111156216c456805d1b6d03760208dff01ba216c45b896b0c8218fc4578b570aba1f7c144812f821e22ca06ec10d00ef025c038404180ee05b40208119021a03745444041802601dc0b6810d138a0464544844f10ee05dc0a68b01008203bc32d86a717862a1c0f691db025e12343ef87e919de15743ce803f081a0b9418182b50dae484c35e8194808305b408c8077021a2a244e2817709462a1c8ed87df0aba0102097ca8923b61f849888a83058a010c097833f06820c142a88a8504122f0a097ca8315121a041e4820915090106246844f10ee2c0410b8cef081a00fc02183031506116c0978041007609ca0b6c01302ee01dc580906502da09e482c886f094621dc4e28a89150e21e4227848d23b633bc3ef803f0086157454181f908b60c841b0812f8d3204ba0bbc14d00ee2c0412d885b0aa627120b6c14d002621bc25194b305a631a20a6c01300ee22ac2a98a8080ef004c03b814d1726416408c8159816a2e5a0a6c077177e004c0a680f50dae0b4c5809059023228d413c9022829b40945df807780ee05b40a68b0102b2) (ReplayFast.packedGroup 6 0x26f209cc9b1127226fc00789b9091a04e4952897a827301144a68857050d01160078987127226e401692851342401a007c02d000a12cc02281c11272003c07a954710ae261c94289a10f2a04e44bd92f712c6065409d808703670b040e64139927200b425980450382001472889bf0e96197c01f870a801f043c4a64005800a2534007893881ff073486181c480d70aac7f3400f801e25ec01689c100d604e415580ff130e094405d81db25461e6497b939881ff00b44e081b30b8e03fa0d9c00f12f501ae03589b081ff070402289b880d704e403580fe8273003c01682bb12f503fe22480bb005a4bac170406b805a003c128897a801f00b400289c1001e03fc0e4806b04f61abc155854102724a1407087350f02498414a81ab1362105c161406b80d603544c340ff800a047c007c1bf1372270403589b1092a24e41358005036600fc007884112d602ec2f1400f88b24d2c135866f01fe017c96f800f09de085432340ffa4ca4d2c13586e10d2206746ce8357043e4e1410284e901fe06e40f341b38dc601ac0169265127209ac0d9812912d6210c348825b08e106ce01689390366096c4b141b3805a01ac135849d1c1613bc9a589c120420aac035826b028619bc06a85ed12a23a8c6a685eb068a06ca0dfc13900d624e44d880d5005a476c3ee89a1250a261a035c06b137e00b44e09281027300144a6406b800a047c176802d1382104c20a4005805a24e4002810f1371001600289c10cca03ac4c3400592f627049c88111127200b409c89bf05fa097c00282ab00d500160028269227504e6016939102220b444e0866f04d604e411881bf05ed08c66dc910082730b3401682ab130d040617b805281c749d49a94019863a028a002c9b10032001408f867701c60bf481e40e38032001408f8d55005a15044b1825d24ee26e2002c019129a00b400289391b4e01ae1768986800b24e422a80450966006400282b5005a0704035893b05be24fa035c02d0c9625ea002c67707d609e489880450032142407380050ba201f200cc10f005a24e44b18261003219dc0358279000a44c417e86871b3101ae1d582868033258c1689455005a19dc1f582b51272006431f806b096601140e081ed263a04e2035c2d104f225ac1f582cf01ea44ec17882fd21da0f7c00086670d6e1ad47f680e31f76040485a81cf1206435c0358ee6820316240b784f900be3b9a071c0e3020233d200cc019005a258c11889bc8033156c022802d0cee24e412f823905fa258c0a1913b1c9644048c78219212200640be817b218a4614783823b047a056c28a8581107a4c9211cc02d1272097c2ad82ed008a0f4c4b18287023e15048189021207608e410c85268ab700b4497855b0d8217ec1ef8001039a050410b8f610ac211441bc83188ac300047b08d3508a10f4e094812d07a5156e01692150cee09e4022867705fa44ea20ac6c1137e26c4322894d022239e42ae88211272127402284b3137e00b40e0807d04be1054a1b854d0145104e49c8413137d156622b80a283b74a244d841af87760f2c0d741bd83b606f22aac1d9038913d6288863488ff176c324411b89ea046a009c01308fd0136009804c8aa7004c33e408980260222002c0130009101e0098406848f004c12345418026250a045c013011507f600981fc87d7004c1f5453f80261fea291c0130df9143600987f48a17004c3eb450980261b5a03cc01300f10a6e009829a8a03004c2f944ff80261632275c0132025137e0098c36899b004c80a44b78026242a242c0130ee90256009809488e7004c46f446d802616921bdc01306f5117e0098b16823f004c08f44478026305a212c0131545106e0098c0e881f004c610440180262a921ffc01318350f9e0098c28877f004c51043bd80262e421d3c01318450e5e0098c2486e3004c37b4359802630ba1a6c013184d0d260098c148687004c537433b80262c52197c01316390cb60098a1e864b004c5134323802628a218dc01314450c560098a2a8613004c4ec42ff8026282a17ec0130de10bde00986f285e3004c37a42eb80262362171c01318750b560098aaa85a7004c55442c780262a02159c013154d0ab60098a92854b004c556429f80262aba148c013138d09e60098278851f004c169427d802630e213ac013185909960098c3484c7004c618425780262f52129c0131725081e10388368143028400b424585664712117c4ef051d08ae27782448453002491641438026050a113c3bd0f8617f43f2422389861f02104c35f0145080e25b86d083f3418482d833120a506be9e380a2816b004c05a414ba6320732097c8990c4a0d2a084c2c3038a147c2ea40a38026028c62d810918ae051451d8c47025e052c1bd8c5e8297028c62d810918ae480c08c899e825f052c084ca3b025e2f6c08481af250a26843ee91db18a504260d78abb133e043451d812f17b64a1c0848ba509461994630412f825e028c62d9025008904be0d780a3025e316a0edc2bb1d4d028e4cf81db0146315c51d81af204a17646af8bdb188e317c469905918c1076e051814b98ae043c55d40a3933e028c5d281af029606bc0518ba510de2aec15d8a3b01d309442d440a381460bb45ed40a381462aec47682868147267c0d780e918ae0ae40518c61147607fc1e683c703b6311a074c0a318c2))))) (q (q (q (ReplayFast.packedGroup 6 0x28c18e8345015e3b721a2c33106723b6a18ec35f0146444c76f833322150bfe8e48f25066e46c2177c42b087a1a92170c2690b6d0b7e0a7813b05a215242b285e485a306e40e242cf83862132166c2b50a123a2403c42a39e923ca426b8f42821b231c538802b1655025e52e82ab142901de086809704de0a8c1d5804d00ee15aa151c10d00210a6e44f83a6845f0a3c0e7826b045d081e23a8493040d09767918cb1214d08c68688fb321e643d426890f082f311bc1f88afd02f23ae2116c5350a620eda0b9c46902e5002621680091a4108961778208840b12349ad41db8786087433382f682971f743f087e913424a8c3ce822d14ca4bdc17f93a1052104c64ef89e109b6275a08ec001023a180485690eb044a43b208eccb92255046653c82ab14d9042e05d8e2e81730cdc78740b59d3e3f3c19b8fd8816719cc210408381063bda01ec5f90a7600f2057d109066e444a044ca791386171c1a1407186c2028a02ec4a30d6500d65b39516804b04640024013839a146c07f4011815e0eac0088b5f274d0046002807104ba02bc07b8025075609bc05980350952017400883710b6e02241eb80130a45022601a8071004a03dc02e801106e2097405783ab095200cc059902b04620144916848102861fc407383f9244e070c0f1828f2aca19cc519401180ba02bc1d58035095200cc059807104ba02d4044821d0422102c4b28010811309742db80af075612a4028803301ce03dc01281cd1a7603fc1eb87a900f2022205ac05d01ee009417b405d815e0eac01a84a90066039c059807104ba017405a814b0c4e087410883a309fe00442848130816b0974059805d03b600d41d584a90536073432c86190b36177405c80c080bb00d408e80af075612a4028807104ba00fc07b802500ba16dc26f86410169017601280f705f900d6059807104ba02bc01f80f7004a03cc685848b00ba0fd401a8205016b142c20380b5019209d201ac0af016601743fe8035006609741d581db02160a6c0e686590c32166c2ee854301810a6e12e81170756087410886a1277e157c283410b84ba02cc02e81db015e1ff401980710296187c313821d04220e8c0f581b5051d017668580b304ba02bc07b802504de0a8c14d805d05ee1a8202ec357021601741fc920f006a0ee425881cc854702cc0578d0b00e2097407b8025075609bc1b885b70a46004c150c7a3002d004e1b885b709be004c2d5850d205600cc01a80510462028c1fc81410aa20ee4a7091c880e30eac038429b8cba087407f42878166001212ec217038a02bc3e4825d04360a1c00280af042e07143e481cd01ee009411e80b2850f3e847a0800500a23fc46d784fd0a1e144418b91b484bb085c123c1c50756090e0db80168127024c002423d8c4a0bda11dc499296508e60ea81c4840b0bf42db40b7816e00120edc2c3038a189431183b082ab2d7c002411386ca001207bc0af004a355407b821119ea0eac2548033090e128c10e86d10cce0f7c10b8031048e00bc0e189eb022504c681187b51fed044e14781e281ef009467a80e5075609bc0e681c50ba606cc2cd85c5002e02bc019802f006a0014059805102620fe42d981d70a5611dc2e082f111f2083c6348181065d02be1d5805f85420012026c0af00090096026939501ee07340a6849d075612a40178155040a076c01981c50b3624949078025286e0f6422b807d0bf2088c27f81ea804b09bc9ca83ab029a12a402f93470146127407b81cd005e05540ed820501fe146c27e81c50b36483c4928033004a039c08784b3038217e40f5828f0226132c3e0807c8227130411c8551022508e611c8ff1026a1cfc92a823b2a2e3ec211dd52d0c863d4211ccf931fba190c8544231830216dc2864205872a0a8c2ec805e83b74e4c1fb805e809b12740a69395075612a4017815501ee0734160804c82ab02cc264845700bd013678f939501ee174c0a683ab095200d40178033038a07342cd85a70902039c24e848704de40ac0ed86cd02aa086c10a8861099614ac0c08243085213fc2f08c690099076e25686d109820ff42788279043e18e47f641bf883e001207bc14d272a08740a08217075612a40738211021e12cc019802f01ee116422b8243037e017c2ec80b307ee13042c188f103b6070c0e0828f0a1220520edc2c329c2559207bd395043a05041d584a909021274256826f09960ff42648005268e0fdc0ed95650586165407b41db83864c540dc81c98b7601f20a6c3ab029a00120dfc45904860faa0b5c52d02d6526a097c32d0b560c8a048c091025d06567819175066e460a0b3c35f0696028a088c3f50145021e8ba83851ef500b68658f8d1faa45648d490a500c614440b38634801f09ec14d4005801e001425194b3000a003c01684b3010d00b601689bf000a003c7fa89b8810f1a1c08f402d800a003c35c8195127200b422a80870dda0b0411984c5073a18fc18189b108221f342ae870d104228ba043c1950cee00b42598111010d065625e800f0d0e001209cd29f141e0f7c1784045827609e2007c139005a003c4dc8939089e001432d89b1091a476c3ef87e10aba4a8c022896309763014206897b0606337c05186b1093e26aa022c939005a003c4dc81391362476c3f4879d008a253442b825b032a0a1c6cc4195805a001417282f303da) (ReplayFast.packedGroup 6 0x7c609d80108343072c14380b7002207640d041cb9fd63cf481a805920160a1c05b8239002215540e8904129fe415c7fc82d90e7e1d0429792550eca24c40f890270c0a1de20d0c1c3033a023a0c5c631002905de7ff8285202d05b61fe881882a714dc44d812b1a86073c0db822b023d0536176800c827f0f0c00a408f811e18ac00a40cf93a601fe006820b277201fc542826b07da29c412d813e80ff081418188050c7e476c3f092a30fbe1574222814d019e010c53d827700fd053600687010966093412d807f023229e403585a7073a0f64080407f8942050c09d83ed1bae07140d0807f1712209c0a8413fa3b61f849888445008609c41628ee7002a107417982ab05922b0a074c019063e0d3a006c15301d200945f78a1d17ea072c50e800d04b6095a074c00d00b3058c008400d961a05dc16d800d009e03a41d581cd0da6005c2e7805881d3013c094813f0da6005c02cc31707dd003602c8257161a09dc0a68bf502ee01dc0748a1d02da0fb409d818b0a8a22944548b8114fe073400a848d0b4e15ec064800d09690b6e02c814d17ea05dc07482db07da2e049dc8b7e85b700fc0a68bf5143a05dc0e3807705b64ee40648a9685b700fc0a68bf5038e01dc50e80c91529053602c83f7004a4d2c78f83d7029a013c9ca84f3095106b624e8025035905de02c836100aa05da0b8c2f90029052617483f081d3095c0a4805907ee03a20a4ca1d02e2095a02cc05904ad03561a2835680b305245fa80d517fe01dc02c834a829328745fe815304be12cc0a485a8821f04ec371809b07d1035603b810f01a905162e5862c821f0b6c00a810f028a0d2a16dc2db00ee009406ac0d517e90b6e36085fb00fa287412b817105b62e14170801085b701dc9408a9e84e3010c2a583cf0aa21f8498892a306821ec2100c36104e2053c02a81a6835b15641e34147a1e6181c8a940d581aa2a7a07ec2df027609dc10f809b1fda005c5c4863907fa4fc206fc01100aa013202cc02507ae0162046c26b018a06dc0468056803b17ec080400da3b61f744d0803f05ba0b6c25980e9003a4c8407e882f0102037c05883bb0019007603b820107da29b2006c0271a920074382800d0ea61d7c38e8147035a1aa47a98f71039e3d321fbc02524050ee6012849d08b20ee426443f5831600521f9c11104110ab6088801484030ab453f80e987e62fd40a982bb040203a450d420182a608045fa82f300de2872100cbf504022ff21f9cbf50b8e2872105c44304150fc6119835687df02b409b43ed8276099a1f4c04f002d0f8e00c83b682e309440a982bb02e2009424e83e3281a036c9ca43e38882114c1e3c35f099105c600a806f02a60aec12888c117ce11240b892f525461e6497b8b07027609dc04d82b7802e013c9f8417182e22fcc5f3825128f22fc20b8c171004a2fd20b8c4a30576094407980db281a1124229801100aa02dc1af8be680df01bc128817102a701dc54f406f889e0adc00a8251017a0fa40a98dd301ae07b495187e126a6152c03b83c707560f8c02a805114e601bc00b43e9807e094405e847907c70eac1dd83e182aa02c21eec093002d0ece04c80b08147070400c80a2802b01dc00a432180320eca002c32100090c7e18f800482230444002405580aa0012028c05100090f661f7800487af0fb400243d387ae00121e1c3e300090ee61f08004815702ac00240a981520012056c0ad0009026604c8004809f013c002408d811a0012053c0a7000901de03b8004801311f4004404180820d32023c47b008d046608c8342812f025c18d42d782de0b5a1b1c4f70bc9031e33780c6840b110c102435d891e194a1a8c50506a10c9e193845c862f0c9c18b4313864e0c4a1adc3270b05028e1b180a286af0d6c051434f86ba028a190c3e901450c7e1ee80a285f315cc051405580aa028a174c56301450afe2b680a285270d3c051405180a2028a132c321014508ce18f80a28383116c051411f85d2198a063c0c70ca903561498256802b1e0c132801501aa2b84651878b1955005600a8cac81ab2b841328ca3002a299406a8bc30b8e32b206aca651946005406a84eb023e325c9198be8823f328c532826523b603543ee89a1250a2fe2036ce291be20b74725401584ca2b8400a8a6500da047c5e181b50616328c36d8cab010a23f416082c282e30aec2d4411f85da01b657081c114ca2fe494289a10fba476c64c4015838205c42598015023e36ea00acae102e2128c3688a65253e13ac35a86cf058217143c485a9049a096c4b58015195601b42b3835682e307040028ae10f12196c65541699dfe3a140b481c31dae3acc06c860512d105a677f81c51d9a3a140b48ec31dae05c42ab41699d9a163c742806700a605a466b8cd905863b5ca99875b0ec21fcc3c982bf1dfe14a430285e9074a0bc417b86770d96196c1198f05274a138c2528166857f04ec15f8537102e116c3458039053a0bda0b4c4e509da04ac094812d1d663b3403395330eb6486ca7f816305f21e9c0b442a9836a0aa21d1c2dd1ede3bdc23f90d886cb10b44ed43618af2028a1afc0a307e600121abcb29166e4ee4051434b896611cc3fb8a9f06f62ff2058c0b100090d169d28339a3e60732103c5f708e903b60768597040d0cce768833106723b3a18ed0e721c60ccc76940af86be)) (q (ReplayFast.packedGroup 6 0x459c4069164812f00341558b3f012e2b6412d810a8253003458080892742030c39b92a301a202360988308806312840bc839b06da04a401881e5026e165404689710756059c104408d894205e41cd836d051636b401881e5026e173c1608595075601dc1bc81450b7605941aa816103b225c40d081dd011a14220eecfc9233e3e048cc85af2329068614581e5004a04dc16082f682c307140d0897102c1068605381e3031e00cc40c416586f20a2c01881e5004a04dc16085cf02f236b4250839b06da05140eb81e1038a02c410b815d05ee0ec20aec531033a10d20a2c015004a0dc40a281dd03ae078416d82ed237a432c7c690e91faa15443d28002828b00941b88595002a0d54006897105da46f47c6917f12de15440e1804b214904de0d8839c806307ec0a28031025305e409b403183f600541f2803103860a34ab28128806307140da828b004a07ec00a83e50b9e06840b2815d09420034095839b08fa0db4146809301620144027803100660d6c21a94690d3a00b41e283cf166232141ff82ab23c10a361d58016848316ec299857c8463559400b4147828e0a3411841fb8516009409581fb04820bda0a4c1c102910a4e8d5910f0c1e469a146c60f15f1051e0a3915a85170eac00880b70da505e609581b1024e14741d58555013605e405841e587b209042e581b082e718bc00a403582e600d20e4c1eb03ce06dc0da84ef051d05963178164834f009417e412b8256069c0f2890d03d606dc1ee41a78256049c0e281b705a2075409381c5025a081414594db0a8e0c5c18c808f085e0a4c0d985cb034e12b426381c907fa005a0d3c2f7034d07561028127038a0754058412b824e07140e88205013604ac40080b08517147428b808e837f06fc11d41f7855607da13fc59506e502260448a76847706940084205824e081400283388453268453d832f250a27a2112c393062508160d8851d072a027a0d8c127039906a61e185c90c1e181c8c141a78b9a05960b280148343398c6f986071ced02de02780b6824f049c9d24129812602c2093c1a1025204ec0f881c3024e06a41ca81a6835323ac0288057002d069e09483e0834314940d083170009068616185250a8e050c114812907a2209c00b8317012601440584179862e059e0288016824f149418b41118b0e06c201ac1a11d963a0c01a80151daa044477881c31d62049c77781a902f2183c28280110c6a3bb405580631d29049e74181a11d96044477881c31d623b5401a801502ce3bcc3038eed1dee049c77a850f1b5e3a540558ea2824f144c366869101fe0f5c1b841119daa00d400a86010c163bcc0b38eee806b3a0c0d08ecb1dce17ec01a81c31de2044422886c3043a3bd2088c1a11d9600d40e18ef11d060de41c386611dda149404f8110806b3a0c0d08ecb025a3ac40e6801f0b9600d4093821f034e47e43a38eeb0e3e561c03a8e9500c200dc00b4035839a3ac476a85fb1d063b0496a8ef70c42185c7778ef30a0a00d40038634824f068476581cd0b363a0c758801f1daa049c3a3871f0d52074474a41279d06007c46b867b1dde3bd429b8126834f3ac410f809d23f23baa0d0c1ab0342071409482c30a3e069c29e8205001a124c0ee82a6840b081477341a783560b0c74181a102ce07147778ed50732069c76080111dee185c00a860f1dda08ec0558eeb1d2a1e94ac341a183423bb477981ab1daa181c00a8e830586019c2e595330ebe1c7c03a802123e63baa0d0cef31daa06ac74181c50586019c28f95330ebe1c7c03a800300420de4775830f013e3bbc088834a82cf3b5474181a11de20b0c0e6822502ce3bb2112c5191dce14c430e81d91d2a018c0eb8ee905b2089418e830f0e3e3bac3b5834703de058c21a422586f2001400184350e3e058c97141a19d0608940d0828b1d2a07641998ecb038a0e540f080671dd619a413f428b844a18542ca828b07a625c2145ce830342000c38c92290e3a48843a7921b00c6089430a85130a620a2c76581c5061e06c477584d309aa008417d843502c60644a908ec08517144c30a828b29c106861128615002a144c2d38e830bc20de4a7083331d2a0c7438e921b03420a2e4328eb1003e19ec77a86cd1ded06867418379063a1c64914806307763b9c2a28ccf19a63b2c0e2830d061e06c4145828d1dd6164c1c481a08667089474181d9038a078413f875f0e3e3a0c18e8e9503b23b2c0e28067061e01d40108eea863b561c2338eea844b0894058427f9dd23b9c0e18ecb04fe0c32112c5950c2a02644b841678c1a059c00a420584fe077477441678c363bda0b0c20902c2059c11282a704090586199831c80e704ac254851f02c217b403984830b3211d410e937687df074405881d307de070c04743ef8a32226c60c85ec87db3be419b9164878f07c40e243c38b9245e4302917c869f23e4178434b8c0a005217cc6c308c10bb61e783c5190d0b860ec80b08553085415442db8a625312164c4dd09c2141a162c1b500190a8623e848105410a1e31185370869095e2d385bd0b8a11dc1c6867f060a0ba211dc395274907e62ff8629002900be00883ab016e0a1c01780550da60c4c0fc819d06020712115c5310869082e02a80b682bb0574241872283433844308417782ee06840e2420584fe00320bbc1a1206a08440bb823b0019) (q (ReplayFast.packedGroup 6 0x5c434b868b02db050c08f840902d9091e16181cd011e0b3c0e9836683fb05140c782cf06cd05fe0568045014e03e40b2812b00ee05fc16281a7838a079c0c7807882ff0dc403d913f1ec644f4406914080f304ac1d582f1038a079cab282b10542488c0a1816d0291011605380ad048e011417681fd07d609e403c81a722b23dbc0bf915080f30014093812b20c607140eb81d306ae060403c417f9f7e018c87b880d00420e148ae94ef02c2226c0bf8d4303cd07f60128077049207f2125c1e505a909260028077029a011417685a70d0a268c035824e808b0eac0e682c3061204f40eb81d3008a06dc277824b049219c417d424b8756083417d86710495011612383eb014e0c2409e836f0586074c0eb81cd058a01141b3837180ee0b321b7c2c3039a0eac28c85b5036e059a184c1cd048e02b418482c3039a02b404781b9058a0eac053807707de07ac0e4821700f6162c39342478276013c1234243848607121b6c36d04ba0b8a1b6c02503c908a61ba801683cb03d40fe407982c20d9c03b8078821b00440e98077004a04340af8b011b8e0cba0afc1d303ae06dc0af410d800a0fac463810d03ca123c11487dd1b490d9e85b8fbd21de362c8a0435b815a00421abc2c503890d562ac835684f717ec519422b8bf608aa094c27b025105762fd815c819f09ec067434f8bf60d3a07ec27b01f90b262fd843481db17ec252407f84f601fa037c27b0bf601ba00ac2c900290036076800c85530aa4006434b8bf653121a3c5fb06b50ce61f980148667100c00640138bf6004a09cc139001908be13d822e81ff17ec07f41098bf60422167c2cf002900262fd80088123024400a404184f6010206ec5fb01b903ae075800c864709ec2a940cb8196003218ec01504f61a3a18dc5fb08450c4e2fd84f2861f13ec00a430989b2005217dc50700290bde2e9801485e70e0400642f18bba0052177c79f00190bb61ef801485b71af400642cd84f6142203cc27b00f10b2e2fd84b6858309ec24242b58e7a0032153c72d00190a5ea59800c851f17ec2fc428d8bf64922145c57f00290a1e13d8fec84cf17ec907425d85e60052120c5fb166908862fd892483f717ec98341f98dba00320f4c3550019079670f800c83c7497400641e18d8e00320a8c27b02a1076e6aa800c836b124c00641b38d7200320d0c5b900290656372801482f3189400a41698c3600520b2c6170029058630a8014829717bc00a41458aea005209ec5f1002904de2af8014826318b400a411989360052082c56900290406311801481f3188400a40e781ce003203ec5fb00f902e62fd82f6812f17ec178408d8596003203dc27b051d016e0ce81cc80af3a4c7da83371f7100f615f85ba8063131411e4005800a00441d581450756017c002c005012e06ca002c08d0062081403b80ab015a01ec1ec801507a600141eb83bb06f200f40e28057036a003405c80f92326073c02d40f98aa203e43028f850096426a07ccf55009641f205cc1cd0b4e005407c8551066e02e40e781a5020a04dc1558169032902e605c813c81f3016c0e780c50279016e0e685a7034a1f9c08281370556065477f8f77217e016c7e040c59e1a3dfc7e3909300c605ec27a40b98c0a02e202bc031007a07342d381c5011a081403b80ad00f60f6400a83d3000a0f5c1dd81d3034a1f9c0da81d7001a046408282ab026d00f60188205007a0e841b7836709424f34161808d00ee02b403d83d9002a0f5c1e9800507760bdc08081b50bfe075c2fc85390276085c09e80c501f20b7440a403d8062081403b84a1075602ac056807b07ae0f4c1ec80050722147c2df81c300ae0bdc0f4813b002e04c42f684ef007a079a098c143051e13fc110821d042e0bbc1f58082820b05e42a8810513cd04960b28105820a29e208ed1111dc60cdc88f411987da45a204bc031040a0874380408d80ee00c4056807b07b200141eb808d036607140da8097118a142204bc1b5039a01dc056801500f2154411e825c811b0ad40188077015602b403d808d03c606d4108821707320b32046c08d0062081403d83d907ae070c0e981db03f102360188709056a02ac1ec83d303d101ee08c813b0232146403b81310e120eac018820507b200541eb80050776004421a8241045602b4055853703ce07ac0db81b503860ad400683a10422085c1b3807b01f2025c5808089023a0234155810583fe2cfa04bc00d002a07b4092809705565354138814b140d03e60068553080a03e43578495026e0584a5b82d3020a0c6a0b0c00d0fba052c6e782c6826f0d0c0f2845e823301dc098854500620f6400a83d707a600141dd81cd038a169c28981b5001a04dc0b08011050e02b405581eb056a05e40d0844b00d63f9c0f0811903cb48cc18441e1847a2d620d0c2b5001a00540d0845f05a60ffc18d87070e720a5a0d0c00d055604020bcc179167e0d6452e8c8503da114c3d74179a9aa36fc3ee89a102ca1c1c76382a482cb279c0f6832282c304dc01881c5036a073428983d9000a05840b294c50a6e01dc1d5810f00be0a3c05581ea82cb05840b18031038a06d40e6807702620f5c1bc823d04ce14241478f81009642520b0c3ab006202b40a2c04f0da504de018870907a60f644b84131806208141ec80050e020b0432d81cd02760d6a085cf7122d2) (ReplayFast.packedGroup 6 0x89e113800e81bb037400742758b3e003a133c31b001d09760028430849f003c00283128497001429042498d7e003a123c807001d041e083800e848700145924241800a1fda117c0051ed5088e002850084430014266800e843b0014165800e842b0014160420b91a6003a0fec2e7001d07ee147800e83e32bdc00741ed800a11ca0f5c00f000a0a320f2c33d001d07760028267001d0756002838e83934bdc00741c7801e001412041b7800a47ca0d3c65f001d0686007800504410656341800e832700140fd800e8317458400741818bae003a0bfc32b001d05e600780052a2905d6002831882e7181400741718a9e003a0b4c1ed001d05960028bac82c3182c007415f8c02003a0adc5ab001d055600285df001d054e0028ac4829f0014223414b800a28fa0a4c00518d905160028c70827f0014542413d800a31aa09bc005084904c60028abc825300145214119800a21ea086c0050835042e306800e8203181c00740f98782003a06bc3cb001d034e307800e81a3182400740cf8c06003a063c3cd001d0306308800e817f154400740b98a9a003a05bc005069102ce0028c7c813f00145934097800a29c2049c00513b90246002832c811f0014523408b800a272203ec07d001d020e05c800e80d7025c00740378c26003e1d5806b048607340078011016e013c080823b006e013203fc00510cd01ae00781f0808b0eac0089395016e12a2021c20b0021010602082d280770d446d7400f800a003c01d8045058a0eac15382c3038a4e940aa804301620ab40808217043a020c35083ea808b003c0a6404382f202c2020c00501f2106a00ac0d1007e02c2007c025001e098c002800f00821abc1d580150076009403b82ab0086011404f8091039a0b0c06381ab01c20ae414a87850e764a1452f4043800a0104155800f0076009403b8f6b00863b14501825b04a2231c3718bba8087003c03b802515b5003e02086c10076009403b800f0556010c03f844f00d6169c0e68127011e0ce417e889880ff274c05f881a8087001415584910d5e0eac00a807707ea011404f844b0122354c03582c30fba06ac4d0877f008601fc07082b9052901fe06789ca8087001403f928514ea31ac02180d2801f001402083ab002a00ec03b808b07ea011404f844b1aa61f743ef87e113424c449518315001e10941a182b30792010c1828edb0d1a061c19f400f800a1abc0708a0d24660204058813f088e0f9c344800e811701dc045829100560c92045c02503ca00140208025089e354c3f092a30fb61f7c3dc87dd00ee022c248803b05aa024c15680b10102026420083ad0bc204ac04783388127129c1e4872b06861b8c09d82c7039a09646758d5b1ac2169c19b846507190106002803b0756009403b80d700820db41488425054a123c18782f705aa049c09d808f06861cac19c404181ae0eac01d802500ee010418782f70126049c09d848f0d0a023c25c83390fba268405989d315ca1cac53d404181ae00ec03b804101822b9c0029285005626848028c78818327440158a668083001403b81c7008a112c25c87dd13420104535807fa50a01fa022c2ad0182011405840d7800a00ec1d5802500ee042c0868ad914ba2c9407082b901764a141fa8737167e3244951825b08921ec496980d7018205c40c4817b024e0754849410d800a0eac0128077061e268a085c00508360b4c1ac8085061e092a082c07714f201549dc8ad281f3021413a40c7800a02440008abd02762734069804314ed03060b88338816700ac9428a688127001412e8472811f00ec04782ad07560f82047c03b0756023c08083e0811f0eac00a807700760b0c0e681b7027616d409e85350a6e14cc04780ab07aa050c0e48327087d023e16180b101260c0203cc4a30add01160938555025500ee0568045007601e4135808f02ca0302047c0a7008a0eac056803b00f2031c13581430cde023c26e84e702b610a42a1842f104a10ec10a80b2811f029c02283ab015a00ec03c80c7011e03e40f39565029e488c0d0822281f301141d5803b0386166c1b1828a818f19bc1d580f902d204dc34c81cd05860ad40a981b7018e0bec11781ea80f30eac03c813702e204140a2810b0262068423a83631032070cab2410b84d60584060c15f058501e60b98311029604f4261403b875602b402280a70076042c0e282c30ae2068403c813d02c2085c060410b800a011401d83ab015a029c16281b906e201dc03d916d23323f247c0810b20c604dc44d9195098607acac383852346058439091a110060be2085c005031647cc0ee403b808a00ec05680a702160d4c1628165025604340c98174821b05d40198e6910320522085c1c5058606640b280788077011405380ad021a05940d380ad014e011408681190342059407c85a703860b140db8175039e00141d5817504ba07f4357837102560654094863f0986052415786410d8a20e494787cb0076042c1db82ab081e535c14d841a82eb07ac0b6c07700f504a601f867f002e11040278033030201dc094410d808a05fc0e682c3058a07f4086813702e21a5c345819d02d904361d580ad008a0b0c162837103720734093808f059e04f40e9810b098604ec08687eb0d8605d20fec077063905d68ce8175219105fe0568045014e05fc0e682c3058a0dc40fe8247026e)))) (q (q (ReplayFast.packedGroup 6 0xa4c0b991a4807b14740bc812a8067086400940318a360552013c5130b2a05e429884a305ea080c14740238586073409387b71116008c13a8f872362057c8d981d90532009c7e78823074a018c0c1892080470734093846311161edc16183ab00463e440b0815f02b63e3c7c985190a6201e4013831f060a08ac0cd8dfb05ba0d32013c5310b4207ea011c1cd024e20b444587b705860eac010838b0e92004405580ad1fb6208c49080270e3a1d3c389802323920bfc0c48048804739d428c8023219e14dc1338c1901da06e40e0803d0bda35b2011c16f2a2e0f6c11591ce80373c840e190e900ce192438e87190e9e48a416b95332196077c8e1400f8036008c00781cd0432049c12286cf111602da011c02300363e340078011014e3f5401491bd29b646a401095870e3a1c6490d92290062070c94e90a480633e340e290e9061a08346964029800e085c0e240238036003c0cc819f038a001c8de401b807e01dc05480ad075600440b18055009e12a49ca8cf501e6122c112801b0046414c0148305026e03240484029877e03241594023807e0e9c0868d73060a1614327800722223f3c1b5950121c9006e0978221019208741ac400fa2323e3400781cd053647040938161235246f41d4851902b9003e1d5800f1faa029c0bb400fa2b23e3400790a511b6179a007cf8d00c6446409381c30a3e46a487495870e321c7c914876b2a660c340f791c31a5a061c0bc8213237a0bd44b34007815e141402b817d000e190c0b9800f00363dec7ba82051ee6048439f925509ae074c7a6401b800e015c057817d0a0a003c6d781350e7e1d0492a876509ae006c67881d703a63d3a00dc17d0a0a04d43a387151b5e05cc7c582051f0a008c00d80ad046e3a2a00dc1731e7d001e02b81730066006c05480ad1f3a0b1400d803300ae02bc0be835b00aa02e405680a90a0a001c0148fa0800f00cc00d80a900ae02bc0be85051e5e007c31a800703a605ac7d5402986b6015405680a9038600647cf82051f323c9c09a87410eca1d14575804b060a194415581ee803700cc1028057015e05f40b9806100ca006c0148337123a1cfc92a81d3086e3eb2014c03300360184026820500ae151405a81c3003202e4057817d0a0a39f474b8e9d11ae1d140258aeb060a194436080308037015c0b980af02fa00cc102806100ca14140e9801b1cfa3a4400f8635000e05aa00dc505123a006c3a38715052e01240148f2a80cb151474d8fcd1fae3ccc1cf837680c3070c2a280d28067015c057817d0a0a05cc007803300c2235c00f87470e2a019414b82e11e39019602b8173001e01fc170928c80c3003c1708f8a8067015c05781c3001e04b4019804f01a205f42828f310c6a018400b40338516015c057817d0a0a070c2d3800f0022029c03b80251a723cc47ea8d371f96235c31a80190e7e1d143a38061000e01a40328fd324aa2bac38f80030712033405c881906520cd42c280330c9a19447d786ad0c661b049a0846b01860222066c12d02cd02be145805702e6070c00780cd21423d1c84b81d320e602bc0678fa6815f003c0e180cd015e034605381ca819b02bc02b8173038602b47f780af015a0a2c0e18fe903a602bc0568057038603347ef80cf1e6903360e180af015a02a47ca40af80ae05cc0e18545015e0334102881101a2074c06a4183804e09b206ac04d004a00141d280d5066e3a3c73f86bb1d5903568388f450d763e92068c0ab03be08ea066c05702e6070c00780cc815f015c0b981c3001e02bc066c2e1214102be02b81c30a8a081406880af03a63afc0668e8f1d6a39fc75680cf80421eac35440cd8a8a20fc0668f291f4624447d240cd91ce1c3c38892550e361aa415140af82e6426c75d8fa91e9600840c480cc80af070c007854500ae41fc102907d015e3abc19b831f03aa033c068c0ab0386074411d40cf840a41f4757833706be359c6b4804d019e03c4a6440cfa10a1b2c11e40af80ae070c007907f015a3f8202bc057001e3d5c0578e81015a3cda057c057001e3d5c1028f55066e060c0fa80271e5a02ac79b40578a8a033c02b80af05c204aa02bc0d1019e081403180d500ae3ed4055900881ab070c2a281830fce0744749405780c6001c2a280cf040a035419b805701563a8206ac1c303ea3a4c069c0ab037d033e00f800f01a2001c031816b01a602a406740d39f6e074485740d18a0a22fa067c0ad1f2d00663668012801f034c00780190386033c1458f5520fa14146d78fb5014e4022067c0190386034c06783bb05c23d748418ee106ee001c11a401981a6003c06881b12219003e00780d101a6140c19883fb1eb5003e198850301a6033c1fd8f5d01a6070c281833100320c0c1dd8545001d00667af9085003e0eba007c00f01aa0d540e0806a801f08cc00c800e852f33ec31a427b893a009414b41e9836607a210ac21502a5003e13d800e824b0494007422b8456003a0aec15d001d051e0a3800e85270a4c00741f783ee003a14dc3e5001d0a461a7800e81db0b240074005801e001407641a98352003a138c271001d01be037800e81ab001406a428f8696003a146c347001d0a2e00283448027003c0028012835f06bc00740ff801e001407f412f800a04bc0074109800a0424007401d803a003a004c0050012003a0dec1bd001d) (ReplayFast.packedGroup 6 0x3e01a800d0006003c16e82170235003e0078000806b02547ab4033800600cc01a80d7035900d601a8003001a07dc01b4035806a00341558036806b017c0198069035a00f400686c1034243e40d481690a26077407680ff0b36064401a406980be1b040bc85950a2645e40038108807b1b0401e405f80660d7c001800d00661b04127803705560604357883100d201fc02f40698006081401984ad092e1b0426280ad097e392472691771efa392c44c837f0a261f4c06d81ea806f09ec0194035a2fa436c8b78f75217a019c010812324b100ce01986c1003900ce001800d0d8201a41558083058a0b0caad81c50a3e01b40258003001a1b0403480830b6d00ae7e88f891b5e4272007c0031eea0e2c8b7400d800600dc01583e7001e196c006832f05d617142de85bb062a00cc126826b042e083c0ac809b0b2202f400b8c490f1e0144139403380060c5401583e7001e196c0a1800d065e0bac01b85c50b7a16ec0dd8263277207040198477053a16442048159042200e412a809b02ce00d2006c00f05d6003401581430cb6002c13b813b043e03f434b809b02a2068a01bc3e7005600dc22c81c10082098a01bc00f05d600ac32d8d150cce1b6c131804106a600da020d3b9000500de35a86b70056196c0068033099e050415f87c1050d00ce26e82e90cfd003e001800d00560b8c0ad86af001e098c04180c70066470410291b107ce041c182863f0382022435086a305d219ac08f403387ce000c01981a1001e098c041800d05c61abc01581070c7e022469d86a101da070435180770cde0a7c04781588067003c041802b04ee34ec0aa813b05a1003e00783e6802b0924001400f80560ee404b840e801b003413d8262801b000c12487df0aba003435883e6801b000c03b829f091e003c18a80c9007e0034015831f0119003e00180410966031c01581db0106003c0db83e727720704019836100210036001840f00ee0a7c17580410b4e031c24780f104920c543ef87e3019215ec05d87b9101e0d7418182c5038a147c00a8037085a10cc13282330019005600184b304921f8495187dd0f7e113c1b4800529c6020400a4037807e00ac0e080710a8a0d8401b8185065d010600180410966020c01140958006386c88a404185de00ae001809f09660104171827d013e0274015809503b50176027805c812b027c259806b000609f404f80c7089a52f43ef809d0056123c07084ab062a07fc0bb903d1aba0a0c10280950fa1027e04e80f50445027603b829e812f000c11381ac8127035c0bb408f80060af49fa8248811b070405180e9057e05d2045c2c50eb207e2019c0710d3e00cc2e1407d855204e2001c14f00ee000a017c0251e3d000e0018145004a00bc78f81ec8007000c0598153011e01f494289a10fba476c09e407d8616078c0b2402f8166000e0a78003011e00bc0a285c702c900be017814c808f0b1404682db0211000e0128002805f000c012814f05561b0406e802f029e0aac001804700ee00940988119051219943f4813f0f3a07f404b4047805e01dc045402f829e0aac001804700fa19dc01781bd1d8a096c012809e80fb011c0a7807d0252069c049404781ea000c023807d004a097203ec14f0572000c9198a03004a0522023c0e1029e0ae415586af005e4c8439a813b0f020a540d581c4805f053c33b81bd000600940a54003808e1b04041814f005e08148298f4100061c7490d809d1fe2085c2db4047808e053c13d82ab0d8201f481e4047829e09ec15586c108b24d2c1dd8077042a4e54722807b0cde093c023805e812f0b7c04b407f804a4e5400880e507d10166020805900fe02d484580af04964542057cf6f070a02bc8ac40b5a276070c06590d9050a084489340af804244ec28888550b6e36bc0558fbe80ff092c6fd40598082016403b82431bf6031c102915880b3010402c908b00ee090c7b780c722b240bc10280ab015a45446618fbf00f314443214059828204ec0bc81c703150106360815b05fa010403c80591c5638a489d915f205e0aac0f0804a80b301fc03c80590d8201dc56b822f0416094412d8bbb167a04ec00982f280ff01e402c825f010a01dc4e6407980f2016603f81f104fa01fc02c80c70d820bf424b8c4f0fba486424b802f1aba08146e78095a0a60dfc7a0407f80b2010436082fd012a02bc0ad86c1243201fc8179067077e064c12c8261077a0bcc19d40af84fa025602c82490fd21e7404a80af057607241538b44815f05345e380958f16016603b8497018e016462787df24c2056c36080af0d5e060404a86c4815f0a7c02086c105fa0b140e2955b00da16dc01180a98a3e012a02cc07715c90106360806900b203ac020827d07ce01fe063876880b31b04034807f00b2191413e40598d8201a41cb807f00ee0254191921904d20164236407f8d5e125c0ad86c5106220e4947807f018e50146278396811301dc034808881230b3403d904a8113031c1358277001e0cbc166807b220e3c440bd8217212901fe4d0807f04a601dc9d082d280ff09ac03cc077008101a60418069055607dc0f88079047e05b48b64079810609ac13481c7230a2d040b88ca680d3020c07382c5049e008c0f08333034206d2032c1bf0389018606c80ff038a073427e80071eee3f04321908c809703bc07881ea8093)) (q (ReplayFast.packedGroup 6 0x4427f807b036601f2008c00503d201dc035800f059a441a001c00500ee01ac00780030122076a001c011040a0124035800f0156014c033804f000609e4002807700d6003c001813b002e01ec10d8138802f3e047e4909500f24652008c00500d601dc007917f015e01ec045400f80ee0534008800d001e2d041d5810e801b001c05d800c80232b6c007c011002e01040074017800e004400a87e90f3a1f7c01e814d01622b3400b8a7b0142004c1418281013d005e0038011007a05340588acd013a220c02a80050cae1d24364815708ed004e003803d0092017c0594011800e00f40a680b115a900061dd803d00860004564808519050036024805f00e1001e03b89d3000a022c002800d00220eac00380150fd21e743ef87b90fba01a401e8045011e2934504806d01461aac52b809d038208044f480490032093432b865b016e199a006c00d013629a2008c001000e0c7c0208a56801b001400380150fba26840ed80930102001425180f308f612041378117075603dc02e804c800f001c52f400981160012003c005005e12cc07a8240800b001424e802501e6002412781130951001600980e7002208140038005095e026402382c501060b0c0e28109034217d413f836503ce109c21c82b10072064400e818d001a0472009c035000e00b403b80b5007e02c40378017002602e43714011806a00040148007013a009a004c3ab00fd001e0d68007002200241e34011800e037a004c0070012070c008802305fa0d840ec817e8013001c0e6859b03ba004402a8064800f003c01b805900ee0084004859b0386001c0ee815509fa147400d853f014e082200dc2c5009201dc01580ad00c2013c01981a5039e03148c9400980b206840e281090b2a002402a80a700a201cc0f3400980b204242ca81c50a3e049c010801b041202ac0048083048e012a00dc059038a008403b800f006e007c29f808300363e3200fc059021216540e280210092079c0c8801e804301640548205015600c40e281090b2a002428f802119f2012a010c0a9015601641028031021216540e280090a3e0084693804a804301640548205015602b4018810900c6008438c92290222020c86a402180c6248403a80211db500c62cd81c300ae07740188fb91eb200ec84040a980b2003c01b80a90b36015c0ee9112815337846ef80a9038901660418022806f00f402180368007016400140238046000a019c033024902e60018033020900361d1800c816f095c00140b584e20032037c06f001902ce071800c816307cc00640af82060032051c00d0832000a050c1fd0019027e3448002813b0794001409ba432000a04bd28500190256602800c812703ec006408d86f6000a044c195000502160428002810f1ac400140719c5e0032036c369000501a6247800280cf0b74006405f84b6003202dc25f0019013e16c800c809305a4006404585720032021c0f9000500fe06b8002807b031c00140378066321201ac033195100b60198a6a805300cc64540278066327a00fc033168d0066172800c802f00cc53c401380662a3a007c31f00030eac021800301ae00040e68127001d00060018013000201dc06b801f0052005c18b83b3005a0064013402d800600dc06b81c3005a445c7ab910921a60c1c182806714ea01d40c78719024642ba016c00d000606a401b80d705ba01240bb8305014e29d40cc81468053003488c917f237a0b740149158802f007c00b40278006004c06b81c5000e3e248dd909d0a1e02646d78fd0803f171428f801e802f000c2ca80d70026009c1d58179002e0a4410340178eb2003400381d722f2444c16c91968027000c000807701ae009c2a280130bc2005c2d380c110264a3c39787b3013233fc05889cd007e1a3200bc013006a0b0c02d82e08027000c06b8013062e05dc01e8035075612bc07780f1013202c4027805b033a067c0cb81eb038a00b43658016806b004c04c80348027144c28c81cc8003000402f8013003d009e0128044803f000c06b81cd038a166c00380ff03ba13f401b909d1f12190c04c8fd0802700040e681c5000e017c009801f0132000c0e685c501ae0714003828b006a42747c4803b1fa1007e001800d000207340e2800700be004c00f86cb0946035c2d383ab013202c401f804f002e1784060880b102626843d9834124ae0b1200bc4af007a209c00b401f8006003406b81cd075645fc8de81031b6a009c11c83b48027000c00680d7039a169c0e283ab0c7e0064009837d22fe44647c691bd020605a416e801f004e45648e18695039e0a34865819f02663c8202fc3ab00870264058832100a208a2000c127000100de001800d01ae05a405f9112806b08b40764001800600040498042800300340018025006e017c07883ab042e01a4085810100020b7408d806d070a00d48a7406d806a3db2000c00301e200940008035010d01a60018025006e017c06b80f1075601b47aa838700d24432036c003004a00dc02f80d701e20eac1c183851eb601a601a81af07c60dd4050405f801a000c08a821700be0b74424405f8faa000a01bc003001a00dc88c811505ba085c8ac4037801e070c01280f101de0eac257803701061b2c01e848906ea026411880b0807b10b4446403781e2009400783ab006b147c0bc86cd00d619b410885f70b21) (q (ReplayFast.packedGroup 2 0x21c64e4003800e00040d6800300b6022456a4003800a00040128f1f15c90006004800b00ee000456d800d00062d02005c007002a113c3f092a3012a0024000800f06e2004c580800384ee00141d584a30286196c005813b0e9207142e285bd0d96029441382b68003000c03b80008007001400780770006) (ReplayFast.packedGroup 0 0xee0004002800704f600940d68f1f0006023404b87350aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33581 : (runProg 6 (evenMask 217) (s33581,get4 s33581 0) p33581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h74 h78 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R Z7330 u16 16),(R u1 Z3 1)⟩,⟨(R Z1279 u26 26),(R Z4997 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2101,Z5753,Z2101,Z2101⟩,⟨Z2844,Z6518,Z2844,Z2844⟩⟩,⟨⟨Z300,Z4244,(R Z7429 u88 88),Z300⟩,⟨Z1469,Z5248,Z1469,Z1469⟩,⟨(R u109 Z2324 109),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3074 u64 64),(R (R Z6719 u70 70) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z758,Z4656,(R (R (R Z7659 u64 64) u88 88) u94 94),Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5362 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6066 u70 70) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R Z6852 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1004,(R Z4854 u8 8),(R Z7787 u94 94),Z1004⟩,⟨Z1953,(R Z5657 u106 106),Z1953,Z1953⟩,⟨Z2678,(R Z6354 u88 88),Z2678,Z2678⟩,⟨Z3591,(R (R Z7015 u64 64) u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R (R Z7353 u16 16) u94 94),(R u1 Z42 1)⟩,⟨Z1360,(R (R Z5015 u76 76) u106 106),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R (R Z5773 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2877,Z6558,Z2877,Z2877⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4366 u22 22) u63 63) u127 127),Z7476,(R u87 Z345 87)⟩,⟨(R Z1513 u94 94),Z5268,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5863,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3100,(R (R Z6767 u16 16) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4724,(R Z7682 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z5386,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z6112,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3380,(R Z6873 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4876 u8 8),(R Z7814 u64 64),(R Z1036 u88 88)⟩,⟨(R Z1994 u70 70),Z5675,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2720 113),(R Z6402 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,(R (R Z7067 u16 16) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z150,(R Z3982 u8 8),(R Z7371 u16 16),Z150⟩,⟨Z1407,(R Z5032 u76 76),Z1407,Z1407⟩,⟨Z2242,Z5792,Z2242,Z2242⟩,⟨Z2947,(R Z6588 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u43 Z530 43),Z4534,(R Z7535 u94 94),(R u43 Z530 43)⟩,⟨(R u87 Z1600 87),Z5289,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2478,Z5976,Z2478,Z2478⟩,⟨Z3158,Z6796,Z3158,Z3158⟩⟩,⟨⟨(R u90 Z927 90),(R Z4774 u8 8),Z7743,(R u90 Z927 90)⟩,⟨Z1862,(R (R Z5411 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6168 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R (R (R Z6931 u16 16) u64 64) u70 70),Z3489,Z3489⟩⟩,⟨⟨Z1093,(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z7839 u64 64),Z1093⟩,⟨Z2052,Z5703,Z2052,Z2052⟩,⟨Z2771,Z6438,Z2771,Z2771⟩,⟨Z3684,(R Z7140 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z194,(R Z4092 u76 76),(R (R Z7391 u16 16) u64 64),Z194⟩,⟨Z1433,(R Z5051 u76 76),Z1433,Z1433⟩,⟨(R u45 Z2298 45),(R (R Z5816 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u106 106),Z6658,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u45 Z634 45),Z4596,Z7612,(R u45 Z634 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5309 u63 63) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6008,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3305,(R Z6826 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z986,(R Z4797 u8 8),(R Z7767 u64 64),Z986⟩,⟨Z1887,(R Z5484 u22 22),Z1887,Z1887⟩,⟨Z2660,Z6296,Z2660,Z2660⟩,⟨Z3525,(R (R Z6992 u70 70) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u87 Z1194 87),(R Z4947 u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,(R (R Z5731 u63 63) u127 127),Z2084,Z2084⟩,⟨Z2787,(R Z6472 u88 88),Z2787,Z2787⟩,⟨Z3760,(R (R Z7295 u16 16) u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R (R Z7336 u16 16) u88 88),(R u1 Z9 1)⟩,⟨Z1293,(R (R (R Z5001 u63 63) u76 76) u127 127),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5757,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z6534 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4268,Z7448,(R (R Z323 u8 8) u23 23)⟩,⟨Z1473,Z5253,Z1473,Z1473⟩,⟨(R u109 Z2328 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3078 u64 64),(R Z6725 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z775,(R Z4680 u106 106),(R Z7667 u88 88),Z775⟩,⟨Z1748,Z5370,Z1748,Z1748⟩,⟨(R u49 Z2528 49),(R Z6074 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,Z6856,Z3335,Z3335⟩⟩,⟨⟨Z1008,(R Z4859 u8 8),(R Z7792 u94 94),Z1008⟩,⟨Z1961,(R (R Z5662 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6362,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3599,(R Z7022 u70 70),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R Z7357 u16 16),(R u1 Z91 1)⟩,⟨Z1366,(R Z5019 u76 76),Z1366,Z1366⟩,⟨(R u107 Z2229 107),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2888 u88 88),(R Z6566 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z386,Z4471,(R Z7487 u64 64),Z386⟩,⟨(R Z1517 u94 94),Z5272,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5868 u63 63) u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3104,(R Z6773 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4740 u8 8) u76 76),(R Z7701 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1840,Z5393,Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6126,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R Z6886 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4881 u8 8),(R Z7822 u64 64),(R Z1041 u88 88)⟩,⟨Z2017,Z5682,Z2017,Z2017⟩,⟨Z2736,Z6410,Z2736,Z2736⟩,⟨Z3639,Z7079,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4004 u8 8),(R Z7375 u16 16),(R Z164 u8 8)⟩,⟨Z1411,(R (R Z5036 u76 76) u106 106),Z1411,Z1411⟩,⟨(R u43 Z2246 43),Z5798,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R (R Z6597 u64 64) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4552 u63 63) u127 127),Z7544,(R u107 Z558 107)⟩,⟨(R u87 Z1606 87),Z5293,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2483,(R Z5984 u88 88),Z2483,Z2483⟩,⟨(R Z3182 u64 64),(R Z6805 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4781 u8 8),Z7748,(R Z958 u23 23)⟩,⟨Z1873,(R Z5446 u22 22),Z1873,Z1873⟩,⟨Z2636,(R Z6244 u16 16),Z2636,Z2636⟩,⟨Z3496,(R Z6941 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z4929 u76 76),(R Z7845 u64 64),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2060,(R (R Z5707 u63 63) u127 127),Z2060,Z2060⟩,⟨Z2775,(R Z6446 u64 64),Z2775,Z2775⟩,⟨Z3712,(R Z7151 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4104 u76 76),(R (R Z7397 u16 16) u64 64),(R u1 Z201 1)⟩,⟨(R u90 Z1441 90),(R (R (R Z5055 u63 63) u76 76) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2310 45),(R Z5823 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3019 43),Z6680,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4612,(R Z7622 u64 64),(R u109 Z659 109)⟩,⟨Z1657,(R Z5317 u22 22),Z1657,Z1657⟩,⟨(R u113 Z2512 113),(R Z6028 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3309,Z6840,Z3309,Z3309⟩⟩,⟨⟨Z992,(R (R Z4804 u8 8) u22 22),(R Z7771 u94 94),Z992⟩,⟨(R u45 Z1892 45),(R (R Z5495 u22 22) u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2665,(R Z6304 u88 88),Z2665,Z2665⟩,⟨Z3548,(R Z6996 u70 70),Z3548,Z3548⟩⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z4951 u63 63) u76 76) u127 127),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2088,(R Z5739 u106 106),Z2088,Z2088⟩,⟨(R Z2810 u23 23),(R Z6482 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3764,(R Z7300 u16 16),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z7340 u16 16) u88 88),(R u65 Z26 65)⟩,⟨(R u90 (R u74 Z1341 74) 90),(R Z5005 u76 76),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,⟨(R Z2179 u10 10),Z5764,(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨(R Z2861 u64 64),Z6544,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z331,Z4302,(R (R Z7460 u64 64) u94 94),Z331⟩,⟨Z1480,(R (R Z5257 u63 63) u127 127),Z1480,Z1480⟩,⟨(R u45 Z2332 45),(R Z5855 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3089,Z6734,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z807 78),Z4696,(R (R Z7672 u64 64) u88 88),(R u78 Z807 78)⟩,⟨Z1756,Z5374,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6084 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3352,(R Z6862 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1019,(R Z4866 u8 8),Z7797,Z1019⟩,⟨Z1972,(R Z5666 u106 106),Z1972,Z1972⟩,⟨(R u49 Z2699 49),Z6372,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3604,(R (R Z7033 u64 64) u70 70),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R (R Z7362 u16 16) u94 94),(R u65 Z116 65)⟩,⟨Z1383,(R (R Z5023 u76 76) u106 106),Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R (R Z5782 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u88 88),(R Z6574 u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4492 u106 106),(R Z7507 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5277,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5903,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3124 45),Z6783,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z883,(R (R (R Z4745 u8 8) u76 76) u106 106),(R Z7733 u94 94),Z883⟩,⟨Z1849,Z5398,Z1849,Z1849⟩,⟨(R u113 Z2602 113),(R Z6134 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3439,(R Z6895 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R (R (R Z4893 u8 8) u63 63) u106 106) u127 127),(R Z7829 u64 64),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2043,(R Z5693 u106 106),Z2043,Z2043⟩,⟨(R Z2758 u22 22),Z6418,(R Z2758 u22 22),(R Z2758 u22 22)⟩,⟨Z3656,(R Z7094 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z174,(R Z4038 u8 8),(R Z7379 u16 16),Z174⟩,⟨Z1419,(R (R Z5043 u76 76) u106 106),Z1419,Z1419⟩,⟨(R u43 Z2250 43),(R Z5804 u106 106),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2972 u26 26),Z6612,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z4568 u106 106),(R Z7568 u88 88),(R (R Z587 u10 10) u16 16)⟩,⟨(R u87 Z1615 87),(R Z5299 u106 106),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2490 49),Z5990,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u94 94),Z6812,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4788 u8 8),(R Z7753 u64 64),(R u87 Z968 87)⟩,⟨Z1879,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1879,Z1879⟩,⟨Z2647,(R (R Z6257 u16 16) u94 94),Z2647,Z2647⟩,⟨Z3503,(R (R Z6958 u64 64) u70 70),Z3503,Z3503⟩⟩,⟨⟨(R u87 Z1186 87),(R Z4935 u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,Z5713,Z2076,Z2076⟩,⟨Z2779,(R Z6454 u88 88),Z2779,Z2779⟩,⟨Z3719,Z7158,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4118 u63 63) u76 76) u127 127),Z7404,(R u65 Z239 65)⟩,⟨Z1448,Z5200,Z1448,Z1448⟩,⟨(R u109 Z2315 109),(R (R Z5831 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R Z6688 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),Z4624,(R Z7646 u88 88),(R u78 (R u74 Z710 74) 78)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5352,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2516 113),(R Z6048 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3313 u127 127),Z6844,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨Z996,(R (R Z4809 u8 8) u22 22),(R Z7777 u94 94),Z996⟩,⟨(R u109 Z1925 109),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,Z6320,Z2670,Z2670⟩,⟨Z3557,(R (R Z7001 u70 70) u94 94),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1223 u22 22) u23 23),(R (R Z4962 u22 22) u76 76),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2092,Z5744,Z2092,Z2092⟩,⟨(R u87 Z2820 87),(R (R Z6490 u64 64) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3794,(R (R Z7306 u16 16) u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7348 u16 16),(R u1 Z36 1)⟩,⟨(R u90 Z1348 90),(R Z5009 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2218 43),(R Z5768 u106 106),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2869,Z6550,Z2869,Z2869⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4312 u63 63) u127 127),Z7469,(R u87 Z336 87)⟩,⟨Z1503,Z5263,Z1503,Z1503⟩,⟨(R u109 Z2357 109),(R (R (R Z5859 u63 63) u106 106) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3096,Z6742,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4708 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),(R u78 Z818 78)⟩,⟨(R (R Z1782 u66 66) u106 106),Z5379,(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨(R u113 Z2552 113),(R Z6096 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,Z6869,Z3372,Z3372⟩⟩,⟨⟨Z1029,(R Z4871 u8 8),(R Z7807 u64 64),Z1029⟩,⟨Z1990,Z5670,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z6388,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R Z7061 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R (R Z7366 u16 16) u94 94),(R u65 Z128 65)⟩,⟨Z1391,(R Z5027 u76 76),Z1391,Z1391⟩,⟨(R u107 Z2238 107),(R (R Z5787 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R Z6584 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4510 u63 63) u127 127),Z7526,Z512⟩,⟨Z1575,Z5283,Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),Z5960,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3141 109),Z6788,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R (R Z4750 u8 8) u63 63) u76 76) u127 127),(R Z7738 u94 94),(R (R Z908 u22 22) u26 26)⟩,⟨Z1856,(R Z5405 u106 106),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6147,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3464,(R (R Z6922 u16 16) u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u87 Z1072 87),(R (R (R Z4897 u8 8) u63 63) u127 127),Z7834,(R u87 Z1072 87)⟩,⟨Z2048,Z5698,Z2048,Z2048⟩,⟨Z2764,Z6430,Z2764,Z2764⟩,⟨Z3672,(R Z7113 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7386 u16 16),(R (R Z189 u66 66) u76 76)⟩,⟨Z1423,(R Z5047 u76 76),Z1423,Z1423⟩,⟨(R u107 Z2274 107),Z5811,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2983,Z6634,Z2983,Z2983⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z4586 u63 63) u127 127),(R Z7596 u64 64),(R (R Z591 u10 10) u16 16)⟩,⟨Z1627,Z5305,Z1627,Z1627⟩,⟨(R u49 Z2499 49),(R Z5996 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3301,(R Z6821 u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u87 Z979 87),(R Z4792 u8 8),(R Z7758 u64 64),(R u87 Z979 87)⟩,⟨Z1883,(R Z5476 u22 22),Z1883,Z1883⟩,⟨Z2651,(R Z6280 u16 16),Z2651,Z2651⟩,⟨Z3519,(R (R Z6977 u70 70) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u87 Z1190 87),(R Z4942 u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,Z5722,Z2080,Z2080⟩,⟨Z2783,(R Z6464 u88 88),Z2783,Z2783⟩,⟨Z3737,(R Z7166 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z4208,(R Z7424 u88 88),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1464 u76 76),Z5206,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2320 109),Z5835,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,(R Z6710 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z747 u16 16),Z4636,(R (R Z7654 u88 88) u94 94),(R Z747 u16 16)⟩,⟨Z1678,(R Z5357 u106 106),Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R (R Z6056 u70 70) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3317,(R Z6848 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1000,(R Z4847 u8 8),(R Z7782 u94 94),Z1000⟩,⟨Z1943,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1943,Z1943⟩,⟨Z2674,Z6340,Z2674,Z2674⟩,⟨Z3578,(R (R Z7005 u70 70) u94 94),Z3578,Z3578⟩⟩,⟨⟨Z1254,(R Z4992 u76 76),Z1254,Z1254⟩,⟨Z2096,(R (R Z5749 u63 63) u127 127),Z2096,Z2096⟩,⟨(R Z2834 u127 127),(R Z6500 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3810,(R Z7314 u16 16),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R (R Z7333 u16 16) u88 88),(R u1 Z4 1)⟩,⟨(R u90 Z1281 90),(R Z4998 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2102,Z5754,Z2102,Z2102⟩,⟨Z2846,Z6522,Z2846,Z2846⟩⟩,⟨⟨Z315,(R (R Z4250 u63 63) u127 127),(R Z7431 u88 88),Z315⟩,⟨Z1470,Z5249,Z1470,Z1470⟩,⟨(R u109 Z2325 109),Z5844,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3075 u64 64),(R Z6721 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4672 u63 63) u127 127),(R Z7660 u88 88),Z772⟩,⟨Z1731,Z5363,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z6068 u70 70) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R Z6853 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1005,(R Z4856 u8 8),(R Z7788 u94 94),Z1005⟩,⟨Z1955,Z5658,Z1955,Z1955⟩,⟨Z2679,(R Z6356 u88 88),Z2679,Z2679⟩,⟨Z3593,(R Z7016 u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7354 u16 16),(R u1 Z45 1)⟩,⟨Z1361,(R Z5016 u76 76),Z1361,Z1361⟩,⟨(R u107 Z2226 107),(R Z5774 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,Z6560,Z2878,Z2878⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4368 u22 22) u63 63) u127 127),Z7477,(R u87 Z346 87)⟩,⟨(R Z1514 u94 94),Z5269,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5865 u63 63) u127 127),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3101,(R Z6769 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4728 u63 63) u127 127),(R (R Z7684 u64 64) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5387,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6116,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,(R Z6877 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4878 u8 8),(R Z7817 u64 64),(R Z1037 u88 88)⟩,⟨(R Z1995 u70 70),Z5678,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2726 113),(R Z6404 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3633,Z7068,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,(R Z3986 u8 8),(R Z7372 u16 16),Z161⟩,⟨Z1408,(R Z5033 u76 76),Z1408,Z1408⟩,⟨(R u43 Z2243 43),Z5793,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R Z6590 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z531 43),Z4536,(R Z7536 u94 94),(R u43 Z531 43)⟩,⟨Z1601,Z5290,Z1601,Z1601⟩,⟨Z2479,Z5978,Z2479,Z2479⟩,⟨Z3176,(R Z6797 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R Z932 u66 66),(R Z4776 u8 8),Z7744,(R Z932 u66 66)⟩,⟨Z1863,(R (R Z5414 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2626,(R Z6236 u16 16),Z2626,Z2626⟩,⟨Z3491,(R Z6932 u70 70),Z3491,Z3491⟩⟩,⟨⟨Z1128,(R Z4921 u76 76),(R Z7841 u64 64),Z1128⟩,⟨Z2054,(R (R Z5704 u63 63) u127 127),Z2054,Z2054⟩,⟨Z2772,Z6440,Z2772,Z2772⟩,⟨Z3707,(R Z7141 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4098 u76 76) u106 106),(R Z7392 u16 16),(R u1 Z195 1)⟩,⟨(R Z1435 u26 26),(R Z5052 u76 76),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2301 45),Z5819,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z6672 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4600 u106 106),Z7613,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5310,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6012,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,(R (R Z6828 u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z989,(R (R (R Z4798 u8 8) u63 63) u127 127),(R Z7768 u64 64),Z989⟩,⟨Z1888,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1888,Z1888⟩,⟨Z2662,Z6298,Z2662,Z2662⟩,⟨Z3545,(R Z6993 u70 70),Z3545,Z3545⟩⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R Z4948 u76 76),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2085,Z5734,Z2085,Z2085⟩,⟨Z2790,(R Z6476 u88 88),Z2790,Z2790⟩,⟨Z3761,(R Z7297 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R (R Z7337 u16 16) u88 88),(R u1 Z12 1)⟩,⟨(R Z1306 u73 73),(R Z5002 u76 76),(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2176,(R (R Z5760 u63 63) u127 127),Z2176,Z2176⟩,⟨Z2853,(R Z6536 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z328,Z4276,(R Z7452 u64 64),Z328⟩,⟨Z1474,Z5254,Z1474,Z1474⟩,⟨Z2329,(R (R Z5852 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3083,(R Z6728 u70 70),Z3083,Z3083⟩⟩,⟨⟨Z776,(R Z4684 u106 106),(R Z7668 u88 88),Z776⟩,⟨Z1749,Z5371,Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z6076 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩,⟨⟨Z1009,(R Z4860 u8 8),(R (R Z7793 u64 64) u94 94),Z1009⟩,⟨Z1962,Z5663,Z1962,Z1962⟩,⟨(R u49 Z2687 49),Z6364,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3601,(R Z7024 u70 70),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z7358 u16 16),(R u1 Z92 1)⟩,⟨Z1367,(R (R (R Z5020 u63 63) u76 76) u127 127),Z1367,Z1367⟩,⟨(R u107 Z2230 107),Z5779,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2889 u88 88),(R Z6568 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z388,Z4474,(R Z7502 u88 88),Z388⟩,⟨Z1523,Z5274,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5870 u63 63) u127 127),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,(R (R Z6778 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4742 u8 8) u76 76),(R Z7702 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,Z5394,Z1841,Z1841⟩,⟨(R u49 Z2578 49),Z6128,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,(R Z6887 u70 70),Z3434,Z3434⟩⟩,⟨⟨Z1042,(R (R (R Z4882 u8 8) u63 63) u127 127),Z7824,Z1042⟩,⟨Z2018,Z5685,Z2018,Z2018⟩,⟨Z2748,Z6412,Z2748,Z2748⟩,⟨Z3641,(R Z7086 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4020 u8 8),(R (R Z7376 u16 16) u64 64),(R Z166 u8 8)⟩,⟨Z1412,(R Z5040 u76 76),Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z5799,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),(R (R Z6598 u64 64) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z559 u73 73) u76 76),Z4556,(R Z7556 u64 64),(R (R Z559 u73 73) u76 76)⟩,⟨(R u87 Z1609 87),Z5294,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2484,Z5986,Z2484,Z2484⟩,⟨Z3186,Z6808,Z3186,Z3186⟩⟩,⟨⟨(R Z959 u23 23),(R Z4782 u8 8),Z7749,(R Z959 u23 23)⟩,⟨Z1875,(R Z5451 u22 22),Z1875,Z1875⟩,⟨Z2642,(R (R Z6248 u16 16) u88 88),Z2642,Z2642⟩,⟨Z3498,(R Z6943 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z4931 u76 76) u106 106),(R Z7847 u64 64),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2061,Z5710,Z2061,Z2061⟩,⟨Z2776,(R Z6448 u64 64),Z2776,Z2776⟩,⟨Z3713,Z7152,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4108 u76 76),(R Z7399 u88 88),(R u1 Z206 1)⟩,⟨(R u90 Z1443 90),(R (R (R Z5056 u63 63) u76 76) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2312 45),(R (R (R Z5827 u63 63) u106 106) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3028 107),Z6682,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4616,(R (R Z7634 u88 88) u94 94),(R u109 Z660 109)⟩,⟨Z1658,(R Z5323 u22 22),Z1658,Z1658⟩,⟨(R u113 Z2513 113),(R Z6032 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3310,Z6841,Z3310,Z3310⟩⟩,⟨⟨Z993,(R (R Z4805 u8 8) u22 22),(R Z7772 u94 94),Z993⟩,⟨(R u45 Z1898 45),(R (R (R (R Z5498 u22 22) u63 63) u106 106) u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2666,Z6308,Z2666,Z2666⟩,⟨Z3550,(R Z6997 u70 70),Z3550,Z3550⟩⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R (R Z4954 u22 22) u76 76),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2089,(R Z5740 u106 106),Z2089,Z2089⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z6484 u88 88),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩,⟨Z3765,(R Z7301 u16 16),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R (R (R Z7342 u16 16) u64 64) u88 88),(R u65 Z27 65)⟩,⟨(R u90 Z1342 90),(R (R Z5006 u76 76) u106 106),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2211 43),Z5765,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2866 u64 64),Z6546,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z332 87),Z4304,Z7463,(R u87 Z332 87)⟩,⟨Z1489,Z5258,Z1489,Z1489⟩,⟨(R u45 Z2334 45),(R (R (R Z5856 u63 63) u106 106) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3091,(R Z6736 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z811,Z4700,(R Z7673 u88 88),Z811⟩,⟨(R (R Z1779 u66 66) u106 106),Z5375,(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨(R u113 Z2549 113),(R Z6088 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3353,Z6863,Z3353,Z3353⟩⟩,⟨⟨Z1023,(R (R (R Z4867 u8 8) u63 63) u127 127),Z7798,Z1023⟩,⟨Z1980,Z5667,Z1980,Z1980⟩,⟨(R u49 Z2700 49),Z6382,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3613,(R (R Z7035 u64 64) u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R (R Z7363 u16 16) u94 94),(R u65 Z117 65)⟩,⟨Z1385,(R Z5024 u76 76),Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z5783,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2895 49),(R Z6576 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4494,(R (R Z7511 u64 64) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5279 u106 106),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2435,(R Z5950 u64 64),Z2435,Z2435⟩,⟨(R u45 Z3125 45),(R Z6784 u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4747 u8 8) u76 76),(R Z7734 u94 94),(R (R Z904 u22 22) u26 26)⟩,⟨Z1850,Z5399,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R Z6136 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,(R Z6898 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R Z1068 u23 23),(R Z4894 u8 8),(R Z7831 u64 64),(R Z1068 u23 23)⟩,⟨Z2044,(R Z5694 u106 106),Z2044,Z2044⟩,⟨(R Z2759 u22 22),Z6420,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3658,(R Z7108 u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z177,(R Z4040 u8 8),(R (R Z7382 u16 16) u64 64),Z177⟩,⟨Z1420,(R (R Z5044 u76 76) u106 106),Z1420,Z1420⟩,⟨(R u43 Z2251 43),(R (R (R Z5806 u63 63) u106 106) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,Z6624,Z2973,Z2973⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4570,(R Z7572 u88 88),(R (R Z588 u10 10) u16 16)⟩,⟨(R Z1621 u127 127),(R Z5301 u106 106),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2491 49),Z5991,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3208 u94 94),Z6813,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4789 u8 8),Z7754,(R u87 Z969 87)⟩,⟨Z1880,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1880,Z1880⟩,⟨Z2648,(R (R Z6260 u16 16) u94 94),Z2648,Z2648⟩,⟨Z3505,(R (R Z6962 u70 70) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u87 Z1187 87),(R (R (R Z4936 u63 63) u76 76) u127 127),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,Z5715,Z2077,Z2077⟩,⟨Z2780,(R Z6456 u88 88),Z2780,Z2780⟩,⟨Z3721,Z7161,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R (R Z4119 u63 63) u76 76) u127 127),Z7405,(R Z244 u70 70)⟩,⟨(R u90 Z1450 90),Z5201,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2316 109),Z5832,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),(R Z6698 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R Z4626 u106 106),(R Z7647 u88 88),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5353,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2517 113),(R Z6050 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u127 127),Z6845,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z997,(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R Z7778 u94 94),Z997⟩,⟨(R u109 Z1930 109),(R Z5503 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,Z6324,Z2671,Z2671⟩,⟨Z3559,(R (R Z7002 u70 70) u94 94),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z4963 u22 22) u76 76),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2093,Z5745,Z2093,Z2093⟩,⟨(R u87 Z2823 87),(R (R Z6492 u64 64) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3795,(R Z7310 u16 16),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3849,(R Z7349 u16 16),(R u1 Z38 1)⟩,⟨(R u90 (R u74 Z1349 74) 90),(R Z5010 u76 76),(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,⟨(R u43 Z2222 43),Z5769,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2871,Z6552,Z2871,Z2871⟩⟩,⟨⟨(R u87 Z340 87),(R Z4324 u22 22),Z7471,(R u87 Z340 87)⟩,⟨Z1506,Z5265,Z1506,Z1506⟩,⟨(R u109 Z2358 109),(R Z5860 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3097,Z6745,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z819 78),Z4712,(R Z7678 u88 88),(R u78 Z819 78)⟩,⟨(R u43 Z1789 43),Z5380,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,Z6870,Z3373,Z3373⟩⟩,⟨⟨Z1030,(R Z4872 u8 8),Z7808,Z1030⟩,⟨(R Z1991 u70 70),(R (R Z5671 u63 63) u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2714 113),Z6394,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,(R Z7064 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R (R Z7368 u16 16) u94 94),(R u65 Z130 65)⟩,⟨Z1394,(R (R (R Z5028 u63 63) u76 76) u127 127),Z1394,Z1394⟩,⟨(R u107 Z2239 107),(R (R Z5788 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R Z6585 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4512 u63 63) u127 127),(R Z7530 u64 64),(R u43 Z519 43)⟩,⟨Z1578,(R (R Z5284 u63 63) u127 127),Z1578,Z1578⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5968 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3150 109),Z6790,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4768 u8 8),(R (R Z7740 u64 64) u94 94),(R u90 Z920 90)⟩,⟨Z1857,(R (R (R Z5407 u63 63) u106 106) u127 127),Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6152,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3465,(R (R Z6924 u16 16) u70 70),Z3465,Z3465⟩⟩,⟨⟨Z1076,(R Z4898 u8 8),Z7835,Z1076⟩,⟨Z2049,Z5699,Z2049,Z2049⟩,⟨Z2768,Z6432,Z2768,Z2768⟩,⟨Z3674,(R Z7128 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4074 u76 76),(R (R Z7387 u16 16) u64 64),(R Z190 u66 66)⟩,⟨Z1430,(R Z5048 u76 76),Z1430,Z1430⟩,⟨(R u107 Z2276 107),(R (R Z5813 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2985 90),Z6638,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z618,(R (R Z4587 u63 63) u127 127),(R Z7599 u94 94),Z618⟩,⟨Z1630,(R (R Z5306 u63 63) u127 127),Z1630,Z1630⟩,⟨(R u49 Z2505 49),Z6000,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3302,(R Z6822 u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u87 Z980 87),(R Z4794 u8 8),Z7760,(R u87 Z980 87)⟩,⟨Z1884,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1884,Z1884⟩,⟨Z2653,(R Z6284 u16 16),Z2653,Z2653⟩,⟨Z3521,(R (R Z6978 u70 70) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u87 Z1191 87),(R Z4943 u76 76),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2081,(R (R Z5724 u63 63) u127 127),Z2081,Z2081⟩,⟨Z2784,(R Z6466 u88 88),Z2784,Z2784⟩,⟨Z3756,(R Z7169 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4222,(R (R Z7425 u88 88) u94 94),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1466,(R (R Z5207 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u109 Z2321 109),(R (R Z5836 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R Z6712 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z748 u16 16),Z4640,(R (R Z7655 u88 88) u94 94),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5358,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6060 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R Z6849 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1001,(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z7783 u94 94),Z1001⟩,⟨Z1946,Z5653,Z1946,Z1946⟩,⟨Z2675,(R Z6348 u64 64),Z2675,Z2675⟩,⟨Z3581,(R (R Z7006 u70 70) u94 94),Z3581,Z3581⟩⟩,⟨⟨(R Z1275 u26 26),(R Z4993 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2097,Z5750,Z2097,Z2097⟩,⟨Z2840,Z6504,Z2840,Z2840⟩,⟨Z3811,(R Z7316 u16 16),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R (R (R Z7334 u16 16) u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R u90 Z1284 90),(R Z4999 u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5755 u106 106),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6526,Z2847,Z2847⟩⟩,⟨⟨Z318,(R (R Z4252 u63 63) u127 127),(R (R Z7433 u64 64) u88 88),Z318⟩,⟨Z1471,Z5250,Z1471,Z1471⟩,⟨(R u109 Z2326 109),Z5845,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3076,(R (R Z6722 u70 70) u94 94),Z3076,Z3076⟩⟩,⟨⟨Z773,(R Z4674 u106 106),(R Z7662 u88 88),Z773⟩,⟨Z1742,(R Z5367 u106 106),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6070 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z6854 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1006,(R Z4857 u8 8),(R (R Z7790 u64 64) u94 94),Z1006⟩,⟨Z1956,Z5660,Z1956,Z1956⟩,⟨Z2680,Z6358,Z2680,Z2680⟩,⟨Z3595,(R Z7019 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7355 u16 16),Z88⟩,⟨Z1362,(R Z5017 u76 76),Z1362,Z1362⟩,⟨(R u107 Z2227 107),(R Z5776 u106 106),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2880,Z6562,Z2880,Z2880⟩⟩,⟨⟨Z348,Z4469,(R Z7478 u64 64),Z348⟩,⟨(R Z1515 u94 94),Z5270,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2382,Z5866,Z2382,Z2382⟩,⟨Z3102,(R (R Z6770 u16 16) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4730 u63 63) u127 127),(R (R Z7686 u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z5389 u63 63) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),(R Z6122 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3388,(R Z6880 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4879 u8 8),Z7818,(R Z1038 u88 88)⟩,⟨Z1996,(R (R Z5679 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2731,Z6406,Z2731,Z2731⟩,⟨Z3635,Z7075,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3988 u8 8),(R Z7373 u16 16),(R Z162 u8 8)⟩,⟨Z1409,(R Z5034 u76 76),Z1409,Z1409⟩,⟨(R u43 Z2244 43),Z5794,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R Z6592 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z556 107),Z4540,(R (R Z7538 u64 64) u94 94),(R u107 Z556 107)⟩,⟨(R u87 Z1603 87),(R (R Z5291 u63 63) u127 127),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2481,Z5980,Z2481,Z2481⟩,⟨(R Z3179 u64 64),Z6800,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,(R Z4779 u8 8),Z7745,Z936⟩,⟨Z1869,(R (R Z5416 u63 63) u127 127),Z1869,Z1869⟩,⟨Z2628,(R Z6240 u16 16),Z2628,Z2628⟩,⟨Z3493,(R Z6939 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z4925 u76 76),(R Z7842 u64 64),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2055,Z5705,Z2055,Z2055⟩,⟨Z2773,Z6442,Z2773,Z2773⟩,⟨Z3708,(R (R Z7144 u64 64) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4100 u76 76) u106 106),(R Z7393 u16 16),(R u1 Z199 1)⟩,⟨(R Z1437 u26 26),(R (R (R Z5053 u63 63) u76 76) u127 127),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2306 45),Z5820,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3002 43),Z6674,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4604,(R Z7617 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5311 u63 63) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6018,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3307,Z6833,Z3307,Z3307⟩⟩,⟨⟨Z990,(R (R Z4801 u8 8) u22 22),(R Z7769 u94 94),Z990⟩,⟨Z1889,(R Z5489 u22 22),Z1889,Z1889⟩,⟨Z2663,Z6300,Z2663,Z2663⟩,⟨Z3546,(R Z6994 u70 70),Z3546,Z3546⟩⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R Z4949 u76 76),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2086,(R (R Z5737 u63 63) u127 127),Z2086,Z2086⟩,⟨Z2793,(R Z6478 u88 88),Z2793,Z2793⟩,⟨Z3762,(R (R Z7298 u16 16) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R (R Z7338 u16 16) u88 88),(R u1 Z18 1)⟩,⟨(R u90 Z1335 90),(R Z5003 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2177 u10 10),(R Z5762 u106 106),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2856,Z6540,Z2856,Z2856⟩⟩,⟨⟨(R u87 Z329 87),(R Z4292 u106 106),(R Z7456 u94 94),(R u87 Z329 87)⟩,⟨Z1475,Z5255,Z1475,Z1475⟩,⟨(R u45 Z2330 45),(R Z5853 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3085,(R (R Z6730 u64 64) u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z805 78),(R Z4688 u106 106),(R Z7669 u88 88),(R u78 Z805 78)⟩,⟨Z1754,(R (R Z5372 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z6078 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,Z6858,Z3339,Z3339⟩⟩,⟨⟨Z1017,(R Z4864 u8 8),(R (R Z7795 u64 64) u94 94),Z1017⟩,⟨Z1964,Z5664,Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z6366 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3602,(R (R Z7026 u64 64) u70 70),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R Z7360 u16 16),(R u1 Z100 1)⟩,⟨Z1369,(R Z5021 u76 76),Z1369,Z1369⟩,⟨(R u107 Z2232 107),Z5780,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2890 u88 88),(R Z6570 u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z397,Z4478,(R (R Z7503 u88 88) u94 94),Z397⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5275,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5871 u63 63) u127 127),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3111 45),Z6779,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4743 u8 8) u76 76),(R (R Z7704 u64 64) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1843,Z5395,Z1843,Z1843⟩,⟨(R u49 Z2579 49),Z6130,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3436,(R (R Z6889 u70 70) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R Z4885 u8 8),Z7825,(R (R Z1063 u22 22) u23 23)⟩,⟨Z2020,(R (R Z5686 u63 63) u127 127),Z2020,Z2020⟩,⟨(R Z2756 u22 22),(R Z6414 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3653,Z7088,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4032 u8 8),(R Z7377 u16 16),(R Z167 u8 8)⟩,⟨Z1413,(R (R (R Z5041 u63 63) u76 76) u127 127),Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R (R Z5801 u63 63) u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),(R (R Z6599 u64 64) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z585,Z4560,(R Z7560 u64 64),Z585⟩,⟨Z1610,(R (R Z5297 u63 63) u127 127),Z1610,Z1610⟩,⟨Z2485,Z5988,Z2485,Z2485⟩,⟨Z3195,(R Z6809 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z960,(R (R (R Z4783 u8 8) u63 63) u127 127),Z7750,Z960⟩,⟨Z1876,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1876,Z1876⟩,⟨Z2645,(R Z6254 u16 16),Z2645,Z2645⟩,⟨Z3500,(R (R Z6950 u70 70) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4932 u76 76),(R Z7848 u64 64),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2063,(R Z5711 u106 106),Z2063,Z2063⟩,⟨Z2777,(R Z6450 u88 88),Z2777,Z2777⟩,⟨Z3715,Z7155,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4116 u76 76),Z7401,(R u65 Z231 65)⟩,⟨Z1444,Z5197,Z1444,Z1444⟩,⟨(R u109 Z2313 109),Z5829,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),Z6684,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4618 u63 63) u127 127),(R (R Z7643 u88 88) u94 94),(R u109 Z664 109)⟩,⟨Z1661,(R Z5325 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2514 113),(R (R Z6040 u16 16) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u127 127),Z6842,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨Z994,(R (R Z4806 u8 8) u22 22),(R (R Z7775 u64 64) u94 94),Z994⟩,⟨(R u109 Z1918 109),(R Z5499 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,Z6312,Z2668,Z2668⟩,⟨Z3553,(R Z6998 u70 70),Z3553,Z3553⟩⟩,⟨⟨Z1219,(R (R Z4958 u22 22) u76 76),Z1219,Z1219⟩,⟨Z2090,(R Z5741 u106 106),Z2090,Z2090⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z6486 u88 88),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩,⟨Z3769,(R Z7303 u16 16),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3843,(R Z7345 u16 16),(R u65 Z30 65)⟩,⟨(R u90 (R u74 Z1343 74) 90),(R Z5007 u76 76),(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,⟨(R u43 Z2213 43),Z5766,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,Z6548,Z2867,Z2867⟩⟩,⟨⟨Z333,Z4306,(R Z7467 u64 64),Z333⟩,⟨Z1490,Z5260,Z1490,Z1490⟩,⟨(R u45 Z2335 45),(R Z5857 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3093,Z6738,Z3093,Z3093⟩⟩,⟨⟨Z812,Z4704,(R Z7674 u88 88),Z812⟩,⟨(R Z1780 u66 66),(R Z5376 u106 106),(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨(R u113 Z2550 113),(R Z6092 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨Z1024,(R Z4868 u8 8),(R Z7802 u64 64),Z1024⟩,⟨Z1981,Z5668,Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6384,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3614,(R Z7053 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R (R Z7364 u16 16) u94 94),(R u65 Z118 65)⟩,⟨Z1387,(R Z5025 u76 76),Z1387,Z1387⟩,⟨(R u107 Z2236 107),(R (R Z5785 u63 63) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),(R Z6580 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z404 u88 88),Z4496,(R Z7522 u94 94),(R Z404 u88 88)⟩,⟨Z1572,Z5281,Z1572,Z1572⟩,⟨(R Z2456 u64 64),(R Z5954 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3137 109),Z6786,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4748 u8 8) u76 76),(R Z7736 u94 94),(R (R Z905 u22 22) u26 26)⟩,⟨Z1851,(R Z5403 u106 106),Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6140,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,(R (R Z6917 u16 16) u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u87 Z1070 87),(R Z4895 u8 8),(R Z7832 u64 64),(R u87 Z1070 87)⟩,⟨Z2046,(R Z5696 u106 106),Z2046,Z2046⟩,⟨(R Z2760 u22 22),Z6422,(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3660,(R Z7111 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z186,(R Z4044 u8 8),(R Z7383 u16 16),Z186⟩,⟨Z1421,(R (R Z5045 u76 76) u106 106),Z1421,Z1421⟩,⟨(R u43 Z2252 43),Z5808,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2976 90),(R Z6628 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z589 u10 10),Z4572,(R (R Z7577 u64 64) u88 88),(R Z589 u10 10)⟩,⟨Z1625,(R (R (R Z5302 u63 63) u106 106) u127 127),Z1625,Z1625⟩,⟨(R u49 Z2495 49),Z5992,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3209 u94 94),(R Z6819 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z970,(R Z4790 u8 8),Z7755,Z970⟩,⟨Z1881,(R Z5473 u22 22),Z1881,Z1881⟩,⟨Z2649,(R Z6264 u16 16),Z2649,Z2649⟩,⟨Z3506,(R (R Z6975 u70 70) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u87 Z1188 87),(R Z4940 u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,(R (R Z5716 u63 63) u127 127),Z2078,Z2078⟩,⟨Z2781,(R (R Z6458 u88 88) u94 94),Z2781,Z2781⟩,⟨Z3733,(R Z7162 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z4120 u63 63) u76 76) u127 127),Z7406,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1452 90),(R Z5202 u106 106),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2317 109),Z5833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u127 127),(R Z6700 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z724,(R Z4628 u106 106),(R Z7649 u88 88),Z724⟩,⟨(R (R Z1675 u88 88) u94 94),Z5354,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2518 113),(R Z6052 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3315 u127 127),Z6846,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z998,(R Z4838 u8 8),(R Z7779 u94 94),Z998⟩,⟨(R u109 Z1931 109),(R (R (R Z5505 u22 22) u63 63) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2672,Z6328,Z2672,Z2672⟩,⟨Z3572,(R (R Z7003 u70 70) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R (R Z4965 u22 22) u63 63) u76 76) u127 127),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2094,(R (R Z5746 u63 63) u127 127),Z2094,Z2094⟩,⟨(R u87 Z2829 87),Z6494,(R u87 Z2829 87),(R u87 Z2829 87)⟩,⟨Z3799,(R (R Z7311 u16 16) u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7351 u16 16),(R u1 Z39 1)⟩,⟨(R u90 (R u74 Z1353 74) 90),(R (R (R Z5011 u63 63) u76 76) u127 127),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,⟨(R u43 Z2223 43),Z5770,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,Z6554,Z2872,Z2872⟩⟩,⟨⟨(R u87 Z342 87),(R Z4340 u22 22),Z7474,(R u87 Z342 87)⟩,⟨Z1507,Z5266,Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z5861 u63 63) u106 106) u127 127),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3098,Z6746,Z3098,Z3098⟩⟩,⟨⟨Z823,Z4716,(R Z7679 u88 88),Z823⟩,⟨(R u107 Z1815 107),(R (R Z5381 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩,⟨⟨Z1031,(R Z4873 u8 8),Z7810,Z1031⟩,⟨(R Z1992 u70 70),Z5672,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2718 113),Z6396,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3619,(R Z7065 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3962,(R (R (R Z7369 u16 16) u64 64) u94 94),Z139⟩,⟨Z1395,(R (R Z5030 u76 76) u106 106),Z1395,Z1395⟩,⟨(R u107 Z2240 107),Z5789,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R Z6586 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z522 43),Z4515,(R Z7533 u94 94),(R u43 Z522 43)⟩,⟨Z1584,Z5287,Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),Z5972,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3151 109),(R Z6792 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z922,(R (R Z4769 u8 8) u22 22),Z7741,Z922⟩,⟨Z1858,Z5409,Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3467,(R (R Z6926 u16 16) u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u87 Z1082 87),(R (R (R Z4900 u8 8) u63 63) u127 127),(R Z7836 u64 64),(R u87 Z1082 87)⟩,⟨Z2050,Z5700,Z2050,Z2050⟩,⟨Z2769,Z6434,Z2769,Z2769⟩,⟨Z3675,Z7129,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4078 u76 76),(R Z7388 u16 16),(R (R Z191 u66 66) u76 76)⟩,⟨Z1431,(R Z5049 u76 76),Z1431,Z1431⟩,⟨(R (R Z2294 u76 76) u106 106),Z5814,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u90 Z2987 90),Z6646,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4588 u63 63) u127 127),(R Z7601 u94 94),(R u45 Z631 45)⟩,⟨Z1636,Z5307,Z1636,Z1636⟩,⟨(R u113 Z2506 113),Z6002,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3303,(R Z6823 u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u87 Z981 87),(R Z4795 u8 8),(R Z7762 u64 64),(R u87 Z981 87)⟩,⟨Z1885,(R Z5481 u22 22),Z1885,Z1885⟩,⟨Z2654,(R (R Z6289 u16 16) u64 64),Z2654,Z2654⟩,⟨Z3522,(R (R Z6979 u70 70) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u87 Z1192 87),(R Z4944 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,Z5727,Z2082,Z2082⟩,⟨Z2785,(R Z6468 u88 88),Z2785,Z2785⟩,⟨Z3758,(R Z7171 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z4232 u106 106),(R Z7427 u88 88),(R (R Z272 u14 14) u22 22)⟩,⟨Z1467,(R (R (R Z5221 u22 22) u63 63) u127 127),Z1467,Z1467⟩,⟨(R u109 Z2322 109),(R (R Z5837 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3068,(R Z6713 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4646 u63 63) u127 127),(R (R Z7656 u88 88) u94 94),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5360,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z6062 u70 70),Z2522,Z2522⟩,⟨Z3320,(R Z6850 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1002,(R Z4850 u8 8),(R Z7784 u94 94),Z1002⟩,⟨Z1949,Z5654,Z1949,Z1949⟩,⟨Z2676,Z6350,Z2676,Z2676⟩,⟨Z3585,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3585,Z3585⟩⟩,⟨⟨(R Z1276 u26 26),(R Z4994 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2099,(R (R Z5751 u63 63) u127 127),Z2099,Z2099⟩,⟨Z2841,Z6514,Z2841,Z2841⟩,⟨Z3813,(R (R Z7319 u16 16) u64 64),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R (R Z7335 u16 16) u88 88),(R u1 Z8 1)⟩,⟨(R u90 Z1287 90),(R Z5000 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5756,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z6532 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4266,(R Z7444 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨Z1472,(R Z5252 u106 106),Z1472,Z1472⟩,⟨(R u109 Z2327 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),(R Z6724 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z774,(R Z4676 u106 106),(R (R Z7666 u64 64) u88 88),Z774⟩,⟨Z1744,Z5368,Z1744,Z1744⟩,⟨(R u49 Z2527 49),(R Z6072 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3328,(R (R Z6855 u64 64) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1007,(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7791 u94 94),Z1007⟩,⟨Z1959,Z5661,Z1959,Z1959⟩,⟨Z2681,Z6360,Z2681,Z2681⟩,⟨Z3598,(R (R Z7021 u64 64) u70 70),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R Z7356 u16 16),(R u1 Z89 1)⟩,⟨Z1365,(R Z5018 u76 76),Z1365,Z1365⟩,⟨(R u107 Z2228 107),(R Z5777 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,Z6564,Z2883,Z2883⟩⟩,⟨⟨Z384,Z4470,(R Z7482 u64 64),Z384⟩,⟨(R Z1516 u94 94),(R Z5271 u106 106),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5867 u63 63) u127 127),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3103,(R Z6771 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4732 u63 63) u127 127),(R Z7696 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z5392,Z1837,Z1837⟩,⟨Z2575,(R Z6124 u88 88),Z2575,Z2575⟩,⟨Z3432,(R (R Z6885 u16 16) u70 70),Z3432,Z3432⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4880 u8 8),Z7820,(R Z1040 u88 88)⟩,⟨Z2006,Z5680,Z2006,Z2006⟩,⟨Z2734,Z6408,Z2734,Z2734⟩,⟨Z3637,Z7076,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3992 u8 8) u22 22),(R Z7374 u16 16),(R Z163 u8 8)⟩,⟨Z1410,(R (R (R Z5035 u63 63) u76 76) u127 127),Z1410,Z1410⟩,⟨(R u43 Z2245 43),(R (R Z5795 u63 63) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,(R Z6596 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4550 u63 63) u127 127),Z7542,(R u107 Z557 107)⟩,⟨Z1604,(R Z5292 u106 106),Z1604,Z1604⟩,⟨Z2482,(R Z5982 u88 88),Z2482,Z2482⟩,⟨(R Z3181 u64 64),Z6801,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4780 u8 8),Z7746,(R Z957 u23 23)⟩,⟨Z1870,(R (R Z5417 u63 63) u127 127),Z1870,Z1870⟩,⟨Z2634,(R Z6242 u16 16),Z2634,Z2634⟩,⟨Z3495,(R Z6940 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z4927 u76 76),Z7843,(R (R Z1143 u88 88) u94 94)⟩,⟨Z2057,(R (R Z5706 u63 63) u127 127),Z2057,Z2057⟩,⟨Z2774,Z6444,Z2774,Z2774⟩,⟨Z3710,Z7147,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4102 u76 76),(R (R Z7394 u16 16) u64 64),(R u1 Z200 1)⟩,⟨(R u90 Z1440 90),(R Z5054 u76 76),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2309 45),Z5821,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3009 43),Z6676,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4608,Z7618,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5312 u63 63) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6022,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3308,(R Z6839 u94 94),Z3308,Z3308⟩⟩,⟨⟨Z991,(R (R Z4803 u8 8) u22 22),(R Z7770 u94 94),Z991⟩,⟨Z1890,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1890,Z1890⟩,⟨Z2664,(R Z6302 u88 88),Z2664,Z2664⟩,⟨Z3547,(R Z6995 u70 70),Z3547,Z3547⟩⟩,⟨⟨(R (R u87 Z1197 87) u88 88),(R Z4950 u76 76),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2087,(R Z5738 u106 106),Z2087,Z2087⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z6480 u88 88),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩,⟨Z3763,(R Z7299 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R (R Z7339 u16 16) u88 88),(R u65 Z24 65)⟩,⟨(R u90 (R u74 Z1336 74) 90),(R Z5004 u76 76),(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,⟨(R Z2178 u10 10),Z5763,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2859,Z6542,Z2859,Z2859⟩⟩,⟨⟨Z330,Z4294,(R Z7457 u94 94),Z330⟩,⟨Z1477,Z5256,Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R Z5854 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3087,Z6733,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4692 u63 63) u106 106) u127 127),(R Z7670 u88 88),(R u78 Z806 78)⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z6082 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3351,Z6860,Z3351,Z3351⟩⟩,⟨⟨Z1018,(R Z4865 u8 8),(R (R Z7796 u64 64) u94 94),Z1018⟩,⟨Z1965,Z5665,Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z6368 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3603,(R (R Z7030 u64 64) u70 70),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R (R Z7361 u16 16) u64 64),(R u65 Z115 65)⟩,⟨Z1371,(R Z5022 u76 76),Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z5781,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2891 u88 88),(R Z6572 u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4490 u106 106),(R Z7506 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5276 u63 63) u127 127),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5872 u63 63) u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3115 45),(R Z6781 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4744 u8 8) u76 76),(R Z7722 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,(R (R Z5396 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6132,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3437,(R (R Z6892 u70 70) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z4888 u8 8) u63 63) u127 127),(R Z7826 u64 64),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2032,(R Z5687 u106 106),Z2032,Z2032⟩,⟨(R Z2757 u22 22),(R Z6416 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3654,Z7089,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z173,(R Z4036 u8 8),(R Z7378 u16 16),Z173⟩,⟨Z1418,(R (R Z5042 u76 76) u106 106),Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z5802 u106 106),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2971 u26 26),(R (R Z6600 u64 64) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z4566 u106 106),(R Z7563 u64 64),(R (R Z586 u10 10) u16 16)⟩,⟨(R u87 Z1612 87),(R Z5298 u106 106),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2486,Z5989,Z2486,Z2486⟩,⟨(R Z3206 u94 94),Z6811,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4787 u8 8),Z7751,(R u87 Z967 87)⟩,⟨Z1878,(R (R Z5458 u22 22) u106 106),Z1878,Z1878⟩,⟨Z2646,(R Z6256 u16 16),Z2646,Z2646⟩,⟨Z3501,(R Z6951 u70 70),Z3501,Z3501⟩⟩,⟨⟨(R u87 Z1185 87),(R Z4934 u76 76),(R Z7850 u64 64),(R u87 Z1185 87)⟩,⟨Z2066,Z5712,Z2066,Z2066⟩,⟨Z2778,(R Z6452 u88 88),Z2778,Z2778⟩,⟨Z3716,(R Z7157 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4117 u63 63) u76 76) u127 127),(R Z7402 u94 94),(R u65 Z232 65)⟩,⟨Z1446,Z5198,Z1446,Z1446⟩,⟨(R u109 Z2314 109),Z5830,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3035 107),(R Z6685 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R (R Z4620 u63 63) u127 127),(R Z7644 u88 88),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1670,(R (R (R Z5326 u22 22) u63 63) u127 127),Z1670,Z1670⟩,⟨(R u113 Z2515 113),(R Z6044 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3312 u127 127),Z6843,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨Z995,(R (R Z4808 u8 8) u22 22),(R Z7776 u94 94),Z995⟩,⟨(R u109 Z1924 109),(R Z5501 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2669,(R Z6316 u94 94),Z2669,Z2669⟩,⟨Z3555,(R (R Z7000 u64 64) u70 70),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z4961 u22 22) u76 76),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2091,(R (R (R Z5742 u63 63) u106 106) u127 127),Z2091,Z2091⟩,⟨(R u87 Z2817 87),(R Z6488 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3773,(R Z7304 u16 16),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3845,(R Z7347 u16 16),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 (R u74 Z1347 74) 90),(R Z5008 u76 76),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,⟨(R u43 Z2214 43),(R (R Z5767 u63 63) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2868,Z6549,Z2868,Z2868⟩⟩,⟨⟨(R u87 Z334 87),Z4308,Z7468,(R u87 Z334 87)⟩,⟨Z1492,(R Z5262 u106 106),Z1492,Z1492⟩,⟨(R u45 Z2337 45),(R Z5858 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3095,Z6741,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4706 u63 63) u127 127),(R Z7675 u88 88),(R u78 Z817 78)⟩,⟨(R (R Z1781 u66 66) u106 106),Z5377,(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨(R u113 Z2551 113),(R Z6094 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,(R Z6868 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1025,(R Z4869 u8 8),Z7803,Z1025⟩,⟨Z1983,Z5669,Z1983,Z1983⟩,⟨(R u113 Z2712 113),Z6386,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3615,(R (R Z7056 u16 16) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R (R Z7365 u16 16) u94 94),(R u65 Z126 65)⟩,⟨Z1388,(R Z5026 u76 76),Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z5786,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R Z6582 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4506,Z7523,(R (R Z405 u70 70) u88 88)⟩,⟨Z1573,Z5282,Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R Z5956 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3139 109),Z6787,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4749 u8 8) u76 76),(R Z7737 u94 94),(R Z906 u22 22)⟩,⟨Z1853,(R Z5404 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6145,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3463,(R (R (R Z6920 u16 16) u70 70) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4896 u8 8),Z7833,(R u87 Z1071 87)⟩,⟨Z2047,(R (R (R Z5697 u63 63) u106 106) u127 127),Z2047,Z2047⟩,⟨Z2762,Z6426,Z2762,Z2762⟩,⟨Z3671,(R Z7112 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7385 u16 16),(R (R Z188 u66 66) u76 76)⟩,⟨Z1422,(R (R (R (R Z5046 u63 63) u76 76) u106 106) u127 127),Z1422,Z1422⟩,⟨(R u107 Z2273 107),(R (R Z5810 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2979 90),Z6630,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4585 u63 63) u127 127),(R Z7588 u94 94),(R Z590 u16 16)⟩,⟨Z1626,Z5304,Z1626,Z1626⟩,⟨(R u49 Z2497 49),(R Z5994 u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3210 u94 94),(R (R Z6820 u88 88) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z971,(R Z4791 u8 8),Z7756,Z971⟩,⟨Z1882,(R Z5474 u22 22),Z1882,Z1882⟩,⟨Z2650,(R Z6276 u16 16),Z2650,Z2650⟩,⟨Z3517,(R (R Z6976 u70 70) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u87 Z1189 87),(R Z4941 u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,Z5720,Z2079,Z2079⟩,⟨Z2782,(R (R Z6460 u88 88) u94 94),Z2782,Z2782⟩,⟨Z3735,Z7164,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4206,(R Z7410 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1454 90),Z5203,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2319 109),(R (R Z5834 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z6708 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),Z4632,(R (R Z7651 u64 64) u88 88),(R Z746 u16 16)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5355,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2519 113),(R (R Z6054 u70 70) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3316,(R Z6847 u64 64),Z3316,Z3316⟩⟩,⟨⟨Z999,(R Z4846 u8 8),(R (R Z7781 u64 64) u94 94),Z999⟩,⟨Z1939,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1939,Z1939⟩,⟨Z2673,Z6332,Z2673,Z2673⟩,⟨Z3575,(R (R Z7004 u70 70) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1226 u8 8) u23 23),(R Z4991 u76 76),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2095,Z5748,Z2095,Z2095⟩,⟨(R u87 Z2832 87),Z6496,(R u87 Z2832 87),(R u87 Z2832 87)⟩,⟨Z3800,(R Z7312 u16 16),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3858,(R (R Z7352 u16 16) u64 64),(R u1 Z41 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5013 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2224 43),Z5772,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2874,Z6556,Z2874,Z2874⟩⟩,⟨⟨(R u87 Z343 87),(R Z4360 u22 22),Z7475,(R u87 Z343 87)⟩,⟨Z1510,(R (R Z5267 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u109 Z2363 109),(R (R (R Z5862 u63 63) u106 106) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3099,(R Z6747 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4720 u63 63) u127 127),(R (R Z7681 u64 64) u88 88),(R Z828 u76 76)⟩,⟨(R u107 Z1818 107),Z5382,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6108 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3378,Z6872,Z3378,Z3378⟩⟩,⟨⟨Z1035,(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z7811 u64 64),Z1035⟩,⟨(R Z1993 u70 70),Z5673,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2719 113),(R Z6400 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3620,(R Z7066 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3976 u8 8) u76 76),(R Z7370 u16 16),Z141⟩,⟨Z1397,(R Z5031 u76 76),Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z5791,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R Z6587 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z525 43),Z4516,(R Z7534 u94 94),(R u43 Z525 43)⟩,⟨Z1599,Z5288,Z1599,Z1599⟩,⟨Z2476,Z5974,Z2476,Z2476⟩,⟨(R Z3153 u127 127),(R Z6794 u88 88),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4772 u8 8),Z7742,(R u90 Z924 90)⟩,⟨Z1859,Z5410,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6164,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R (R Z6929 u16 16) u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u87 Z1083 87),(R (R (R Z4902 u8 8) u63 63) u127 127),Z7837,(R u87 Z1083 87)⟩,⟨Z2051,(R (R Z5701 u63 63) u127 127),Z2051,Z2051⟩,⟨Z2770,Z6436,Z2770,Z2770⟩,⟨Z3680,(R Z7136 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4080 u76 76),(R Z7389 u16 16),(R (R Z193 u66 66) u76 76)⟩,⟨Z1432,(R (R (R Z5050 u63 63) u76 76) u127 127),Z1432,Z1432⟩,⟨(R u45 Z2297 45),(R (R Z5815 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u90 Z2990 90),(R Z6650 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4592,(R (R Z7604 u64 64) u94 94),(R u45 Z633 45)⟩,⟨(R Z1647 u64 64),Z5308,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3304,(R Z6824 u88 88),Z3304,Z3304⟩⟩,⟨⟨Z982,(R Z4796 u8 8),(R Z7765 u64 64),Z982⟩,⟨Z1886,(R Z5483 u22 22),Z1886,Z1886⟩,⟨Z2659,(R (R Z6292 u16 16) u64 64),Z2659,Z2659⟩,⟨Z3524,(R (R (R Z6981 u64 64) u70 70) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u87 Z1193 87),(R (R Z4946 u76 76) u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2083,Z5729,Z2083,Z2083⟩,⟨Z2786,(R Z6470 u88 88),Z2786,Z2786⟩,⟨Z3759,(R Z7293 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4240,(R Z7428 u88 88),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1468,Z5247,Z1468,Z1468⟩,⟨(R u109 Z2323 109),(R Z5840 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3073 u64 64),(R Z6716 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4648 u63 63) u127 127),(R (R Z7657 u88 88) u94 94),Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5361,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6064 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R Z6851 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z1003,(R Z4851 u8 8),(R (R Z7786 u64 64) u94 94),Z1003⟩,⟨Z1950,Z5655,Z1950,Z1950⟩,⟨Z2677,Z6352,Z2677,Z2677⟩,⟨Z3589,(R Z7011 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R Z1278 u26 26),(R (R Z4996 u76 76) u106 106),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2100,(R (R Z5752 u63 63) u127 127),Z2100,Z2100⟩,⟨Z2843,Z6516,Z2843,Z2843⟩,⟨Z3814,(R Z7326 u16 16),Z3814,Z3814⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33581 ok33581)
