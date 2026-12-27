import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 1071964470836232228) (lf 57349)) (node (lf 127555698237576) (lf 954842292282884112) (lf 9445831973799331790956) (lf 127555698237576)) (node (lf 15503777927) (lf 116556554731578) (lf 15503777927) (lf 15503777927)) (node (lf 16175145161) (lf 1062930883167813644) (lf 16175145161) (lf 16175145161))) (node (node (lf 92919001391241) (lf 3408241) (lf 828755793683021866) (lf 92919001391241)) (node (lf 105015105904807) (lf 954846689523925016) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 1144027563506270286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017710) (lf 1044938474622779404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957257) (lf 107214598307894) (lf 1098982770468175920) (lf 5435957257)) (node (lf 7852236837) (lf 7822338313941447966760) (lf 7852236837) (lf 7852236837)) (node (lf 9003002018649834406084) (lf 1044951123972915250) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 1044916484390027284) (lf 2023607) (lf 2023607))) (node (node (lf 1556622) (lf 8855193839290336739344) (lf 8707718987882426777656) (lf 1556622)) (node (lf 1548460) (lf 954858784151830574) (lf 1548460) (lf 1548460)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645)) (node (lf 70927023743073) (lf 801731996492808228) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1089541) (lf 3195205) (lf 6936741474914936373286) (lf 1089541)) (node (lf 1417261) (lf 7527028270378879615000) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 112156629106752) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 91262686642188) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3383707) (lf 8560118005998136262698) (lf 13624500363)) (node (lf 26941189365777) (lf 918817895189413912) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523156041) (lf 1044951121154342920) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 1071984262045827084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704458261) (lf 13087014976) (lf 1071986461069115440) (lf 5704458261)) (node (lf 105015777091751) (lf 819749696624312364) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 1062965524495695952) (lf 2023635) (lf 2023635)) (node (lf 16443580601) (lf 8560054943508725055508) (lf 16443580601) (lf 16443580601))) (node (node (lf 30239724216359) (lf 8855220860888101011472) (lf 9445777902016500924472) (lf 30239724216359)) (node (lf 17114325167) (lf 100059853570102) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1152996279987863560) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 936842186350477348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 7231925408891845099558) (lf 2617319431)) (node (lf 59926672416781) (lf 774702707113295896) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 131949717749824) (lf 13893214411) (lf 13893214411)) (node (lf 130307497500845) (lf 1062942977795899404) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431691) (lf 107212048171024) (lf 9003056036550084984874) (lf 113809185431691)) (node (lf 91882494582086001678942224) (lf 1143997876692549656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 116010422517796) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 6936723447322287325198) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282159251) (lf 116561319559252) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 1515577) (lf 7600959372857044434988) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 936823494652559368) (lf 1777865) (lf 1777865)) (node (lf 17114816755) (lf 7010564470111323176980) (lf 17114816755) (lf 17114816755))) (node (node (lf 1035923583082487942) (lf 927820693310488592) (lf 9445669817824467091516) (lf 1035923583082487942)) (node (lf 96718788228421268288241712) (lf 7822338321638029361206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008067021611204) (lf 7674701293364533772296) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424537) (lf 140746078683172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 9445579733737291612198) (lf 40134926082057)) (node (lf 61026184060971) (lf 819738701508034584) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323595) (lf 8855365009061525962828) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203907735787) (lf 936846584397053964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140973581) (lf 107213926907948) (lf 855785088431358000) (lf 1140973581)) (node (lf 3825623077) (lf 927833887450021928) (lf 3825623077) (lf 3825623077)) (node (lf 1080978823360118928) (lf 950363986388828202) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880243) (lf 8781496933888400261134) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 7600743184681767469072) (lf 9445777898717966041138) (lf 972861642219094152)) (node (lf 34638710399027) (lf 1080958476891324460) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 747672307484622856) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985975) (lf 9002866873271107174420) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 31338833158153) (lf 7822320286348798918672) (lf 9003056050843736145988) (lf 31338833158153)) (node (lf 125908377247941) (lf 8322023482) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 801718802353078284) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 1071957873766367268) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 1071971067906097188) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1080943082923098128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 131949717749818) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 3221520396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 1062942977795948586) (lf 6198790635083801870468)) (node (lf 131404458746027) (lf 1143997876692058136) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967751) (lf 116556554829908) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372022478413690945710) (lf 1153024867290284044) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731948680) (lf 13086752826) (lf 1062957271447273520) (lf 9731948680)) (node (lf 11363716799950966112276) (lf 927833890537193512) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 729159) (lf 950373882933149752) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 747678905225494548) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509764625) (lf 774698304637599760) (lf 7674728341350577111096) (lf 6509764625)) (node (lf 69823350956091) (lf 1144009971319963694) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 7010528434717234380808) (lf 1892581) (lf 1892581)) (node (lf 70926889525313) (lf 882796790993436708) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 9445498668943998795814) (lf 1409392645)) (node (lf 59926672416811) (lf 756688308603781144) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 954876376337989696) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 882796790993436684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 8781496949281563050026) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 8855364980474223640600) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412361) (lf 14160363532) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084153425) (lf 1153051255569743884) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268876933) (lf 918844288233209928) (lf 1153052355081388080) (lf 10268876933)) (node (lf 135802102669479) (lf 918828887084318764) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 1153049062116687976) (lf 2023575) (lf 2023575)) (node (lf 17248755897) (lf 828743699055116308) (lf 17248755897) (lf 17248755897))) (node (node (lf 88859811084653856798556166) (lf 819734301314039824) (lf 9445831945212029468728) (lf 88859811084653856798556166)) (node (lf 4362592313) (lf 900819985864589366) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 9445534681248343408648) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 1098971775351734308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 9002812839971183280166) (lf 10134560903)) (node (lf 59927477723149) (lf 783709902341521432) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 7822338331533634011208) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218401956012) (lf 101158828245004) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13892722831) (lf 878301993096364056) (lf 9445831937515448074282) (lf 13892722831)) (node (lf 1466419) (lf 783718698031890472) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 127557509644324) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419314385) (lf 828740400520232974) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253401) (lf 13087244384) (lf 9445588747533616136242) (lf 1253401)) (node (lf 35737953558569) (lf 9371846803936382615596) (lf 35737953558569) (lf 35737953558569)) (node (lf 761883) (lf 639585917098639368) (lf 761883) (lf 761883)) (node (lf 114852675792889672658419804) (lf 6936804515414115024916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26940786663461) (lf 79173159174160) (lf 9445804925813288452156) (lf 26940786663461)) (node (lf 1663171) (lf 954863183003811894) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719)) (node (lf 3277089) (lf 882803388063301668) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 9002893904764476096550) (lf 79791760605869320014209028)) (node (lf 34637904994319) (lf 83567179153432) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 8855392030659290234956) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058063) (lf 1153019369732063244) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 94564442800163) (lf 1062950674377408560) (lf 26939175854089)) (node (lf 4094058517) (lf 918826688061112360) (lf 4094058517) (lf 4094058517)) (node (lf 1745107) (lf 1062965521945559082) (lf 1745107) (lf 1745107)) (node (lf 8389566579) (lf 9445777878926756741134) (lf 8389566579) (lf 8389566579))) (node (node (lf 972878684850651272) (lf 684626316519211024) (lf 9003083062545895768114) (lf 972878684850651272)) (node (lf 94905178124558541550665754) (lf 7600878309163263246382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 828737101985251336) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 9002947938064399990804) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57728186064937) (lf 9371846788543219826704) (lf 8707908152260916215888) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 954873077803057210) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960348811304) (lf 1062927584632881164) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326251) (lf 936852081955274788) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1099005860212703268) (lf 1597573)) (node (lf 96218878664843) (lf 9372026932528314974224) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135164195684672269221896) (lf 927851479636181056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 104457765683212) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 6936777505910978658346) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 900803494800850968) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 131949717749856) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 1044942872669356044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13959831688) (lf 13087014970) (lf 1062963868517138480) (lf 13959831688)) (node (lf 34638307680295) (lf 92367299018792) (lf 34638307680295) (lf 34638307680295)) (node (lf 581655) (lf 1044951124644003900) (lf 581655) (lf 581655)) (node (lf 16577896633) (lf 7674593213570546450452) (lf 16577896633) (lf 16577896633))) (node (node (lf 158336117047312) (lf 774698309066784784) (lf 8560226100085774745656) (lf 158336117047312)) (node (lf 34638576148527) (lf 927837187193028654) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 801715503818473480) (lf 1925351) (lf 1925351)) (node (lf 14167680481138104336448) (lf 1098969576328445988) (lf 14167680481138104336448) (lf 14167680481138104336448)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 882796790993518630) (lf 4630683653)) (node (lf 33538124898317) (lf 774702702684110872) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 1144027563506122816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630434348) (lf 1098969576328445964) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1171471) (lf 878297594512916496) (lf 9002866885365735079978) (lf 1171471)) (node (lf 35737416605713) (lf 8855392002071987912728) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412305) (lf 116008006483982) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 7010429358823966933006) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 954846693886673028) (lf 1144024269602144328) (lf 7674674294856513683506) (lf 954846693886673028)) (node (lf 105015642742935) (lf 918828887084367916) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 74769206706184) (lf 5973385289) (lf 5973385289)) (node (lf 1153056760913395896) (lf 936830091722620948) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 127005338443943) (lf 7822239221555506102288) (lf 7674728343549600366652) (lf 127005338443943)) (node (lf 4362575929) (lf 1080963973643763766) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 103358119936036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 15839109290) (lf 783709904489005080) (lf 15839109290) (lf 15839109290)) (node (lf 59928820162629) (lf 8855365006862502707272) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574799) (lf 114354578391052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697611) (lf 918841536568459288) (lf 882803388063301680) (lf 113811198697611)) (node (lf 7718002739) (lf 8855220874082240544808) (lf 7718002739) (lf 7718002739)) (node (lf 114912858284177) (lf 950352991003951142) (lf 114912858284177) (lf 114912858284177)) (node (lf 1153054011731804368) (lf 6789203537927871021070) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84122774184073) (lf 6198790635077291409424) (lf 8560226096787239862322) (lf 84122774184073)) (node (lf 4362543129) (lf 9371864818334892130348) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 666607514057605128) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 9002839851673342902292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31339370061863) (lf 927820693310537744) (lf 9445669818923978719294) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 1144014369366736950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 9445669789237164769288) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1071954575231434788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 9445669805729839185958) (lf 110511187370119)) (node (lf 25841409253391) (lf 954846689523875864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298815690) (lf 112158508318796) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507191861423) (lf 936849882931986444) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 44533509398543) (lf 1144021519279570988) (lf 855787287454646320) (lf 44533509398543)) (node (lf 7852154901) (lf 1080956277062369320) (lf 7852154901) (lf 7852154901)) (node (lf 1744981) (lf 116010422517808) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 747678904554389524) (lf 16443547861) (lf 16443547861))) (node (node (lf 1802388) (lf 6715371526736136437776) (lf 7231970454783723536440) (lf 1802388)) (node (lf 68723839311931) (lf 900815587818029102) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810637) (lf 1044909887320260616) (lf 1810637) (lf 1810637)) (node (lf 1153061709118619838) (lf 9445777882225291624468) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 101716168335497) (lf 8855355968876922372112) (lf 8781713142954398154832) (lf 101716168335497)) (node (lf 5302198343) (lf 1144024264971190330) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 765693303332175884) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 1153024867290284068) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1153052355081388068) (lf 1204363)) (node (lf 128654538801323) (lf 6715371531134182948888) (lf 128654538801323) (lf 128654538801323)) (node (lf 128106595147973) (lf 109959484866624) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 129749620129804) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3473789) (lf 9002812842170206535722) (lf 2885787659)) (node (lf 1071952929991475342) (lf 7600977376260437671960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071971074416656526) (lf 116007603830792) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926084202545) (lf 1153029265336860684) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12013707411) (lf 109964249595968) (lf 1062977062656868400) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 783720897457799212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 950367286265937982) (lf 1777863) (lf 1777863)) (node (lf 17248985321) (lf 765693303735009300) (lf 17248985321) (lf 17248985321))) (node (node (lf 417827) (lf 783705504295010320) (lf 9445669815625443835960) (lf 417827)) (node (lf 11732696719620923932718) (lf 95665833902126) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1925315) (lf 936823494652854280) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 828755793682972708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1071947978161651750) (lf 13221666949)) (node (lf 26941055082509) (lf 7600833261072361553944) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 1144030862041055296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307900154029) (lf 846770192460890124) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593105863934074890) (lf 927848735286345744) (lf 8560226092389193351210) (lf 9961593105863934074890)) (node (lf 62125695639569) (lf 83571205996568) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388905489) (lf 950367283447365652) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 801718802353258510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253527) (lf 954876383787122766) (lf 9445561725935851864114) (lf 1253527)) (node (lf 9076653869361651925142) (lf 1080958476085624876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 828737101985054728) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 1098959680723877908) (lf 2056315) (lf 2056315))) (node (node (lf 127005875364007) (lf 9371765723749927010320) (lf 9445615774628938547260) (lf 127005875364007)) (node (lf 4362543153) (lf 7822320307239519846454) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 7231970428395444469768) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 127550328537124) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3473761) (lf 7231970444888118886438) (lf 1122313)) (node (lf 1433647) (lf 819738699360550936) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1144024264971386952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 140746078683148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13892968591) (lf 1080971123154092056) (lf 1071954575231434800) (lf 13892968591)) (node (lf 133053122240658) (lf 819747495453573160) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178579089) (lf 1153037514224697382) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577896691) (lf 9445561706144642564110) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280490633) (lf 684626312090026000) (lf 9445669812326908952626) (lf 119307280490633)) (node (lf 12416639145) (lf 954857685445673004) (lf 12416639145) (lf 12416639145)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634747998) (lf 9002857866071852417044) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727112241161) (lf 79173159223312) (lf 9445804926912800079934) (lf 57727112241161)) (node (lf 112713432342661) (lf 112155286831162) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 9445831918823750402056) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 855785088431357988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 9003083055948826001446) (lf 110510650499205)) (node (lf 61027123585063) (lf 1143997876692008984) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 954876377143345230) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 1153022668266995724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 107214061436974) (lf 1062952873400696880) (lf 3288473613)) (node (lf 3825508373) (lf 7822320299542938452008) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632852) (lf 127557509644336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 846758097832935444) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765490324) (lf 7527028265980833103888) (lf 9002857885863061717048) (lf 14765490324)) (node (lf 4362575917) (lf 1144009971319914542) (lf 4362575917) (lf 4362575917)) (node (lf 8657838173) (lf 747672308155727880) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 9445804903823055896596) (lf 2105473) (lf 2105473))) (node (node (lf 101166412513416) (lf 927820694518611984) (lf 8781713156148537688168) (lf 101166412513416)) (node (lf 15503794375) (lf 112158508154938) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 855765297221763084) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375413) (lf 1098982770468175908) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 1098986069003108388) (lf 90117)) (node (lf 1400875) (lf 8855391997673941401616) (lf 9445831974898843418734) (lf 1400875)) (node (lf 8486430125394151096454) (lf 131948912312378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145129) (lf 1153002877057400844) (lf 16175145129) (lf 16175145129))) (node (node (lf 110511187435657) (lf 3457393) (lf 846770192460939306) (lf 110511187435657)) (node (lf 96218744414351) (lf 83569326686232) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1080977168588996686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 1062952873400696844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398537) (lf 1080971125167358006) (lf 1153025966801928240) (lf 44533509398537)) (node (lf 7852236821) (lf 918826689403387944) (lf 7852236821) (lf 7852236821)) (node (lf 8117540287063797563540) (lf 1098994319501459506) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 1098959680723779604) (lf 17114783987) (lf 17114783987))) (node (node (lf 12751913102) (lf 756683910557270032) (lf 8781505964177399201848) (lf 12751913102)) (node (lf 1564735) (lf 95663954591790) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 8781397851398063046664) (lf 827459) (lf 827459)) (node (lf 70927023743041) (lf 828753594659684388) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7231889380094826070054) (lf 872488965)) (node (lf 26941055131685) (lf 7600815246673852039192) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 1080976068271767616) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 801731996492808204) (lf 15772246187) (lf 15772246187))) (node (node (lf 111062084075659) (lf 3408255) (lf 9002839863767970807850) (lf 111062084075659)) (node (lf 35737416622121) (lf 9371864807339775852568) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 1153037512211431432) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084186193) (lf 1099005860212703244) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268876947) (lf 131954482479168) (lf 1099008059235991600) (lf 10268876947)) (node (lf 105015777091735) (lf 819749698503360556) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (node (lf 16443449529) (lf 9002776801278559600660) (lf 16443449529) (lf 16443449529))) (node (node (lf 30239724199943) (lf 783705508321542160) (lf 8781713129760258621496) (lf 30239724199943)) (node (lf 139650796011694) (lf 900819985864540214) (lf 139650796011694) (lf 139650796011694)) (node (lf 7852597349) (lf 7674647250169005228040) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1044928579017981988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 7674647266661679644710) (lf 2617368583)) (node (lf 33538124849165) (lf 9371720692151699734552) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 1144046255204073536) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218402152652) (lf 1098971775351734284) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 107212048400400) (lf 9445777894319919530026) (lf 9731956871)) (node (lf 91882494649641645491191824) (lf 774711499179786280) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750363153) (lf 116010825220132) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347177) (lf 6936741461720796839950) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237127) (lf 116561319788628) (lf 9445579740334361378866) (lf 1237127)) (node (lf 4362543159) (lf 7822320301741961707564) (lf 4362543159) (lf 4362543159)) (node (lf 14564270233) (lf 1071931485486940168) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 7674647256766074994708) (lf 17114816747) (lf 17114816747))) (node (node (lf 1035927981128999046) (lf 954842291477364752) (lf 9445777904215524180028) (lf 1035927981128999046)) (node (lf 565315) (lf 918834385984782390) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8781505937789120135176) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 828760191729549348) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 9445588740936546369574) (lf 79791760605864921497911300)) (node (lf 34637904994343) (lf 8855256894083166552088) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886871749) (lf 927853681746493516) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 1044932977064558604) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 107213926957100) (lf 882806686598234160) (lf 26939175854093)) (node (lf 3825623061) (lf 92365419659304) (lf 3825623061) (lf 3825623061)) (node (lf 1080978823360086160) (lf 950367284923760682) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16846315699) (lf 9445579720543152078862) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850667668) (lf 7822104113566684741648) (lf 8781713126461723738162) (lf 972878684850667668)) (node (lf 34638576115755) (lf 1144008871808827436) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 765686706262540296) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985967) (lf 9445588731040941719572) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57728185999397) (lf 900799096754339856) (lf 9445795923012080205892) (lf 57728185999397)) (node (lf 117111747289221) (lf 139646432968762) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 828740400519954444) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195179) (lf 1098979471933243428) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1098992666072973348) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 79173159485456) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729259970569) (lf 1144046255204073530) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 97859890610188) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 1098971775351783466) (lf 7379382255801213173892)) (node (lf 131403384971407) (lf 7527172385566955733016) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858267791) (lf 1144030862041153620) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 936853181466918924) (lf 1974385) (lf 1974385))) (node (node (lf 114358941237384) (lf 109964249595962) (lf 1098986069003108400) (lf 114358941237384)) (node (lf 11363716799950965997588) (lf 954855486422417448) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 974937) (lf 1062965522885083192) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 6567788569145960087572) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092313) (lf 774698305040252944) (lf 8560172056890246201400) (lf 6510092313)) (node (lf 35738356211759) (lf 900815589428756526) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 7674611221371986198536) (lf 1925349) (lf 1925349)) (node (lf 70926889394241) (lf 936839987327189028) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 801731996492890150) (lf 2483134469)) (node (lf 33538124898341) (lf 9371702677753190219800) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 113256140750912) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 936839987327189004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121270329483274) (lf 3539327) (lf 9445579735936314867754) (lf 9887797121270329483274)) (node (lf 62126769446959) (lf 927825094444171288) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 116011093688332) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926084153393) (lf 1153052355081388044) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14295441557) (lf 927851487487967304) (lf 1153055653616320560) (lf 14295441557)) (node (lf 105015642841255) (lf 94564442914860) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004269683425430) (lf 1071986467847127148) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 15638143161) (lf 846758097833033748) (lf 15638143161) (lf 15638143161))) (node (node (lf 88859811120682653817520134) (lf 7379517363785671557136) (lf 8707718990081450033212) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 927841584031465526) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 6936804508817045258248) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1153014971685486628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 9445534697741017825318) (lf 11208302727)) (node (lf 130304812884139) (lf 7527055291976643887128) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772246155) (lf 918844281589432392) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 103358119936012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113811198713999) (lf 107212584730648) (lf 828760191729549360) (lf 113811198713999)) (node (lf 3959873587) (lf 783718698434543656) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595533) (lf 130856044576804) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011731837160) (lf 846754799298150414) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825410069) (lf 139651063988320) (lf 8560172053591711318066) (lf 3825410069)) (node (lf 35737953558553) (lf 7600977387255553949740) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 6936615357632695353352) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419772) (lf 7231952420594004721684) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338833174565) (lf 1143993478645497872) (lf 9445831947411052724284) (lf 31338833174565)) (node (lf 1613893) (lf 8855392018564662329398) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 936846584397053988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3228009) (lf 8560226090190170095654) (lf 84122371432583)) (node (lf 61027123601455) (lf 900803493190123544) (lf 61027123601455) (lf 61027123601455)) (node (lf 8707854109071898132676) (lf 954875279510765644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058031) (lf 846777889042399244) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 94564442988588) (lf 1071957873766367280) (lf 44531361898505)) (node (lf 7852236851) (lf 927833887450071080) (lf 7852236851) (lf 7852236851)) (node (lf 1728707) (lf 1071972721200316458) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 9445795893325266255886) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644171) (lf 9371630615761105649680) (lf 9445804920315730313266) (lf 3959644171)) (node (lf 1548349) (lf 819750796135940142) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 846751500763168776) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 9445669795834234535956) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128457) (lf 7600977371862391160848) (lf 8781695128555888640080) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 109957605818426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960214593576) (lf 1152999578522468364) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3506479) (lf 1044938474622779428) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3162431) (lf 1153049056546455588) (lf 1138823)) (node (lf 129204361732267) (lf 1143993478646038544) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 954873077803057216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 107756703219724) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7231925411090868355114) (lf 7379454317793767399556)) (node (lf 131404458745999) (lf 8855337958876459368472) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 1144046255204073568) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084202601) (lf 1062957271447273484) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1204243) (lf 131954482479162) (lf 1071971067906097200) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1144006672785342504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974871) (lf 1153024867290472508) (lf 974871) (lf 974871)) (node (lf 17249001705) (lf 8560036929110215540756) (lf 17249001705) (lf 17249001705))) (node (node (lf 303139) (lf 9371720687753653223440) (lf 8707800052675719594040) (lf 303139)) (node (lf 69823216705591) (lf 954858784957300782) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990887) (lf 828737101985349640) (lf 1990887) (lf 1990887)) (node (lf 17249067249) (lf 1153012772662198308) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 936839987327270950) (lf 4630814725)) (node (lf 59927477723179) (lf 774702703086764056) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 116554675683392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824881924623227781164) (lf 1153012772662198284) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 43433863553039) (lf 878301992559493136) (lf 9445588743135569625130) (lf 43433863553039)) (node (lf 62126769446957) (lf 954846692208443416) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434513) (lf 950352989393338382) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 9445399576558056931342) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 927853686511222860) (lf 8560118010396182773810) (lf 1237015)) (node (lf 135802505322663) (lf 927836086473326636) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 765686706262343688) (lf 5973385241) (lf 5973385241)) (node (lf 1108019664322756792) (lf 1044916484390125588) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 127005875314855) (lf 819734303461523472) (lf 8560172059089269456956) (lf 127005875314855)) (node (lf 4362575921) (lf 100063880151094) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 8707691939896383438856) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 104457765781540) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 129754989961386) (lf 8855220865286147522584) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535388872717) (lf 954873078608461896) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 127550328537100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 927848735823216664) (lf 936846584397054000) (lf 11745222791)) (node (lf 32439284424723) (lf 783718702461075496) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595473) (lf 116009617195046) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011597586640) (lf 9002812826777043746830) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101715094462613) (lf 6346364587667236257808) (lf 8707800049377184710706) (lf 101715094462613)) (node (lf 3825541145) (lf 7822347323339725979692) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 6272559592575707807752) (lf 1810635) (lf 1810635)) (node (lf 114852675792886373586534460) (lf 9445561709443177447444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 26940786663433) (lf 954842291477413904) (lf 9445777905315035807806) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 1080963974449463350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 9003056017858387312648) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 1098976173398310948) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 8781695105466144456742) (lf 110512261111943)) (node (lf 61026049810471) (lf 83569326637080) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464516) (lf 1144026463994642508) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485263) (lf 1044936275599491084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 878301994572759086) (lf 882808885621522480) (lf 1140957193)) (node (lf 4094107685) (lf 92367298756648) (lf 4094107685) (lf 4094107685)) (node (lf 64327135043605) (lf 116010825220144) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 81367081975828) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14765490324) (lf 756683906128085008) (lf 7674692312553558081592) (lf 14765490324)) (node (lf 4094124077) (lf 954858784151781422) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 1071931485487136776) (lf 794719) (lf 794719)) (node (lf 1153061709118554302) (lf 8781713109969049321492) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 128105521160359) (lf 918813497142902800) (lf 9445795929609149972560) (lf 128105521160359)) (node (lf 6912811079) (lf 927853678659469370) (lf 6912811079) (lf 6912811079)) (node (lf 15638257865) (lf 81367081844748) (lf 15638257865) (lf 15638257865)) (node (lf 3260721) (lf 936853181466918948) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1153055653616320548) (lf 1597579)) (node (lf 1053937981860438154) (lf 756688304174596120) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 110514274869385) (lf 1144024264971190336) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 130849265975308) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 3506557) (lf 9445534699940041080874) (lf 2885804043)) (node (lf 1071961176664260750) (lf 7822338305145354944536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071971074416623758) (lf 950352988990685192) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856716849) (lf 1044949469739221004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 112163272884288) (lf 1071984262045827120) (lf 12013723795)) (node (lf 105015777091763) (lf 783720899605282860) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 950373883738456132) (lf 2023641) (lf 2023641)) (node (lf 17248985305) (lf 6567806583544469602324) (lf 17248985305) (lf 17248985305))) (node (node (lf 6778331173) (lf 7379481334988652527632) (lf 8707908139066776682552) (lf 6778331173)) (node (lf 12819292335) (lf 1144009971320225838) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1044909887320358920) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 846770192460890148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 107762072748165) (lf 3408207) (lf 1098969576328527910) (lf 107762072748165)) (node (lf 59926672416805) (lf 7822194189957278826520) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 131948912312384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823949) (lf 882798990016725004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593105863934074886) (lf 954842291477176336) (lf 9002947950159027896362) (lf 9961593105863934074886)) (node (lf 62126769446929) (lf 1143997876692320280) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 1153037513016737812) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 828740400520134670) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 113262784675918) (lf 7010609522600271380530) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 94566322012204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 846751500762972168) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 1153002877057630228) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875298439) (lf 79169132642320) (lf 8560226102284798001212) (lf 127005875298439)) (node (lf 70922862534705) (lf 900819987475267638) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 129749620228132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 7674692302657953431590) (lf 22541666230281)) (node (lf 26941189349415) (lf 7527091320773662916632) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 1144024264971616328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61029808201775) (lf 828760191729549324) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7600842263877932630150) (lf 107212585271320) (lf 1098976173398310960) (lf 7600842263877932630150)) (node (lf 16241811602) (lf 819747497601056808) (lf 16241811602) (lf 16241811602)) (node (lf 132505178546321) (lf 116009885630506) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846332147) (lf 7231970431693979353102) (lf 16846332147) (lf 16846332147))) (node (node (lf 119309428007061) (lf 684626312492679184) (lf 8707908135768241799218) (lf 119309428007061)) (node (lf 12416639129) (lf 1080958476085887020) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 8707529810309797806088) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634616894) (lf 9445579723841686962196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31339370061861) (lf 1143993478645547024) (lf 9445831948510564352062) (lf 31339370061861)) (node (lf 125908377215173) (lf 116553870213178) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 666610811518697484) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 882806686598234148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 9445804913718660546598) (lf 92919001325701)) (node (lf 61026049777679) (lf 900803493190172696) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 8855392031758801862734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407143362735) (lf 855787287454646284) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 5435957261) (lf 107214597996598) (lf 1071960072789655600) (lf 5435957261)) (node (lf 7852204069) (lf 900812290893873192) (lf 7852204069) (lf 7852204069)) (node (lf 119311307415701) (lf 129756532932656) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023667) (lf 855765297221894164) (lf 2023667) (lf 2023667))) (node (node (lf 12819030159) (lf 7600815242275805528080) (lf 9445579743632896262200) (lf 12819030159)) (node (lf 8389140541) (lf 900815587818078254) (lf 8389140541) (lf 8389140541)) (node (lf 8657838161) (lf 6789149491433807593480) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841393) (lf 9445831925420820168724) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 127555698237606) (lf 8855364976076177129488) (lf 9003083092232709718120) (lf 127555698237606)) (node (lf 13490512007) (lf 113256140750906) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 882786895388639244) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 1153025966801928228) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 1153029265336860708) (lf 90119)) (node (lf 32438747504683) (lf 954842294161932304) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 8322285626) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 91262015537164) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261177481) (lf 3482023) (lf 882798990016774186) (lf 110512261177481)) (node (lf 131403384971431) (lf 1080947480969347096) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967755) (lf 9372026966613175435342) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762365821102) (lf 1071960072789655564) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5436219409) (lf 107214598537270) (lf 936856480001851440) (lf 5436219409)) (node (lf 7852040213) (lf 7822347321140702724136) (lf 7852040213) (lf 7852040213)) (node (lf 9003002018649834406036) (lf 1153037515030003762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 1153002877057531924) (lf 16577880247) (lf 16577880247))) (node (node (lf 12751913102) (lf 9371702673355143708688) (lf 9002866893062316474424) (lf 12751913102)) (node (lf 35738356244535) (lf 1080959575597252654) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 9445480638052814864392) (lf 876647) (lf 876647)) (node (lf 70927023611969) (lf 846767993437601828) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 8560054953404329705510) (lf 2483101701)) (node (lf 33538393350187) (lf 7822176175558769311768) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 112158508154944) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 828753594659684364) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9445561721537805353002) (lf 9887652990688889487364)) (node (lf 26941189333009) (lf 7822347312344609701912) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843434573) (lf 14160265228) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084186161) (lf 1153049056546455564) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108257235091) (lf 13087244352) (lf 1153051255569743920) (lf 117108257235091)) (node (lf 135802505339063) (lf 94562295431212) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 1071984268823871592) (lf 2023623) (lf 2023623)) (node (lf 17248887001) (lf 9445498659048394145812) (lf 17248887001) (lf 17248887001))) (node (node (lf 88858040197222780681601030) (lf 9371729694952907980816) (lf 9445795916415010439224) (lf 88858040197222780681601030)) (node (lf 4362592317) (lf 100062001053750) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 8560090965708674318344) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 1062942977795899428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79187223900077411688054791) (lf 3424597) (lf 8560090982201348735014) (lf 79187223900077411688054791)) (node (lf 59927477723173) (lf 6715398552731947221016) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 139646433460288) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152620) (lf 1153014971685486604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96216999387271) (lf 1144021517400522768) (lf 9003083058147849257002) (lf 96216999387271)) (node (lf 91882494649641645491159056) (lf 774711501327269928) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843385361) (lf 116011093688356) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856721) (lf 8560054940210190172174) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1499287) (lf 1144030866671910996) (lf 7674701316454277955634) (lf 1499287)) (node (lf 3825655849) (lf 900814489917128748) (lf 3825655849) (lf 3825655849)) (node (lf 1777817) (lf 1098953083653816328) (lf 1777817) (lf 1777817)) (node (lf 139654823035114) (lf 9002812830075578630164) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1035927981531652230) (lf 79171280125968) (lf 9003074060844199149628) (lf 1035927981531652230)) (node (lf 1614019) (lf 8855355989767643299894) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9445588724443871952904) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 846774590507466788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 8560172046994641551398) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 819738703387082776) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 9371873843126332932172) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 1071954575231434764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898509) (lf 900827139401121836) (lf 936849882931986480) (lf 44531361898509)) (node (lf 7852204083) (lf 1144006672785031208) (lf 7852204083) (lf 7852204083)) (node (lf 1080978823225868432) (lf 950373881993625642) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9224480056519836713138) (lf 8560145012202737745934) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822186296669536392) (lf 684626314640162832) (lf 9003074055346641010738) (lf 7969822186296669536392)) (node (lf 94902964506261946789871642) (lf 819750793585803310) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 74770012209160) (lf 8389402717) (lf 8389402717)) (node (lf 141304358985919) (lf 9445615752638705991700) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 57727112224777) (lf 8855337954478412857360) (lf 9445804930211334963268) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 918844280247222330) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040680) (lf 846754799297871884) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 1153022668266995748) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1153035862406725668) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 1143993478645809168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 139646433460282) (lf 57729796874249) (lf 57729796874249)) (node (lf 8255283307) (lf 101158828146700) (lf 8255283307) (lf 8255283307))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 1153014971685535786) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 7600959361861928157208) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 1080980467123880020) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 1153025966801928204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13959831694) (lf 112163272884282) (lf 1153029265336860720) (lf 13959831694)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 1098994319904112696) (lf 729111) (lf 729111)) (node (lf 17249001717) (lf 6789149498030877360148) (lf 17249001717) (lf 17249001717))) (node (node (lf 6510092305) (lf 7527046280379342618640) (lf 8781532985775163473976) (lf 6510092305)) (node (lf 69823350956087) (lf 7822338317239982850094) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990885) (lf 8781415865796572561416) (lf 1990885) (lf 1990885)) (node (lf 70926084087873) (lf 1044926379994693668) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 828753594659766310) (lf 4630618117)) (node (lf 24741897609229) (lf 6420241640352802766872) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 1080977167783411776) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792233005) (lf 1044926379994693644) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270128132100) (lf 3277185) (lf 8560145027595900534826) (lf 9887797121270128132100)) (node (lf 62125695688721) (lf 9371873814539030609944) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523123217) (lf 116012436029452) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129454063665) (lf 1153055653616320524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108257235077) (lf 109964249792584) (lf 6936804531906789441586) (lf 117108257235077)) (node (lf 105015642841239) (lf 94566321963052) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1153055659186454644) (lf 1777753) (lf 1777753)) (node (lf 1153056760913527000) (lf 855765297221992468) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 100617059377319) (lf 7527091316375616405520) (lf 9002866895261339729980) (lf 100617059377319)) (node (lf 70922862583857) (lf 954863182198341686) (lf 70922862583857) (lf 70922862583857)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 97859890708516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 7231952430489609371686) (lf 13355786375)) (node (lf 12617883818) (lf 7600842268271616311320) (lf 12617883818) (lf 12617883818)) (node (lf 8634004080183119200394) (lf 8855355999663247949896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994217999302828) (lf 104457765781516) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11745222795) (lf 107212584779800) (lf 846774590507466800) (lf 11745222795)) (node (lf 3691405331) (lf 7822203205952626606120) (lf 3691405331) (lf 3691405331)) (node (lf 114912858316945) (lf 134154579509284) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919587536) (lf 936826793187737614) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410057) (lf 131954482577520) (lf 8781532982476628590642) (lf 3825410057)) (node (lf 31339772715033) (lf 918828888426643500) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 7674485120582419595272) (lf 614427) (lf 614427)) (node (lf 114852675792889672658288700) (lf 7674674278363839266836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 22542605918217) (lf 900799095143661584) (lf 7674728344649111994430) (lf 22542605918217)) (node (lf 46734412161093) (lf 1080963973644025910) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 8781587002582412951560) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1044932977064558628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3309929) (lf 8781587019075087368230) (lf 92918464454791)) (node (lf 61026184060943) (lf 918817891968040984) (lf 61026184060943) (lf 61026184060943)) (node (lf 990906280989769924) (lf 9371900864724097204300) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735759) (lf 855785088431357964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473615) (lf 107213927219244) (lf 1098979471933243440) (lf 3288473615)) (node (lf 3422855189) (lf 954855485616947240) (lf 3422855189) (lf 3422855189)) (node (lf 1990867) (lf 1098994318964588586) (lf 1990867) (lf 1990867)) (node (lf 8389566549) (lf 9445804900524521013262) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832607381) (lf 6346436645261274316816) (lf 9445831941913494585394) (lf 14832607381)) (node (lf 4362575931) (lf 9371765740242601426990) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 882780298319003656) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388927) (lf 8707908119275567382548) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57728185999369) (lf 7822338300747308433424) (lf 9003056057440805912656) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 1080973869248479290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145191) (lf 81366276538380) (lf 16175145191) (lf 16175145191)) (node (lf 3178801) (lf 1062952873400696868) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1153051255569743908) (lf 1204359)) (node (lf 129204227498123) (lf 6346436649659320827928) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485861384) (lf 109957605818432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 114354578292748) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3416479) (lf 7674647268860702900266) (lf 1138699)) (node (lf 855780147877691534) (lf 900803496679899160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071971074416656582) (lf 139646433460320) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913489) (lf 1071964470836232204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 13087244346) (lf 1098992666072973360) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1080956277868068904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038938879508502) (lf 1153037515701092412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249001657) (lf 9002758786880050085908) (lf 17249001657) (lf 17249001657))) (node (node (lf 319523) (lf 6715398548333900709904) (lf 8781587028970692018232) (lf 319523)) (node (lf 69823216705583) (lf 8855392014166615818286) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892547) (lf 846751500763267080) (lf 1892547) (lf 1892547)) (node (lf 17249059056) (lf 93461709930532) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 1044926379994775590) (lf 10000343173)) (node (lf 59926403964941) (lf 7379472332187444281368) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 1080980466318344256) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 93461709930508) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961593089371192508422) (lf 107212047859728) (lf 8560172049193664806954) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 9371900836136794882072) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 950357387439915022) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225898279994892218925104) (lf 747675606019506190) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3691192343) (lf 954875284275494988) (lf 8707691962986127622194) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 954857684640202796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 74770012012552) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760108089528) (lf 1062930883168043028) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 127004935774343) (lf 8855256889685120040976) (lf 8707746011679214305340) (lf 127004935774343)) (node (lf 70922862567473) (lf 1144014369366474806) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906709733) (lf 9002839845076273135624) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 107756703318052) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 9002839861568947552294) (lf 11208417415)) (node (lf 129754989961386) (lf 783709906368053272) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928820162573) (lf 1080973869248675912) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856700463) (lf 129749620228108) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13892706439) (lf 954870333587488792) (lf 1044932977064558640) (lf 13892706439)) (node (lf 12215279762) (lf 9371729708147047514152) (lf 12215279762) (lf 12215279762)) (node (lf 132505178579145) (lf 950357389050527782) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 9445534684546878291982) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 6420151563962208682000) (lf 8781587025672157134898) (lf 101715094462601)) (node (lf 35737953443865) (lf 927836087681400876) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 6567707497755597504520) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 7674692292762348781588) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128487) (lf 79171280175120) (lf 9445795919713545322558) (lf 57727649128487)) (node (lf 117111747322053) (lf 1144014369366966326) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 9445777875628221857800) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 1153019369732063268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432581) (lf 3260781) (lf 9003056034351061729318) (lf 84122371432581)) (node (lf 61027123585067) (lf 1080947480969297944) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815684) (lf 1080976069077368908) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203773485231) (lf 1062950674377408524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175837705) (lf 107214061125678) (lf 936852081955274800) (lf 26939175837705)) (node (lf 4094107669) (lf 1144006672785080360) (lf 4094107669) (lf 4094107669)) (node (lf 102762974726248130400632900) (lf 116011093688368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 801722100888141844) (lf 2023543) (lf 2023543))) (node (node (lf 1802428) (lf 756683906530738192) (lf 8560136028093227171896) (lf 1802428)) (node (lf 8389107771) (lf 95663954542638) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 1098953083654012936) (lf 778319) (lf 778319)) (node (lf 1153061708850118846) (lf 9003074038853966594068) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 128104447402121) (lf 9371864802941729341456) (lf 9445804936808404729936) (lf 128104447402121)) (node (lf 4899528711) (lf 954875276826345530) (lf 4899528711) (lf 4899528711)) (node (lf 15638257833) (lf 828743699054886924) (lf 15638257833) (lf 15638257833)) (node (lf 3309873) (lf 1044939574134423588) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 765703199339659302) (lf 1597587)) (node (lf 128654404575370) (lf 756688304577249304) (lf 128654404575370) (lf 128654404575370)) (node (lf 128107132035271) (lf 927853678659469376) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 134148203511820) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3539325) (lf 7231952432688632627242) (lf 11476787339)) (node (lf 1071961176664227982) (lf 918817893310365720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071970524325265550) (lf 116007603929096) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 70926084186217) (lf 1098992666072973324) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 945853788350218387) (lf 113262784528448) (lf 1099005860212703280) (lf 945853788350218387)) (node (lf 101717107957927) (lf 783720901484331052) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1062965523690389572) (lf 1777815) (lf 1777815)) (node (lf 17248985273) (lf 6789167512429386874900) (lf 17248985273) (lf 17248985273))) (node (node (lf 88255274378863047984037892) (lf 7822203192758487072784) (lf 8781695115361749106744) (lf 88255274378863047984037892)) (node (lf 140200551833775) (lf 1080959576402952238) (lf 140200551833775) (lf 140200551833775)) (node (lf 1089999768121016514) (lf 1071931485487235080) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227907) (lf 855777391849848868) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3457359) (lf 1153012772662280230) (lf 1105927)) (node (lf 33538393350157) (lf 774702705234247704) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 8322285632) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 936842186350477324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 954842291477438480) (lf 9445669807928862441514) (lf 9731956875)) (node (lf 91880723694654925561987088) (lf 1080947481775046680) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395921) (lf 116009885581348) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363561) (lf 846754799298052110) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282175639) (lf 113262784905294) (lf 7674692309255023198258) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 1144008871808335916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 855758700151930888) (lf 1777877) (lf 1777877)) (node (lf 8389615675) (lf 6789203541226405904404) (lf 8389615675) (lf 8389615675))) (node (node (lf 819750800968704134) (lf 900799095143612432) (lf 8781587031169715273788) (lf 819750800968704134)) (node (lf 8657575993) (lf 8855337975369133785142) (lf 8657575993) (lf 8657575993)) (node (lf 15906676933) (lf 8560136001704948105224) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 130849266073636) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 8560136018197622521894) (lf 40133852274697)) (node (lf 34637904994347) (lf 7600878297068635340824) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114897932) (lf 7822347340931912024140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438094895) (lf 855781789896425484) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 1144021517937393688) (lf 1153019369732063280) (lf 1187857)) (node (lf 133053122240658) (lf 9371765736944066543656) (lf 133053122240658) (lf 133053122240658)) (node (lf 1080978823360118984) (lf 950357389318963242) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443662515) (lf 7674692289463813898254) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007049) (lf 7379382255796850196496) (lf 8781695112063214223410) (lf 119309428007049)) (node (lf 12416524441) (lf 94566322274348) (lf 12416524441) (lf 12416524441)) (node (lf 137453719142602) (lf 9002677715489687502856) (lf 137453719142602) (lf 137453719142602)) (node (lf 115457138711704186097745982) (lf 7231979442191768993812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 26940786647049) (lf 7527172381168909221904) (lf 9002947964452679057476) (lf 26940786647049)) (node (lf 117111478853765) (lf 6442975290) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 78067741605900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 936849882931986468) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187370117) (lf 3342703) (lf 9445831935316424818726) (lf 110511187370117)) (node (lf 91276186993368266130636814) (lf 918817891968090136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100948774286038799349235726) (lf 1080977167783559246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 882808885621522444) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44533509398541) (lf 107214598045750) (lf 1098981670956531760) (lf 44533509398541)) (node (lf 7852204053) (lf 900812292772921384) (lf 7852204053) (lf 7852204053)) (node (lf 134704738771093) (lf 950360688390766642) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089207) (lf 882786895388770324) (lf 2089207) (lf 2089207))) (node (node (lf 1228942) (lf 7822176171160722800656) (lf 7231979461982978293816) (lf 1228942)) (node (lf 68723839311917) (lf 918829986595995694) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537232) (lf 6936723444023752441864) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023841377) (lf 765703198936973348) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 127554691580040) (lf 927820696397660176) (lf 9445804950002544263272) (lf 127554691580040)) (node (lf 15503843527) (lf 1080977167783411770) (lf 15503843527) (lf 15503843527)) (node (lf 15638241481) (lf 936830091722391564) (lf 15638241481) (lf 15638241481)) (node (lf 3424565) (lf 936856480001851428) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548871) (lf 3424567) (lf 1044949469739221028) (lf 548871)) (node (lf 32438747488267) (lf 9371900831738748370960) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729796874309) (lf 139646433230906) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 93461307228172) (lf 15638012073) (lf 15638012073))) (node (node (lf 110512261243017) (lf 3506545) (lf 1044928579018031146) (lf 110512261243017)) (node (lf 105015105904783) (lf 83571205734424) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 1080980466318442580) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 1098981670956531724) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114908697059465) (lf 1144021519950659638) (lf 1044942872669356080) (lf 114908697059465)) (node (lf 11363464596172407341076) (lf 927833888658145320) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9003002017000365523092) (lf 950362887816708152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 6272640663966070390804) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362280977) (lf 6715389541134645952528) (lf 9445588750832151019576) (lf 4362280977)) (node (lf 35738356244527) (lf 95665833639982) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 765686706665242632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889525345) (lf 855775192826560548) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 9002776811174164250662) (lf 4630585349)) (node (lf 26941055131661) (lf 756688306724732952) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 1144026463994478656) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 846767993437601804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 8707709972986590625834) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 927825092565123096) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523155985) (lf 116009885581324) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722499121) (lf 1099008059235991564) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408787) (lf 139651063988288) (lf 1099009158747635760) (lf 14295408787)) (node (lf 101717107859607) (lf 900814488306401324) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 1099005866588143720) (lf 1630359) (lf 1630359)) (node (lf 17248886969) (lf 801722100888240148) (lf 17248886969) (lf 17248886969))) (node (node (lf 88859811120685952419553314) (lf 819734300911386640) (lf 9445804923614265196600) (lf 88859811120685952419553314)) (node (lf 35738356228145) (lf 1144014369366425654) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 9002812823478508863496) (lf 7047258149) (lf 7047258149)) (node (lf 3358983) (lf 1071950177184858148) (lf 3358983) (lf 3358983)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 8781451911086266007590) (lf 9597689991)) (node (lf 59926403915789) (lf 783709901938868248) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 7600977402648716738632) (lf 15772278987) (lf 15772278987)) (node (lf 8855504637150434525356) (lf 97859890708492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745239183) (lf 878297595049787416) (lf 9445804915917683802154) (lf 11745239183)) (node (lf 91882494649641645356941328) (lf 6715398561528040243240) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192721) (lf 116011630624804) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347153) (lf 801718802353356814) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159239) (lf 131954482479200) (lf 9002866889763781591090) (lf 12282159239)) (node (lf 3825655833) (lf 900814491796176940) (lf 3825655833) (lf 3825655833)) (node (lf 1007709) (lf 1152996279987568648) (lf 1007709) (lf 1007709)) (node (lf 70926889558125) (lf 9445534687845413175316) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1384489) (lf 1080943082922786832) (lf 9445795918614033694780) (lf 1384489)) (node (lf 1630403) (lf 927841585239539766) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (node (lf 3244321) (lf 855781789896425508) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014209030) (lf 3178857) (lf 8781532975879558823974) (lf 79791760605869320014209030)) (node (lf 61026184060967) (lf 9371765728147973521432) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960662733) (lf 954875277631717452) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203907735783) (lf 1098976173398310924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973577) (lf 954870334929666092) (lf 1044936275599491120) (lf 1140973577)) (node (lf 4094058533) (lf 900812289283194920) (lf 4094058533) (lf 4094058533)) (node (lf 696403) (lf 1044951123436044330) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 9445588727742406836238) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 8855121781696298680336) (lf 9445795913116475555890) (lf 972878684850667656)) (node (lf 94905178124558541550665770) (lf 819750793988456494) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 801715503818375176) (lf 6241820749) (lf 6241820749)) (node (lf 141304358887615) (lf 8560226080294565445652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31339370061833) (lf 900799098633388048) (lf 9445831951809099235396) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 927851479636181050) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807456308923179341512744) (lf 936826793187459084) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309867) (lf 882808885621522468) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1071984262045827108) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1080943083728535568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877828) (lf 918844280247222336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 103358119837708) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 6789203553321033809962) (lf 7379454317793297612932)) (node (lf 131404458746023) (lf 7822320290746845429784) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 1144030862041382996) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 936856480001851404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358941237384) (lf 116561319460922) (lf 1044949469739221040) (lf 114358941237384)) (node (lf 34638441930791) (lf 1080956277062631464) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 1153037515432656952) (lf 974919) (lf 974919)) (node (lf 16577896681) (lf 7231871355800711905300) (lf 16577896681) (lf 16577896681))) (node (node (lf 158333969563664) (lf 774698307187736592) (lf 9445615772429915291704) (lf 158333969563664)) (node (lf 69823350956079) (lf 918829987938271278) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 9445498652451324379144) (lf 1876163) (lf 1876163)) (node (lf 14167680482238421401664) (lf 1071947978161569828) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 846767993437683750) (lf 2483200005)) (node (lf 59926403964965) (lf 6715389545532692463640) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 113258019799104) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 1071947978161569804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270329483268) (lf 878285499884830736) (lf 8781505956480817807402) (lf 9887797121270329483268)) (node (lf 35737416605737) (lf 954846690329395224) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 950340894765252622) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926083956785) (lf 6789068429939049660430) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14295408773) (lf 109964250021960) (lf 7010591508201761865778) (lf 14295408773)) (node (lf 135802505322675) (lf 900814488306450476) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 639585914816921608) (lf 6510288981) (lf 6510288981)) (node (lf 1153056760913526968) (lf 882786895388868628) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 96218610196615) (lf 7600878292670588829712) (lf 9445588753031174275132) (lf 96218610196615)) (node (lf 8657575999) (lf 100062001102902) (lf 8657575999) (lf 8657575999)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 101158828245028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 7674674288259443916838) (lf 10134610055)) (node (lf 129754989961386) (lf 7822203197156533583896) (lf 129754989961386) (lf 129754989961386)) (node (lf 1679437) (lf 927851480844189768) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 107756703318028) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 900827138058944536) (lf 855781789896425520) (lf 13892706443)) (node (lf 3959840787) (lf 783718700582027304) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595529) (lf 140751649374244) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731837136) (lf 1152999578522746894) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84628054252196339615170568) (lf 139651063988348) (lf 9445615769131380408370) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 8855355984270085161004) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 9445372551661757775880) (lf 1007643) (lf 1007643)) (node (lf 114852675792889672121417788) (lf 8707691946493453205524) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241189) (lf 918813493921579024) (lf 9002947961154144174142) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 100063880413238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 1062947375842476068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 9002947947960004640806) (lf 92919001325703)) (node (lf 34637770743847) (lf 927825091356999704) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062963875027697860) (lf 1080976068271931468) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203907735727) (lf 882806686598234124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957263) (lf 107213927448620) (lf 1153022668266995760) (lf 5435957263)) (node (lf 7852154917) (lf 92365419708456) (lf 7852154917) (lf 7852154917)) (node (lf 1728659) (lf 1153037514493132842) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 9445831922122285285390) (lf 16443662549) (lf 16443662549))) (node (node (lf 1540244) (lf 6420223621556246741008) (lf 7010609525898806263864) (lf 1540244)) (node (lf 35738222026797) (lf 95661807058990) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810645) (lf 936823494652755976) (lf 1810645) (lf 1810645)) (node (lf 1153061709118619886) (lf 8781695095570539806740) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 89462576903014139050622984) (lf 918813495263854608) (lf 9445777915210640457808) (lf 89462576903014139050622984)) (node (lf 1630279) (lf 109959484866618) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 747678904554258444) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211569) (lf 1098981670956531748) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1099009158747635748) (lf 1597575)) (node (lf 95669055742090) (lf 6420223625954293252120) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912455614661) (lf 1080973869248479296) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 127550328438796) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3441021) (lf 8560090984400371990570) (lf 1006739467)) (node (lf 1071961176664260774) (lf 9371846792941266337816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 936862535504150670) (lf 1144046255204171888) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856913457) (lf 1098986069003108364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 139651063988282) (lf 1153035862406725680) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1144006672785571880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 1153024867290570812) (lf 1777875) (lf 1777875)) (node (lf 16577798329) (lf 9445480644649884631060) (lf 16577798329) (lf 16577798329))) (node (node (lf 352291) (lf 783705503892357136) (lf 9002947957855609290808) (lf 352291)) (node (lf 69823216672815) (lf 1080959575597514798) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 855758700152225800) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 801734195516096548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 1062940778772693030) (lf 13221568645)) (node (lf 33538393350181) (lf 7527046284777389129752) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 116556554731584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 801734195516096524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723237347941498886) (lf 107212047908880) (lf 9445615764733333897258) (lf 81605370723237347941498886)) (node (lf 62126769446953) (lf 1080947480969609240) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 950352989795991572) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 78068547092494) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 112163273048140) (lf 9002839868166017318962) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 94564442964012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 801715503818178568) (lf 6510288921) (lf 6510288921)) (node (lf 1153055660596461752) (lf 1071938082557001748) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 100617059360903) (lf 819734305340571664) (lf 9002893916859104002108) (lf 100617059360903)) (node (lf 8657575997) (lf 7527172402059630149686) (lf 8657575997) (lf 8657575997)) (node (lf 16443580645) (lf 9445561702846107680776) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 114354578391076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 9445561719338782097446) (lf 13356032135)) (node (lf 15839232173) (lf 819738698957897752) (lf 15839232173) (lf 15839232173)) (node (lf 59928551661581) (lf 109959485063240) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076637231) (lf 134148203610124) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 113811198697607) (lf 107212585041944) (lf 1062947375842476080) (lf 113811198697607)) (node (lf 16241836211) (lf 819747495050919976) (lf 16241836211) (lf 16241836211)) (node (lf 114912724066449) (lf 1044951123167608870) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679219) (lf 7674674275065304383502) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094446217) (lf 6715299469142098378768) (lf 9002947954557074407474) (lf 101715094446217)) (node (lf 101717107875993) (lf 927836089560449068) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 6789068426640514777096) (lf 1728715) (lf 1728715)) (node (lf 70927023726655) (lf 8707709960891962720276) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 57728185999399) (lf 1080943082922835984) (lf 9003083069142965534782) (lf 57728185999399)) (node (lf 125907840344261) (lf 109955995140154) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 9445804897225986129928) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 846777889042399268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 9445777892120896274470) (lf 92918464454789)) (node (lf 61026049810447) (lf 83571205685272) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 1144026463994871884) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 1098979471933243404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 107214061174830) (lf 1044938474622779440) (lf 44531361882121)) (node (lf 7852236857) (lf 7527172394363048755240) (lf 7852236857) (lf 7852236857)) (node (lf 102762089264516544363790356) (lf 116012436029488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 828743699055018004) (lf 7986896951) (lf 7986896951))) (node (node (lf 14765490324) (lf 7379454313390888255504) (lf 8707709980683172020280) (lf 14765490324)) (node (lf 68723570860077) (lf 95665833590830) (lf 68723570860077) (lf 68723570860077)) (node (lf 1040479) (lf 1152996279987765256) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678910) (lf 9445795896623801139220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 128105521160329) (lf 7822347307946563190800) (lf 9445831958406169002064) (lf 128105521160329)) (node (lf 13893181639) (lf 112156629106746) (lf 13893181639) (lf 13893181639)) (node (lf 16175145189) (lf 846758097832804364) (lf 16175145189) (lf 16175145189)) (node (lf 3326257) (lf 1071961172301299748) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 873778601320824964) (lf 3547567) (lf 6567806593440074252326) (lf 873778601320824964)) (node (lf 128654538793098) (lf 7379454317788934766616) (lf 128654538793098) (lf 128654538793098)) (node (lf 114912455614601) (lf 954875276826345536) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 140746078584844) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3359103) (lf 7674674290458467172394) (lf 13624270987)) (node (lf 35737416622125) (lf 8855355973274968883224) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 950373879711924232) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1153035862406725644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 116561319460928) (lf 1153049056546455600) (lf 1220629)) (node (lf 101717107957911) (lf 819749694476828716) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1098994320709419076) (lf 1728711) (lf 1728711)) (node (lf 16443580633) (lf 7231889370199221420052) (lf 16443580633) (lf 16443580633))) (node (node (lf 1368103) (lf 783705506442493968) (lf 9003056044246666379320) (lf 1368103)) (node (lf 17114325175) (lf 1144009971320455214) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1098953083654111240) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 882798990016725028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 6789203551122010554406) (lf 1006706695)) (node (lf 59927477755949) (lf 8855211858086892765208) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302231115) (lf 139646433230912) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 1044928579017981964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387275) (lf 954870333050617872) (lf 8781695107665167712298) (lf 96216999387275)) (node (lf 91882494649641645491191848) (lf 9372026936926361485336) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843418129) (lf 14160363556) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 1152999578522648590) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237139) (lf 1144027568137027662) (lf 8781496953679609561138) (lf 1237139)) (node (lf 9076653868811560468630) (lf 7527172396562072010796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 882780298318807048) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 6936777493816350752788) (lf 8523833403) (lf 8523833403))) (node (node (lf 1035927981531660455) (lf 918813493921529872) (lf 9002947960054632546364) (lf 1035927981531660455)) (node (lf 8657575985) (lf 900819989354315830) (lf 8657575985) (lf 8657575985)) (node (lf 16443547845) (lf 9445579717244617195528) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 134148203610148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 8781496947082539794470) (lf 40134926016521)) (node (lf 26941189349391) (lf 7822239225953552613400) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082885) (lf 927853679867445324) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567834670) (lf 882803388063301644) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9346855575561) (lf 878296496611885096) (lf 846777889042399280) (lf 9346855575561)) (node (lf 4094107699) (lf 92363272175656) (lf 4094107699) (lf 4094107699)) (node (lf 941365585509941392) (lf 950360687853895722) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16846348531) (lf 8560136005003482988558) (lf 16846348531) (lf 16846348531))) (node (node (lf 828746454143238280) (lf 7526956208386795044880) (lf 9003056040948131495986) (lf 828746454143238280)) (node (lf 101717040758936) (lf 1144008871808598060) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810525) (lf 9445399573259522048008) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 8707718968091217477652) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727649128485) (lf 7600959357463881646096) (lf 9445669822222513602628) (lf 57727649128485)) (node (lf 125907571875973) (lf 131948912050234) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 78068546912268) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 1044936275599491108) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261111941) (lf 3375473) (lf 801734195516145706) (lf 110512261111941)) (node (lf 91277957943850287122137102) (lf 927825091357048856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 113258019946574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762366017742) (lf 936852081955274764) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288473609) (lf 927848737836482614) (lf 1153024867290284080) (lf 3288473609)) (node (lf 4093943829) (lf 9371846801737359360040) (lf 4093943829) (lf 4093943829)) (node (lf 134704470204565) (lf 950367285460631602) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023655) (lf 936830091722522644) (lf 2023655) (lf 2023655))) (node (node (lf 1556630) (lf 756683908678221840) (lf 8560145035292481929272) (lf 1556630)) (node (lf 8389107757) (lf 927837185984954414) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877)) (node (lf 70927023841345) (lf 91262686642212) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1044936279962468488) (lf 9371873810140984098832) (lf 9445831971600308535400) (lf 1044936279962468488)) (node (lf 13893165191) (lf 116554675683386) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 1044916484389896204) (lf 15638241449) (lf 15638241449)) (node (lf 3506485) (lf 1044942872669356068) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p38003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x366412c8d6f057a077c936421d8136370464f8da306c6362c1678285050636646b78d41047235340718583038e076c6d781df1b92174410e9209005609641b082c30fde223c3d792ba86c335bc04d8dc11b32160c0ed8daf03be37241d692b2843b370464f8da306c6362c1b08dbb0c32092c10e801303860c9c0c245839b32026c6e08c9f1b460d8c6c582cf050635346a080e31ade00ac11c810b06c236ec0c98583033a16b42d382e11b9637246d7824b03e625b22c1cd990136370464f8da306c6362c16782831a9a350407180971ade00ac11c82851b9a0d846dd82590f9a1f3c44788890fde1ec416080a90d16482434b844f0c32092c6e485b50c8d0b3e04d8dc1193e368c1b18d8b1b3209646b781931afe0c440e482cf1a9a0a2c6e685c9034e1f5444687cb1a8235bc0e48c9f1b46064c11c802b0fca06746d782ef24550b3e6cc8d6f1afe072464f8da30136370418882590326010c0d287d50fae223444787cb0f364adc1678d410056025c0ce858300111f662bf81930fb2066c0d347e5993e368c1708d6e8137026c6b78d9903b6077c6d78dc9193e368c6b7872105de373a04dcc9f1b4635bc0c988711afe0a04147828d1b32362c6e68d4d0446026c3f288890f9e0bbc1708dcf1b5e4b049574dc783261f3c3ec819d00020692438c8711b1609646b781931b8e366495f8d41013203e405287b10f5a222444687cf0fc206742c0820c9b8f21c46c592b11add21c664f8da31ade0a246cc8dcd0b924a443ea888d10e21f2c95a8dcd193e368c6b7819305ce36ec9718dcb241216b4305862f033a113c0198dc6a5c7092c1c052e1a4ea1f3296dc5d125b54b7e2a0852aa48f175c30f924703894b762b8846ca5b701440e25219827a4862937c5450dfa1cca64fcc9f1b5e35bc17c82fb24dd026e30882770136083296cc11905a94b5e04d827104194b562a086070e654b4e02b81c0a5a304c4967c56f02e948ae2d3922b1b914b361e1845707a54b2e92587caa5931b7416c482590a22092963c0dd01494b162da8642a58749c43e552bd8aa605d2958c22d1a814aa61fd801ea46302640564c9f9b3235bc91881c91afe071c18e81df1b9217440e1805500ae005464f92a905b14abe6b781932579082604d820885bb16442cb81c5002a0b72918d231063a4ac2934c013003207142c982dca46336646bf92af04b20994918826724d14abe6cc8d6f03264abc44687cb256e4b0c95ed2bd03394b0e6b785b11b9e35bc960c5a724d94afe6b792bd80563502957cd7f1b324abc95852bb812e038c05252af8fc21f546b78193061a4abc0d285850b9200140218dcd1a9a4adc1068d8b2573187c1459266a56f35bc95ac2391a814ac695882d4a5671c9c6e842098326088c10452b19ade04646ac82d70dba0c146e752af9ade064c186831d1afe07240d352ad82a60d7a955c53b0a554aa6370872b0a554a9e2db8608a54b1adc304522b8e42373a6e3d22b1b8d4a8e02b81c2a543176c295522b9ade0bb41778d591b9e1cde01c922a8e5f1cbc28d873690d72224435529f8c26191294ec0f91a814a6e44787aea5331f943cf8d8ca52f165c34047978f2e002294ac0e305794a4e13582bea4fb172c35e927ca523065412c81a703520c440218dc1050e3532947c5c5251b1a5c2f2528b8c421572162d25d05894a2623484630ab94a1e2ad8470a50b00a494052838ba2070c02a80570e4a1c4c295528181f202921f6c3c507d949fe02b852aa4fb1d9c340527b80a2070293cc2c324ef1ebc93ac88f0fdd49ce0de81bf002621e62c8821e8927124c29547a38f4621e2938c88d0fa949be6ac92371b9d49b63908dc8a4d703e405447998f321f523cfc79f0fb121963f485870f462192934cdcd1a9a187c933c09d043d1f2643d87c8a4cb0f1c02984930baa100a931c64324c3185430b855ca4bf05b42ae525d8faa22343f6525b86b20b5a92cc0190439495e3f682c08f331e6492ac8670bc9494e04c8227041149463eb924f911e1f8a926c6190439492e44687e0a493186432352478026086a23ac51d067911be23a855308dd491600a83fb0262150c21c524390ee1ece42887b2a48314ec91fc56f0a0948f63d888239112208a439c873247722243e752398c46028410e52378232370e36e82da9b3b1864325464d8f5a02b2324c6490b1619326c6c197008609c40d44d89803e04640b84d879b0e36246cb82751b393626130825d1b85361e6c38d8d04d6362291ac0a10ab948ce04e8619043d48c66bf8d9904b6362a917c0c302f935d615d82a914a535760ea81c91ae135466a88d5d05da35d26a8c2f105de3542916c015001604c40b84427850a10ea20cc427083214aa21dc61f0d0510d621d8519086948ae1e284ff0b7e0fb2914c61d0c3615720b2c54302c9489e2a18166a44b21542f5c895108517a62f5857f0bd1488e44a8854a443112424e483f8a561d842ae47a58f4a20fa90fc3f70882132424b521d87ee126a90dc6e305b51a1e30f821e8d0b1a1c2c88684a4330d6c0b4c54502cd057e0b4851d02bd485e09f8184a42b0a440e2521386860e141658316a42304d4090814ea41f149428d8087086d4836165836d0611482e1c282cb228948266e68dcb0d223662903c11905b148160c9819c9adb35b401580251a7d35b670980231ad9) (ReplayFast.packedGroup 6 0x1f026d9cb3911be4de40a2817f02fa0e6c0648b190d0a2ccc153865521d51f0659b8189131604d459d8b3716724d2429b85730aca1e542be885711161f040a7811f27122cc43248627232636cc08390e903020a9c1d08b189a172cdc0c4898b16724d2429b857300b24e5459885630afa215442d889510ba20cc4438d0b16754a0e9ac8b249a172cdc02c93951662158c2a08b392692237c31387950c92342c9bc93550a4e4d4c2ef928320a54e5626b8110a0a72ce459886490c4e1ad40e99052a72705141cd8184a7231de42a086010e6a1bf499bcb3d0efa2cea209cb371676104c3be8b3d25f74de41af484387f214aa209cb37146606244c5938b166a210c5978413096a2cc4416c571266d104e46f8a3306822cec2b2938b166a104c59c80610a6e15cc2be8857111620b497d938f89a613645998b3107e20f34208441380c214dc2b984c10bc24c8c42b888b105a1f0420a8413079a14449c6cb31029e047c9c4538b8ade4cda421cb37146606244c5884309b64bec9bd9337870205d297dcb3b25f62c941c0837523814bee59d871d164a0e043768375237d200e44f8803026a1be43ad933707064e1458c484389ce28cc59b818913162cec2b285370ae62ce49a4857d10aa225442186ed25f54e262b881709eef2ce459d8f6b09ae2cc432486271eed4d4e9a98b33087210dc26b83cb27122cc29a9c3f709a210e29a4c4af26a64d229c4c627270f10fc22c5385818e06029c1c035011e4e0600a8130a6ff1104238537d8c021cb29bdc5530ae24c1459884a316654de60a2839f02fd371e3838dc6a6ef15bc0978170a6eb0fdc29553738ef21d5439d87950e9a18043738732a6e30bf41828fd6a6df14f4471877d0f0e2cf459c86fd0e621cd43778d40a6db1084295536b8f262cf241bc89b10ba20da9b4c84911354d9e0d09060881f4a4420740c3817a030c00f53658fc20f029b1c88b10594d8609c808302c14d7e3389350a6bb12845a6535b914215dc44f875a99ef33dc81985830a554d6639f857707261be43ad53578e020d6c39a530587ee134498253559672237c0bf817d073e0e843b380c301922c7c58c81bd16660a9c32a81a120714d4e0648b328eaf0e7c3ab4829907220a29a8c0d9243913de27384f6a69f1cd42e7852aa69b1bf4398534b96620f3459a5349897613042578b31165e487c59953478dfa2cf23d0c00910a21e829a2c1ed1aed212642e8848a687014c06d4839914220e299bc397266d4d06960887ea67f1cb49848d408a0313a428047af89d21eba1ebc3d708dd220e4428882a67b14742948730a6771bfc2f6872ca67314ac396860108054cde0d08318a66b224c40c533386f6437a998c4410ab90cde20f852a866b0cd42948336a4eb04ac99847e38fc649d415e5331827a14fc0b1532f8106489a03ac07500d6007a996c17d245e02f408392a302c149062749240901b2254406532b89ce0f3427a53299142200a95bc56f256d19d633a9326909b22844268514a64f1c0c383859ca47f13a491f481d903e2072992c8a7107b221441e53238a6a13042be53218ba2182298fc0cd003d4c76269849aa6370c047ea48079116201a98cc857262f222c3e053158dfe1bec2ce5313824e007a988c89f0576228498847e18fc2227a988c81707814c3e09c8ac382fa05fc06383a291bf237c561530d8cda1252985c7430e821672984c4ed0e821b92983c27721f54c1606484968a0b13a4282450187aa1402981c571099a11042364ac58b6a191250ac4e90a0125b642e885a91bf25b446f8ac503162854917813902fa02f4951838102dd25b64b6818d15894c061d092ff8cde1dd2049c14307f614aa048c0910016024a6a0c5f71a814a962e585b525494bf633a86790b394bee09084f8a5f31cf41b8874ca5ef0b2c89d52f58cc2199c2ce52f38a8a058a978c347062d4bbe1ba874ca5db05140bf48718a8a21c2917c143245d4bae05e817ca5d3482427c52e790b6217440d47d786f61f5a972c5410c021cd2971c61904354b4e42992c19142227a95fc5770df20e343ad52b7825605ca95ac5490e994ace30086d0a5630e448a452af8df20e3491552a38252048c00f52a187ee10e2449c89511252116422874d1116225a94ec2cb06114a464218895105549b64458844a45715dc39d877f0fae1d6c911c893112a228a904c843112a1efa6e4c13902c5371e2e5876e9a9b488c4494d418dfa17b42ce87430cc21dba438c13d02c5204e27486f1245216723f0c8a1102d1f6609e870906711f5e3bf87d58e761d323e7c53d0e610676019819c8f8b14ec2b785028f5f15b41ea85028f37187c34047578e121dc2323c5a30bc9160e2ed92a286c30d8419483998a56176c9694361837e0b3e37f92a0843b012c0e0409b9ade366495a809a841321743e2409b81364a746cc409b9b32026c6e083ab043a366404d8dc104b2327c6d18d6f03261f946d782091a9a0b3c6bf8291050637346c5861104161f8c44787ef057a0b0c0ef869925663722167c31103920af43f888890fb2371a104cd990136370412c8c9f1b4635bc0c982091afe0c440e48043057a49740d242098fca36bc64f8da31ade08246e882ef0e3a373a104c21d1b32026c6e08259193e368c6b782ef1b9e0b3c3f6888d0fc2204c1048d8b050a37343ab8398859f)) (q (ReplayFast.packedGroup 6 0x12c0fd4a338a4a127222dca150796116a060c0c1131628cc0c48b36a6d74b949b9936aa76f0e040bc53b581aa05f29d9c52902fd4ec60a2817ca75f00e40b853ad8ad2048499b53ab828a1c241cf8338a7531c0439a53a7806e022a9d2c53b0de20f6c50a53a3816206129d0c04701154e7e024852aa73b194c3ae539b8a4a1cd29ccc54b0eb14e5e2ce84470cc612529c8c03501154a4620a929109e94dbe3cb87ca892348a4248844ca6af0fdc24b4f4f87de0fdc7a753498a82149c29484310e6616fc1f65313888a11b2984c3f108f91e762f2879d10d13d3e9aa8b32869b00dc1f3414d8b7619120a0c147028103060a6849f069a2cdc0608b31096a128c5978b33010a032408740c1869a3d3c59b814d093e238c9848b2f09522ccc088806d00ee0302984c34d029a127c929c08502213dd691284f49e9f2cdc0a69349167103062208571260611c408681710c76030498983ea9ab70f3427b8459105720d4423414d94664c240a6834d010a01649ab8b2f166e14dc59d882d0aca2cc49c58b35272213741e6936f252213da3d0c481264a1d720a6d35714662cdc917853726120d344718b3b105a05343d08b35025e049c00f80bd02111e865988b370aca4e44599843f1eea2cc4599843f166e159459c84dd0f0e1504303857310a6215441c883326a6149c1f7925302f905365199309166e4d5c4168b311676159429b834d26962cd49c88b331e9e05346ad84db26de2cbc41583cd0f41356e5988b3b167219243138d5aa723159426884d3165e2ce41e687871eef4e4427b4f4f96622cdc59d856508ee10fc7a78f758c06136c59783cd07e213dc42088470bd620e441a885508f611642b9864f0c4a1de43654f4f96622cec59b8b390c92137431387871eee3d3c38e86ed1ee94d5e519811f26964d5a9c8c5eb10aa15ca207c567079a103c27b48878f4a221a9c7c13f003d4e3639d8576a6f7189c35853718a3a05f29b7c4db271e2cba9b0c5bf07d14d7e2208494a6af048459a52e1a40a4b841635355887e11f2984d22f11c64c2459a93772696049c00f80bd02194d2e2b78170a64704fc08e5309966e2cec2b28a33261214dc1a6932302220214597810d01922ccc1f8882d16620f3427b929108214cde37684f8a6470484519530980b20442974c5d703894b5e9148682a59b48ec9025253816211f23d0c5eb09ed161e3d08586a48b16e41f45211887e11ea906c54b0e9d357601c83e89a83110424b48ad88c21572450c5b907c922563e887b3015d223e3808732911b0fdc218488b811e222601a80370a0522160a3887d809a14aa1f0c3e1142921ee2dd85bd0e5a149421841418282007a418c45908f620e441848138dde204a437c00b2489218e3c98d4090c30d0c906485d8a664842181c30326e106762d9819c90a3065496b481f8b564b323adc1d31ab915f60cb9252834b06540d241a9832a06a20d3c195034d08360cb820c841f065c107420b832e082a1e7c3c3079d0f461e183d087a70f0c1e9447d8aea11f227cc4e709f113d627384f48ae715cc2be45778aee1d6a3aec5770eb91d662bb8758890715d424144818aea120223dc57508f511fe2ba847e9003207c400482f90ba20ba004c88900111ea644487a88f3b223c3ce4821911e20823e6c88f0f9920d644288348fbf22143ef4515911614523fec88b0ff920ce44a88328ff722543fd404591420112405c8a11015205640a887c909f20544374827902a209a3ddc8510f751eae42887aa8f6f21ec4564797911a1e5a3d3c88d0f6d161e43185868f3b21842c34515909e1452022c7a7008900263ce8008835706540d552838ae64c8a8c9c01905b536ce36e811b063e0b62280c53b0ada14026d1c13902fd1d7e2bb875e9a1715149ab4c9f8a864d8244fc4cf26bd21c61ad88708f8b13a43e244278bae109a1f2c3c507c90fae1e283ea8dcb13b4372411d89de0472283c4e90a0d140e2748502889b0f2422643e7878a0f9a1f4c3c507d1100e1e384029007327c6d147c18e064c222bcc01f254604dc0b04413810604421a6ca3311be2cdc209818913161f04401857b0af2342c58f834d113d342e9bc9336913f237c9c88b2f00c248bc58f889f0a3a05f40638b19037a068482781071af5227e59d87790a6e1df49b78b3d166a1bf427387310dce484409092e890071f045198b370312262c46f83531005216e2a086010e65200e9178a3311be200c42d92e5165e0184685485ba45e237c29487010dfe05f458f81c3018e415c0d08b1890072cdc29b85730f262cec59e85650e76200c58f8701028a05fc0be83830736032458c8b330cba1d7444f88a110a622442be84a9165e15049bd885a90071e4c59e8b3b0e762cdc2b285370ae604d440188a10f7a214c448857d1b662cbc03084b5271936ce3c98b3d166e14dc300937b1b6601640a79053823e05c26d9c541093e2cdc59d85650872149442dd37306d605d23e0cb3716721f043c38b3a8f8328cc46f8353166e28cc0c4898b245e237c6d98b1f10b62cbc03087c11a1736dc0478035006e4ddc9c4934b231d216e59b8189131636cc58f8b39269248bc29b857311be1504685919909ae2cc42b1857d10a6216c450885d113e221c9418b3d0dfa1cd42ef85f3085e070c6db90531675342e59b8189131636cc58f88df1a16) (q (ReplayFast.packedGroup 6 0x3d147e982fd1de93d1617d82f91e8951f689b8f3d060a3f0aa3dc0f91cd148562eb9214a8f3506c9025477a8ee12f42638a9ea8ef259c25d895ea8eb10c40fb8432a8d7149c09f814328d6125aa39c5630ae551c62b184bb0ae551be2b184b50ae551b606a946b819e007aa34c6d3091a1b2aa33c58b0d0551960e287070bae1ddaa31c077022151862b78a14a8bf152c23d545d85ae1b8c3708770a63f50d49a5817f030204bc0a1931ea8b7136c3028438a8b306c42ee545787ee123421c545589c61ebc27054538936514629381848f5f14ec3d7544f8c2e11320bcc56f025e05e2061d435018551362da81fc8187030c0c0544ba64e1dd2a24c0bf018a007a036c07700da007aa23c73d0e99511698586758ee219d43b9544381920432087c085021d51062f3943f909e1f4aa1ec57102e550ee257935aa8731cfc9ad446b8ab611aaa1bc51d0a4e10daa1ac13f02fd50ce37c8316a8634edc1e7542f8b4e4b82a16ca65059629da966c2c70b5a4b343f8542b891a1382a14c43f08fd509e2ad8772a71f050c9c7542584ae48cc12654238e7a189c3a75421889a157222ec567079a1172a0fc7430eed1ffe27c87ff061150768fb915905de4032a0dd23b0f615066316874ea82f1ffc94e4225844a5064a0b9083048638d2a0cc223047208dc71c5417845608b47254225844a3ec470482311f2908961128e07047a3e6a112c227044a383a9c0c00b27015056006801902611e462bd87909ab700e41f6469d8ace10fc207869d1ab54b4e3af92d30ae510b62b384f8883b10b420e852aa827173c2e6852aa823158427c540f859626caa01c1970446067298dd403281e4c6c8a1540f85d60bbc7f85403a036500c8e5540d8df24d6e9ad8572a817096c8215409823204c2a03c3cd09ed50169b487d4a40f1b74903540385ce45b2a00c57102e91ffe42487fea53b0dd494e524fa49e1fba9ffc08706ae04f491353fd87ba04bc3e2535ba6b6214a9fdc5410c0210c29fcc5d103894fde006808aa7eb14c46ad53f3813a007a9f8c49708754fbe24684e2a7db187c142821aa7d70f242ae53e98dda4bba9f3c3cd23614f962e5930aa7c714a40c253e18b9616dc2ce53df872a4e729eed30b0edd4f6e2dd93d98c2616729ebc1ad03fd4bbe39e92eea7ab0a4434153d3a47a0f3a9e2c6070e694eee0ee90eea76f209c3e94b3da21a13cc79d4b3b8c061cba59cc6770ce6167259bc5bd07d12cd61768e629667033c0be4b31880614aa415c6550d61117627a882b08b92cbe37c851511492c962df83e482bf111423940c182be030458fc12b0ade4eda58cc3f70929057e0af8b3a9317136423848e38df61b920afcb31023e4f143bc8b3902be2cbc59b8b350ac214bc3be8b3d0dfa1bb427c8841109620e440088e30ede19b44c584a91665238e06088e30a8a1d04592886306ea342c9e18b1f06824a724c5c0c111c6193c336866f16662c641f8848101664dac4c54b31a78a1de459c815f165e2cdc59a85610a5e2cec3be8b3d0dfa1bb49dd8b31096a0f3427a884110724f4c3b78555276d4f4e327866d16664f461f89210a7971514301835d0e694f160af8b37278a4f2c59d4f778ac214bc25a83cd1eed4f3e301835d0e5d4f2e08f8b2f166a158429780c1279613e42f588550ae6127c26184a9096a262c5998b31025215c49818441279b0fac2de8470a7971bb459a53c9830a4f1e06680d3003d48560289214a78b057c5978b37166a15842978b3b27762cc49a3c4b5079a15cc42a85eb268d4f0e3c986fd0e694dae09c92eb245e4a8a99bc6fd0edd2ce659b815f165e2ce459d8787166a158494188550bd614bc9a383cd266e2cc29a3c6ed09e94cde59a85610a5e2cec99b93ba9e9f1be49c64cf78bfe1672437c13902f9057e47180c1166e057c43780710106262c59a85610a5e2cec67b8157266e4a8c2f5926d0dda215444b8b370ac214bc7a78b31097a15cc3bc877d268e4b927a7c57109aa11140ba847106d618949b587510a421ce42ae4cf7966e057c060886f0106262c59a9389166212f459d807d00e2021c2a185610a5e18044388b1f19ee133c20f8b33087e04e46d1817d02c602c41a08f4f10a615cc3be8b3d0dfa14ac1c0855102e53d3e1c19329107211f4288850f062e0b2c5924cf7818221c44c58b31097a237c2a18b3519ee10c41f685890b7e070c37691ed2016073c8374cf7818221c458f898b097a237c2a185610a5e149c2928da302fa02c47a7883910a615cc3be8b3d07422c6415281a119ed4dae060854326d54f0641e8858a77f04e40b3486f8182150c59a85610a5e2cec4168b31277e4cdc42085eb10722154300886f093e15cc3bc877d167a1bf409c817d0e5a02c439b8f4f086d21be59880c10a862cd42b0852f11c6180421c843510de149c292851f07ee0fe439b8b332672128c3bc8572a77f03042a193bd827205820afc15f16694cb637d82d682bf2cdc59c815f1316131c2b0852f16761e1c2b988550bd6224c99b93bb1662189c99687490e7a2c929ddc571276d15e609d8578a6a70fdc270532d8dda2cea900c1392659057e060808302be104e24f811082bf2ce459d87870182020c2a185610a5e15cc42a88330bd64cdc209816102be2cc432485270c4e4d4c39087270dda480299bc11f266d104e26b8412a773) (ReplayFast.packedGroup 6 0x55b6373853f8a7e55b2ac2c2ab056628b2a14c3c1266a151a443c6551a56221c3584d2b8caa50a2691c127025e007a2f8c5f10bf64c2a67dccfb1a461a5c6955583878e13ac2955421803213bca105581ab02447c3629124ab031b243639118aaff523429f93612ad915e628e8578aafb3ab41778e68aaf7463c8d284571cf155e672b84f31be555de2aa8170aaeb112405150e185b60cea795d0f321fa13cc79543a987520ece1d883b921fd0ea687783b322f50e961d283b107520ee487843a5874a43841d9916e874b0eac1d290deaae710e421985b907d955c625f84bb094a27e2034c8a3101a0da2033c067000201a2ab7c75f264a50a2ab6c12b247d55ae065935789a24d5aab4c145073605fa087c4db021d501e2b3940690e7091c43954c183aa530223dc78108f5508e2b594228923154c248440f8a62103a43dc5b510f552ee11394ba98a3311c62854af895e52baa69c1e329a554a609f817ca18b0bf4862498b8ae2262a42ec34710b952d62b095288a9f16fc2a743678e760d9aa51c05529694eb622494a2a62715c4989419d8a664eb20c9c1930339207e016881ea48f0a14923545f8dc2165c2c986830dc61dda3b9c65128be1d7235ad2830982216444186b48e0f1c1c381930b25ea1dca955c4e92555559e2ae8491813e1242418c43f1061559627583c70a8a1bf429555638e7e11eaab0c371284523ce1c3838511e5557e29b8533128155760408608aab70f141e4857109b211b2422c6ed108a13e23a9c56b0ea60dac0b755598a7a5182aa8c5712aa152362b7948caaaf228c44987d4aaab135caa655538e8a1572aa8c3c5079211ca8f4d1e9221e1a448f5554589ae11b2a3ecf451ea20b847814d818d0212723add47d2a8a1d6c7c681dd1b01553e1188245045554ee25c845c9267524c127492b8e1254ea494c929094612d44954929926612a4494548d8a7e5232aa6c3c5078e020c2a18432aa97134c986554989424f9a986c3c9078e4c32aa3c4db01115516a3e8d9b1f72073481a53fb878a0f1c9fd5537aa6e1e343c389250b39550e29e95418ade140aa9fc53d0a0554f62a284eb078e1c04a9dc13d0a5554e60a2833caa6f16744908789129154d609c852aaa671c043ba55319e4e3bd40e48f0aaa5f246c1e6891eaa5b1e4c99b552ba95a190c30a876eaa5314bc2b9537b897e4dea446c4cf1119549e32785df0d95153e27f83ea86cf1dfc95f436586ce153c1b24cf78bea33da3a5c5cb0c3616722a3c74b0a8e1d4aa62c09d0c3e5312a92c9d51842548e25c8c148ccb19ac332859ca97f172402194beaa43012c044551f8b22086aa8ed43f0bc9546e217808eaa330c84a8bc5d1037d2d8e5ae878516c554563018794aa0f07d4a83551380c654463d587d0aa1f089ca654c97992e1e14648550d852a175c33f550b8ba2070aa84c04b008e0a62a83c5d10096070aa82c60f0419540e2eb81beaa0301440de54ff8c1618baa7ec78b0efe2e6a5c4cb830efa2e22a7dc035011953be2e894eea9f3012c0de54f78ba20702a7ac0e3058d4a5607c82c6a4bb497494a54f38a6a304aa78d41b014953be0e080170b3953b63d980a4a9bb0104a6e54eb809653a62eb81c0a9cf1e343c18789192906ae02081aaa9cb184410654e38d2e17142f354e189fe356aa6fc04304f653762e481a8a9b71a2ca5654d98c721672575caef15d6128c57454d7894625e2a6ac5d724f5475e07c94caa203151439a50c585ea0be47f750b18a8a28b218ac3152202422c13a91268a273f8c8cf81df21d90c5618a91d704c242c218ac25d04d64312189c3150a260c4aa69c1df03ca364aa68c5410a8a023aa67c02d079e48f405354cd804a4812439c5ad299221cc31754418b8a5102a65c099249d51062d3944129914f5630985d70d7612349ea54c980564812a63c3e9006e0802927c61104c20b04927820ca983010ca6054c58516086aa61c2c124ee02a2a60c5c7297f0994160925d035152f62bf85850c5d52ee04c825b04193cf6a5d8f3d05fe3f0aa5dc2e905ce3bdaa5cc65d0eb952de32a84af08fd52d6294876f0ee2175c1478331038952c6a588f4d1fba0bb48984c5198a231342548c60a9670be41718faca96352c47a182f91f9552c617082e31dfd311e25d8c46a95f12942558c4a988f12bc2608c4698a3128c25a8c50a95b184c32154ab820e1392a54cf6b201a0be48cc54a7809205447cd54a58cd20ff424a54a3819e028aa50c42b0b7200dc1f5445d8a621172a4fc5b50b761cb2a4ec535095215caa4dc535293315942b953df8e7e4f7a23dc4af0ca214243ac850b0a1e15cc9e0847a8a13229c454883d12da11ec2848572a92f04ac9a554959c963ec412390f8a927095c10c54918bfe1ccaa47c0370b7210ac1f4548d8256140aa45c88310b151f6a3e81df03aa07ac6b0547da8fa07940e78d78a8fb51f46b254899f82090c72c54879f7e090c72b50a7a14e3fac740823921ed429e8538e53046e385a853c243047a3ee27cdc035011d38e6292851b09a210c2118c2311f3638e41178e0e9f3708d47cd42319d063fb411690a6845708ac11882431f4908ae720822b1c3152160e781d51f6137ee0178033005637ea7cdc2471f35520e1778f7aa02b3f0470f8241202952068c382e11ff551fe30f8218a8fb07647bf4f45a8fa)))) (q (q (ReplayFast.packedGroup 6 0x7547c14e839dee0bc47f14245848a525411b82391d0552561228e5504865252122c245048e08ec7254fed9fda5a0c704824929295a0e11f96829fdb3eec70c823d1fd95ae61678b3086331be418c56b78c420862b5ac6650d95572636d95c90de55ace37c878526b53dee7bd91a905f2406ab58c4e909da1bcab57c7090eed4e66240847f0a1e4e62b56c709043e18843b756ab892e5aa6293817ca64b1d7c9928482ad4f102c1e756a5809e014c295815b0a7a4e02b51c2d505ae00542c981c49ea30374b298c15098a30ea7a4cf491ea20c0477b56a18dfa1e4c9e5569f8ad25a7637688450a1648aab4dc62304355a669ff88dead2f2e1c3c38b84ad132ec43c38bb2ac9b17f42f9930a991f59343c2878b191d593661b877d187156feb44877d0f16306a1f0c6f10a7a0f82695c4a51a5555863c4956090f7150443d54118a5e504230bc52f2c99118e2318616a80f14c4a0352698c4656fa16ec32b050249a416e821ea6734cec99c469d89561a72326c02d0c994a462989290aac71e04ab155618ad65582519ca330ee95a5636884650d955a4e36e86f2a73714649cd5691893e11c2b47c5f70e655a36a50803707d616fc39955cd878e5732646cc8d0f1a30dab45cc830f1a30bab23d64715815a2660c878518b55a1e1a88347176536be261805d0fcb1f946d756858cde54b235ac5e10d695a0e1208e0ead031bfc39a567f8aca14bc422567d803a0044098567b99ee0802b3cc5f30e6959de2dd86f29d9b1cec3a74de79bce03d4766567589de13b416c43d789ae0f5ab39c7930dfa4d3439696718c060d7a9ebc60327ad59be39d875cacdb59b46228787188559b63c0877d188159ae3be8a86acd3591c55f87871581591e3c0877d157958eeb23963b182d591e2609646accf13340855373a5ca15049b956658c0210d2b2ec52f2cb9598e2618c0e8bdf17e42f7859cacc3111405153eb89d64faab2fc5650e9d59763739410acb72734b2cc4b11821594eb2989cd098e305ab2bc47308de11042715655898612a44e855d18d8e57421b9c37317c1594e26184c113ad59462b287d48933110424c564f9a9a1d3ab26c56109e90f8e1f1850281af034406b4821904221a2b25c44109922c62b1dc4c12c7559269e0949cac8f12bc608564587fa14aa219c039086556a62b195a8ab2312ecac856438f824bd2b20c08527291c1e3838770ac7f06b40fc563daab6248ab1dc4a91859573e25a8b7aab0b16f41f65361879a2aba2a7c0390a9d28feac28a53053e28fa282c50326c21412536d5cf14d958e60e994dca483348c9205637819619c498e441187e212842085635894a30aa6a0c5bd0b7628525f6c4cd1a812f9e5f384c109522ff25f3cbe7095e2fb2b19c4a918b958c60408110ac5f15a442255f392da5272600c5692be502fe0868111017e011c00f4bf997de30045fc53cda79a11b2b16d62d05520aac507562d93460aec5ce562b89b20432b14c441099a11c23a9c8930ea54f4625093d09aeb35d44aa82ab12cd589e1ea948cac4b4e049c8562386da3012b10c1f70221587e15583c0ac3b0e04b0dc63f08e15866b0c84b3098a2a32b0cc95d09562582b0bca93155212b44b35615891214aab09c4db0da55846932852aa6ab128c9aa560f83fa0424128828303895836b06866d0cde2e42b06cc7d0cfa2e5a767ce591b42037c767560b8e16210ab04c2b5161d581e2de83e4ac0b4cd41e0560387ee1344ab95419a55210da1bec56b06fa50623d4c56b25f1019e03387a90f8d58068a48f6305da3feaaffc671093157f6311844cabf70ab452452a9878e4aa2443c4bf055a221aafcc5bd0b6a10c2600c3cd180157de384839d25fd57d6384876eabe7048442255f18e761cf45f143778ad60dda159d5f105560acc58d55f1972e0a7c5ad55efabde2e5c15b8aceabdf0a8c1558b0eabdb15540bb55eb959e0a7c46f55e989c210c2af3c4010bb957960d68a26abc756fc2ae55e186ea2f72aefc58b0c7a087c12855dda2f20bfc7f14f3d9e7a3f5c89682ed1e91576e12886c7022157660e283fd0bae1272adcc5892b71575e2cd85990792554a96dc1f925b608026c0c595078e16641e48d80abab0cf419a870505b5574e1f3803902dd574635d876eab9f0f3453855cd87fe007aae5c287246557262c5858d0e89571e08c82daab8b1a5c8ca55c3837a06fc02a82ceab83109444483e8ab7f028410f52ab87f64aaaacec51b0a3a0cea283c5072b3949162119244890f121c2ae46178b7a185c32155bd9f360422addc6190c8556e62c88642ab6f1cf442255b58db61d12ad9c597043d468e0238088a33743a48cd86972345302e39e873b181556c633b84e0ab5f1cf439d8c06ab5b43bc8d386972341141e2dd85bd0a0d56ae2c685970c8556a621f84a30cba14243af55a78c320862ad2c4a328e5568e065810cab431b1c086559f87fe1272aced24107d2141aacdc56f0ab956661fb92aa81af035c00f5597896a12f44ae53b9a7720802acac3f90bb90dde39e8376ab2718dc2ce44758a3611d29dcd3b9011526ae25a84bd13550dde1bb9418993f4dac64f5591894630b2ac7c0c902f94d4e21b9353086906e60dc85dcab1b1cec9ad4d5b8b7a356a7bac4b5079a3dd42b9558b893212741fb84e4ab1316eca0fd4ad283e190aac3c4b513c9) (q (ReplayFast.packedGroup 6 0x16942038695079e20842f1576595a62b2c3c58aceaec701240aa8088aec34b0ca6e575f8b8e1e62baed5c702e15d6e01b8b36aeb31494396575788a603dc4ee575588a62772ba9c40501155d460409740ae9f4dac0b7574d8a821c041ac93c487a316cc1e893b7a76e064aba5d39102e15ceeb9d9406ae93031c9c95747a71e14aaba2c7010a8a342c9538730ae831514ba0448187e212b42405743a4461d723d0c65d0f41559609c9564a7334e64a5a574186ba059a99fc6fd267d5cfe2a286fd0f26196439641ef834207bab9ec0590a8a0582692c6910d423492b9dc84110724f42b9cc72d0e6233dc1af542787aa10c29a3d43f0bd128cea138a3297a7181cb9549b5936a205a5e6c64f0eb92f2e261935a978b504c3044bbd879a10425d8c6ef0de24bf2531c785071e56a2481c90317a526d696094b8908b15a429888448c3b18742264903979a5ce45d889030aca062c0c68a63136a327cb969497177a2f145e58535268d5ce65d8878b17995cde2a08734ae6b16e439657338b12172c379872cae6315049ba46eb8ac6128c375572f826e4bca2bcc57902cd5cb62b8936b02e15cae2a08438adeb123434256a792de2b3c0c48da3142d36362d296a690a3172430882732de91616938924b1b1a161442847998f3206a2b94c0271ad951461d080d90eee156ca28849caa2b1f3ca8a8732ae4f27543be89daae4b1c041ad85451a161cc42db9692ae4714bc1f8869d1eed5c869e3828728695c7eab28926a76b04ec9da571d89c21404271516585c24592a7dc04b29f557761568b86a73b047cb1753258742368a96fc09f01b54a4691e80ac9faf039c0708d349f8704ec43e4f49838605541674235846a3e525b2c41f009a100a503cd4901e6377a502c36304de0c445b24a03ad6e51fc3b745cd8b9a504c20c853d07d52806304870125bd27de2e586132a6d0c0e7a483032bb90c061808fc285d70bac89b49ed93da0b9417d8fc493db3f5c177912c93c30f3494846638cc62c624e9c0352771270e2a2835d278926c635f8658835700940d592c324090d86ae1832706c126762d6824729911d6641c92c12422143c3ac497d827a0ce24b1c5890ba222fe3798732906f20dc3a848bd9a9a51ca0b5c16b13a522ee0e0804b243101a6165806926b1219639d939c8dd3228c45288ab101a201c40e83650dd20c4a375c65d087e1424a5c416b940a270c0b58a0110ca281c2b2878b028a05f40c5896306e21bac4ce838f13da280c39d88bf0e020d6c43892190252048c023801f019e27dca5c88a31152224c4b69373293a2782375ca052ad21baa432ca0526f21bae0b589c28dd3096c1e0465990c61d04a96416b9402062c4b189b114020d0c16585650f160e141b8873d117622f4b8e897d04b2281c37c8f4f255e228c45288ab0dd21bac09c880d1126201c40e817d06d20d943a79213078202c406c854d02d608a4307851113ee0834992865910c95c764be92d58746368a4beca011b464de41c183a1138626c44ce8a0506860b2c1b686fd0f164b5450196a112fa5c6e15181a12e360f0296ac5650f160d0c165836d05560f0440b881910364ca4449896d06264bbc94181a10dce27844be835d25a95c6e40b932906255c5614986d093db2814b8a89b1071a27b29ccd39910a527b650089b10f0a3d3c45188930eaa062c4f68962ae330decb8bc343078127b609c817d1b4622fc4e183a32ac2033406989ed25464e22b8ac7550d161e545028a010f0a1c040c5956912c626744e1835b2d824f7c1b886e71146224cb285227827601c491347e18fc24d629f1d3e30eed18ee31d859cae2716d439757118e761dec3ac570f857e1fc43cf94dea5334a64428570d8dfa1dd2b85c2830ba249eab36d66d187630fc3bd8c3cae1316e41f557078a3a0c9c2c157058b221822b81c78b16b55c062e88582adff18fc23745838b06070c02a852aaa47548c4ea56fd982a12b4615423382ae05ba118c013001a0222115c231045609241198e06adf71a44a7f56f9a1e63f9c0e49058adef1a3ca7f56cd804e5b3403147dd8fba1fa4b7ac1a9000a0832a29c3a10cfa0364a2956f38efe3b32b78c66d264e4f72b77c3a1030156de2b495b6a81b1df4a0650538bd6414ab76c3890eb95bae06c9392add30c6c16a56e7adce0be41769138adcf3d4c1708f46adcb07340ee903cadc703040c3818b131d5b86b6b96dfa6a61392a07d40f13895b76b6e96df1e0a0ba47ea56df85fe0b9c7a356dd9fe23d6c1769142adb736fc20591b8adb30fe421b56d78a8213924d0c9a1056a0ae45c249a193420adc4cc56d5802a006406d56d385aa4b6408d8160ada3027412656cf86ea59fab66d51103255b2e10081fb2d93012c0e255ebabd60a8c1578b1aad8f226c4b694b4ac37027410b511fac36447c34a9116ac371a6c34b91eeab971b7416b5053a0a6501a265c5710882132cb0d517984ae572c1265141813a0a1c10f4fed808e022c00680da848b09147f65137a2f23f4c8a082f3226d45e6b638fef05c245e2b63c2df05ce3f8ab62c2cb068a40fab61c34503420b2c81f5675acea34129ccc83925824e62b60c5450e615afea9f86f2ad7b023c1af87010e522212b5dc1df29915a0e04b80a89bf7010c13281a8806337ecb418ded0062384ab41c029005a3bf2a4acfaf1fbe) (ReplayFast.packedGroup 6 0x252cbc186e70a061bf498088f31202047c1a882cb10c223e409a87f92652202c41c831706260da41b2850f04e21534139848284f725242cd858f09ce16642ca88b92a6e251c3bc83c50036005c3bf894b0dfa4c0410f937911f207140c388c12ab624dc13b93d7125909de21f83f109420f34bb8864f2a5a1554829883b08fa09dc13d90228aeb22e4254849f27f624ba273c8ff127e22e447f859b0b3224ec3a293eb0ade557c2b8855f06e21cf41c4818b128224dc2738759128e15d448081452f06150449683f109424ad40be80b10f4115d62ba8b2f07e2061c49688c127af136c9fd53a388fa05149d152dd86b24f5a95ac18b11f255a44804b2f826a2cbc9ac493f8316252a49ec73f0ca21d72483c6f50e02241c1c48576923b1bf448e48ff91fe24ec39e88d2923b1e4c98048ff91fe062c4a048ff8dfa14f4bb988ff023e0f141e484eb2ab215bc2ae86e70e72247449dc18b1291247648e818b120124761b8834b070a4a7416587f90ffa202c44b92b506d123fe1e2954091a714cc1bd8c00917322e446988ff123924e629e87012b0523fe0c5893a917324ec45c9565127d22e649e854511725e0c47f48b98e760f14a4689390ac214bc48e83c9071a5acc0c6849f11724b74bb64fe39e8a51f417182ed1fc55e1e1e2948caf071c04bb9c1452b055dbe08f8870aedb127caa68928aed71564295574f8aa2504ab63c07902215ae65cd8387180d59762c785990c85564e31e9592ab53183ca5d54178aca5b1c9f453f986ea508a9f2c11f2cb920a6298913f280d0f9e1f3817088230fc41e6843f082220a423e53d18dda50429d9c6ed0ffd4bc67108e4903963822922c1392b1d483e6b581d31f0942c60ed903ca15b07e49fc8200a12304e4ba84d8d87261be46c65055872e56a281fc0c702f93b96453883d27a13b16442888901112d760e590e694831c0430183590e6923be5ae88ef2e0629026c6d359114a201c4c8c13505964bc2477cb5d11de26440c680c0977b00e492248ef870223bcba74b638a7a48fa5b0c0872e811d6625286270e765bcc328875911212d5e1d09384968f0e7ca994b239646097c13490ac96473b9412e8ec4963b528c495d27f2d710ef61de90de91d741547c182ef207d23a67c182ed207d213691b833a905f04ec0b347eb8dfe17b439a47df8fbe439482781c91fb91f7e3ef8fb703a23e2a3efc1cb03b640ca0b2c529241e021c39b81648f87364c6bd81c91ad11efe08f816e808b01145b142d3a652484a103c5930e160b6c19c4045840e1de416980c10dfa01145b092e5168e23bc3df89b10cb2180c336866f11be2d5c58e82a3069e12a487247bf840e0b4c06087790dfa011488097868def16dc13e42d3840e2d72013c0271b19081ebb580450ef20b4c39782070c065e0a32dc6ed024206741a394168caf14f439a45878dfa1504b26873485a723b437e80450ef20b4c2c485930de614f439a88632f050b4e1698207840e030213fd05103be40b2103c8df04fe28f41a9820716360114151837b0702437a169c207008a03045b086032d960e041cf83a484ff5e0c37e80450ef25b0488085b70a8a081cbb58b1b11da5a8410492e510c6237cb58866d0dba2cac13f8b21027a0cec49580572d7109fe18681a1068a0b2cbc2903e84fb1bf4b8693e50ee1082637e86592201081ebc1877907424ecc98040458ef22d8c37e804501824c045b041efa05e3b2c1389082808b01149bc8b62808b2c8c2a280c12ee6424446f8b2321621de45b180c1054614f42a0872b0a5a147428c83412ede1e2c5908b4516b20e2c09a80610ad25b8c0be80c9165602c4a808b55008a1fac104882f029e047c9c48bbd169901161f8857500c204d40d088e911d623b437e827f04fa193c32d8657040e4cdc2ee930b0b3e01140a7811f2aed011627381a10f7a1efc3e19329008a21342f587df06261bdc0f782d30b0e00cc01784f6a1632c6cb8190b096472d8c84887792f0a2c8cbb65785aa06570c596c559266d2c8e84888df01820a8cbc2878b16462cb40d0838106da40babc3c18b14815e1646f80c105462c840d080c116ba2cac1b88381205d5e0e5b080c0af0315540ba577f851e540abbec3212a055dee01a813087cf00e41f3577982ae1cdc21b57778a9e11bab81c18b01814bde96c902aa413056c0a9852aa35b133c58c513fa412053a848c0c121222d8689f8b5d0f1a2d8289fc7892e0542463bc8b63227e0d64a2e838101820d74b86866f2eda5ddc97b878b06f628f4590909116b20e2c37691aca5ef2c8c596838b06da4bdabbbcb63227e1de4b86866f2eda1bf43b8874101820d741ac853d2ce61bc4bbb878b11de4bd2bbbc35d147a42445ae4b6396c60302bbac65d2e7544fe1ae80c12eea44fcbb7c18b16b944fe06083412ede0d641ae8b632eea1de43c4878b16b62c8484896730a7a2d6409086ed033a212c400929d1655424637380c106f60d6459088ed06820e0459582cb21222d640909417033942461ac82590de21bbc97a82d7266e44fcb5b909104c243325b1cb630f161dfc5af577581825dce520878b14795dc6090973aa6bb5dc4254935caee32d142518b3eaedf5db4060976f07422d8abb7c78b0efe0e845af5549880a581caa4576d963a2c6cbb5c78b01815da62da86b70c895d9e3dd87da8bc7))) (q (ReplayFast.packedGroup 6 0xc0c86282f305ee3c0a928c61104e65374928820ca48b0cac14696a291f323e415482bb172d23e64cf82ab141123deabc8e4e918f0f945929734916323e445888f704ee062c92288c6916323e4458818d11ed1dce1ae8772aa9f14a4b83469d87e21a729e0c03327812456080891487a300cc1e84a038e12280aaa6c2392d7523562b188d4a7f716cc9fd49078ac6241aaa5c28f2ef955163099768aa7f0c6c16b551b80b25ca2331c4470cc554660f995189b03360413b44918aae1242a6ac0a12bf95256050969a87c315b41f0530da61a09daa3ed54b04ed516e15482a101814ce613b9338a8a3187caf1469d8a621a72a1dd6192c2d221e0598886a7eb159c9fa54318efa59429f4c56927d15036042945aa7f700cc1e9527f838a015493f53f98dfe174488053eb8b12164c37f85f527c7195c3795089848e08b48445293875a4a4a9ebc5710ade0fb29e0c5b32862064a9d1c29129a91f8e30882610fc6082a95ac5ad240948460e981d10f852d7617682f120350f8e2b683e2967b2cf4895427f84fe2d747db81d5200d2d760e781c9221d09fe835903303be3e2a0ebc27f16ba52540e881d71f7109fe908827f03b6078c81a52119f063dfc0f48f8c96bb07240e78b5ca2a71574291817ea0a7128c4fd50238b2e162c3794fe3a8ee259455b84bf15393dd604e81809e8b50d416d4e83ac360602597d59712ca12e45484a338b5a53324c2d0d71f760bb479a494f8a8601f40b049459c12245e6f982ed1c8d245607f80f31ca12446086951b021124364c2897f0efa260a47dc1c901da0af43f8923b0f3e15fe902857f1bf523d63d387ac91730bb418282f92196572c87648b5828a5752432c405080520063c4838f10c91d861d0867d01b228cca28876127c51dce2a293be8ebf05ac284c56906f6200213bc50904ee2442284c50904ee245c48495650316232a284c8b90ee622d44868277128a142432e88f5018e062c43788ca8a1324542518563087e14244a1875f14c60e3447a974911f5251613b8908922b1df448a49438946158c285850f0ae64f04908490d84ee2432489c8532969243e2a084368ee71dcc45ac277116a0634484490b89aa4fea3b9c2770ee6232c0c589088ee709dc45c89090b36163c2cc85952ab6244ca9b9555121612a41e2948d121e52d442992c110720fc4a9e88fb0ee6559448b4773871a1dca49fc56d2a7d24ee49d87850f16253a49dc9250efa249a468c18b11a123660c588d8927342ac87f8229238d24c6063886e925f1364b7f48fd8706368a41dc189124115d61cf827b828a061213bc27b107609dc47e857492531e4cafb48fd8312233246ac52f1ee915d613d89208a073f8c7a282e505de3a0a13bc8d504f622e42cc859b0b2a163c49088b7124e24a448c84a904ee58f4aa895370c4a249439e856529362154449874f06d6500213bc27b124a248448d8563117224a448c86fd107623342cc801b0b2a005c9bc88fd125e1e4c98088f7043e071413b86250c5a0944060427792360f142818277123d140e39e83c50a7a55642b785030dce047c1ba82cb068e0c242ba8750925f09ec47e801d0b360b64492891b1172248448c84a90b32163c491864309ba189c1659152925320ec13d88cd124214dc45c85990b3616542c793d7124654dc25789250aca15cc42a889312524fe448d4929878a0f242b8954491ab20ec13d88b90e7e248446688b70a6e24c447e86f9072624843aa88b90b32166c2ca858f11aa246c2b1892f12464f5c494856312724d6a46ac4eb11a924e63be89249263248439f85990b3616542c781452f0624e42a0891f12320fc4254817f02fa5d241c180b111ee1e8432e95372c7a5dc448d492faa6e50ea483c56b129108aeaa7822a920b03d4a874301a26e23fc18089ec91ff44dc17b89ec91e70f24275925e907720ec13d88b9078a248445b84b1291a247c29788f3124920ee13d88b9124a24841e285990b3616542c7883b1236555448c84a9291a58f448f9537282d23ce2b2873d0a8a5e0c09c88fd2e3e0e4ca06483b924220ec3be81392e3d20ee1e2948d123e139e251941684f7139c13d88d72aca13ac41d893711ab15c4aeb483baa7a5594480836d078a52344a0894b0ace2524400c6ed255d157e1a482b70781139e13d88b909ce157cab288db2aca200446481452f0624e42a088d5119e12a4a0b48018aca559440088d51076215444993e890775274a5a88cf093e12bc9fd88d890030f1429e95590ade1b9c281811f25f221842bac8011139157e273827b117216642cd855f0e7a15943a2857511ba0e249f5856f0ae22354468852f094610fc37595a52d664d6c46388531192143c1cd8839274515d62b2873d0a8a04e4ac1857510a621549608893120e4d64bc393e9128915d62b2949d1076151409c95830dea15941b894b5031a127c2ba83890dda48aa41dc1392a7a0f146d1817d291a0e8c0638759831a05aa2bac8c52a9a24c22afc4e704f616642cd894f11b61d14a9e890526b222a44b685750abe4faa2bac8b9293a24bc3ac849f096212bc2ba954d141d1d661e294b5291a250a273c78b04f6139cab288da89cf1e1413d88dd2a7a04e46d1817d0746031c0c688c484f7062c2cd858f09ce16642ca88b92a6e1de41e2894704f625244a0877f0e7a0dc429e95590ade) (q (ReplayFast.packedGroup 6 0x28a831d0b120c6097481450b184b6098c85941cbaeb245dca8381cb21de072482b41cb839642c2baccfe51f82079c0e88d772a0e3e4a9ddd1771fca3f040f38d76a2ef45dc6db81db1b4145de0f093ba9ceb0f1c1e4849504ed39ae73591771c9208fc73a5177849208f48744e6ba1be39ac1209176a6bb1464bac50c5824220a25a5c567218929b65368a6a96834d745aa8b4b096a2d02bc9c3c72f2609daa44d795291208dc11e8e1eaf2b3a247f8823921fd199633882770cc940861329020af27134c24b5791a78e0602bc7c48d28895e3611182391c895b9e7e0908d045a396266fc09919be2672acbd6e72b2e3c12bc5c0870c0e0802a59d4b32f163ca417690caaf170be41708f26a9673ebca598ef299830b9466057899c3e3f041138faa9ef73dec7a9cf5305f60bf47824f539ea60c147f2578785964522b9bc12106a63bda92cc2d705aa165c92c5647887e4fd294bc10301d2379a754d015047608e475452218dfa5cda572c7872c8d2b763c3941695af033c91048b58b264a5a103d435028a060c45a820724f52b2637e8770958f2b5c5638ac907262b5256bcad7072a0e4456e4ad795ae0e5c5725783a6824deabbec51d02fd5dce2ad876b09395dc62b6853d14295db6bb681e103ce3ee2bb6d0e703ba3f7abb4c0b30f415d5e2b6815eae6b0b5cae586e12d815ca69bb80c2ad670e34b59571f85c20b9480d5707aace0612876d0ed2e0e436c1708fbeae0f0bec1728faca1db43b47d782ef21954df62a086fd0f264df2b7fc34f05460f029e4c14507364f22b5dc52124524c52b4dc28b008e12340839650a9ff1a34a7f56978b5600b41e75651813a036ab27c35f25c958f62d381e5240958e630882730419494604c81cd045a4942b0ccc730efe31c2b0bd6b10e592e765ce8b83172e1e245cc55fda54605baaf1c53d0a55374674f80f31ba12e76b4b878b0f1a2e72aebcad1098e25baa22c2770d06511433f48bd8f0e22f2aeac2830211512e3a0874325fa512aacdc2f72b8e0baa97ac7410e864bd4a2555979fca0b8c7ea48bd897622f4a11555f8c4e30eaaa8c53d2aa21bc4396555bac9e15ca958c3472539460e16592b0a303460434691829a9b35343a455518b7216dc50a5521859e49faa82c24d044a01123ccc0430b8e09943cc54e58b6e1cd2a6ecadb05962b8a104d53d041101d603a8160a42b485483053339016205a104c7410e86156409e835b0a8a342c2c3820919ee504cba241d99b2a076487b51f3869e4cca690d3651e9d337666e91f31a414f86143961aa7b703d4057529384b20b02946c4250699422607e82c09cab09b41604d1da4ee0b02688c5ab19d933be3d980f9015d33b6348860b08ae18ba675ccc503be3442650cceb03be07746504ceb993207ac6644ce9850a0872673c1d5193533960e08ce380261a1a670c4ed09d64f8266fd2cb2a0933762298d1c99b717142d181e9251933462eb828f038932f627684eb27b520563088cb70d2e17143f4865f902a197a65bc26129c932ce1308611041a1f9c3d9926a84d709ac65e4ca783e2548264dc5c71bf51a6601b95848bcf169c0e785c70bcd09ae65b8cdf04d64f647d2426b99b6326c0128cdd044232dc66f81dd19da1f2c3e987cd24e2213c3f7869919ca040c6538ceb0d3655441608cd104b209ac670951919ce169c20694e2994f326c34c8ce5004a077467687d3109e329ca6e8ce6994f172c844955e8d33326c66e869919c6339c65385cb21120942653cc9b0d32338c6738405004a077467687cb24e232dc66f8ceb2aa2556c66880e903e61744659955519de1a446744699993600940ee8ced0fa21eac66e8cb719be39546598ca704a203d4031804119a2565c9ea8ce719d61a64677cce7193632dc66f8ceb252633ba34cc69919df1c9c677559799b633741108ca704a24f5467586972881338e66e8ce304a155e6031800501494a4e01281dd19da1f343f787cb24e233741108cb719be55449498cd119c20a34a8c555f84a23372aadc02503ba33b43e687ef0f9649c466e8221196e337caa88cd103e61744aaa8ce90d220b0412c826d24f632caaaac5b50d8a1822aa8c2672c7153760ee86ad081a17a2671c4e9080a102c67184652c0d33b666e8221196e337c90285b10b4e33b43908ce6a97b172c84453d989d213bc995c1572ef5337665b8cdf19b6337467691e319d208ec022871d19dd337666d8cdd0472329a66eccdb196e337c0228cef09da13bc3938ce703be237c1ac82d905de3372844c4ed09d616d49ec4fbb8c261a0a7d2c55102e1395601f80e900c53906a5e85e4996f13b417c82e1196e571c66e48fb84ca23ea71ac55102e9386627684ef05b51f6e28b855c8f771f6c3dd80b6846b102422989790c0a2772114c229046a39548448fba846b386484482349c3338d41178e08845308a411c8241044e3e92114c2291c32088c7204229845208ec703516585f645928f9c4571a35478e2dd96b08d0316242c586809a3b115468e4c4d8986131c626513789d2566a862c53126553d662b893cc93db27b425f84bb13c527b64ee84c718950c061808e9923be11548f1448f88125d5a181c51f091e1572180c30123e6114c754430188a2115c74f42f786060bdc8628ef905f63d62175c2eb13da44da175c2eb06013c0eb2b84e485ef) (ReplayFast.packedGroup 6 0x16e02e805b15cd373e6b78dcf05de200a5bfc6530ca22dfabffd0ab25724722ab7c395072e2e929cbc4cf272e5662059c65d094e02ccab757d38a165f4c4485557aaae3d3abfec24722495fee20690f4aff331bc1558b8ea42b472490a8ee2afef0c1480657f39b2a43d420490f2aa2343741768fc080cb009403295112c79360613b80c921663602bced7f32f39560e1c2838b16e91db61e383c904ee560c064849d0eda060abeec1a106255f2ebe5899f05520a8c4bf566d85522b420d5c1cd035501a639f8068a9ff1474bee4cdf8b4253fa117c22f19bd23fe1a088feaa9f148caa74c97992e59b2b1ec0252c795a5e22b9696aa9b169caa64663899e198abdec6670cc219b413b859caa93113caa449638b26258a374c3910dd117362c485ccaef3056cbbc533f8f264cfa4fbc5b513ed5c3e132970e80d30e4c03456b9af7a5ae2600c53318015fd62ea8b64981b1c2c9cb4b7796ee2e7c1c38c0ca72f149438293969a9f038c6a757f3870a0e2c4cb57f1874219d2bf7d2650305120632e8480ac934c8c03a56458e165912984d649087e4c2203ac13925d601d2763d32910160c4c1b282711d8d512e1e383c917e919d6a258674a30b0f54237512f855650a27ecd1851fb20bbc89757ed84ee134c73a57a18a7a1bc42fb872cad1f14f4378968ea6131284984434b86965e82befd7df191e1dfc6444b9585760aa45ca4ec589d23b12bf5d6d5242d5fa642d8794ac130aecb0457e78dce1cb2bf2c78d0f16283abf0c7c125f95456336952c825b137c3664125824a04b49e343398e0214f427497e106712dde1c78b769dcb1c0429e83592a29298e32e8ee52971250e32e894314c55f8e2748d4124c55f8619f835906c15f7e6478c8aafbb14a499e81f30e5931d6bee878d0f1631d2beecc6f0f1231c2bedca9b190e1e2464457d992062e5c0d08b0e86ab125c13b434b86960d5456d46b18c4e1ac2bebcc030f123012beac5010c11104629884a108215f4e960938cafa309dca24516f879a46e25e9c3bb22dd2e9e19d96b107312de637f86fb2b250596292860317a605925b6cb79174e0e1c5b64b7987160e145bc57cf871a0e245d257cd896a27a2906c139241a05f2be5c2b505522b3abe4c65d27315f1e28e85290e595f161ac8200af87150444657c186b22ceabdec38f07122dd25ead7bd17a95efe509878b14195ef63bf8785179d2f565ea878b17a15eee560878b15755ee60d08cf32b8640b24bec70112f95ede1cc833aa15b00d485657b5871a0e244d357b38212028c03b97b1a71e05f224cc0d909312dde1c48b768fc31f842af52a78e624a9c39a54e7871e0e3452241b3836607ea64bd4e7192d3de67b58f790d363cea64bcc970f161dfc64945e18a960da220ac5e10829536632094d8af5f0fc4250840eaf5b202c1b257ab80fe07f2bc8c0472ca154e6384839f2a714c1e1d08761286a09dcbc850839d964c1c84157a987420a6abd3d2b902f95e961ad82770a8a1e4c37e86010e42218c99f84ed05aa04de00a81371661178e2e285e2af470d0c53057a1af422982460c8c1031622babd0c349144d5d662c99758a5fb19f413b92fc8413082499b579fa6164cdabcec9a7070e2652bcdc2bb056e25fa430c31304b60d92169c2cb10c21ffc3fc850d0a160b4a6e3cdc70ab2504abccd3352dfd5e5e79d92d921b9319e1a18c668def342ca9e839d0dee31725e2c5b908322f125f3cbe718062f9c5f58be709562feabcac4a915255e4e2a0872caeb3165c3414bed81922fb2b5bc78d0f162af2604c78d0f163022b19c9030f1a1e245e746b3855612ec35946b189761ac2906cb3301aa007a240c0b309012206358887f110220e4449920d08fd580e0e48fe8abe7150c0419602aabb0fe4344555b9cb237ac0788e9ea7f718ac47753338972026a97ac6fd2403527ca9550558df24152848d58b09c1323639786fb0de531ee2e587348e0f4bd43834c6dad6e4cda635cdc3239531a62b2873d06ea556a633c38506da0b2c1e0933306d131761ad87012d8124be26c863f125e52843694c498106557260fc39f25ea1d5a31dc4b118f518d631a863a97a713540438bd297eb127413b4bc1907252da5c6c63f0d952c0637e8776953732343c58787186924d660f8b0118da31a460f8b0118da319c3c28bc10df231ac2b2818b153606340b58da3070604e45808c6d17ea1cfc63389352be6327cac793fb26b52c0660f8c6726f22f0449a818b031a2a6c0b5813910de15148489325193e4804ac78b012a022e346248c5d03420a8c2549032abe724d429a85371892327c54d53fbac663122634cc6b2ad231a45c651a9830e05aa634cc6902d606346334c69a7f6193c329865d18d246a462e53fb98ce1dfc39d89350aca062c54d813927f6327cac7875d18923174af988a8a7f70e245fa433384ae09346a095ba86630cc4199892aa5bf014c28f855d06064b7a9dbd3b727f55c7eb8f835106862862b8fcad9068e2872474c8e91e1959ae544966b1505521e6478c3295eb2bd43be8aeea63b0324269810ca3530324b54931ca1fb46a487e823704723a1a87ed48721f946a67f78fbf047a387264dcc9b22723f5417d916ca2ef0c1486d4c9bae3e3f9417791a8858b075413282c519351e662d18798a15342a41368ec2a1670f24bc950b18aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x115c8e08425237112968e4969b1dc50d5e15189a086972ebc5c181a115dd0a7e20284de84a70d44bd1424fabde2bbc61d82a7170508166108c33079a30520c8d7252f6d043e087960918760ae4577410f94125e6c4ea40bba4e2495a033c0bb0d16093c03380c7021e0ea40c88ee321fe037408481f703e252248e194c120c10646063810f07525d24498835e821f23d426d810c80cf093c05d820500ce43fc1d48359028a05f41a5817e80cf02ec12782052ade043c03390ff07520eac8d7817b06be0fcc0c890ab242a094a0c8d7a71721019e05d824f040a043c06e8149256e06443e3923b21fe0d5c0e380672ba646e45ad829f03263fc21abcda3069745e4af5410f90de06041a5810f21fe1454129d2cf2ba6344a102c357028a4de4ac7817f02fa2e0c61f8c2117ba30ac1c192cf0e7e1974a5c8c332392228c2b392b9112642ac1028253187a1894766435786ae23d425283f389b6494a1abd22f02fa14742938b8311ea2ebca06865115dd093e1ab956906ae096412790ff07e6604c9e291af127203641498287051a472485590610fba345a49cc9391a2f27144d98a0d1b1a259249ccee301da43fa3eec6110b920ad4158810501fe1f748e08dbf109e137c2028425085e46e48e185a529c50fce1ab886f01b209dc06980cd2bf90d2e1a583f286af093cab790ff1272345cb5c97cb235e0ea41ab8321303e4184133825b2ffd345e4ea80f91d11344e5ad91b892734ec4ab745159dc6344c0be424f81761a2c28a95f7073e15d45a391af0cda4ae4c1190ab1a2e3f8c8e086bb21fe24e4154824f16353f8e7f1838717ee129c5fd4fe3971e129cb064d179706097487f45158176247428a4ce399c63342049c5410125145605d851521fe0ea41d591af1a2e3f8cc0f921521564ae45c84fe386ba5f2a6fdd2b90d95019e20281c70292021c6df80ff00cd345e771886f02fa607c689c14304da09948e48cd120c12e46077952c96b72e3c5c583cd172519460de93668a2b2e0c4ea90ff242a03fc07690ab1b7e3b8c93392b9008e16448e481c504ce4182252cbaf170654049b38aee864b5b6c8e140ef8c42499a05dc0bb300e03bc192865107eb031c0864325a382601c5ab8325187631bc63e84a118aa43fc92995ee864b601c5ab91c1064a43fc15597f9094a2e421f9c35f22f50ecea578c4f096e317a192d635184103be05d980701de5d249bc865081df02ec26e9807245e09dc0778ac30ca204fc06381750212602403c801f0633084485840ef8176601c5ab80ef284a6022077c0bb300e2d5c26e817d0a3a03bc87f95ef010a0422033c067032103be61e8b5b25ea471a05dc0ef245e563c06481810a4e04e40a292bd26ae125c24e8325017655bc4a382892f6656f40b740bb81de03240c083831dc6563c09f8145027204cc06e84771a26345c26883252ade096447a980f1fc645bc29c83b321fe0adc1f980bb06322b8a1f9cadb06334b3c0b7810900ee04c205dc6f926b22294403851506320fcc1fa8dfb2ece02ea8b7cbbb1b1a2faa7f1d2cf2ba64d848dc48f59842305496795d322dd0c962688ee30a52149c06e84772ee6528c3b79061090a010c89b95d3301246e41108e89005a025c05288f5016903be7f180ef1876300c6498a09071246bc192839b30490c9661d956f01b221bc0c38ab681df03bcb75832523826094b6b40ef9fc60c948e096d72ade03644378ee302fa03bc28e89ef262212dc4f657cf896e27bab6bcc21097e2752192cfe309ca0c9406c886f2dd66064b6b9310a78b5f3cc0d8c06a62306040be83830a524f149888187302d4f161a093c50695606e1c28bd0a62329cc530896515764c449ac581981b221bcb75981397ba2ebc5418d8d187d0c967f1956f028a0c940be981f285647243298c3f1576061c50643259fc655bc0a284e51a2a368c437854328564ffc9ba964524f60c94c0d83a9170555be1d191af2d72604cab78b829fc71d847f1982518753f8e3b0981d303247047f19821238212fc4ea982591f243fac0cc6fd09ca3454b6b9375303a1d84c0f9819030250acb86581982f66062c11c9d5138a0e1c4cf58219842061c4f7581989ca0fdc771817d2ee6528cc0c581f9706267c0c38a50b03b1d8468a8da3027221bc1cf981d0a8a1bf4a9093750a564994272981b238212fc4cf581d98425fe487f581ba0c2472413390fe8ca3606c34291c9303a194c328581d990219545cd580f98e64b3cae9980f2371601e27091c1300e31bc50484a718f9606e63e8c930d0a472432e8b96b00f13848e09571300d6066830826521fd605e4e28a0d302b36344d95813980e2f441c88b9ab023256c53d805f14394d8654e9361152108165c182050181603e64583cd18b145be8b78c32885b0484299842ca42b096c12f826124296036934855cb0171bb48e558098c9218a48e352018dfa5b5c900580793de138462f84b32381557ea4f9262a7f715ac766528ba4d24a2a314c62919224fec6384b5baabe3082314c62916b6189c5a658058c421d12aa9cf75249918b630f95528c5318a43168c6eb0071cec600580183a63e4a328c65117215d169fc974495cf08845735249872e3d3a315c62b157a18b454f462b8c5218ac5504ae7848a08946a0924891031954440405d959e25fc1568b0e80b7016c4ba80611399) (q (ReplayFast.packedGroup 6 0x72423b91c1089e15fc8558e89005603f405787b10f5a48ec92592050f4f1604a5d479f8d6e172c2da861303ea4a9410e93a3243e02d22bfc0b908ee470401390ff000a113c744802b01fa02bc3d8923b0f3e4ae4771860f20c207242bf460f8b9607d467440b9a91211dc8e090ff000a113c7f888771fe2183c8e490ff1dc609b423b91c108f203c4002844f1d12025c05587ad0f4e02e2307c477238243fc8e4869b000a113c30790610392099c744802b01fa3474057460fa392009c87f8005089e183c8558e890056225604c8cb288ef08ec00294891d1211948dc802d004e43fc227847719de1f42307c1f52e15129607194c08477471c87f8005089e3fc411d84a52382183c43bd1c310e73a2407e802b112a5532307d1c721fe12948e086a71fe208ec2d68027000a113c744825708de03f401594a1015e2d6c2b687b10f6a4724238923b0f4611144ce862f0392183c83093ed215512968e390ff1fe208ec002844f1d12095c01584a520c221dc8e186a103be553443987d10c16183c3d991c9215602b404a93ec894b00ac87f823b0b5a009c002844f03924ad43e587d10fa6492c3d987a32b52129243bc027085e3fc487f823b0096541c0fa88df03b645ec18e88272db9129695d96fb094a42aa413c1571f3506a612d81a8816b0a3ca2240279b7e43fc002844f1fe200940ee88271d12522405a80f5237202bc23287b10f66470491d87f52a9a53348e185b1239621dc01395452391009e07a869b2a1e009c855487788ca47041e290ff1d1203d4a448ff103ba093401391c90b96536436e914305c21c848bd40278d36009c1608ee304b248ca413cdbf21fe3fc40ee8025000a113c8e3823b256a1f443d993db1d11209601294f12c79207e9258cb68fbb077c12d87c78b4e171c2f3886710d249c43e681a9000248123ddd48b28e1194633295948b570ca429545158f8e091e25e8c4c82ef414c4f8402781d23952002c0052372091c2de8e891fe2009c110822d1b3a42aa013c005237205dca4791c31d1200ac01384252382101487f80fd03be1ab4aa694410fa21f348e487b30fde029416080950132096434390aa82ef3a246df8023000a46e412385bd004e10147f890ff291203d40ee85ab1fe248142d891cb0e6e5b7436e81770ade1bca123c0052372009c74491c70ca21094a4785152386471c8e0869f1d123fc412382570da62d3a328d1c7004e3a246df8023080a3fc412390ff01ea077451985ab8fa21ecc3d59578842f025c2d54005800a3a240168027080a3fc42d98217238e43fca44860d238210bc8e1954d03be1f443e987b3109e4aeca718ee32392041c35d942a8c1b00b407e845327a602ba2d5c0e512710d360169291079d085e7f8802d080a1454b4b8247104a209c43b87b5015e02b404c809721563b8c10b80fb2381085e217969b2386337c8e44005804e10146df8e8921fe03d40168ff1291207740c996cd0fa20014a76406781ee114ca6740279d1243fc013806723720d3401b948f1fe25224abf91c3005655343e887b32576085c77191c1020e4e820bcc09719ce010c3dd406782f21a2c0338e89005a009c87f8ff1291211dc3e887cd0f661fbc95d82171dc6470436286bb238647240ef80f90582543c12c9233215511de7f881932a9a076c0e491c322f64184a83831d0e424c6a0bcc067004e3a2401690ff1fe252240bc87d10f664aec77182172956470210bc0fd0ca202ba0bcc1932a9a071c0e491c320c216d4990406782f21a2c74491c708ae16ac87f8241005a019c12b8b3f0a6a085c06e80af02de1ec43da811f10461e8c40f86330c5e1834b174217a38e115c87f824101f226320bcc17923823a248e384570b5643fc120802d004e019c27280dd020e02bc771816f0f62025c08f8823299e207c29a8561296a21542f584f91d1243fc8e3824104ae1bb447741799d12471c22b85ab21fe0904016802701fa1a9c5ad80af23921ec491d88232d2e101c8e185cb02f23a2487f91c704823fc412b81931682071c0e48671043a41820bcc257169d009e01391b902f236fc87f802723723fc40ee9489078a1f74744802301ea471c12b8a330fa21ecc95d80a51dc6025404c90ab02de574c01c81272892085a013cb91238236fc87f8e89004e471c23b86c50d76470c63591c888ef3a2487f8dbf1722009c8e383cb1d1236fc01190ff01ea3fc4a4481dd0b6648143e887b30f560294002809900c642acb6d8619258a470a05ace89004643fc07a8ff1291207742d99479015d009e8e0802301ea09042d58457015e1ec43d687b510461e9c3d1802719da470c8e486bf09ba11dc2468ee3007e025c05a4b9188261f7687f8e891b7e03d468a87dd1722470427286c50d761a2c8e191c903d6543c8558c6b2372581c2de8ff1291215bc6ae954d2bda1f343f79293301931ae0f5840b0b4a538c43487cd2a9a3fc25c8d0ff1d1203d45c891b90b7a2cdc7f88d5d001e3d6c1828c6b2db91f1e3e384bb2b0d2e4620497548fbb3a246df802321fe03d403391c704821f743458ff104ae077451987d10f9a1ecc3f780a50582025404c8259042e42aa49cc40712712d6e05792432ded24e622985a5299d23d6110864882f3581c0bc8b368fbb13948e080f708aa1f1e4f884c113b9194622a8453238e5d6c8dc451588aa) (ReplayFast.packedGroup 6 0x3f8a4d0c0e31a29263672580f11cfd21de92190fc81cf039c64b42bf9d0e3672073c0e708ee541415f863f0da2136426a8e8103fa07ec1ae924d0f8f004c9fb42bf8d16039ca8284770da2208474081fd2aba08843e380dd2fda136c083975b10ee26348dc83bf057e26843f887ef1d7a2e2491d929b012e08440c9928500da3be408b817c90ef40bc7d890fb1d9621dc87947c7aaba088407386d10d161f1c68a83bf01f242a268ac821205e3ec49f690f68f8f392c68a87c7171210141df84df01b22682aaec4772a0a186432585bb01ce3a040fe93cf0c32192c2dd85bd0b1e557404e924caabb05bcaac8035282a5ec2921ce4b1c4e1e646f24e8181ce383e4108af48f8f20847258e271c1e3a0468a87c69d0b3ec46be8ecb21e600ac0c9941b2d05331607e80e31db926867258e851c4e3314b878de481cf039c64b43bd877e0ef2073c0e708ee541436292431342557431f948f18ee5be42298cc4aabb11dc30c85b52802192a662ce4b1c4e07247074cab998a33d411c8caa81cf325c07384770c061b1482981111219490e3018af4a0a7490caae90f520a636eaaaec0f701fa3652921ce4b20a634ea743d55d0f02490a626c6030c0202320ecc1d9189a40ba6bed0f308a643d2626c1d9189a35f26fbcdf71cfa13cc74355878c6e55fe99397810edd55e660a84a1185533b69938cec866f150419b556f9332267c3c589a2aabb284c3c3924297eb2fd42ee55338efe282aa42c5bb2e25345e01a8d16a4872834504877b1415268692190f490432684817948521ed039e0738821205d547e3c48a0aa52727543c389d8a1bf1e2c4c15083800632da500ca012a2d338e1408ce296b7175c142879a969f2d3c84141ed96b643dc86f81ed1b292cfe59f8fb11b2a079487b457f8afe4a4c6ca5513872a30fa500c5d129ee015c50054fda9ee545c00996ad192d53b668593f9038918ce13a8b888c6318c42c08632946728cc0209512a9c73ec49db90f2a9bf099476e5293a52643d2a67c40509c953362e5848d0875023e0478ec3809221f20f7cec303dd52be866831121e136f6387871f1b794c4638b872b2ec636f69b68c6a83b307640ea81d31b79039e41093111f6103860708de501ce34ea943c555250d2c56a578b14a5431504b9592a12ab9280602a8a00a97758ccb448baea95f52bc3c4878d162152be577878715e533962eb8ce495cb2b9455c877b15751e7e2cd83c925fa1e7aa55c4c513d94c86b868af499cf4c84673548b8a42585aa43d487236610346dc5487880e10246de4ec1897212f457d4ebd9bca3b0476f93ed1d7951e60ab9100962f0c6c1d14af5962e2bd43c5877f16253f1679f8fc505c63be279fc2e105f23cfaa24c11702a604c26a5c7010ab2022404885411109038607080f31a955116bc095f4a87f5f7ca43540d8a8a0d7a9f6c5c70b4e1794a1f94c8a7cf06f40df80132a3d4c86adf93210efe31625cfc5a703ca5474b1e4b1796222c5c3c28af297132e24a7e8b990f0a2e7a9f1c4e92bc54f7659695330eea146cae153db893a243c26f53d3a3960f34bef53b1831a2ae2961c2890ce9253612c8285205e521496146738ce62ce4a9b894ca75321ac3d84c7598ea308c612878718414d9e6048bdea64356fc62b5311839a3652961c0432ebd4a4e0758ecaa52319f413b828904f9495e009800d011d494e37787ce9fd71bb40b549a1934207240ea8fea93433e140ef905c9303164c2e9973286af26041ab89a1054a275a4c0c9812cda2bc2923d2b90219490eb01905aa27b164cb994fe994125f944eb4f55a27a3fa41768f54a4634fac39749a5934a268c3be899ea42b25ac4b4877d12c9483e1449450a397339c1e69486a37346e48d951c798621df461751b99db6530482c51af9cfa038c76d5175a152521c67384b927cd0a8602283bf21520a845c450619276252c4a4877f20c142aebd590aaa2df0efc85450aba71e0612854d72713b1418649d8920a0bf004c10f50219406491a58ec66d04ee199c33097bd264e4c2c2768b1c9d874084761825b1d81408612f9020a0a7040c07a8e7e8aff15fc6dd80f11a953fbe0fd85d72d953f8e7c28ebd1fd61e647f74ee386b24ea2770c18b18812c565788b0f0f162c524a6c923129a1e2c4a34cdf801e370a63bcc7719bd02be3f7929b015702ac00180ae9cab1c041af4dab9966325a6cec9d714221dfc5074d1da702534268bd3810111018e01180629a2b3a141338e269a270e74a994cef8a32146c676c5dd27b933a6bc0933699cf56fc60a4c77ac321e2c3c28c7699bf3094613877d184126364c6905f04ca3b825e9d79f192d0eb61d68bd299671cbc99b86fd0e824f8a635c08d012215147e14c4d83d6074c82e4bf58a321cb25c8d24b10a12e265c48b8696b72d6c6de81e722e92d6e0f581e91b552d3e854826104be3b8223bc47700092cfe59f8d6b03d63faa59fc1df03ba36f2410d20f03ba07246be45e78b6600cc1e788210bcd2636133826d1d8121dea6f92c3032521ce1df82be8f3f0f1c5fa43e9880a0fa22bfc10301d23b7223bc24504ae0112116c3bf25c1009e11680268477009ca0d81928173009ca0d94c8804f00ac9184005a9123fc487f8027238611dc8e08005089e21ca013cff1047602e401382212a89009e87f8005004e08ec05c879f20c2))) (q (ReplayFast.packedGroup 6 0x5e4073847703da57dc10c83bd0c921c1a1dec58903865414009924c843319a410b84770c7a512cac381ed83da19a410b817901ce11dc57a8ef90da2136c59f804b1c1d07b6334821708ee07b410c86d109b2541430c83bc843319a477c847683db19a410b944b02f211dc31f8af518ee2de49728ce70cee07b439a975b0a7a4f4c10c90f28cef11dc33482172896039c5bc92e519ce18fc63b817915ea174436295930216494ca4793d319d245c40ed8fe68cd3085c0bc80e70cd22e745a78c9727ba19dc19092728cef039ca7e8477290a36aa334c21701ce325c32bd70d0c930a04a82462d809615147a44219a366077c7f3421781ce05e410b9504816b02d464b4217850a33920bcc1790226039a0f7d579096a128c608417983de011410b817901ce11dc10c81f5044a1b4430c84d9077b521432541ef842e05e4859868b038e03740738477044218f431b863f043207d4042975b077a07bcabf863f18ee2de432b91ca83df39f47f391b303de43ca10cc17908ee042c3628200842f05e4316847683df00aca17417981ce044c0bc944b192e039c23b948503b2174465941d9a90a5e7a0bccc9701ce11dc0898178832b0a14a8241798bae184ca4294ad016a1a0c26684410216125c0fa939a816b175c33e80b4822707c408440e783de05e407381130cda19bc0ec95052f2211dc07381132a0a05e433786130432039c23b81130d6e208435d894d03b207bc0bc930d0cce19bc3458613044218f431f9593032a4c9cab78edf1bca21dc75e869920c2085c33441d9822611dc07386bb0d6e414c0ec81fd2a0a4ae40bc80e7022619bc0f7866d12f625fc23b86bb0d6e51fc34582210c7e535c0ca41ef81ce07bc3244217842e389a339cb7d2b9e2e0a324c11308ee039c316c6bb0219065687a8edd2376530482d41138c92039c23b8113254a184c2e585b5032a11a40bc86771afa1a0c339859b0c5a09f233bc94d085e03820cac1950c93044c4108b14832b039c23b8113254a184c96285cb02f20654341939508564c0a322c097104918b66be86fd0c26172c95294bd0d0615040bd937488d33fa494997e52a3d044e08980e703df4ae4a82411382f21bf423b80e70c26044c0f780452a8a19140a68c470b12527ca82862d0a3252549f841ef822625340bc86fd038e11dc0738613044219247f48c4713ee4b1433b8b9d03de3a1c74284690ee119de23b80e7022625343248fe9188e06540bc4649822604320cac5b51fc5044e0bc847701ce184c08981950c9219140a6944d290a36eca82835d09c61f1c33e92e28c93044c0ca847702f248042328467089e1bf40e380e70c2608843208649173a07bc76f87710cee138c34185412916260473d84f129c626343558fe913423af233bc6770ce51dc627687411cf61dc2324c17901ce3b6c1d08294832b11dc0bc920108ce039c2da85cb297a181c271867d0ce62e743a0945103dd044e23b80e70c26416408980450c9219140a684cd0b1252143419505214e0d643168289297649643558e8082275004084807701020214110905901ba071c0bc847701ce184c32184dd2eb6167ca42867d06b22e74a5d816f25a2044c76f81951f0a389c817802b0d5608b20cacedf032a068c830905d1c95418635582651d79417676590f31f62025c1e1803326de064a76fd0f720ba099476f505982f211dc07386130b6a172c96284cd0d063f8e94895049db719f413b92c298a3314462a8c6f094231f2742ce851c953a1e35794df20b539ee3b59450815f02bc1634e0f904e05ba4cac16b132e26544aa865b134536ee37e97929b730e8c0c04d9d82360b5268ad1bb1b76102c8d84c47988e1abc35490f6988f43d435591ba8767311c1d94cc58122468c2a08037086105e60bc8c96931b389c1318e7a929b26346628e8690ef3454725462da14e0894410887721fa36742d1894d1d9505e60bc847701ce36e4707862d0c7e31dc24890610c7a088435d86b70d16184c4108af5049a02745bc8edb00ee021403692652eb6339c2778fe327a614f4ba34fe39cfa41647f393ed23653b6e0238c771712418423b9651294a16746f2869919d245bc15497c322e9383e0bc80e7298a54126dcc0e702f235f6145950499d335f472547999b7246cc20691b08c5b1adc0ec81fd15e905e623b80e70d760d5435b868b104233a40fd81fd06ba05e45c481ef0f32088431e863f16f23af4707810d0c59383e63b8b8908ee039c35d86b70c261a242ce8de5287e1a6433483cd19ce15041fb94748cd343cc13290588c5b11dc31f866929aa164c70784e90ade18b2707c9810a8258940b7479988ee039c35d810d08ee039c0bc8b8903de1e6422786b7008a429c309821b19d207ec1ae81fd0d160a843e3902f1f6210142a0921f0bce1a2487983d5130105e6674847701ce1adc35d835503fa208434582590cd654141448e0f044218fc1088b792b263af463b8de50d3242aca1f8ce727a655248798e7d20b246cc8d781789c1f039ca8282892aa611da3ccc47701ce1aec35b88210d16184c63b864b0b7a16ec43d8ce72ab24f4c87990590f3246ca43bc82110ee429a6f2c53d0dde1cb23cccedb0f3246da1aac3c707920d524c6c98d1bc933a607384770d6e383a073cce901cd3be6362810c9d0f3b2c07290f49d0352bc8174d9d8472) (q (ReplayFast.packedGroup 6 0x12bc54c4fdf8c02584a73dc77d176924ce31e893295cb14044ae49e18ace278244ac68b15c91f760e793ec88130a2473d40678812019a111c2230fb91f862fa9230844f089c44a47838f061f82777c5211ddd3f5eae0928c9f630d74bc543f189420fc2628c3b318a13e1606e94aa9e7f0a2ca6642f385e63cfa688c2411a21379637d8de492fb0d6c4be4f498df6494a763c3911d8d3be62f697a485a70db4169423581ee08d23f0c3890fc11ace3c686b2826f13bc09b4eef8a2e585a76fc6ff269d258e37f896282cb0d740b2481584c2205276ec19f24213b6e06c8277278d3b2e2518aa88d631e1c358403f807e43fa75ec779007d3aa625a89cc979b4b045e64e8787064e124f4c18d13d13a1675490152ffa3962740d6e72f1a5e2273ec2930d99393625897c89a73136cb6342b18562282216ec17d05ba060268acd15031634e268acd15150d389e4d180d913f9383e0c489a89bbf0e141c38a449b5715146e44d999e6a442427991229b2f14bca794d9389d214f41cc4c6d8f2651fc6364ce58a7a1cb2501ca0319ca09da6bec57126624b5a6acc39f1b45353e0a793190ae534f6b718a3c9a7306244ec4d2f830e2ae268ac18d12d133d655c8187141533ae26184bd181d33a69828a3899cb19f46894c4782423cba5a7ce59169e44921f8c3cd0ace0fc2450cb2511421cba5e9c2ad17010abe3bd82ae966f15ac59b48378ad620dc22c4b7d9a9e351a5a7c45722192cfe3a88831a6d206721f8c3f110612cde1e685310dda501427a4b1d8dce48aa516c701140f04f41ad833a94070e7433a49f79dde038c89549a59d1a474407e9102835b15a40d6490d921a05f24d0c2112ae92636a86829a921b05c409f977a802f243400b974a921b5d2c3e3800b008e5ec21a4c2b506920f0243bc35d25e520a601a9408904b5a1c543482195121ee61a38bb48f3329a49ac8a588ee336c48ce8e7321423f7c92890508cef4e3c0bf46698cd23f5c503466981fe03b407c8d2e8caf0a0414181808c93018441446458c8a03e407f8d3c8c8b39340798d9688f311e407c80ff1a7118b65f08d8d176517666c68bac8b5729a41c98a588aff57c460044799b2603cc72444779bfa0bb473043db85da45421d6ca2f2ad228b21aac6ed28510b760a283a2857f35bc6ac82ed10050abe31393fa8433086445142a1a4464fa210cc89327f5085e063810883eb0f6c9cb41c3922a366407d8d34835b15ac49a419581e203f4697417981ee377a073c4bb139d001601f800481c312f44bb40a7816e31da04bd4871a2900fe23b8097007e48cca82409781ce00fc1419504807f039c04b803f01c208742ec85db0bae012ca7b94f902f2342c04882310a825414b56873515ea029c05a40e1aa0a11dc0738179007e025c0ca80e12896012c0f881f529da18640d781ac81c311dc073809703ea00fc0f8861302f203820cac47701ce05e401f8097032a07c40fa804b29da325c5ce933724422d3c30a81ad8f8e087a0cac1f103ea184c070cfef1a165d343e3821f2a09025e070809701ce11dc0bc803f035a0654ab78b4f288a49ca0cac0e1121a26945a78619167e417ca7b409781ce00fc0d69503012e15d40ca41ad835a512c070803f02f2039c23b81c3266e156c30a874119ee11a4ab786d1169e31b410f863d0c7e564c009800d168e176caec93db09be0fb46dd84ff2bd9070e0d680e1007e05e423b89a5169e569c07082bf0c0608848b78ecb1b2a392c87b86451f6106b6070803f02f2039c2348195035a01148108224835b03840bc8469032a1bf423b86bb06aa1adc07385d70c7a18fcac987071bca541410082dd06b2590c66887230016015cab98b1c832b11dc35d83550d6e039c2eb8613007e05e49508ce7032a0a846ca97fb21ed065667384770c7e2de4ac98c771bca4f4cb038798816b0c9c2d540a799d633d201fc03f01ce029c05a8195035a012c6858545038616243f5933b2d6218b20d6c0e702f2029c05a804b035906bea42931525c906560738c97032a195a0d6c089006a05ba05ac0b5014e00fc0738b3f2a0a0a0499040b5832a039a053c47701ce05e401f80a7016a0654a2581f1036207643979485035e541430c859d262a1bbc9e592e519ce50fc3e393a7035a0f3463b863f249906b687991af22dd02d607380a703e211dc0d880b52896076464b40b5a90a02d205bd3d319cd029e0738179016e06b407082172e1a029a10bc64901cd02de04b80e7035a05e423b86bb0cde0a3c2bf80a7a15245bc5ea90f1071a5efa04bc17901c211a201fc477042e1adca2582190b6a039c2e881790c0200fc048950706b63174a8286190502167436e897c807f05e410b84770d8a15fc35b944b0cb242a410c890d0b6a09641d68045055e3b2c87d8d9521ea392c04b8479007e008c05b95050f72186494d864b089e029a1d6c477042e1b142bf80e70d6e512c32c81792152180467382190ba218fcac98b7909da19a4a828281075a1c84395831d064e1b94495855b2bfd0eb692983ad2c0e5fca334cce72a16002c59b916f2fe50ef60bb8a08842f11dc07385d10b6a085ca258bd28433180c10c944b01ce07d423b85b50ba205e4bcf80e1057d08660738477042f16d405ac613016907b60f78c2082f305e4073821703da0864a828a0327cd085e33482172896) (ReplayFast.packedGroup 6 0x22bc1e295591292190c3138b4f0e3a43a21a4c8d7078a59f44a083cd188d086eab283ad1b0203061a483ad0f3e006c17988af078a16642cd858f0c861e5464b874511e6550c37980c1078a09dc1d6879f0b3616643a288f32a8622bc64b83c92ad60dac45983ab0196086c496894b12822cdc4a4421b8316232c46e82af11b5032e1d682f3116d03065a78b3d1269006e00d83ad115e0bccb2e401b84ae0eb413b80110792166400e83c70036030410d80cb093a0a249c248b791a224da459c8af124623644a348af875a0f1c13b963728fa360241dc53528dd0eb641d83ad119a22bc0c688d690770eb441d88c1116d20ee0c3883a89d7506c01343ad878a52342a2953d09d60f1c09c9565069205fc29588b107060eb437a88c3118a24044a088b31241231649d818d123e24942b4852f1476270c26184bd12462464485891a9187249c0c6894a916714244a44877805a089a1dac3b51d7909161228044905b3eb47df82f11de51db61db8ebc875b05ac46288c31166142445b43498022007476d886e84ab2f6c5eb83cd17b108ae12a80c1845601161a4876d11ce14bc2b08045075a03040c6899310ee368c1cf898706862624165836d11de0e0437687bf0ffd1db60228b1f10ed01169c5834911de159402288e70dda03040c588ed105a1db49bc8a2f11c2047c9c48a37070228c40b994170aa6128c67448e186860d240c582d314611db606088ef11ce1bb441685430692062c47681390eda327a416c8e711de0d24060818b008a20b451a88e510de5cb406488e1164d20b647388ef0dda0d24060818b008a2354478882d146d23c602288ef11ce1bb41a488d5105a0d24022886f0192238459448ed875a0d2402288f114865cb464f8b5111aa2d221d6c3ad11d923865a0941690ef03041a4818b031a254a1d6c0c10eaa0d240c5818d075a23845188989261e4dac43843ad81820e2439f8349031a062c022887712a623bc28493e9145e0eb444881452582563ca5c8a3890ef030443b80c106da1cfc1a4818d0a5e1d5402288ef2c5e047c438930f130d28f629785611a990a861509358932350d476d8180931f4e740b94349869228f40228b2b11de4494476c381259e239a2f0c2cb068e4ca4405883913220c4c1b2850f04e6120c2a685e086930d244c788ed2e5a327c9b5886f0272525c5a68b45016203244738b552e7a104246fc0cb021121de28488ee8903416c6c243498692037424096e3147a4c9458d945b1b464de459080c1165601141b6834305960f0440b932910160c4c1b281a104e6237c1ae88770ece43aa43bc045070243fa240c0c116560e14590937906932d7c595804509022c849ac88ab103a03041c480dd11da5b8c51e886f0272368c1d180cd01a64a8c1b6834910ee237a240cb5f01822cac5a9836d10e2048c09483890e7e23b40229569241a2c6c5aa94b9114e22ac41e881d09025bfcb4c8b4496a7037469e4b4386f6348251dc5652b19239e5ac88e72e0628ea473c0c10eb221bc05888e7008a327cb9680c9168624d48d7930916a53b5e76b905e8853106c214852a972b1e5464b8faa8e172e540b540b580ae02d234fc70b0b26571c19d4695a23e44a48fe86ad23e91a3e34a910f22321a3c88d4695a02a1a7c34a9120a02b4054888505fa3d21a6c35391f89daf1a5c35691f09bc7378c07180f11ce1378e76b80fd1bc507b682f81eca54b1644b22844ca5273b2c3d78fe2a5230f84bea484d8e0204f4ba2884d18b94a2e29b9498a1e32ae464a8bcf1b1a301218cc31902e93e1655d8c0717a2196c6454ef5833a24d273aca752d9e2ac228ad5c303ad032e06597d085eb09dc2688e7485e70f149818276848f091c28a89e32f9e282216fcf3d05e60bd416f8ef498f71bfc63d405da1e20172123c2471f0a315425c8c6ea4e7321c8928c02a4b34f7c32982ad2f05494e39e96cea49b1efca035243855a194c35842af855e5f4c45e4ecf82d64fa44e249c3898e270a6f5c16b023e59fa5bed4b510aa17ac9e840e99d9e2df407480f51bd548c60d08627206d35363138d4d28e1489604c8938a42307ec4b196ca917f164c2fa86ff117d4746945821ea3970b5cae586e10e61470e17592d905ed46ee2fa9680991b323439a51b9878e0f14218482f80de20ba5e6cbcd112146de261949aa30b13548c251b38a82210a6eac6ff0a8259e20f0d013234207846ea4895912a2ada8d8d5ab2ced46be2b18561126924ce2c58932a2eb03640c04d4f8aca14dc6a751718312271a8a1c2cb06ea450a8b7d7811591449639e83751801448e75e91c29eb73af48a192d91eb5444e08f92b0a2133af48a150fdab560b5a87bc375301543c6878899f05722e5a6c2cd8521ee5b94c0050fb837e545cae185890dfe585a6e2d1031b8a03d47464d85a1ee35dc0e48d84a1ef3684b728fc0a1e7119412b44f98a6613e2878c2a5054e28223cfc27701961e7a859c2a52f7142ae0ab81108f3f163c3cf50a792c6070220ac05f0829270e32992d282cb270c0b293cea0c35ceca9397aea0bf5954b2d4fe79fce01d2073c4c701cd41762588c2ca0b71c9c3ad50598e264db2810d2252821405634691129fd354040be4fe782724c8c0be82d70192164c370813690871bfc4214fe39fc612bcbca4fe3955213045464ecb9fc612ec7654fe3953e)))) (q (q (ReplayFast.packedGroup 6 0x32443148ecc856330ec1b7838106923af41598c3b09e624c415890fe87032d2455b42b39876300c1b78b97070e08841598381169a3af41e083431206300c61d822105662e5c1bc8c9107021cf475e8b4d07825bfc1a08351161e2adc9ff887124ea315408f8845190d2d3661d837904420e0475e8c0319221cf440c889306fa50046374b49830e28225a2cc3b19262d0c481850919212d0e601873f187655a45cb8b4311f20d6c62e8871246e23325a1cda3070604e4ac78947124231f46378a6318a913ce2a2813916822d0c97987150f2a4c942794b43811a30ec4378779023e04a4091812b11e62c9c61a89d7185a12c4a5a88550bd64f446204b41a6f21e52046c7950dfa15149bc8da3027221bc99289030ece1d942798129024623cc96c808d2e824efc1ab8ad11952327467880f30596271a568c52b2d4a4b7c060816d044b0934112408d8a8a13cc094886f02462c9c96c88f30256240c1a1813902ae011c47780c1013e02345b084e32d1a4c4c0bb91311a124624165925f17f20dec8b9408d9fd20d5c04690eb19e640b4840905904e6075c56844f390de04e46e4817102c21c741ae85510ae214ac2798b3d92422c82279c35709e61394123850fa22a3cc41828fb689e70fdc20f96d502ee445479882d505e2434a124c73b06f65a7a059c4a70166143cbb4424193121cca11fc241049208f411f8e931d4e13cc70042499b32092447b4895912a3e5c7d482e51f312ce69388b9084833cac6fb82411eae46d427991c4858b0b1470b433d8c3e16720a0c70102820cf2595c73b0e7e3012008c0112e51035e00880d696530044b244b27802251b2590c0111fcd02fe00880be83eb00440fa41d98022076258fc01119d906be00881ae963700446774a4380225d1a51cc0112f6128de008979e946b00446064a3380225fc203ac01100e928c6008920c824b00440924a2f80222de24fbc01129b126c600896428c6b004431a49938022307a4c4c0112629261e00893c892a70044b5d470780221c1a33ac0110ce9252e008959280db004403645878022161a13ec01104f915e60088578929300445d8494780225cb24a0c011271d24ee0089720926f0044920492d80225cfa493c011267d19660088658924b00444d8492380225ad2490c011193d247e00896f08bdf00442f7491b8022593248cc0112cf517c600885f0921700446914141802205023a5c0110e9524260088cf6920f0044a3540c38022030a480c011263d23ce008936a91e3004459c48ef80224a8a409c0111025218e008886291db004499348e780224c2a45dc0111b111676008859c803f004400f41e38bd649320f0c1e11176078c0f28db691774d147f24257917606fa087c01111ce470c29485230a3a36741c0850311921cc4125811f02da1f043bc825721da498439985b5258a33dc2ce85f30ba2529c47584791dba23b43b2925f25121184a308111021e05ac4b99253130523b647590ed052e3f641d582631595239e294851d11ce1e5439848e78022147429491c30e66148c6ce85030f8205b49308cf70272239212bc0110c2614a428e87630e6616d42e5859d1b3a1b92122c25704892396b8f8345069e0d4c52c48e18b26571a46ed63b182a30ac2558c3a91b70b3c19d48d98b765a4a28ac1c70a29235ead691a11fca429473c91a72332077c468c0fd2a1d233eb298f5113a923367e090ef05c24372465c1db03ce3582464cc970f2a326a462c8c3198634341778cfc9187230c6608ccc91870b8417d8d029183403417d91f680cf0bec8f38ead1bb247dc86485b30132019a45bcfc121de0bec89548b38a8a1cca458c8b11cee0bbc72d48b185c20bec7334677802219da457d08f1f320bb478e4895912a428c1709098912b0bec177908e90c31de4a424025804a0734519485980221facac94225808a0e041124801965e2a723ded66911291eee2ae87db0a425394b58479f9f96402c1728fdc877b397473682e11c2105de3cf8177077a129c2588c6e877b0ef43cfd5710f3e12bc25989ee8f3f55c44f586b3898e317a0bbcc7d02ee12f463046b1a6463b6a219c0350865166e9d7846e8b330044b9c45958dfa1c041d1458f802248bc9758d22829f042402c814f0f7a4ca440588611d8d13463ee904a88d71bb446a43c984a201121e3c53f02d50e3e155838f26ca20021e2c34316850eb63738b62869308841c042f596ba520c78242df85be3f12179c011038a004c02897b084ef04ec386871d02cf3f0c0b3421b8b12519a065c55508d5030600893f2803b1eec358401b93ee3ab2008c3ad05e622bc13b83c5002216642cd801d0b2a163c06089231242246ca9b801b119a54f4a4682d92be6247c48c952f1eee235418282f11f91006e45780c11246006c1d682f3123624841b58537121222f449240c1843622cc10d80c11162006c1a480cb0316241c2ca859b0b1e1664a9b82f52506217c40e82ab06d60eb413b958f019206040a283832e2e232217ac5950b36163c2cc9537075a09dc1e482f528e214dc98288ce85eb216444182f50316233a17ac3ad04ee150426882f52372193c2ef86b28693030445882ab0b2a166c2c785992a6e086c1d682f304ee24dc46b8351078e59f44a08349024224b479d8f290a82134439391b8878f0eb417989370b2a166c2c785992a6e) (q (ReplayFast.packedGroup 6 0x1984a4b8ce10321300e2b487d497db10fc9fa862520c12ec608e801e95631bf43c997a12f7a28dc38384430a7a13a49a5812f150a2ac49d691b309bd2a1609784e9121628e40298a428b1f4d2c097853d0ade00442c7817b06922ec454297e307912ec69a58011245e242c2c7852702f62ec41a493790a7a1bf42b784e9049649a42048a9f042a042408691372aa21d042cc84ff2eae137448d8085037a2c7a5d8c56f09d22b5caba9773241d2e46294817d171b3b6c5544abf921a0422495c92b0d3e100a55ed56d02d52ac60a2894102f60e8c05197bd0ab654b2554c5290b2a05fa1f1c12f07c508663be821926b12a7e3b2980c952703cc70a40dfa52e379c06f8e508d0302f4b3043fd8316259a110c6850d0222d45f6962907fa08844fb4a85acc228e203ac54500e91a3e3478ed70d42417a529c98927c5262e30186cc928f17742ce45f186d630846198c3d187e2cdc60a44d9817a42c2221c349002215bc0b8858f02f648bc485931d07d6525c28e8529028a136422180a3226e136c1088db9049604243b2876b1f3617c4365444389b6242c2b7855b29aa112c22181091f360f2435d86c70d8a57441d1829903e21cd2221c44304511366008856f02e2163c0bd810c8887350429c43eba45e13642b8938907d6242c222961c87d74e244a384d9263a5054b158111018e00d40618131128213bc529846f1316528422186cd0da61d9c34485890ba610a41f54a75985e1bb46144a53869218f24b3ca85024a2e44315ca75150a011409296b70ae22a7c2b78ab10aa62af4376941711aa2e5c7659357152501160928a53157a29d439e862b12ce04940228a852d6e48bca0093890496047c73a80110b1e242c51fc17b2cc1259e0928045150a5adc55e817114ea047c39e8e7508af14f4bf14045950a115c5c8862b150a5adc55e8aa9157e48bc5ab93792712047c53a873d1cea1bf429e858f121601142229757226e13fc3a087430b31115e3158a852d6e2af45548abf153e2e344b38b5726f2240c0b88a75023e1cf496c8e750596004429e858f0dfa05ec02291671cd2554422a845722b2453c7eb81088c570d245548abf18060e845428a3f1762500447a862b21f1300e5428bb115522afc9bc9401120629d447a862b070a46aa5fcc18d02492ec655e837b15092aa63de8a7494a72e4454247bd950a04943c287bd02fa04cc0a289030df24d64452880724251ef63de8a9f024a2a143c283890e7e2ec455486eb14a6031c5c84bb1824a2a140648b90972f51dc0648eca909b13bcb6a848b14851ef6092884d12061ef454287850e7e0db49c4811f2cfe2af2426ca850f0a1d5418686f926b22294403884c972306344b3484da42606340998ac312cd1ef609287bd156213cc61a818d109a05aa3dec7bd025621c23dec755157a1ef439d8b8d12ce1c040a2958f2e9205fc0be93e31552294c2c7838301620fbc94987a0971b06345424b798a8a22cc447932c96bf4b6491b8c5c96bb368c43783a316b3033406988ef02e109462798c5c808b0944022422184424a7a42cc859008926864d0804486330c640224933926601125aad42500892d4e879804496a308846364b4d971a0112517ca2f008927de4fb8044925f24bc0224b4984423a0a562c22115892d1611093e09297252c02244cb899601125a1d6d100892c3e110961a95cf45e4022414d8442053251fc221147d2adeaef80449413576c022464bac1e0112320c221298918fe11092388c7318e4022424b84960112109c213008908461088044842b085402246378c6e011231ec63f008914e6110864a8703190402243338c7a0112126c24d00890ace0a2960a85632b9c1998044829f3af48bd4125824a324c61d814f16ae4c941c0414f8562049464986fd172e053c6488c3b180605f45048ab724e614f49f18053056618a447c42b382fa02c4648873d0a72240c1598c3b0686053c1bd83c118ce205c40c85490bc2224c63e92ef16661b9c485923e941330ec0a7853912060ac460182cb024a324c37e83430a8a023459e967511f254845a297d920790ac60928c930dfa282461d814f1922049464982b1008a04e455b9273169209462b785270a46147400893770eca290c89b9269088a5f8c1284a098a72240c60182cb1b3a0acc61d8343029e0ac48a4913902722adc1af817b1daa061c504810903e207dc86e904b2982458229cc12526f2324a0a7c12519264de461d8b4d156e0d445a18a0919220dec60181251926240c09a82b30cb60b2c6438b5700224d2c5cb811f0b1e4b640bd8b0f029e042429c808518a92c3e6488b431412300c5a68ab71206196c643934b25b204946498b570a7a1de4587835f21f65f64b624b4d968628243bc8545109a2cf64798b3c968730ec601812519261bf43bc80dd16862adc2a293251b4604e447c839f12060d0c1658b4521f65f64669902b0a56572c16a96d30e5a003c2108c6a968b0d74b9a90ca9687061c61d42b398760e14601412585662adc6d182b3156e1d543ca8c97168a2d0c4378c87074604949a5484d827a5d441ad8871265e2132159cc030eaa325c6488d8d24e6240c0a282b30c53163c9a542b3969230ea158c2b32ad20ac4601436f871a50ca158c34912060acc1108c3b06de3af41588b5719265004967935918de321c45185671126) (ReplayFast.packedGroup 6 0xf440e3940f011219a2226c56b0ade18941b58a15079611640be88350a522264372874f12961de499d43f58cde5ea21ecc625184231c45fb873d07b215bc29d97e307c6110c43789ef030e2a721f1c56f0a765f8c274926101b2034c066844d126d0f661b58935035a1bb43a8889b10923bd454e93252ad231cc2848bc28433092c24f83d907ea174c10c863b0f5e0f8c6388bf70e7a126462f8177095a18dc625856d1002034c066844d126e24d446993e9153a22449929569258231cc1b38bc2926f13a49fe8937226e250436d91b31295200614d97a910de0e6c6398a9d1b1a2f0a24cc49f26a20364437818710010f8e3d7863b0ba60f6424f863d024a1314259849918fe313c3c4857107c61b7c69e47af843218ec1fa83d9093e27bc505863d024a11a424c89c5093e27e425589e307c63b3c6c0889107060e84960893d17f90f8e29d83e307aa1ebc9898127119f3b6c51c463b8ba6063431d82190ba60fd41ec849f0c4a0dac26088cf02ee15b45f989bf0e7a597c44892c10316257c992956913ea0d9c4d648cf8c76174c1fa88cf095e15c40c586df12c1233e31e85d30ae2062c4b386df96b221ba260c6df0c7a13044f284af13bd130626084a913f51b7e4f584a913b918ee1ec849f01b25aa424d421987b2127c31d93510dbe128c25e85d307ea127c312836b13fa30b40c58961264a55a45fd8219135d1b7e31d844f0ba60fd41ec849f0c4a0dac36f8a0b26a215ac0bb89c50ada1cf43a78891258224745fe83672ad226ca36fc4bf024a247425f8125094e174c312836b0dbe31fc640856b2de6224496083672ad22f1a36fc89f0c77174c1fa83d9093e092c31d86df0972129c627945301b22fac6738c59053621bc1cd8a911b1a2eea36fc3f50ba618ec1ec849f0496282c4f184a113f227143b080d917fa0a6c437877f073660544b2463b897a128c25a89df01b221bc0c5895c8ba70fd42e9863b0cf7548c25e8ea88c77174c1ec83f501ce18ec4ea84a7113e30aa31dc0e7097a128c44f89d08ba70f641fa80e70c7a30844e78ceb0962227c60e40e78ba6039c46745d38ba6275425f81248ba712f425d89d681cf174c31d964b01ce308a31dcd2320ba275a2e9c1251842592c691456d8ef24aca1fac49f07e912de3bc8c770cb21b421ecc5d30ada12dc33d849f0c7611044fb857108da0f640b88571088200e49e6812701ae2684ae6849687b313b42b8921f07b2035c99886df02e2045cb98463b8ce2127c31d8c232b46039a31dc49f28860364437818b28ed15b625b856d0ba619c43ca849f192e18eca2180d913de03ecaad463b893e174c22080d92d5512de2e986710ada127c31d8125097e12dc22786710f2a193ca568a1110f6305231dc5d30ce215b4327849f0c4a0dac25d84bd192e18ec1fa8a0e8c77302cb2f88912582568c4c645d38ada193c24f86250ba618ec4d28c63097a128c1fa89d098c7269424f8c1d09620fd44e749a5893e269425184b118ee2fcc63183f513e9318e1b5873b2cbe2244960875d07120fd44df4bf387ea27ca4d2c36b134a31dc6318c6517e6159464149a5893e0dac25e8563134a1e2c5fd8c2d19071cec6414c2d87ea27025fdc3f513fd26961fa89fc8c7715b42e9863b0c9e18941b581250d6e1ae44d28c2d185631fc5fd8c810ad656bc3bf8c8387125d0cb7949a5893e0dac63b8c7317ee30841fa8b2b071227bc3ae89a511565c541cd881d2ab621bc12980fd078130b62b6864f093e129c50883f513a928463128bfd165628441fa8a0a97fb0fd45064a1186d61dfc9fd889125821d741c18389270a271231dc6130d1656e433f45d38ada18f464b864f093e18941b585d3024a284431d8293021928466418c0b0aca1d3c44892c1131a12c46168bfd2dda32124c6c9d7138e5bb450845d38ada184c31e867f0f2a092c4c682930baa174cb308d0926e244f24c6c56d0c2618f433f8c970496263431d80cd19fa368ca1d8d230baa174c684818b1b013426274853d07c6290a67ec6130c7a19fc2ea85cb0ba61e5424f8541284e44f231dc63d049615b430980c7131915b633e866f19fa1d9c3b18d0925fa52b431d856d16ae1de46c084c7095e05ac4e089fd224a368c4b04d819b4634f4259816b1ac325945058d4da24a271269ecc7f17f631e48928aa69a47348c61584b313a9348e26384af13a115b6276853d0ada348a31dc4ed16ae15c431d853d1a471bbc9448a148c77049464187790c7634846d189668a031bbc2804d21824a44948b84c83990612c45074d0d86d615949d9463b8c7605aa684c38116ae05da681d591095e307267ec66f0cfa28cc1c085bb0b6a36ec6284cf7822225ba351d0370d4640ca679cfa31e420bb484b4cef94f625740c68a9099db3e4477882f11f0133a67d580a71f3d338684980a7213533360c6896b0a12255a661c759150133061b5818b031205ac854980313b5327e8d48c32992735446b34c91a1360bbc8644c879d5e3aec1768ed0956f505455b4c7d85560adcaf28a5098df242c2824c6d921605c2630c6c30f291126198844924bd31561b595b6988f0f1c4ac4c3b86860dacb8d4c1fa0fa3e4c177904a981b434c7db82ef222922fe2df968d2d6210a237bc589117d06463c981908413525cb3b4191ad421bf42a286f7041204f41ad8d0b18ba))) (q (ReplayFast.packedGroup 6 0x3e847db91d720111ac630b82ef1cc245443ee90428c2f3a748f687dd20dd174e3c1915705da3da222cd56904320964125899102fe0a5c0ae80210a3a1ccc1af81f1038e026c2e984590b4e16c48f645d39f423edc7e5900915260d8c1d587e288bb55a41258219087a036406382590742247437e9307283e05fc48084e12b1200842cf85bd0b6a1474293810f02ba10c41af81c708b23e847db8fcb1ffa0d8c1d5825488b348143e887cd0f661fbc22c82ef1d3a445485d8099250111668698e6101f20eac15e43f1a2623f74177919687b3565c64d83afab6a497a09bc219087a0ebc1ec8333146618dc06c80cd289e031c09b8625145e0fc429685410a7a151426f960723be34546608c6914d90fc606680d32ad20fc440088ef2b2d0fc6ab48a33019a034c06c80c707e204e46d186df11de05842a8856f0a564ce4b3b87210b262d94b8a43f186be180c39695b5226e34546608cc3199a505c53443d9819a036406395ab09c240348ac82ef05c20bb48fb91991ed61c8c3888a852ced0ebe1d78c9707425df497a43af887a034c06c81370432092c3128333146631dcab48a2f075e2bd41f8845902f6117436286010bda1f7c20183d92c0e02dc3958d1b0a55117606c80c704fe075c3ad84df06be01f40ab86b088b355a40bf8da3052e14741af86b70e690fc6ab480d3051a542c0bf8da3120214741af8c8c875f28cc63b856301b2031c1b5860327963bbc1d7828d052205fc48086d10a3a53fc6468c8f09be1b9c0f894370796185c423926d106a225c22c854b0ea234521d7c60318ee033406c80c703fa126c36897150c9e05fc4c889010a3a01fc01b8c8f0e5a56fc05b86e708ba0fc48e69105075e03e44e8449b83fa137cbd585410933107c521443d826e08641258625272621bc0be81810a3a149c29483a10e060ccc21e835f0c06126439686e7093631dc2e9829903fa193c33286bb0ce21bbc0868c8f0d3251d4adf80b708ba0fc48828d15198203e44b045d386be07c40848669242a062c854449b86be180c10c824b09361aec14c81f103620424334894b0dde34540b58cc1282e256224dc68b0da20a3c2e94499a72621bc21e824b02fa06041d0870306be180c0a185270a3a04dc10c862506d61de436386b90e3a043424d829903e206c433484391296238c39c855b2aee028c08f890b02d659fc4fe89f32c8e279a21ec24b272621bc0be818107421c0c29485270a3a04dc10c862506d610f43bc86c70d860434a5887331a2a05b439b86e70a8e10c444d849912da526c945895c887b05f4294851d0e62092c9c9886f02fa06041d087030666147410c843d02da15bca5886c5191910f6125939310de05f40c083a10e0618dcada85290a3a04dc10c862502e21eec08f843d113e31dc42c92e50dde56fc9fa8c8e913f092c9c9886f02fa06041d087030a52147410c88018e6a1b1430188e523311c0e2918c970f2a1c0c46495970b7605b49314703ab5614a4291851d06be527c93194ad0ade0a64b3b94fe8c7740347b582ed22b1174e8f78e9f201a1f7483844ad8da21cac99c430ba01a47dc1828f6a840b0c147a3415da39e3fcc1779144826f08144988205061612b410c8da30272581c1cd886f0dbe02c406c80d3051a15440b684df026e0474a588edb0076016403d815d089a09fc38b9413166111365818afb16161044583413785ae0b542c986e10a8a04da102c4ad0c4a1134063820507420e6c2e94205895a113406382052ad218942e982d70e825174ad587030d721dda102c63b061612b422680c701b2137cb0382190c4a55a40bf85d30a3a0814493812510020f4415d8fb7106f0bbc86943d187a230f2400cfeb141508168ee91cf222a0eac10247afa01a401c3558fb68f070bbc1828f428c7712b422680c70c4a59dcad5891d2ad2174a226c4ad061618949c9863b16ae04240be844d00b204cc61e8c5718e2322455c8253218918ee25686252dde174e1fa844d1a5e30f2226c1ad089912b61ec93710ade1b7c18583d912020e6c1d097e308860fd424cc0170cd10fd64ea8a0b138a25944d98a0d0efe36321ecc56f01a60334636430b87b2086418581252b561264b3b83f50ad6174c2a084ac8ba7368c437932512621b7c06c82930f2a325c0b684e11ef25fdc8fb44ad87ea55a424c8625089a2d5c1d0876109c21bf4a0f95f90a4e05fa24cc56f0a765f8a1facc05187a56ac092836b2ad22f3c16b82cb070a0fd41d08c97192a43c43c18fb116210fd69c290cf0576282a185c3d906160fd46448567123a55a46028c3d179e0d0c24c8ab921e204843bc82d3145e150430097e68933227c10c8da310de24c409c8543051a034c06688ef02e205844a78551189a021c51791b314862c445b2827e87eb227c10c824b0c4a15ac1fa80d3019a55a448e844d1b4604e42a188ef051a05c40b0894f145e18047d885512366290c5b2827f15de2c4c585850915b50fd643783f5272611361b58f8507a21dfcb79889125820d9c1f1cba514c244945e443d197ba2a0c5d7865b18650c2e1ec821904964ff41f1886f1472004c00c80a3130e0b5421e855b07ea0f4461e8a83175e0d1c18543d184960fd443784430432094c67a830bab5e15ac43793fd0a76110c27884050c4a0dac22686e7106e1d441e588970f8a1ff408f830b0612) (q (ReplayFast.packedGroup 6 0x2b41a690190f621eb4202882307a61bb408993d5091a3e4c34184e304b6172c08381fd15a5044e70f824b1f5604dc75f825f01c6161456989a302263e4a00dc63907022624232844f026e092c00d91e311b259dc39186db04323eac70f9005013219349258cb7203222d4bac848d2c2a3afca5185851f250866125844f08ca006c36d91e308c208648a782ed24be3d9210cc461089e092c0c980330fa21ecc146821921360bb492f8f24851b118473482ed24be380a10cc09924d5006e8f390c920363ab40c9809900664f043e587d1080a492c3d98cb70152480c06e93ef003506c66b6910d216e47941138e98826f04dc14b821908ca2fdc0d88157006a0a34098829127b2118431c83812ee228cc1d742918e3a5dc2146cbf7052e06c49ec8157026e08642308467070218f41258015022e0a343ca8729107e0a4420f925f27221d94083829a851b2fdc093829703624f640ab8295026e086431c8381051a23b4148876f1a261d04473835f2cee07c45fa428d822e00d4ab48ac302fa4e844c48336836306c409b821908ce1b7a0d8d56917ee0a5410c8297026e18f41af92d903fa06c44fb82bd0f821e54a7f817d051a05fa15ec4ed0db622b214cd56906bd0a4623092fd0cf2239c276925e851f07f4147829103010a5609b821908c2119414b8bf7023e18e41c0863d04960dac39382bd192e2624390872b2ee20e7414c913d297a19fc5ac84cd0912132414a852b0c12054c19181f701d2497c0b583f50e7259fc68a4299826e0a5c10c863d070218e44c4839d04960a64217860703ee085c06c84e2885f086414b8bf70496280ca848157085e3e6a501c137052e086431e8727070218e45fb82bd192e26241ce8465089e096412584eb172a3f0470f901910ee4012275cd8509d6375c6d08d8f1a8e00ac11344ebaa3613ac1068e991d5638cc0c98b390f9513ae85b90c720525d840c9420d8132009c3d887ad2476492c902858104190e761c0863d0ba207cc4fb86092a9e13b420e42bd94064b6447687210e565f843e08599165a28dc0a9941284330a5c5fb81370c720e0431e8219057a0e7439384eb14061c84bf087c1165a27dc484872b255a504a275c721113d0e7609b863d089e0864125839d192e1e548068e9f217a445c27591ee873b04dc1c08a33026e0e0431c88ed17ee15c415e82970e3a5f841ce855b0eca11b401c8990873b0e843bb42bd97f62fda14bcbf7026e113c10c825904960a5c1ce8bfb057a318e7ee90e51ce2427c2759190857b312c70a8fb7200e03e41dc81e9015649dc15e4c4b85c2434c730909522a213ae275954c985b325c3ca88c1201a466491b82e122b10e7609b863d17ee18e4230839d192e1e546168bfb193530b63ca91e3246e0f621cec13708c20a5c2b88381073a30b48f188ad0e821d944809676985b04dc1c0863917ee15c414b8461073a23b45fd88c50e6622b45fec51d0ceb1d940bf439d8cea1cbc659876b0f750a5e5fb81370c7a18e41c0829723c648dc38c839d08c228cc1eccc9707b10e7609b863d052e1c645fb923704320e7464b9159201a23261709198873b0e7414b41678e1e23bc09d871f02cd0e7609b83810e3228ca14bc1370c7a2fdc31c8381089e08641258bfb112a43b446488ed2fc21f044fb82970ba20e745fe879f116200ac1138c0ba32a0b848aa4bfd821e23243e088c5115a10743b28c9b0f9e5b044849381162a3e6c4728edd11d52feeab492d8915b119c4564bc397861c8422e4bf7a71204da5f9d1ed060a3d9a5e3d41b01552f0ea5895cb05f12d66149978e961314ac2778eda85fb1b8c2ae42f985f23bfc80582fd1fb90be617c8f6905f63d3217cc2f9060a465a460c8c12331141e2b782d525b2003c2834b05866628bc39a872f0a7a5a4a570d5111e752a4e26d840294db00d4aa38f9a942b1cbc64695b50fb515f601a882702ae551a105c57d0416184470d4a119ac63eac7d18f9f0816339a4fdcfb721a60bb479849eb877e4a1407c927893bb03e4a8749bf8d6e180c32c8af4934b434c170872121c9263670a8fa11f6e401c80488158132205241bc837222924f674e82ef1cc124de3b1925e92631c7439192f4913f325c3ca941c908f505c543483586420d7a400c77925ea325a3f1c503269659da3c1ca69150e2a049298a828e13326c1af87012f251c0e85a94e121810bd6384833e840b0bd47ea820522d90a5e2e585d1052d185e30b8ff905e23f1a30bc30505da451a2e9cf411df60bbc7b0454384fe041c3ad44ad9612288c5709125160907ae0f5976c89373dec2dd8459a6965a4a21ed1db1ff60c147b14137826e10f4ad5956905ad10f609b8333087a1b143638a331c3255a4ae582d505ae367400c94352a521b84561924501b2137c22c85430e59116626f849b2c9d10f61998137043210f45198e192ad2572c16a92d905ae367400a94352a521b84922829301b25c54256860329521f7c57a443d8d721b0c34581370432092cab495cb05aa4b64a1a9529248a09fc38181638c2e0c147888dfd0fba3d9a09bc219087a034c066813708b204e42a2932511de1e540b186c70e3a11762e9900b1f960bc477f4459843204dc21e80d9019a513c22e879518c21a2c31b86c70d7228bc22c91e30e3a56d492f94b088b308641258459051a09fc35887039c2a) (ReplayFast.packedGroup 6 0x59c10c8795052a147433a844f049604dc004816704321e5414a87250a8a0a5c876851d02da1d5499888ad275605fc3b3829b11ba0af416681250d361ab48ce42cd83163f8a15ec3511fc6094a14dc98d1896318a14bd37925b10a563ca816d24c21bf439985b5258a0a549c09415052e571c96c86e31176164c99880350c12517c19881f8852f1e5493086fd0e6616d43e0859d28264eac08742958b6a1e540918277088a497c3b288e724361f64087941284ef04a44778fc30af108660b687950dfa18948f185bb0e321c6c46c96770db6498c2c992892662497c456844f088a086414a827711dd0a5608f9381080614ac08b8131006a080408881c101b6075c334816b12fe260c4b9852f18a9086621883fb11de4eac908851511ca12b46318219095e089e106820e8433537412790ca841b0ff40924167801204dc1259485043205b410682271936478cb3b80ad0db6498493185930db20f6445a9331115a111461682950a8232340b38607052e0514bdb4297874623940e58ac7230d0a562228c9b052a323495381672702100c2958a43028a42b214ac8dd1936233428e871f0a8a05fc46b83a306a20cec4b38fe318f9089e0048219041a05b409b92371c32571c96c86e303465c9445b95ab266222b43989409089e23042a0803511ba041420984c111f1086624d9596841b14f42b78f4909d213c4a4280090496571c4668c9b24c2498c27f859d089e37543f08c7b1dbe529c9dd81b1276e3eac70f88772031068e37095c6801300244308779026e325c37e952b0c72068c1068219162a1f84473875684331de464b86fd2a56071c10c82270e5e32ccb3b97590bae4e8c10e96670cd211a2113ca0109da53ba10cd539192d083e6208c3517be083c4b3420d834600244308779192e1bf4a958f4913ee4d2c47093aa83b343ac84082732059068e00488610ef2325c37e952b0c7204dc5ce824b2976068c7a4853d13ee4d2c8dd812b162a2394859829483471bf4a9581a3015a4d34281851705ae164c3a08d7d03b1068e37e92d9015a2254876872f2d821f0412d890911ca545c47540ad8dfa54ac8f181a2801304dc0568c97126216ec8f187790012068e0d19676801304dc004820d015a086464b89310e46478c3bc824b1bca27dc113829b03fa0a5c167429b962a570c3ad42978a4e1bf43bc81fd0bae5c3451f8d08851b07f41af42278e461bf41138401273d089e9c484ff2626242a10cd379192d068e2c986db034502b664b93790159083e39e8044815b083464b86fd0ef21cb42a28ce5001252ec10780ad022704944b381131536196c770420fa976083464b86fd0ef21cb42a28ce5001204dc96c820f0af604941e887890d5e1aa460282cb21a9083e60694bb192e1bf43bc872d0a8a339410c83bf05960f448ab915115361bb43558c40841b325c37e80090ef204dc2da872104fa1caca958639041e325c5ce87790ae208341ae8b3d162a05c42348157054a070a107c31b06461f046e389f6841b1bf41cf85990b2613b43a081a39afa28da056c0ad0a1e1aa4799911d060a3ee2056c7790d5e1aac5f987ae8013002409b8c97173a071c9bc835f297621bc2a28b3d03425404400846908ce0a940b88e2101e6055c6bc404586d61bb42b48b3e80131de40048c971002480428e85412b1e1372004c779026e113c1c0863908ca2e7464b8b1513120d64a5d828d11ce1d042fa80450596044c00482ab17c2009e3c38bdc8013092c0048f95210a0bbc9db908b09e259da004c2cd059606640138fb91f6a382434983c3005a02640568fbd0f62175c00481a31efd009e177820d0132009c05c87ad0b02492c107420d9cae393cb3b84f1276d011623384610ef2325c58a83810c7226241468559041a239c2fa844f0496011486a907f1c8e3eb42d380b8808b04dc3bc8381192e2c5431c8989051a1ce41ae8b9d08ca0d04312836b008a24fcbb8811f0dce0c243fe8897044e0a562c78468844f0dac15482ad188204942b28750808b1de458a835929760d7431c83811312325c09b8b9d08c2119c232849f068208641c8828d0ab21d04106804504c2089cb3b82950c2e1dac8b442958dce0c1430b876b1fa1011612580451f2d0a363b788ad297a3bba113c36b29760b2c5ce825b04ba0c4c40287fb061220243d2880d04be098464b87390e8259dc2cc852d06d2153423f8227024a259c54d8d0d1dc1089e15682ab08d24c0c53a4219973a044c15583d10f0e2f82089d3670249011658a83592976325c09b8b9d0c72113c125826b041a0114089925f0e822424b3b90c121321aac16583bf17bd01161ae804505de0bb47918df11e3e1c849e08f210d56102c3ee8d5303e23c1a022d0931c6e3c6c9db819302421f4402287b3055a02aa106c55d0dc6496a089c2ef0b62092c135925f25b21d048498e37121203e41df8033212e1aac970401b88ca113c125801b0226083485b8e4503261f443d980f90155083617783050dce18e41c0898908ca092c106826104ba096c10c839d0e5a089c12f8ee70a8a3bb4759832127023342113d3d523b249148b54219a0c63c5c825831b25b108361778305089e04dc10c820d1d324edc3768ad306b24b64701420d8056083210cce69229e00b410641138036119431c844f026e092c7d58e1f200a026401685af044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b602e80ad05de426c7348da924a2412a056d0c91d5a41f49288dd880bb45ac17792028037083c02e801b25b20574087815302b604dc96a8009026e1bf497a949f015a04643e0872d0a56173c4fb405d80364b640ae811f021e002409b87950e4e1ca438e820f06ba055c59e829509e60b3419b8baf17ba30f402e82cb0dda436a19bc3371376494c4ec43378cd2131ca80848115be505c57942cd95da05ac3ad95010cd10a56394835d02ae2cf40a9811f059a0a543ac42cd86ba5f2c094812302ae054c1ae87150e524b644378da31fd21d942408ad129ba33c214ac52f031a3fa4240898318aa25ca107c01b25b205740b6811f021e0d0400481370c4a0b341078337052a062c0878341001204dc3128125157e02c40648d3d06aa2dac5cc865b16e90d561b582ab06ae2e94602838b06a90d5e1b59125070e2f3c19cc33107810a560878341001204dc312836b12ce0ce45398a511572377c14a4339801204dc297833914aa3154523433992ce043c1af81c7068200241b582ab06720f041c5838714ad0ce62b0852f1032206c2f5896d27a213dca389283285a4f047d6433786d60cdc4b38aaf149e29c4559838705561cf41e093352cbd0cde1b5818b024a2f245ff8b93157e0e2c15580b101920f0469e83318bc2205a107c3d1041e1e0c29b8331186e2f6c634849f095e510c61443318f060f441b58abf0162032419886ed1062151a198c36b17662f845c38c2f072212bc2f08912859b043c1a08009026e1894166833107a206243c14331866206340c38aae8663061c6ba83311a2a2ae2198c36b0dda0634a14958314c10b36004813702d6265410c979d059a25644b4925312c90b360878341001218941b582911a420a56376912e8523062c505421982d61e0c4dd912513b1006e5a0801a83631e9ca6441199c32086200dc11902ba043c004813706b60d6468b801b03623614190832702fd06c624f81b1038625fc4ba8227831625420d8c24f06ae575c26382ab12e9006e08c815d021e0d6c1ac8d1700121c0409b824b26f205140bf817d06420c6c6c2801b1ba2445c85e907104b633da00dc15d026e5bd400d84651ab5006e004801b2b565b842729677052104660ae816d021e002409b835b0e02046499581310222042401c8b4126f20514064817f0d0a0c8418d8d85003656ac26e967704320b3200dc10f0012092c227801b03623f0472c823b2119088628b91e30e5904665a081370012043c0ae82270232045c277800f06b60d640b682952b1e1c040878009026e092c06183211b0a0b3426e844f003611947e0908d207a4de4110912904e613aa166c54109ae557a14ad381020e209c48884d723621c22113c11709de003c1ad93810e020d640b686250222209ca68840510865cc4214852b07324b5c21093790f2a21ec931844f044e0a548fa4227a23e089a14ad129203241ec8fe91e50d5a179a148c41d043334140b3cccf05de34b20aec137021e05b40ae821902ce14f46a0812f025613a493084570b3a1bbc2808de52ab24a44231846525120d643a086e3074622d444f80e702fe241ca1d82cd030e0fd210cc53d1a8213a43ca871d11ce5564944845682cf14f46a084e924c2115c2ce86ef1bca556494884652c41057629e812f025613a408785910b261bfc0ae87270e421664aac81450b9905762c995c70dfe56e4095816d021e04dc125816708c6119427f83d519ca1e543aa91370ec61d9410c82310522149c9af85dd064e057446e8be7052a1914166812513c612ac4fc4295870a5e741c3890309662da20aec15d131a24f441b80f9075626a44dd839113310a4629e84e9059e0ce41464231ae96013402493e2843314f410c4167ab72092c0b3853d0dfe08663408a8482cf56e437f853d0496059c5429313275a138a0b3c10f2b720a4422786ff0a7a04ac274811f0682002409b840507f25b642188059093e2a1442182310266071c0b38fc1278244320b3c2950701043e10c81670f2a04dc9a5812b0b1e059c3ca82190ade13a49308457269614f437e8a85088a44dc3a0813726f2350447387630eca05fc293810f0e321774ae1891900b213fc236849f0a2a1b9c099824b275a04ac08f844f0012189419b836906620e061c0839d075e0ab45c38d4f17050ebe0928d4f18810e764ec8d4f13a90e064b395fb12b50da61b588250a8e226c44c896d11060e044b3895b14920ab41b44381868e4a2c5d7436992ce29fc4158a48866f059c3ca82190ade13a49308457269614f437e8a85088a44dc3a0813726f2350447387630eca05fc293810f0e321774ae1891900b213fc236849f0a2a04cc125966101624eb4095811f089e0024312836b066e094c1a8834312ce35d45228a6514ba15944404337852a0cc67d790811c9208ec87142959aea58b46a788f88433059c3ca8219052a4de49c490fc861335a46ab83051b690af622980b885375db40f581e51f5d0a5610c87e3271256aa10cc167001204dc1258219052a0a5e70c88c4852b092c09b800902ce08640b687950dfa498414a85410e6616d42f9891b0b3a0a5c4714295849604dc0048167043205b43ca82950a3a15143929415052e0a6cadc8bfd24be513c15e87672e0d0af68769381275605b4b6581c502fa563c7cd88e5090e091c1ab95c50ee10a6e12581370012) (ReplayFast.packedGroup 6 0x1c8c31b891f2ba24c8c345835f027221bc03a852b02c2014c932841b01b6101404a825f04fe066c217847f9f6a3ee470480fb127110be13881cf1e660bb486a4271a0560bb4784419b84e210bc0e481df033641943068e2c885f10bc7c48f8d1c0a11862d2860c885f07546798f011c2e104e12d89ea84e30fec7c981d52025097e004802f0f2601e49a596770db61d5c1258137066603c4517876f0d6e089c1af932300ea478c2c9826f2ba21a2c12f8ae10c760fec7c981051f56096c4b7425f801228bc017879300f24d2cb3b86db0ede1d5c1258137066603c435b822706be478c99180750b2609bc31b891f2ba218f412f89fb0af62c0c58384a712fd097ebb2823b04be2b7c5758ad90596502c84a425f8552437a11dd7cb15dd089ea598dab2b2e3fbcbbf88e503ae23a4457821984b65d92017c07900124d2cb3b8593145e478c373863d026e189401787790d8e1b0c38d871d296252cc6d5823b04be104c10c8b111616289cad780448433128c25e821904e2089a209c1d7085e570a138d22f263a07040eb84ac843309c410c816b263a30a2138ca7f263a256a10cc36b085a04849368219112e4c742a38c2e84bf24d412f84130316292c1518a2084bf308458182a3171d08ee03c802f0e3a36aca5980090d8e52c438d86c30ef24d2c991863d026e092c0e382010d32006c12f888d04e2118411d89cf06ae3082230c36b08c2358425189ff12c2600c4fe446782423152230c4bd094e34f2138c93502d612f42538c7884bf04dc9918009005e1b0c03c871d0402006c36394b1269618f412f893502d612f425c8c5284bf04dc9918009005e1b0c03c871d0402006c31e934b0d32071c6d594b30d8e52c43bc824b04be08ec2f89663139d08ee1388351024208ec7a5427192be0aa4525423b86a204844578ef7047637d212fc67b165e0d440908f4b08a637d2017c07900124d2cb3b8593145e4c8c8f186e70c7a18dc09b824b0c4a00bc63b8b89287e097c23094b325ca339c138846708fe2bd4100801b077e42a407c953a8037006c16e447f9712071c1b4922f0381119e8f186032a2e1c7c217c145073109c6a59842f04e226fc17081c911d111861258137001218dc31e807923c628bc9a596770b2600bc12f943f171231dc34587210e4609bc210869908c2119c7848df308db1f74799446788ce3c4c7878def03be55341e6934688cf096c6f887dd19e51186a1f8b8905da0484138888d0d121b4426d841f0a5604e40a2966b242a0e8c0bc82a9219d10860fe875b15e909c60538b2519c2410412d90d084bf09c4390826f04bd09c697280a711423bf47e482e31fb509be391836106b249fa12fcb89085e1c8c12f8f951efe09bc13982711f663ef42108eb6885f07ec0eb8af484bf2e2439182631efa097412f82611f0e3ad47c7842187460c8c249868884c72e24131825b1f463e740ea83a314822bd2017c07900124d2cb3b859323c61a2c09b824b06d6565c57087210e4600bc1ad8a4106c20fec7d590131f26075412d8ad315aa285cc018acc87f70fec7018f710fba3c5a1fdc2ed1cd213448b0402f87460e446d1960107f600bc176947a87f73eac7ea836304ba2dcc0908a4687233c147928e031ee2026401587dd2a9a3c5c3e896c90f66357c07a80a486af002431e84b1097a063460e417982f20d5c1c5cbb31cf62eba1abc391072e2f8a0bcc38b17a903c63c9870681d703c40728d3481bf03ac06f41039bce040c0bc41ed9dba232c47440798a0601e41ad810f80121514493813725a901e61e98503001218f409b824b26460d5c3bc86c70f261ca422e923f03da48bc16e8171263a1364504810f003e02c402c807907f607bc49a841394fa2f648928c2487f7002431e813706d60ebc22682a317322e4c5cd980314a10ebe0c583af151612a454c43af896a128c54641ed86ae0024363845d0f260f4c09b81ed073a04141d583819376276c1ca899883db140c1ab872900121b1c22e87930ef228bc1e9863d026e0e8c191832106b20414abb817102fa1b942a885531296529415981ed1fda5f2c240822686d30a9415190a886af08140048a2f07a6140c199863d026e092c1df957726961b944a5933b0a3a15040bf83e506aa2e24b35943f014e0e8c0908f1f0642096c787435593624cda087c6c71412043400dc0bd00d9002608780090e3a1c54394835500360ebc1ab8b29027221bc0b8852b0ae20da41c04357875e0d5c0048795073e006c1aa93230ece043c38e87150e521c9c09b824b06be05c42a985712b7249fc0fe83d90702562c0bd83690a550f6626c806c87a720b41e98f2705de3ce21e9c2ed22ed0ebe00d8fa486af006c08780090e3a0d5438a87290f2a04dc9c48356873b185c2e94357ab72507c1ab8170870305dc270845c86d35cc4245824708b90d5e2aa877702fe06047dd848d0a4e032422e95f9048d00261aa801b001208148f185bb06ae56ac931856f2ced0d5e00d938886ab0d54087813706ae0c6c18fc31f02fd0d5e70c8d9d05aa0b5c37195ab0ae24cc4bac933707462b0cbf543558f2a4de416a82d7002a006400795ab0ae222ea017c02f05da426c7349161013253c4aa643379f563c9418290c8859b54fc7a242959b661b74a9f817e841f3f0479d83052255059e0b3967482bb3f0489582ef21b9)) (q (ReplayFast.packedGroup 6 0x1c8c1b041dd838e104c21782ef2266340486a836103ba0f6c6d2442f838e349c88e851303ba0d846e983db806a012ca6840b980ba01e4004868b026e092c05c841307b60bbc860911d1d46467c21791ed0d761b1c8fd91ff2a1e098407a976503e2374a217c05d00f202e41ed82ef1d46447412590c1005e002431e868b01fa09bca8791e123f6356c35c85d71bca252a1edc0b900ba01e40178009066618f4125915f1cc6435484b85b10056026490287cb249632dc8ae86b90d760f6c6ae8a2f2f25104e17082fb22bd02e602e8079005e002431e824b0e6e02e420982e11cc6452c86a909707b602640c986bb0f96207c8ae4413a1ce462c73990a10326026413787cb2322492c35d8cb723390f6e8a88e63229609bc86a43d980aa012c1008147059e0e6436c894a828f005400584fd0a8a04c205cd1e300ba01e401780090172051c02b8055036a252c36c87230a55051e02e8079001218f409b824b028e0f3e9bc81c50b26175cb3b871d15621b420a3c13700ba0f3c0a3832107450f3e00486372b69051e09b805d23c600bc0bf818124be051404f81c51216164cb3b40b9a3c604dc11080b9038206f42c985db064e051a110c51b06c102e602a80570172051e9f196768173012c02880090c7a1cdc3458137049618942c986db037e0c8405c86bb0d8e574457a958123fa3a9486180e92a1d02e6004863d026e092c08580b9164619a467b40b9886a443c7299107091e366a03cc009026e1b0c03c80a9137e2334390815c8153174405440798ba204dc03c80a9838e06fc0e0927b028e05f203cc0090ba2252c27686c3026e26fc03c8c9b03e61cac1b04079801226fc36186c5005e18f439b8721079e23248ac405d805e002431e8137049601e405486b70d8602e411089bf00ba1cdc39083cf85820b84734826f229d0b068c7826f1cf1017664d8c1f015a01740ab81f704ce2b3c565818b142d088605c80090d861adc24f802f0c7a04dc0e381c903b608844758c1f0ada19645c4836902220434023882684431cdc110872120ad088624f8721209a088471240b980121b0c35b849f005e0ccc31e80b903620b0439b90d105c21c8487142c182ba15b46ae8273a2160bbc86841b180121b0c35b849f0c7a0f2c0d8815d0ada1964aac80a68363127c0d8872125e2088622984b683631c8446640b980121b0c35b802f0c7a092c4df908d207a44a40ae8b390e6e1f2c0c9910c815301e401780090c7a092c05490d51ca6421c17782e1223a439c39b91070b66114c05c80090c7a1cdc8838e530496421c04c8cf9038e1d6c0ab835f145e1c8c4428827080a0d32054c079005e002431e824b0362335c8228e2d204a0bbc170802b01fa026483a90510e6e41942d9845304de02a40e3875b0f62055c411835f079e28bc3918885080a209a0d8c079005e0024199863d0d16092c0e4822101fa09bc139825b05821fc43f6923b249606c2139d09705de1c0a137c0fd08a62f1c0c94227833600ba110c1c9005e002431e824b1cc638fc177825b1d461cdc74894030f962ce475086b904dd01e601780090496089c1108e531d3638b4363807904df066c752422780121b14113826f20860bbc170906f0e42413a137c0090d861adc362802f0c7a092c0e489bf283a47d485e87371672477c3e59402844f269441b422180121a2c09b824b0c4a08848879035210e1aecac08099223609cc2e486112c722e243f487550cbd088601780090496088483590250d761b1c839907704c2066a110c0090496072403c819b0d1608848f790c30d76026407c924f23f9088634586c70d7242e48eb91ea80eb00243c98074833704dc3bc8075171101e612d826721721aec85f4075801228bc31e8137049601d42c986670da22ac4b3b8bf480eb00240b68333145e088431e86371296239c51b891f1bca497cab39421289e21bc0068130805f0024199868b026e092c03c91e3145e4d2cb3b85930db600bc3c980f12ba21dbc3ab86b7044e09bc0cd80750c7608b423b83d90fba0f6c7b343d99e220bb4821422d9dfe38547c584131f4101d60cd80090c7a4d2c517802f0f2601e4b3b86db0ede1adc09b91e30b26092c19980f10eae089c137807503fa1a640e3868b045a0f642178e1f1c263814703840704b617a442787f710e510be20d90051dfa3e7c7c484138132104a20dc40708c10f660188cf31ffe3e3470b809908a6096c07e94c2845b002431e934b145e00bc3c980792cee1b6c3b786b7026e478c2c9824b066603c43ab822704de01d40fe86990062071c345822d04e22cd46ff42718b4e48143e9884f0bca17a42e384071c5108b6004868b005e1e4c09b807923c628bc9a596770b26092c19980f10db61dbc3ab86b7044e09bc1fd819b0c7a01d40fe869900620d740e3932301fa05c41ec899504e2169c116427199e6096c78982ed2089066e03c8009269659dc36d8a2f005e57444fd863d0f261dbc35b813723c6164c125833301e21d5c113826f00ea07f434c819b04bf38247ca809908fd066e03c8009269659dc36d8a2f005e57444fd879315c201d43b786b7026e478c2c9824b066603c43ab822704de07f42bd932302e20f643458271122e1f7407d940f21a901d609b807923c60024517934b2cee164c125802f0f260ccc07886db0ede1d5c35b822704de) (q (ReplayFast.packedGroup 6 0x38dc3088223253210149d08de0839f411c80f81cf1c45077602e80b903be00842ef802f001218f435c86bb03ba388c821826f145e33946ad904083bb002401086b900ba02e42ef824b03ca38dc138957c837f017405c802f0042177c00483330c7a1a2c12581bf0d721aec0ee81e51c863ab4138c25b044d079602e80090d161f720eec05d0172077c01085df005e002431e8e3120de09bc5178ce51ab641a20dfc1bf204e38c483c81cf813211fcaa641bf83be169c0df819329923a5c7218d5d080a088a0dfc5c72a3902e6010805d0b4e092c0df81cf05de422c72b9127017240ea0e7c5a720564364723907f0173073c59c87cb299100ce03c802100ba177c0178137006606fc05c81e5039e0774394827127b20b3c81d82ef205509c60e3875b193a0d820eec033037e02e40e38079004201742ef802f00120ccc31e863702ba1b4426d8d5d04e6077447687070ede239c496883517e90776004863d014e28bc67241bf804201742ef802f00120ccc31e86b91362057463b8a2f19ca1cb46ad8541016e09ca05cc03300f2008402e85a70bbe00bc00483330c7a1a2c09b81bf0d8e136c0ae8d5d01721f4c4278271145e33941ae83590bca07749c085c3038909c657a8707125a20d40ee41bf80ba177c00486d1037e01e402e802f001218f434581370496110c9178a091ab6209c9ec8729080a0d8400085e8837f00cc03c805d0b4e00bc00483330c7a092c1f98a091aba07c40ee81f1010a35740004033806600bc0b6805d00f200842ef8009145e3394396815b157e00245178033004201742ef80790e5a14740df81df06661a2c125827102221aec0bf8303146e170c5cf84499a8a0f6e1778d3686072b0c1ac832115ea02b2138c009145e00cc010805d0bbe339401780790e5a056c9c085410a3a0ccc0838f9b0da20d644d88ac2806700bc0df805d00f20084004863d0d1604dc12586c70d72282449e93d90e5200cc2218d5a8067077c2d382cf000209c494780331d290b3e0f8836084af1e4c00441bf80ba077c06e80790042169c01780090c7a1a2c09b824b0056532497087d10f66029404a8099077e32443638a09021a011c1d5890b1ab61ae413585a703be53243e9884f0d1628bc39487dd0bca4a3c23085c3215e0c8493f4079804201742d3824b21da22c444a81df0056532404c87d10f664b1c010824b112a43b4458809900ba169c0ef94c90f96492c65b802f001204dc03c41a981fa12d44bc40798b4e077ca6487d3109e177c199863d0d1628bc39787331166216c3ee85e50a7a35742e196252702118410081c0804301742ef802f001218f4345813704961cdc03c81a900421b1c35c871d0e3606fc18180dd04ae0f6c167897d0256484212bc0090c7a1cdc2d385df0d1604dc12b84490b86176c2f28b9f086221a404887cd299234fa224c94b03821bbc9c04257826e095c0958962859f092c004868b005e18f439b807900421ae438e805d0d8e06fc18180dd0e3606a48f185df04020f6c0a882cf005e3ec40048a2f23c604dc4a596cb0db6112413b43db840200d4004863d0e6e4ee4446843107f2252c37783da86070c0c170918d1cde4274a8790e2860743448a68e5f2a1e424a0dfc5a703261f4c42785e90bca101c2e28c0a804306a403c8009005e18f439b805d0b4e008405c87d3109e0c0a010c1a900f200bc004863d0e6e01742d3868b049611dc01085c30bae1794433886924961f34a6492051c76420c74a402188ee06a403c8009145e01742ef802f026e252c377848100421b440a381c1037e342c9c04147805e0024199863d0c6e04dc9e59381282a05b40e283592e9a080450a939109a6513a010c5df0012252c37786db145e18f439b91e30b4e04dc35d80b5028e4f2c43493810f9a05b40e294c92c7a4814ab3974d1a7e0084086808a890300244a586ef0db628bc8f1863d026e545405a93cb07b511fe9658cb688ef01e40c987d3109e06a4017805d0b4e0c0e004868b0bca170c0a3c00912961bbc51791e30bbe04dc05a93cb27020c0cbe281c4816b07040df8147016a0f620d4c079001228bc017863d0e6e01742d385df0d16092c00081a903f617942f481dd251e171c23087352202567418188e51af6102c82644618d8e1ae48368e2f04de419a13fcf9b294e21f20d4c02f00ba177c13f81fd02ae092c004863d0e6e01e400085a70e3a0c0a000c5a710ce21a493887cd0326532490280b91c5238ec00085c703510c0e8f185df001218f434585e50bd2170c202894b0db61bbcb12925f07b6134c08684910da109fe004802f145e01e402e85df04fe0c0c0a2833e86070d6c004816d0e4628bc31e873723c60c8c29584612cee0f6c36d830302f911862d3868b0dde252c2e188430802179444588690f9a064c6b6920487b7478cb3b94150db6513c92f427f826e0d7c6d180750745077634585e50bd217142e3903920621aec20390328173064ca648e4e80f30024517802f0c7a1cdc8f1805d0bbe04dc12581c703be073c03c903103ae1d6c80e8e210e46055c01a809906be22142be808904fe037449c4079838e0f6c0e385df29a60f64217405d805e002409b805d00f202e40e381dd23c60f6c1ec842f2eda36c40ed8d9a885f18f439b83330c6e00d410e85930bb659dca688a5310b2529c363843087b7) (ReplayFast.packedGroup 6 0x1fcc3e487b7031e1e3c0228c29175a2e0416585e10ff20c1a02ac003005e04dc02a83610a3a056c41a817e80ab01540048003026e5f04a7f83a302fd01560038003000200bc00483330c7a1a2c09b824b0d8e1b0c35c8729059e0d840e3835d06b201540e285c30bb65cac6ae8063200e385c7d188d1201d018e03180211f4240244828d6e80c7387470d8e131c16381c2d186d70c220f0c0cc879c8043106c07e8f9f29964002003c003000200bc004863d0d1604dc1258cbf1c123e547d6819700423f0436386c30d723edc7dc8fbd0b8a184403a80b51f7e168c36b8729059e0d846b281c7081a03dc3ce85e5000e21b43d58062816b002431e802f000238240108fc10d8e3edc3618fb90d723ef438e8075a1da1cdc7da802d00bb114c2f14021800238241258f95013200bc004863d00421adc35d8fb91f6e017487687371f6a169420384530699017600180210bae000465f802f026e01741b0822129d2553c0ad8d9327010176000800900421aec7db86b71f721de40018637026e07c46b2840d00ba4a84673405d8006175c00486b7005e0ccc011c481136100863bc80011c12092c7ca8099000600bc00483330c7a18dc34581371f7a008402e81c703e607c47dc8d650b8a008c03a88ed0ede239c0da83cf01e63efc05293a90c8d01d609b8009066600bc000800304963e547de802100ba2e2413a835907463eca02eccbf06c2056c41a80f10c663eca010c001005e002431e8faf21da1cdc7da805d069e008202ec3c304963e547de86110ef2065c00483330d1626fc7dc8cb30b8a169457a879d27d61b544a54021a1da00047d78779197e000c0178009066604dc0e3835300421b1465980b527f259aa010c0a90da1000e000802f00120ccc31e868b0496000c36286b70d8601e403a80210fbe15b46ae805d03623ed202ec1370012000c35b824b0d16000401786c300f201d401080b70d8a15b43ef81c705460a942bd89d517ba0444b6194a700ba2eba05bc659171101e636186b70d1626fc70f8fab1f82277480c40758012000c36186b70d8a000401783330c7a01d47e08fb7036215b46ae8fb480eb002400186c30d6e00bc00083330c7a04dc125807900ea387a03cc6c30d6e1b142b68d5d0e42196439584b728c22e2405b8ce904c2400203acfab2032361407c8099196e523c3f390050f6600b40524003800601d40eb40038002000c70b8fb901f23e341258fa304b6002434582272a1e404c35c900e80eb00040018f8d1f72092c7d1825b005e385c7e68009026e071c3ad81a9006a055c01983631fea0c8c03a819b202501d65178cc90d8e1c74b5e9007202210142148fff0b5e1832019cb6f148e062c5ba40219fca3e4c70f8fab1f82406407c81d12a1d000e0018009145e281c18685df000200bc199863d0d16092c03a814502fa0cec1ac80bb15ea02e436386b90e3a008401985e9080a357408785c700f1043e7028f8908363e2a05dc1450676177c3ad93d9006a011c8d1882701ba150c214825f03aa3df470292251f1102e67c98e1f1f563f042e3825b01f202ec0d3405d805e002419d869f0e0a252a001c02f0bbe06a40008009066604dc12580b9000614742a285410a7a0174394835f03fa589456189b11635017634581fb0e5e1b1c35c879300b902e601781a9000204dc125810f01721c8c2a281fb11ca3e647f28faf04323e0a0d4c1c703ae1d6c0ab835e821f00bc03a80b9000204dc12583a3021e3e4c7d58fd5140a3fea087c13707460004004824b044e05e47c382631f6502e600080090d1604dc12586c70d721c743c981fb00bb0e8c563805d077a3ecc07e8ff280bb0e8c5638ff7077a3ecca878f9c8007002451785df005e0ccc31b82410e5a249c36386b9000642ac1af81fd006a017203cc5e50b461694801405d826e0e8c06140038bbe00040178009066618f4345824b0006071c0fe835d004200cc2f484051aba5564b124033909e1fdc0198f8f1f4e402470d825b211100ce0198f8b1efa23447024033909e1fdc433924b24e221441338e0721123e82010cfbf1f2a3dfc7de85a30b8e2ce492a4003826e4b541af400180ba177c0108079037e06ec0fe8001021e0d7a000c145005e01742ef81bf03761d6c2d38009066618f4345824b0006170c2f280011ab6357427d84e91085000e017805d0bbe06fc0dd81fd026e00cc05c875b047600842d380090c7a1a2c4a587c1084206f436386b90d6206a400185e50bd24a3c2e3840d1b05000e09b85df03fa1d6c11d85a700120ccc31e868b049621a400087cd1ab635740fa963d240a0d5c6a18d330006493a0d4d54d03524d1a0decc1f0fba55f20ddc079026e07040e781bb06b606f20ddc1cf00f200bc0e0815b02a60084004805703ba0ca40dd976b0dca252a0eec1371fd1073e03c835d038306fc03c802100ba00bc004868b026e070402a81c70b4e0d640e285c3173e179443487cd2992112202ac3330c6e015c02a8a53270107060df802100ba177c0178009066618f451781c100ae4e04aac8ce50a7a357436384388383002403c8835037e00cc010805d0d1604dc12594e90382170c5cf8d87039e367c1778d90839f04dc0ef96a6837f00cc03c802f006a055c6538079005e055c01a803300ba0024345824b0172077c0df82ef03ba073c2e387dd1cca)))) (q (q (ReplayFast.packedGroup 6 0x23fc876807900023f3c7e9809919360eec3a38c410d7e1e7c22a863110ea1edc3c84099816a0d0447f90ed00f200047e7850311861af404c879f08aa03f405480af011b0d44046896681530d3c05489d681331af404c40b5868223fc876807900023f3c28188c30d161a9435386910d423f543cf8fd11f9a026604c81d103ce3e043078d668133187c79f8eb9013202d414482851f8e3e041d38043061e49740d240b58b9610ec3cd8485126d026612c826924fa3f1a03cc8ff06820bec1708079000245942d680210056026434580b5213243b40ed86a70d221a84a64915722d2104c3e88f3f0f664aec76940b591fe000410183c881330d0401088ff00f200048b282e105f6026486d40a986a60d1431582511205026607c85ad03b600ac1dc92e080f30b8417d834100f2436a010c8b1004101e611c88b080eb4b24903972e80cf48a499b406380c6019c87490d705c63cd2033c06700ea0b8c79b868d1e6501d6873868d21d5019e86c868d21a9018e03186910d423dbc8ae82e32339018e8cd806305c63db434b8f7280c7456c34b916280bb0d640d9404b86ba22ca001c003000200be0bf8009828a3672003c72f281a1cb2001c00100120ccc31b8e19000e23b4017953f06365ba436e86e31b3a0054001835f0f2654542a29338800700240038793000604dc000804b03fa071c0038009066618dc476802f2a7e1b8cae8831b1b3a4b6436e85932dd21a2c125891f02fa5b54b18808500ce01740b1822d0a1d0176004863d000200bcb74800f2a7e1b7418d85072b0a4b64001824b0af60f441df805d00ea24d40318c7880eb23dc0908ef31e5e3c6479985a70579017602e8aa680cf0004017831b001218dca9f86e3000e18f41998593123e23b4ae886dd0a0e4b6409b804b00061a2c125830b041e0cdc1c88067075e19cc0f7825b184a24d4376907c80cf34f402e8121126a018e2508c5280bb2a742508a9080ab0f8c5e7404b86565a8a017c0090002000c5828257000d008e56f8af324a62bb2003c0011c320024001863d0c6e04dc1d1831b065e0cb419581d703f6001c01188d90dba370cada871b226e252c00c92a4804700243638af50006000431e888f16f2216c29e802d00460164048958f245e05f42568f9b01620be4254844c8047002457a800300022de401686c70c7a092c5048023005e047c49a8b0b096a0be2017c02d0046047c09082f9165e2882016c36b15f22bf457f9803143d008e1b5802316062c4c5858b371621008e011816b1eee25e2011cdaf0986286c51494171449001e0018001026e0e8c18d8b050011000e00081370006001c58b80070012000418f8da32ce1001e0008009000e252c36e86e100061b0c31e813704964b947a496c1114200b40118b89137e029c022917d21c6097484e402d80121b0c31e800712963d2400086e125ca228436e96c100061adc09b824b07460cac0168b89137e029c0178045869e0d4cb35402fa09a07640e48fda805b00240008003026e0e8c19586c30c7a001c4a58f490dc24b9445086dd2d822cec35b86c50d16092c7bd88b711824e047cd8d8500aa019c160402380020024361800712961b747bd813725b2081c00486c30002001c4a586dd1ef6092c09b863d0d8a1adc46088b70666071c30280791aba0b0417d83b9062a19ca003c5ed0011000e00486c30d6e0004199863711da1dbc2aa86e32eb9000600483330c6e000c00088ed000e1adc36185d111ce1dba003c0010012011419980070f2632ca010ce0b05ca3872003c0010012000c01783330d72175c0114001826e00240018045005e000401086b70d72175c4a584ed0e5e0f640048003000200842eb86b70d721aec09b86370d1200bc022833329d207141008a35006a1cd488092e50a3a563c9dc4001826e00240008003000e011401781c7015207ac0168035009653e421794d1111d00b66b881e91ad100860228001005e002431e824b0042381c44a8fa70e6e3e7c01680630d8e1b0c7d0805d1f45018e00480450496008444a8a2f0006000401780751f5500860228003000200bc00480631fa23f841729017145e008480c807595ea26fc9f587350da213f40a340218002018c70d802f001218f47e880451fc20b9480b8737000e1a2c12586c70d864024010900e80c7065c0228007000200bc004863d0d1604dc13086111712018c70f8e0d1c161b0c1728e171c3a171439b8e13078616943ce85e505a2219c925820a80c7001c004868b13b9011602280070006000401780090d16092c276826b27b23264652894b01ea175c2e88ccb1942543a02ac0631f5501160038003000200bc004863d0d1604dc12580450e6e1c8c38e8721059e0d840e3835d06b2015404c85d72db201d45084099929607146f2938080eb018c5c48ce704c2403c800840b1ae5018e70f8d772032026407a924e80ab1c8438e8003005e002431e8137049612040da83ce808b0d040038003000200bc00483330c7a04dc12580550eaa1e4c38389b106aa24b4493937d0706546419086d10e7220d428e853d1aba05f40e381f10162018c0228e1f1f56404c40a901880c73ffc7098f9f102a4002022c0070002002431e83bf04aa011403180f901fe34c2031c16b139a0f344e74045800e0efc000802f023e002434581370c4a0dac06e84d3058e) (q (ReplayFast.packedGroup 6 0x8dc4b5895b048302bc4b24237a6f225544ad8959070e25a41bd8957059608dc1a4800312ca15943c58c3b12a209044b38d752e32206440d889312da511c9f4956125061b9c0b58ae512bd090637e87930c061b4c365849f0cce505c0b5856f1026339211bc95912ae0b2c4ad896906f608dc1208793221109064b4895b05960dec6ba90cc846f25a44ac837b2b964b645b189651d7a05ac87b94170f2650f4a3b40d58a7a28e45c68a84815f0dec11b80d503621d5405792cf02d5035611b81b101aa50044af40d5836208dc71a956912aa05140be8701045a07044b08b3301aa5cc44ae8b3702d615bc4858172846f08dc39d822d06f608ea11bc1b1256e05ac2978da3070604e42b2873b045a0dec1138509131e50c491585510ae2151444d86f5135a25b429594732b4a26ac1fb89ae844f1b9c37683c6836308dc120822712ae06c40c589a8844f089ca4b816a844f06c41168241046e26dc1258565044e226c4b68da307062244960938d0a16526424f873f0eba227440e884910de04e41b587550dda59fc27a811f07964bcc4d4834907460d0406c83c1135e1a6cad2890301be26b2113c36b044e511a120c349049608b49ac88a912da229440388a311260dac034854d0a920e4c16586f90e7e08dc0d887550006094409c8da310de0e8c12c80d3019a23bc9798341062e14349ad849f0482389c23d949d141e279c3008e7c84830daca2393e904810946125822d26b2229440388a311260dac03485490596363411b875512b625a4057834306de1ba4a23816b02662554373817d01a603344858b628497092c4ac8da3070627241258237134e06c41b5822d1e9e228c44994310dce1bb4623424b8362062c4dd4237836208dc4dd824b03162562125c23703620dac11689c90e7608ea120c3ad02d508de0d882410a6e08dc0a2817d016255a4116836b0e7e08ec380834900061d540c58cc1133214f42b793e307de4b7c2ad824b1d8a094445188a71152224c41e896d28625264373849f2ab22d8c01c8127250e2c9c4e7935513a109460bf838302fa1cfc0d8822d0eba4f7ca5c864f13ae27448d684cb1666122c4e6805b139e2a1425a82be849708dc2b784e90692000c0d885650e7e0dac11687551dca1b9cada874d2452224444d92c112da4f7ca4c89d7093e262a120c237028a05fc1c19569045a0dac0d8873f04760d24001895b12aa09040b593e9282e224444e849f258220743ae93df2dfe193c12587bc848308b41b581b10e7e08dc11d956912aa256c0a2817f070605f43808349000615943aa84e90ade4f8c96f82410dce56d497c922b2452224444d889d0a164b044b6881d27be5264b7f87bd093e092e4c58950848355a44aa895b028a05fc1c1817d06d608b43aa955916c63b9401c812712a22c9cb7f89b512c108ee1ad887124ea37aa11bc9d907121cfc0d8823702d6062c0d8822d069225a4001854506b6486443795690442372402380b1134627f40b688ef0dd6197404f89f32d224e6211bd34b036204ac68a41b194161d54116836b13aa27141c481b113660fd437c850900d205ac2a48b1d0a7d06c611681b110e235849a5816a83631c04116814502fa02c4ab4899f138a27541c48a0b0e760dac08f816d049205ac29e93e3025604bc0938a8507de2594593809f06a227e40d894b90cba1e8409288a7093e20f4b0e8483087e27ba116c22d0f0a54ca116c755215108a630f86ca844f4fa455e4223823e494a110c145276a21c459988ee843305ac3858bd31869082eb1689d92bba3102103c207056a0ae461a420795da0aec58641f59a3e32e41788cfe83d707ac65541f39c7a3a2c7158a051cc1008601088b11c1907ae6548237194907a6395953506bd079e0bf85270ae211049af876322a5079644d896d2931077e4778545105d0776a1a8b270301076e91388ee83b3127c0bb921d048d0756761808883a352144c441cf8d8a09120e2c4a3270d07063c28942837f136c95941bd8cc613a429d95992c8a1c140fa85ef111906ee975952900d9019e3a18066836b15c42cd41b38f0e28f20d8c77f071d00763c3801c834f1df451d41a58ef649620cdc4c50829065ea49822a80bb17d402e41958942591a0c7c3490005058e371980481a303444d0415b84520f220a3c14d000504de36e859c821f24844798dc9027205fc594831b1641040e0fb931081fb0d0c16940f78e760decb4e40f190de505451c40eb9b8235fc13c8dcc81cb24bc04840df8c7a11ba02dc05b302102ee6f18e491d92039487240b9808e030202fc05f266502d605c809b01d602d46a440b981be040a05bc34706a25a1c3dc9803175902d694b8194815f255c4b5850912d102a62e5833c81331c04459408d828a55a40be926901de497a03cc4850c390006000834911fd00061a0802111fe00041e4807911fe00047e78fd3068243b405a808d1fa202647e680a9016e1e8c3fb80f9015d02de3058fd30b52140c3178d11089e11547e48bbd0f3d02be16382c3038e07441368f812e163ae2054c341077243b204cccdb109e1fdc1dc81e92529023605a834111fe43b403c8fd300023f3c2d480991f9a07a405480af0f3e1b040468af1040207ecb4d8b5b050a3ae43b38b8504d23f1a057c45501fa02ac3d887b510d61e8c72040a986821cba04cc0b50682) (ReplayFast.packedGroup 6 0xc46283c90c46497a010c02f0a06008429f80df0f2600bc1c38349000605b409497090651008606f8793070e0d24001802f077205b4876832900420d8c01c80f9260e0b0411b818b11f1037e1c387950c02180c06f809108f20cae11b832b04c5037e1a487950c0618043648713005e1de429f83b902525c2446290ed01be31ac1c082a2877300bc2814387805e43b401080f9077204749bc826280033c0cb2b8329048e0004170879e8653595c1b140c5870e05b42db8349000600bc1e48727118a008487680f9077a031411b81b106520d440c583ab141a3f641d08a9e818b0ef41c385b70692000c1e485b90b1603143ca9559282a2d5c10f40c58b161b242fc85fb022204347cd80c524cd0ef61c388f3070e04a42db802f0e4e231439287130bfe17f463593be870f16dc01787270a05046e5398a83070e294205dc053083a122c201402f869202ec017811b00064de40bf817d07420b5c2cb83bba4ce056a1d6c23702d604741d3c18b1ac10e565ee8c3d065b4494619411b82363674196921b2d5d00be05d8767005d0d3e1a9834f05f329a45408847150502ee1ca83ad0e321c4c39380090e4a3864a09852b074e1de41a487950d92180c300840309960be416b92d905aa165c5b18dab00320a8c472821f01b202ea17cc08d04422d8c17c8091054604140e143ad8016004c00a82d505b6261cad943a7a45e563cbf48402872b31840ad42a38362097c4fa97cd05450e460b5818d17fd0e3e6498d511b4e0c146aa4381820a03fc6e742f5873e0bd21b9cfaf11723ca21b7d23507910cb61968d9c85eb051417a436389ca091c1f843618ae211ca1abd62d06ae0d8c1b08a5486c70d5c0c58b9886af0aacb16835712ce0d86479816e86af0aac1aac18b02490d361a68f4305fe3f2a1a6c2e905ce3bfa19ec48b083e137a149c5451b460e0c09c80b10ac214bc27880d9019a034c1498be1185e23bca1c81610ef201649c48c25082230644a78601003e1b2c277932311b24cb499c43378f2a325c102432f949229a41ca8a888657062c12f432983664de408e4323813a056a18fd6a516610c5617d9781044a1c745648289266d0c3e49d95288617063c0ad42fb8e461c440b683490006056c10882fb0dbe031c5428abe85f705b417d8303aad21b7c1af42fb8692000c0ad872106ba0bec32b81fc85f70d241088213000605b43888723006a4f64761974b003e045c29597310852107c2379421260e56d2172d6df08e6595c222941885c71bbc3788a53080216720b1c1630ab904ee477813b00de5d02169c5710c4a595a08ec9bb1352047411b89d913aa159432d837502d615bc16982e3023a26a44ec89d5046e196c0b583750ade14f40d985372ce6275c45e89cf058205d2171c3750dce511c44b934b0ffa444a169c53d03661bf43bc84691d7a0b4caa896730692000cb3886ef05bf5ef436542d38a7a13a40d986fd0ef211a4aa880671e9209be3f5859c823b26a44dd82cb13b215140d986fd04de27542b282d30f265a844ba834505c60b7c3fc929d023e4c9409c811d13325e140b082d503423354abb857b0a565454a9697f520850b7e99482df03650b8e1a282cb06ea06cca23889126520b7e6d1932507065f744cc42d3935226ec16589d906ea09bc4ea85650366275c2349447113625b49928139023a4a0c4cc82d5139a2d844ba8fe9057f0684153902a836706cc4ea82bf135242a44ed82d3046d0afe4ed89a90df242a41318da3256e0e0c0b585610a5e2764137873b1e9e069c45185eb11264f4427a8749023e114415f42d39b1a26ea168c6e7085906ce08e89bb13aa4de4ab4814504c6276c8548381133205f439f81b3164e27443759401139d06ce9bc81b3046e08ee0948870823b08ec00c89a913762764168817113b215c44e7856f02d627544dd85550a5e0b4c09f89bb13520b4408e84ef001e27541ba865b05ae3af411b86fb0a8a505c52184a30cf60fdc4e842d3aa52003c1b58263117a4c1c4eb95152da90b4600a88ef024e08dc32d816a847726ec4ea937904c6276c854873f13b20dd411d8237180205ac093816e85872aa4b9842c1858215c4131817113764de44d4823713b21bf41a4865b000605ac27481270a7a0354222975724be11c427f87430e8259cc2cc971d0eca0772160c23703664de44d489d905864d2c16042c3825e0b060b5865b137506ce4ea853704c6276c8549401139e05bc4ec811f025e00d401c873b02d606743768f770bd606cc4e6885513ae51cc24f9664857f50f44e742bd86d62f445e48bd53006298215cc36b06a2048418342a38362097c509816b282e272a13cc7270e52584436642759d82038425a897e81c32bec0708af68373146c28c81b884e703340be427186f2095a057c18d031602ba137c22713b1016e048805b013509b6675952484d714f429f82698e5a39543974267adfa130cb2c42638362276a130c98906b6001a12fc1b1141909760c5823684b7276c61f81891b462a2212bc37f06e5095616f8f3c847b0dec11e4243848630641ba8bd684870dec1b68bee847b0db453b41eb83d632ac11e8243197d09460cb82418c3e184c1154237848225ac11b891d12ca09044b5823712ce1d841d08961120205ac4ac84af12d2256c3c594168483256c120896884971bb4601423792d2))) (q (ReplayFast.packedGroup 6 0xe0c1d0876707a20b0424f80e705264dfc238846f11ba155c214939485830f441b582f90a6e099c18b8c3717b62e045d6928b117a214c49a85e11852563c0c482c0862f52d442988550bd6067418b42d3849e02643ca80b1007a0dac3bc817f07060e7c1d0876707a24e248d7829305f214dc133857310a621542f5889305a60cc418bc3172b1e3452198c36b033a508c5ed431797c230bc5c385e117650b4e49a819d18490a4e0738b972b1e340c133cbdf1882449461a424f8f2a1bf42b793e30c5205fc3b283a125bd063e8c0917e81331e54058803d0ef20264092818f15720d44602836b030e05fc9bc8a0b07060e8402a958f173234f41558338831f0494058836b049e061c0bf937907060e8402a803317fe05ac5c9958f055631e4198971880670d441b5819d224a212c0c78032849f04945578a7327d2227440e836b02fe4de41c183a104a6587c52840998f2a02c401e836b0ef2062c0c6817f26f2259c11b83830742563c04c824f03b60d0c52e8a57095e505a127caa514e2293c52f873d0556319cb8c854d1782205a0edc96703363b2c2579389044629ba0cdc52f0aca0dac2b98add10be291c0c7c81d2c3d026652a8ab314ca2aac155852f0ac20d0c25783c125ce15ca03ec967057608da01ec03d0335012e3609246807b012c278803d00fa063c04c407d8a8a043c438807c81331514087886f004205b436f807d0132057e81183ba807b15140878da300421e5427987670692000c01e868f00cb04e427184e5276a2ccc4779388807b04e43ca83490006368c3b38765264a356437e8545021e21bc0108b612a021a3c0af926f007a05849c4894f083e138429584ef146100f62028003021e21bc09c814902da048c094815725be2c9c295875b064633ec06d8d25007a32fc64e806519f1057e1a4800310de1c746d5832303b5012e2a280210ef2093c3ca84f30dfa368c09c886f021e525c6ac93250eca0d24001804b0e3a36ac9df816d024604a413381db117e4b7c518815f2bd1099e38e8dab0692000c2a2810f292e05ac133849f098a5ddc4f6404b82d60e0c37e804b072206345e48b9316160b2c61d42678f2a04e41a480031b461d9499294970a8a043c43786fd0e3a36ac0b6854f1e064b7cb2b852b126a3374656424f80420794127807d90de04e46d187930a8a00841a483a30006033473e80d301b223bc6d5816127121c5426f833d00fa2c22127d49710de0264ab490230692499c10cc003079107962a2810e83371514087819b052600841b587791b4604e4a4b838318661bb42b481e516c2086461f87d511224b047a78baf2ad20f3210cc19b02721de414981e516c22bbca4b8c330dda27542a287931ab24c941278baf06962e0c7f4834520761c7485941e5a92e30cc3768c150a622f749f48c551136047c4249389169630820cdc29300420dac3bc85650432368ca4b83831b2e066c3c98263062e0b4c11095f104ce07943a642d39b460e0ca4b856505a60f1c60d955717510f1e261949b11aa21542f58893282250c408f9389184d0b4e6cb856505a50c5e6cb85650dce1bb404c82d398722eb4609873b0df22f2a0cdc219292e365c149856500420dac3bc879509e6594c37e8d59078e526408e8bdb1826215442b873d117a31a44499363126a1d3416993890dce0f2c08f804b0336008a10cc2190526368ca4b83170f2635643b384f3175a2e840738adc862f086414980210ef21e54131831702722d84a4b8da3079a55a45d6941717410f362a283a301320d6c4389237244e429c5164317a92e21bc09c8da30a8a127c25e84b10692000c73e83a3155202641ad8221243221c40ed8c1d117e05b40af4219852615941b58779061a047410c87951b4604e4a4b838316c20c5c25e84b1079e1cec7a788a311261d341258a75079a24d21e7cc2718620f361a484ca862f368c1c1831710a64b047a78c39282e2f8a18bc565296a15cc61c8aed0a1a142c7a78345114a201c18b82cb17b508663c98779052613cc186811d098e0f1c1e6834900060c3409c886f292e4c945b09501126a08645c0923115d90f361869627027221bc9928b612a0208645c08bdb27122bb40d082cb25ed0f1e1b586ed15ba52d442a85eb112650442a3811f0c4e4e245ec42938a8a1de4087949713b230dc14988711ab20f346224293a92e30dc2a2810f13b221bc6d18c3d17660f1c3ca8c450df20e8c06c8293096230ba1e6c86f016230f40b6812302521b7c5938b871c9a30ba1e3d497186e368c1c18545021e04e461e80210ef21e4c37e93250ece2e1c5f080e7059652d44298855265217ac1e3873327ca4bca1e3c34106ba0c4c0d08af2877b36c4a698d6881330d6c04c43b9ad722e0ca898bdc874f2f7c6c68c42870f2f6c61c85d915010e0607980fb1add0ca6a409148818b491c367402f824e04bc93480a1119d0086393838106920084062802f0e321c943898503118a0e1c1d383290f2a1b24300827f02210e9e1c3802f0e4e1c644628349000600841e485030e261c941c085910be609fc084821724cd0ca63e0850311ce0ca42ce4387805e1c9c38c8503018a0d242fa86030f2a1f04473832912110e06392810f00431c640104363964e28e2010c7270041037e1d3816a804300bc06f87c1018a00842f9891b0b3a0ee41a4802f0653) (q (ReplayFast.packedGroup 6 0x110c2b780b704be05f496f95b50b22186c08280cf12164d2a082c05709d25b5420182db230a5edc4c5833d08f1015e00a805721c1032e034809900c600f43bc8105072a052c0da8b932e92032a0dac395029606d41f58c9e836b0e540a58c8b17fe0e246448701036a34f498e8c9e836b06b449a873b06d652e453188a318a6224c9b9414b8e0205140bd81872ad205f412f80c907d634f45bb814a82f70dacad78c00829732545cc8c71165652e453188a318ae17ac168885a820b01a40a2809900c61de4082974907d64c740bf83830296062c0bb8be1170e30bc622873f0dd630920bbc36b0afd052e49a818b187230dc5c095f10dd630a2082c099007a330468a40698132018c01e80210ef201a40828177188a2ed40a58c390cb62f8a0a5c09900d205dc61f8779004200f4031814b020905de3bc8021007a018c04c8069020a05dc2218263031205ea0c7c27301a905ee3bc803d00c602640348021020a2ebc6c68bdc82ef18b41b59803070d04161b58a871512063c5448a87150629641b5853d0886098c0bb8f4f114622a4449896d286246dc3738cef16c61ccc9fe8127172101a605b809900c600f4010877900d2041455d8ac102f62ad4221818d046d05ee55d818d046e0fac98e8aa3155a128ca0b8a78820b04140c58c94820b1de40c595af11a6322c22180cb830e097a034c069020a062c0bd82bd0886032a0bdc36b0e7630046c681870362110c5ff4105831643c2065c187036101a60348a65071a1be455c8d1508860fac98e8ab3235e2a84555852f094650e453b406986d61cec0658a61257e14241c686f9114a229c4558aaf100e20f440e8443078208dc08280ed05522944539806924261534099851102fa11f406c8aa681971cec065889125824afc0bd40cb8e760dac12581b514be4afc66188a907d625b449a883b151e2b0c26d8d39269102de04c8063007a00843bc80cb016e0d441a1825314ca299c0bdc17b14be06d622180ae82f70dac297824b015e226c1f5931d12da296cad28a5c816f0dac4128821016e05ec0c7ca8104962244960879882f7208441280b714b21be4541873b06d614f40bd85771146224ca1886e70e6651845b185290072049c0bf817d1db60e8a0bdca5902ef0e0c1cb8901149102de1b580b7068e110c7078bae8297110c0c48262823715bc0a284cb037a4eb41ff8c6e81d703ac55a8aaf149e06340d883eb263a24d40e08aa481d70d24001836b01d62aec5398a5115722cac9f486ed0ad2224444d922b25822124285875d297213d43278aa70d9a132c267936081d714bc0758ac114f23154a0b818d023e05f49c482370192052a075c36b01d6295453b873f02360634a5a81b107d64c740a5c3f3075d046e42992c129720634555931d036103ae2b0873b0dda59fc3eb80af023e226c9c4931d07e625b41d794b481cf2a24534873f150e0d2400182f91502127c9f48bcd0d99037e07d81011a89032e97680cb007a018c1cd834909d20a5cb588ab71f49032e1a48003019602341e440cba5da0e6c04c8701028a018c01e80210ef20d24001836b079205f49c4934b2f4e499c3669023093e216c281834f248a07ec016809b06a2052c0118394813728a45128a21166e28aa04cc79300c700f401087790f2a026404d857516ae163c0c08767013e032c1af8062819705f409f8527021201b4042890d15ae04342b884dc80c70d24001817d00120424486816d00c5027e4b381250316099a04dc79526f200f404d8967024a062c0c4811c81371e5404c83490006056c0c08767074205f4291800300422a7c934868f0ae2424204cc09902f6050c0a2851d0f2a1bf401e8021013600445ab80c9013e1ddc127946504365d6408386f3051a1cca04fc34901de086204dc09902f600f4010809f0ab60d24001809b0196138c27281dd271200e41b040cb82f604fc065943701be0774270957707aa04c206fc0392aed032e001855b084a0d8427081dd006a55da04dc795013e0d2400187630aaa026409f85270a3a1bf401e80210136005c662843100fe55dc94381310e6e4e9439988e703e2177204dc099028a04fc0a1817b0196027c3ca87630692486c2ad8527092a0084b9580eb0006155401e8779013600340668f752aee4a1c09880df030e063407389670236094c0c740dfaf3a08dc8a2818b281d026e001867701b606d4480809b07ce05dc06f823682ef061c0c680f326c23a3a075c11d01d6036c48a809a81d7000c01e800d019a3dd4abb92870262039c48a87e481cf00f438e835f2ab2071c6ae858905e607cc1c080f301d6372c1178d8a813f02640bd85270a461e5437e80210eee039c24684e3285615c49c4855d013e117c33b8035121d039e3ca86fd013205ec3bb80cb0692002429180e7128226440ee809f04365d6489b925f0de61172073c7950dfa1ddc00181b50922497c22e871d2961032e04c817b028a149c28e87950dfa00f401080cb05261ddc073834902ed039e24f802103ce077412380e728ad05de001849f02ee15c40da8471013e2502149c49f0f2a156c3b18349092a000c94381768197127c06480c3049e55dc1a484330072000c0658c50849f030c5ab80110dfa1ddcbac821b0de61ccca31835e81cf01fc662409981621e5437e803d0ef20d24001824f01320b4c0b6817f26f2) (ReplayFast.packedGroup 6 0x15141a4800300120b5cb9a8e191b3a0b542c685930b2e1bec00a800f04c25b4c0328c4902050196626815b018a134c99c400980ca006c10280010a8a024c49380090036081458a810f074211a45ce82a507a5024e1a48003003631746d1886f07460a1c0ad4065803631742a2816d00ca4d345ae406582da006c62e800100ca001c37e8b5c80cb07940ab81290246006c5af83490006317400085450e2e02840a3951702a6249c2348b9d162a52ec43782a502b6070c0d080650182334c049415382da006c62e8b5c828f05b4000830281431c5c0a9816d00363174000854502ce504c181854502a6006c62e81670a560794094812302da21bc5ae8b2725be06c418f4081aaee4cda000c35d0a8a37241ae8545277e0d740ef812b024605b400d854500024f2ca3c87310bfe5ac481186f3028e1b6c91a815a80031bec38082d90a42021c040801b06ba00042ae80a1089607440ad40018df6076430194a10e1e242430a800083b31bf400d95c90e5d06f664b81b59b4600243bc8ac9036a0d242aa86fd0e0e554497f8ab72aed06d63bc916e8363246c6dd41638312259a004c009036204946d1801102c6259a0d8c009024a2a6c00481250362368c0c596b6836300245ef8c41024a368c4b3865b26f25a220b1c18908d100263bc800922dd041656485550dfa554413e8ce480131de4004806d95921d04b86861b0dfa368cbbe93790b3100260368c7500121e343c3877915925c34082811f02c619f417d89492d16161c54d97231831058e03681050e6e1de4004878715921d04b8681630de6086c6d18181019234520b1d48d00223452082c7792aee2b22036c779020a058a004c06d020a1de4004816395924a1c2ad83610e825c342df88f10de613fc008945480db1de40d886fd00d900260d887790dfa368c004806daefa1cb2004c7791592002439b9576801306d4391816303621de456487410aaa1bf4b8680092aa25504409894911e2571c2eb85d500da0ecc26e858f150a06049bc846904620274a5d81f301e6200c6e083111afd01b6218801109c100260da872302c606c43bc8349020a2b243a085590aaa1bf4b86898100da11a40049353037a15d41ac8d4b2746003c16d82f4837b1de41e8945d2976046c15d83850596433a036c171245e4de497d9435282a01b4325400989ca091c0de8009028a0f44a5d920b023506f6bf7852a836b06c43bc86fd2efa1cd20d8c77915921d04b86874b0b6e06c499e817e83631de4564970d0e82186c4848da325f5058e75e812d0297009c61e412d86da046e60497d6820b1de4564855501f6000c0ba402786ea009a080cbdf06ea310207dc34904e23af205ec7670d0902663778b6280c7304c0908a7a80af1bbc378890b042a167201ec10916ca0432016ce1902c5008624f846f03b1006e1a4801b01ba015c01e802d0e3a018c3c9809900060e8c01082d502fe0604291815b24d203bc92f80fb0739008639487150032003c277813f2fd6485c426937504f1006e0318057007a00b43c9835f013200841a4800307460cac0c09435245e006c05e815b10f2192a07dc3b903120cbca738b6c81cf05145b1812f02364f8a05bc2f9097a29f2016c057007a02dc38a87290132018c3c98779004200b418540df81be03ec08083db1a61026e0c4818d143900b60a2802d01de05f2016c145005a05f2029c1b101ce284a016d2690692000c0a292b924ce1b342c8927b005a1544295805309162a4cb28402da26e0d24001836b02e248b42ae811f14da147c277875b026200e421b8473005a026c082818b00450416585817b162102661a48057007a000c04c9749018e085ca94835f07920844036409980ae00f404c829881d7049c5b140e7846e05ac0d89125139502de1ac80568133015c1ac80630006056c108805700421c543948099016e195c9c48991030207f403f80d9051604b205bc657150a50d499581fc8133015c01e871d0e521c54031800302b6084c108802105120a1c14086cd03fa026416a80b7006e00d42e096a90bba1674abb88e28197147c2768946816f000c0ad8211119d026600a800f09de1264045406983fa0cf4521405780d255a43bc8021007a018c04c80b700d2015c065814506d604141f5931d02fe0e0c07380eb02962ae455d8aaf14a234f4ad7824b244652e20a5c14b037a06d45568a79156a139c55141bd949e291c52584e7149906d639d836b036a52e40e088a3126a224c12541b586d62a9451197990495052e5608a7714aa2a84555873f0dd504163bc8021007a018c04c80b700d2015c065814506d608dc0bf8383020a34540a5818d1501052e0c68a6905f2494c25e811f271229f2082cab915062aec5578a510dda300c154960481970d24001853d088655a444782370dde06d43778701028a4f8c2b7853d09d205f4bae88db1026041202bc09900d202dc03180210196052c1a4853d111e1bbc00181b5028a1c049f1805709d206f48c2892b269506f61a4853d111e1bbc0019569036a051438093e300ae110c2b784e9037a0acc40981dd2f6e262c20f818b08f2098a0eec53d111e15bc377975c837b13a449584030a0a337c46d41b58e025a3c0a2856f0a7a13a400196450b3a111c2ae98050791052e034814501321c0406593e3004214f444786ef00ae018c1a480032ad2))))) (q (q (q (ReplayFast.packedGroup 6 0xbc47280ab19ce2bd4a1f815300c2048409a864918ee039432b87c281bf006c14380df267a05f206fc3490426000c00d82890d9617dc05485ed0b3a0a0414386e70dba0e6c1a4800300361b2c00086cf093e196430086030bbe1a2c47280df119a072c82b91a71db239e407c94be81bf02ac6738af5287e01844f087c318ee58ac04840abacd65eec3bf8785157102a600d8f490a7a09ba044c665131251642ce402f8036326c96c8f7a801f180c2ff85f50c0e0d6438b87210e56006c0078c97146e02a4bd38d9d0f81003e000801b001e081416b8d9d0b2e05fc8a0817c801f006c0b3800302da003c017855d11ce2a1419182111b71003e00d816d02ce000ca0a91d11466085c00781aa80cf000400d90ef22560d7c570801b038e000c00b8e590a9e44345a780ab0f6248ec0c98fc080af0d6400180df05ea03aa024c00300363afc7748eeb0d420fea01cc01b1cd2387c1768e02804b00041d640178002006c01c806700920d7c47280251cf2037407980171b6d012601c854100e61c0401c80670bfa05b42a0801b0e625ac402940258072019c2a084050002000c00d92d906be239464d8065234a3f9473c870f2e02415c0128db70856463cabd9697247a02aa01cc0010c0e012400d80570e5e4d7401c85410e5a003c554403982624cac01c890e801f003c001830f0791015e033804902da150400080030036408c0448035010a04c402b84ef022e1b4c20f84cf09aa14aca1086fd2b690226024902300360004a0a85410006077439a82fb0125019e024854100360224811806703ba01cc39a41dd8a4a26242df890e8113000400d826880cf000c00d80010092345c01a813102da150481180732442323439a95c907ae50842df8e38809305b42a08001003613a403c8de5274a1bf491080671b76167417d84ff07f2243c16785dd2f7a163c02b40178002005c303842b03ba00d468b80892ab2012438792aa83bb17f430385410f8a01cc0ecc01b2b2e5a4c7bd407380020d7c9bc80ea802f000400d80910bfe07dc00b959708b23dea00bc00102da005a02bc1710002015cb1280790dfa08c202bc001003605c40ec80030a8201cc0ee87350e5a4f640f882fb02b649a42ae86db300a188410f94152aa2015c27f83f92eae51d4ad88b1e83bb000401a80030dfa01e4098815b061e2aa20ecc035000202240488d1700924aac37e80788357006c09880391e06595c1238dd10545063e03c856f0006006c0008de50dfa55440c781b503a606ac2c7815b050207f20e9c01b05bd063e03c856f00361bf4aa88de50006056c0fe81d30eea0a040c741d3af7a23c4213418f83fa000c0ad856f00361bf4aa8853d0e5a00042748a37266e1b2c0c795210bb603bc09f80e9269613fc172890f2cae0c0434789f0835701e4001801b08d2056c0fe8ce305024cdc0778668831f006c519858e80f3006c0008de50a7a15bc03c81ab05ae0e8c0e9835f04320a04108821303fa22244a0818f16c64c8c171801e83a701e40d583a3003614f400187350e5e4e6c29486f114a6084c1e4418f824e063a0d5c53d003606aa03cc53d003601e40d5c7011dc603ac39a407980360614001815f23aa474c03c86a1220501e6000818500f204944b3890303160e9a0afc01102be06ac9e281d3031a26e20e9c18d2f6906ae0af8011000229645d781890365057e008800102be06cc12d85ab072606245ee415fa78a0e341c2818d139501e6001801b0d9601e46f286f1124613a42b7815e80f3000c00d86cb0da615bc29e8de509d201e43964185800613a400d8c971bca14f42b781850e5a1b4c3658079a452254c3a283e1226e0dbc03c41858006325c00d8de50de2248c2b784e90d96057e10c980528a1054e5ea838a81d702b4004834900061c840a2870100361b2c075856f27c6175440940eb8e42000c00d86cb20462604073c6cb028a05f4ab494690d1102b600487210e020a541a480ac81bf05141908399030a02ee141815a815b325c0a2830d003605fc19080ad017614acb588d2919b23414667859f0b8e0bb40d58cbb27b2328a05dc51f00a502b60a2956902fa000c2b7815e80a7000c056817080130514029800902fe0c6c19b40098692014c073801b0e021cb42fb860125da0c6c19080bb00120f940fa80a7197634b41788d048013180400083eb0122002205dc145017605f2004c01b040a0e3c1e9800903a62bd205dc701028a14ac00d872d0c024cec001926501761b3a029c349028a05fc190831b0036000c0298c97023202b6046815a80a7000c0b680e700361c0439680010c02014c2778557023204c401c8473014e33fc66382ef1a3d014e00080e72702006c380872d0c023e6c0a2817d023e177c046852b26720fbc93284cb263a037c056810300a5037ea1f8c7719ce103c06f857b04bd039e00d87010e5a0514274955901d62d8c0a993e3011a504c01c84190692039c201801301a90746ada863f0ab9070e36e872104a906c6114822a82af16342c9860882a7006c274853d04d62f14aac41478a7a3472022c04515e9040e70f80f31aed03166f78e0505da388a000c34900060f2400094971b4621bc81191408143006c1944093843e056a032c01b199e34141708d0e802b5ac46de400999da002418282ed2091002678a82ef1e15000600d8c5d0002) (q (ReplayFast.packedGroup 6 0x36341658c8b06ca0e844068b931032587a015c20307060034000800f00420094004809f0056301401983a102f500ae0078203070600340008021004a04840048013013e006c89282cb21e25e5c1d082ab173100961b58ab914e62abc9f482cb2f5a2242010c34300120e0c00680010026003c04f818b00420634012802914ee142453c83a10336076c24f94428053080c1b582cb06ca2044405896d112252d49f4849f095e510c555402187060034007818b0012000404f820306d629c455982cb0aca0d940c68811101a202c11b896d10322244941855f28462a3c51296411269003e0098001001a0024a5d81130692002464b8383001a000400983a12976080c1b5802106865f6c08d87890f1a0b2c55c8365101e1ff498b880705722174189818700b207340cf846902122c5496d800f03f900861a48009192e0e0c006800100260e8493494bb0006080c1b583d115361e1c2978561104a2a1c5f0812105960d9440787fd262e49b4403830710ba13dc1898d150312016402081cd07965b34088810906c2101406484dc80270024009839f192d004e006801b0042004c811802903b2565c2c691930736087a014c02100260d643918072804300241a4816d00420c841ac831b05ea02b428b805280430084032808c80430d2400b816d00020034004801b246e571c01488290e5e58fc0ab401380363dec18d8204801b0d2400682110ade05c4097812701a900361a4802100f200841a492690ade13a4004801b08122d1c8e891370026003410a809d0ed221bc29e95510b1e1cd4473835f031e022c0f883f9163d0086015801b069216542b784e908121dbc48d800123a2554447385f524ae03bc2e797730a7a1d043108009000615d42c781e90b3223940b8866909c613fc2348021233100ae93484e90746023489b8099300900661668597043e006416a96e925d900a600d811924d200b48e8855d0e82464a004c02f24d20d24001801b000200a4004816d00565054343821f0d96165c31090230c06571c3ed8073193500ae004816d005e49a4274802b05fa571a015c53d09d20d240148001003600ac4938c9b00f21c5c02b9670805700240b6802f24d2006c377802b10c61c84c0287ba80571bbc3788349000600c2004c029005e0d24001801b001213a42b78b6301321bc401595970e4200c60e980788057464c8e84009805200041a48003003600ac365805d0c0617dc0ec87212ce21cac004402b805200bc345834900364ae43438013003200ac16a92e92b2e081457080390e4201241fd8f93094a404a015d2b90aea00bc95c82dc8053006c02281b500ba1dac3ab802f008a017493481b50ed61a1c89b80a10692006c00186d30152071c0009415012a006400992b90d160b5497481fd0052029401580c5008600c41df80ed11f60b12021d28d084a24bc3e3402b8692000c345802f24d201140da805d25721a1c04a876b226e0004a0a80a100361b4c05481c700320b5400992e903fa00a407380a501c626541f580de805326144a2802b0052059c75b4029805200ac0b38cbf1f5a3ee47bf8409033204542e385a1008615c42f2928d10ce3ed41e1879682cf0bb481587dd21a900ae784846d1de500a601580291de5039e017804500ba49a40da876b0d0e44dc05083490036000c36980a900264ba40fe801905aa071c0009415012a4ae434580a504ca03149c480df81be4a3401840dfa5761ecc3fa83bf29e902961a4800301be039c2048571251a00c41df80f90149039e6578cb505da32c206fcddd1bb60bb46f040a5858e1fbc94d80a51bba4b346f440a980021a1c93481b50ed644dca0a801900264ae4a7480a906be23941b982d5190e075c47482652ec902a60da876b00361d5a050c00100ba1a1ca0a8019001a004c95c92690c061804492970929d2495c7ac810b0cd205ac11b812126f2180c000835f11ca0dcc16a8bc31aae3d2c6fa81ed046901761a48003003619643654045800200bc9348349008a14f40c291370c0617dc31080a92b6a0024b384045800200bc05083a301be145c02e8091008901761a480030036180cbe0805d2046039a022c0df0a82339c00080ab287e04840178af5008a01840b381790bda1cac18497371e5208740e48f0c82f30d2401780a107460514001801b2f4e1b2a0b3c3490006006c391871f03ae355ca7586ca81bf00bc05083a30b2a006c52080df2046499c16e41358bee1c84b498ba681bf006c0048730814300bc5c480a125da05e2050c02f000203ac1a480ab287e0484001801b01be3f7c1f5817f014e147429488c7014103ae0bf85230121037e01783491712000c00d8df91ebe3cb477d802b06d24ad457a87d10c061ecc36592bb25723ac2050cd191eba02460b6941523a100be048802f0692000c00d80a112525f0400493930e5637ea050c001012200bc1a48003003659c4365828925725f1c0c140918692000c00d80910d960a2407240918e4200be1a482130036037c01780eb0c0618042fb870f0e3e000413e80a92d265ac405080ab19ce2bd402280610cae1f0c9c280908143006c0ec80a1119a047c13f93bb0cae0eac19a802307a103ae06f83490006006c36580e5a5720602017c01b0e5e037c1a482130036180c30085f7000209f44c48731267a1f3c01784752e16060a017c3490036) (ReplayFast.packedGroup 6 0x18e0318c1317ae30649298c14837b00aca9641b1a82a003a0cfc51d0f261bf4980819d82be05f20c7cbdb06ea30da0abc6370361052e51781b1131104b60ce811081c313b42c985830eb5024eaaa810c81032b6c56c818d031625c40f28a18804f004c0134075a8f24e0a013c01702962f840138779192e01d497a81bd073e52ec41282cb0126472c89a80812195024e64b814b012630f2040c18f0d4a038203ac53d0a82151428e81ca80571554048402781c205340138c97037a00ac3bc854501c231d461e8be109760e7c1d0810f10de52ec105812d059650ac9a6807521a500ae64b8779266e1554a4b802b01c231d4040801b192e05343bc811f004e30f4b45869d1832024c2c34081992e1de404080d7824604a451840d18252048c06880d72b3e23ba070c1010299024e04980df1535024e0ab80e109e2408c39181bd0ef20e8400992f5001e50540494157992e04b61ae8b1506b652ec0708723029a1de4ae5812d0202009c5f082cb02ae2e74bc282be82af0c5400740e181c205341db81cd0e56055c30381bd0ef217f42f98a37029631041d0835b297606f4aa58b150ef22e7443781a1054e043c009942b25ea1a8a0a5c19f029605320abc14d076e055c0a5c14b0249055e0a683b701c2067c2bd835b297607340de8be105960e841ae815706b60b5c58a94bb0e5606f45ce95190342043c00984e52085067e0a68787020103860e681bd0ef207442ff85f5146e067c1d08013258a03820e8c1bd073e0d7a0e7d13f09f107363bc86fd0e5a151467297c71b76072e0a683b7005604040138a87024205341db81010056004c63a8243004e1a7461e8d152b1e30ba04bc58b2e0900060008096839300041ab41c38002070a0d8c0010361053e000814e836b000489141ab800209420cfc0010481067600081ce83370004119419980020c920cbc001047d064e0008318831f00041da41858002078a0bdc001131d05e600092bc82ef0004acd403f800200fa0bac00121ed05ce00091c282df00048a1416d80023d6a0b3c0011265057e0008b5482bb00045a9414d80023af20a3c0011299046e000905282330004735411580020ac2089c00123e504160008e3481df0004b6e40ed80020bda075c0011685039e0008ae681cb000412a40e380020e92070c001032d037e00092ce81ab000498d40cb80024b42062c001237d02b600091bc815300048e440a580023fc2050c0011ad5027e000912c8133000489d40958002341a048c00102e90236000824c81170004866407d800240ba03cc00121e901ce0008e7e80db000469d40678002392a032c0011b2901760008e8880af00048e04055800236fa029c00104490016000800480930004a4440458c3214e2021c0010f260012020c0010f7d00e62db81368067000411286190b7614e42b8814d01f652240f5879303a100c629080ca805f00041a68f54805b09d4070897909862c0a015ca9b186500a6000876d0751009613681b280430004175401b800205ca00ccd1519ea30f200bc0010ed9004e000940080230004122400f800205ba006c035028d002614d83bc800712fc25e812480030d2410c8009001a06f4006801b0032003c01095cb001a368c000817f0a3a148c29481811eea00445428091018e0d240068001001e0084ae5817f027e004400b851d1eea14a4542816d1b46002400196250355004600d960107562b82007c009001a368c007896706aa0002007c00d003601b40008021004a0aec0068da30036003c9e2825f087a00449c280ea801f003c000800d0756004a012c01b041e4b640ae40138692000c00d91031d1a47547fd818d056e189c5e3899c801f0084000800d0036368c00790f1179e3014a2e83852f0d003e000818b00120004010800d1b46083400d942d14ca29dc1c2910322920aac03e8d9d207e2952000c001001e004c0128021801a4bb2009c0010042003c00680290022004c0d9818914b100a6006801b003100860008a83072a003c5d780138ade13a40468170801f003c00980011505004e00780130729003e186800d0036003c010802b0c5a2f84622945d005100ae00d836b180205dc39c8ac88053003c0a48021001a006c8928d8d230631145c38b571a290086007801302920c34006801b00320e1a009c00d0036004c00cc0e52e19004e1a38149061a003400483490006006c03c83a702be440c8ea91870d220d7c8ec81f725723714084811c801f0c34006801b001e0004540801112b6004c0af910301f23a32009ca69061a006c082945d2e1a460c4a48a48801f0004278830d0012259c17c849f098e12bc08e944314fd00360048383001a0004009800f013e00841e8802500322a0417c8a69098e00a408e4019801a0004009800f004200941e88009013e006c1b5853700322f6c61b8387059622f4b3a8935074202449c44019801a00041a4801300420f4429b800f004a0d1c004809f00360dac2b08121005618b46228be107420b2cb3a87ff01223d4c00c8f46805704842b08537068e0dac376819d03121ffc2f5926d0592215444b8067296a1a9c2a3402587a22eb45d08bb314b214bc2334021801200340008013001e027c01080550316295c5328a5f282e063424f84af046e510c52e402180120e0c0068001001e027c101836b06860084012802b17fe))) (q (ReplayFast.packedGroup 6 0x1de3ca800480c3018c15d82ab1335017e02f801700c5017e121806100c600f402f818b152a00cc4b38389055e004c545405f81be017c01e80630316018454a405f80c600f40c5805f151e018c01e818b19de00cc54a931d00260ebca0b4061807a018c0c6805f00c1018e031804300ee2ea401e8c190aca018c60d8ce70e761be404489cd01be004c6cb8c0f263a00a40f7905526b63a1c5bd408980ee2ea460d86f9183200f40c48a7b292e368c6cb8383034e004c6754077983200f49bc81452ad24bb460d8ce717ae57c45bd838300ee27340c48a7b292e21c41118c1280ef00f4009958f181e1bac01440639832024460b8027007a15bc2b88c131b2e303ca38885511264fa45eb40618a8a043c4f3405f8a8a00f408780ae80bb06344f2405b831a279a01fc18b007b2fac01e8c59182a010c092803f05560aec5c58b5713c500fe60a8c57007e2eec165838506e2053439e971918ce205c40c85491016224c3a783650c4a080c0ad403f807a4de462c403d98ae305401e80df18a60e241248509224a047c5dd8871152100f61b6814c8077062c54b4039831a26f2019cbeb031629aa014cc4f1822062c546818d0a8a043c4ef4025861e233a003c0690066010c01c80110c7a28bc31b8333004a001c2a081af0e5a5ac4014835f007a00ec39b943700a60e6c19f828304f500ee01d80ee807b1b7409b831d0ca100ee210831d036e0c9c295805304220a145d886d1082e00ea016c03f01ea0172014c011145e009400380390c6e06bc199863d0066010c0148d0b0a821cb4b58802d01de04dc6d991b2805b2bd407094970de500a62a0872d2ef2048c094803d2551001e0128011066618dc517863d007200cc021800700b619ac35d8665026e379401485451a1604440708af5005a403402b82e722b100a631e960700a60a2c144827b0051016e02180330072004431e8a2f004a001c368806100c63794b03868b00a600a403b805b2baa1d6a02dcaf500b6017c0da8199014a0174a2080a880ef5bac26f402986be053c01481e100be016a031c6dd1a1615140708af501de04a409188df02f2034426f406180220ccc00380df0de500f61088052800f00cc0088a2f004a55a400340258066009401e829880bf059c11e405b95de2bcc5748aed15be018c25a9416807b0094390872b00221b14300863d007200cc0218111007a2bd40a68ce718ee017c0d9822d06f6284a01ec0d516be4ef2012c025007200442f6894b145e5b042a2805303860844094857880532bd40558ce7014e01841a98dac804b004436286010c7a00e40198043022200a4012805a8073004431b8a2f006600e4362803d0e6a14f403b403d80721aec3628333145e18f4019803d12960224b3b87230ade3f5cb5f948d14da0d7c0db95e681134cec0dc8006807b00e4019819b0d8a379427683410d7628bc31e8059008600f42a081bf083e1cb468b86e711b203bc0558c77287e159c03ac5330242073c099852a807b01d40074039866618dc517863d0066010c04480390cd619c435b86651a16379403b803d0e5a0034007403d9bca1a6446c8723011a10c40078d1700a60a2c01e408d80ea03bc017805315ea0534142819080ef1cbc46c8076807318dc517863d00661b4430085ed291e252c046835b18ba04f401c81c30676048c09480bf29f502363008033011a1c84aac9383001d02363008f492706070c0764089945e00cc04486d10c0217b44a584ed00a60844046835f02e61c7c13f81c2811b13b42a2819b2d8209dc0e14089866618dc51780330d6e19940038de511b201dc0cd835e80ef06bc03a80e48067180c0198069051e014c007828b042200d451c40338c061b2c01980770fc25214301854502ca4f2c64686fb291a18d4a6340778066180c365939b290a01dc6f280890c32014a03bc6030d961b440199485191a147403b808d020e06ea046c60300661b2ca428c8d00ee147402192dd158501de3018b3b0d96236403b820113a6039203bd4850a823232019c6030d960d6403b80330e461464a2c8069129602442aa88e325b2003a03bca2f00d303ec02440338c061b2c396949f00663bbc06f96770b2601a40bc807701b25aa424e407782f202343688b4d00a60a040fe8b65148601dcbd584de811b033410880a280d3180c39686cb293e00cc7778b4d0da202341089175270a137c32b97ab00d20a72019c60300661b2a021c6fd0f26010c07586030e5a1cd40959685062a55da095c12b00a5059e0c5819e8257010c3c986fd01d6180c39681bd0256059cbde86ef0cc25a840d8821e82571e4c1388b51025503ae0de80430f261bf40ce80eb06be24a40d5949f033a03ac1af8793132506460c882e905fe3eb47e48e0b08363f320c8d53105ce3bcc77e8f01083637b2095c14d1d0103ae0ce80430f261bf4075892d0e5a19b477c40eb833a1e4c39080eb2a5a1b2c3a0820881d7067439081910cde540c07581a900221bf43c9872128f204ac08f866d0cce189401986bb197a18f408892090e6e5994932866902d625dc4bd819512f103ae0f287930cce198402186fd0022527c09b80ef029a32f4336866f027209c4295886f01d64d0a0cec0432786196435b801080872474021851d0339010e02180170f2601220a7c8e506be053a0cfc37b2c45010e0cf82570085) (q (ReplayFast.packedGroup 6 0x1861fc802880bf1504014405d8f02270a02ac6070051006e39b801a809f042c00c404b88ca5612024c21300a500b655c837114e500ae01680c7021a00ac052402d801e00b40888035018602a40864045972603dc5cd403386f20002016c0af005702442b7800f006a041c0784027950206246194023800e604a00bc0070206005c173802300a9005e6d490dd01ea39a2003c061000e053400b95e11879001e00380270ef200ac0148601005a3f7c0df84db0c264a840d78085009d00b600c8027005600a430087790066054c685802c806700640c480ab000e0c3496a402d831202aa015c02b096a004c63b402b829a009c3bc83b7005a4c7400980df238e31dc015943e805b00b400c81890156001c96a402d800e009c3bc8701028a037c0168019031202ac2a28c5d1a164f2c09a402d81be50fc0a683b7004e1de498e8013238e31dc015c04117d9001e0138779000d00860078035019500564878028801b10dc01440018022014c00988f500020534024400180420054363800100260032010c015022218643628ac4802b006401080ff002a0062011c14d00590086032806d0472028200ac0f300cd0036085805f0b7a0112004c04f001e002401a80150066041400680210f2a1bf404780130196016c08b90590e6500860258009001e00cc010802b009e047c06f938309b6043405480e30045012e0198021002a014c0278009001e012c06f93830c02136c08686cd24660a0c0eb403380420054029800f001200d40358123018200cc02e402380462bba02ec0090042004c0418015009e1e5437e805b1166025c962801080b700442dd808a80430054029804f001e002401a80210246054405c817c8043003c01a8105001a07540d1870d00410056029804f001e002401a80110c3252144c4805b002a041404f40158022521430c8989006a0544b6080152201016e0278009001e0044a4280530c32262401a805b010601ac048812302a2056488080c12e9e024a02dc0df009e003c008948500a61864015804900b6004c321402b805605e489b80270ef2003c004803500a603c405c893b02462c3c02e404f8012066c1af805325da55a49bc804f05b90026052800900a602fc1af804f1b4502fe02980a5009e4bb2057c0a500a602b6587815e8013002405280a980a6013e5a280e680172c043ca400980120294029809d0152002c028804f028205a447240a9814a014c04e8009001e23bc97688e48013029400784790032044406f800900a623cc0638b4900b61b1c008400980a60024008861900264b12004c02708f2006405480df0222127c07180a5001e047c04e88ef00122bcc5778a1d15da1bb4810928a815311e49178018814b042405240a7abaa0a0c052c6690031026e04d8aef030e289a000c435000200a2051c0ad0762465204fc00d03a902662a29534811b01049e8408b802256ec02940618086009a00cc061061a006408e406389de290a00cc01900c2022c031808d023e0c344e28371070a028c0b5949704a6503c96c816d013e02643b287670e3a44dca96955908c60042051c11f0ad21bb407e408d938a0dc40a6830d281e0d0c04682371a9a05ac5b195cb02de1c7404f406384ba018c046c1390a8a36ac0cd816080c721bc058949702d6022c99280190f16047c091812900c62c9c92993d12cfe265c4e088410a96010c41c94b7138d022e03080190116062c0578237292e05ac2978565011a0dec1a1822700821ffa046c2cb1395022e0308019141a037c3af4061803201849bc81b30116062c3c580af046e272ca4b816b2ede494a045c01926f206cc4e29569133e28341b895af002e05149768383002627bc0458891258252e44fc80df02d602442a882c3166e00a2045c01313de4de40d987a90dda037c0b540619352018411b818b136501864d48019134e0dc439e9497002e26cc0b580af0a5e26e404580611359022e4d9949702d614bc4d4801906e222f402189028033022c50989d913921cfc00c82371416525c6d1886f02d61584297808d136e0e8cb5982591c4e004c25189f2811b006411b8a0b13b2022c509956913460d6c6d5823b024628c400989fd038227ca00cc1490031022e051823726f226dc4ec81391392022c03183430596027c96c92f28117022c051819b046d022e0518237011a4de44db89d9008615140e489c900c65b4c165808a81470a444ec408da64a0062043c3f70051018e1b6837b139101862b8817a80bf1b34320815a80bb001ca0a801100a618dc10f405b80ba017c9c1812d000e50540ab805a80bf1504300826880bb001c811941500b7087c029403f832a5cec34697ae807b10d4014403b810e00a201ccb19005100cead08010805300ec0218063007a00a41fe8063005200f40198545167a0172019d379007500a601f8063006600fc01d8063264a525c437803d002e2dc45f480b1002614bc5f2947110a620e46958029019200e201fc03d00be018c01f805a80bf018c3c6803f00be0e1401d818b031a2574992949700c205ac9f493352e3100fe031803f007a037c00981e500c62a2c5478a950a5e0dc445e405f811a018c01e80170026037c5db8bb9097652d442a8893174655845df403b807a017c03189e900be018c00788f30075023602f937917e2017c9bc8c5b26f2018c1b880898d16) (ReplayFast.packedGroup 6 0x1340238183093a0e0c327966f2762010a00bc02b09d252342b7853d2ab2222401886f10e1a03a2006c00101e6007c01587730089000600680170272000400b8139027e008200bc0130056031c04c800d00be007c000806b011e020c00b804b00c2049c01940618df6001caa180610e1a59dc7424061aa861c0403480670e2a04640cb8a810686297a025c0210001005e29593e309de04c47d2400d802600ac063805f009e002c0258099002e147c27784e91f4a5dec006404b8016017c0278527027e04e4010800c802f004c01580c7002201dc02f804f0056004402580d100ce14ac9ae8061010604dc00b4033831a004c00f8007016e00aa000c03300020dfc5434045831a010e009801f000e29f4543846b01be2a02016c045005a010c5444045805a01140218c44808b004c0039497005a010c61c801f0056036c613402d812a007e022801f00862aea00fc013008a01c45308a9d157215ac541800700560d9c1c688a3115620cc40e802d003e4abc55386e7087e129c2849719155e03e42b7853d08b5007e0098045153a001c55c873b150601c453083671146224c1be8081003e15ac01692af0dce55642848aae8103001c0228ab9150601c45308367115620741c6802b14a20aa4b8c4071a5da004c02280df155e2ae40218abb0e7605143808a9d000e00ac1c1839b14a202e40598aa70102021c02f807101c203cc295803709de155c0774081800e2cda022c043008a30f461f873b001e004c6108da3070621bc003802b0252048c5938edb185602cc5c14045802615140218da30706525c4378007005603c40588081191224d458581ad0e760d744178dc911de047c06780cd008a02cc63c408181e202c4057835d06b62c442848080815f03c405885451b460e0c43793bf1b92047c0948123015e2c9c76d80f517322c4463f9775007502c60098545008621bc0589497027231cc6458b1306ba20bcba08dc911de016401d80cf0822320206ac0130aca158c612401f81aa007a07ec18d14f903de03480670021038602f80e081eb004c63840cb83122a1a05ec68b0179030e34580c280e301c406540bf8d1602fa001c68b0005016e345805a81171a2c04540e98296032a073c68b040d034e345845681a328bc06540b58d1623d2053c68b2fc5027e345811481371a2c93140978d164b12049c68b08c5021634595aa80ff1a2c34240778c6e032a033c6c70195013e30180ca80970ccc06540498d161e52018cec30191007e00f80ad001d007e02580df0092013c005801f006e52841f680d1006218f4068800701ee1e543b29288809f014c0058287009d012e005804b006e014c141804f816a013a025c00b003e4f5c048401f8b7a16e4068401b80a6029c07f400b802203f4005809708ca16f4045400b81fa023c015800b08ca02fc36380930036014c04e806d00a203fa00dc00701d1002e07e8093011e014c005828301fd002e00580fd0056057400d804b0021006e003808f00ce004407486c70115002e07e8093011e00ac0788085001615bc0fe801a801703f4042802b003e02fc047809301e2014c03b800700fe0a0c140849d0ab6002c074401f81fa027c029802b011e0844003856f002203d4363801f01a603a203bc007050a0a2c0fe80770d8203a203bc07d017e19f407380768037006c04d40ff83fa002204dc53f013503f600885bd08ca0fa49bb80a881f70274023806c81ef5a5434a80ca81eb049c0b840f3812e032a078c1c7001102b602980f10302036405640f180a6004c0bf8143028a045c6d1802b03020274010806d014e0044004861903fa07e4b3892c480e301c404b80288007032c00184b30d65018e031801e81df2c9c24b40ed98624d645d540eb80fa08f41ba8a868143147429380a081cf0db41ba8af281a31a3c36680ca80fb01f406880e5831200aa071c1870055034603e80e301a10386065807101c1038e015818d01c6004c5ec40e3805606345f0800700560634a4b8bdb01b712f4046d4b510aa17ac04640d181a229a2021c0430195035633880ca81a3025403e409980765d0204ac18d005501f65ee80d500fa2b8c06d8ba506861bf40688a7306ba15140cf809501c61bdc43781391b565d04417813b013200ec067886481c70344a4b8a7281b74de406a407d80562f7406d8bdd00560ad40e380d510de35649929501174a2dd40d0807d033e2f7206ac02b17ba001c60380d515c60ad460280e3174a4f141e240e397ba00ac06d802b01aa2f7457182b506b6044c60240e1812e037604380a081ab00ac5ee80d501b7061c53940d181a200aa06acc0717ba368ca4b838317fe0d746d5811f015e3012068c18717b9032e0158bf9019500a602f80870051032e5ef802b000e04940658c430e7e310408080d1186a14bca0b817b097a15c461140cb819630d4068c1250056525c0b140cb800e2f7c06584f31ab2240c62081752b9605ba065c12502c600aa064c0dd2ea5031e06e829e81870374a6740bf81ba1382036c0dd01b500660368018805700ac00c40b9805a2a0a057c77f049102ae2b181c4815310141f24029887200a2050c4310051027e1ee8028812f133c0144093884600a2047c425005102161ea80288107107c014407f882e00a2038c601005101b6042802880d701fc014406787be00a2032c0710051)))) (q (q (ReplayFast.packedGroup 5 0xac0038067009a002c03e9497282e01a2009c7330e5e1bf4010400b8312010a002c0050e2a002c394856f013d002e0028729000a005c00a802b0e4e041400980bf0016021c295800f006a512200ac02b002a00140c68729007a000c0278049030e01ac39380870052037401b806502aa2ccc031403d86f601cc03c4015800a016c39387290e2a00ac00a80df18661bb4033856b002e0d0401e8013017e002c057808700b22a0c0828074807b1bb4033804f0136031200ac0df00b600143bc802b0312023400a80a71501005600287790e4e00ac00b804d002a2154a4d80af015200f200ac00506ba016c3bc872700560624046806f002e035441980a715da031c05a80af007a0f2c00a80ab185102be0cd800a807b066c01e408d809a010c29f808d00d102a600880af001d029e376806f00c252d45be8855023e1d4a00ac0110b7a02a400a4005800a026e1ba807c812716ec04296772d6215bc04d400b8026002a041c0a701030214b3b4039a682020a00ac5bd0126020401c400b817e002c0438014800302f400040138026030c00040bf8002004c05f40a9802602a2001c0130006000202dc0010026016a045c0010026022a044c089000100fe01f8000818f039c00040c18002004c069401d803a000205cc1a50001017602e8000816f490c00040b58d6a0002059cb7f0001029e0008013014d027e0008013013d02c645e800081370004009809a815f004c6ad40978026025c00040a1ae22000204ac8870001024e0498000810b004c0428000811f558c0004083a6f60002040c0010026536a03fd3df000101ee941800080ef01fc000407385760002038c653000101be313800080d7004c54e4069802624d2033c0131841018625d8000809f12fc000404d898e0002025c01318bd01262628000808f1e24000404580263092021c01314f900ce32a800080630ab400040218092000200fc013171d005e0098001016a0042000c007002e007c06f8c33187a0004892807c803f00ac0c48000802f038c000400d81ae003a000c009000200ac006811b0ee603aa006c0010056003400b801f02720d746d582730275007e075807301f201e200bc0010056005c029802d0042007a016c86f06ba01bc03d8dab0246030200fc0c90086011c9d8837b028d005e000801f009e00ac029801101f6005c050817c802f004c00b401f80260384008801781be1a62006c013003e00ac25e84c3007603f2000c0f7001a000400b813900f6003c599812306c5005e0068017004300d400740178026013c00080f3001a002c00b80910aa6007c29a8007093e46bc2b98853258200b401580c90286) (q (ReplayFast.packedGroup 4 0x61442a400b8002010401f4003800201f400180070056013c005801515022a0ca5a8853258201fc3cc956914910056001800b150600540078127025e000c005807d003a29fc0a28b3306c50056000807d0006002c3aa80070f32228c449800f024e04bc05683a31db6233c0c98377150d002ea4b802b003e1d54003807d0042002c61e801505422eba00acc5d01020042005c0010056013c003807d003a52d442992c100161d54003807d10de55a406c80ec80170004015804f0016088400a401f800201f4619801d185221bc06c8b81017230da00ec0010ac610fc047401780fa0dd4044400b8eaa001c010800a802b00740038017002a30f200bc0010ac6005c5c38bb30df20e5c02e94970a5e30da00bc0010ac601bc39d801716ce007c45188a9112625b43a494b50dce14fc5c0401f8df223f49c64017802e000200ec00100062a1c5248a83002f01c401880b7003a21fc28592c10141000e000802b0006005c03e9569017206245c140178eaa05240728022802b00045d78b83006249240388038801700040278755017e02cc03b91f4800700ac0c48c3c8003000402280010056063407a40018016038c00a806b002a00ac0058047000a003c1bd8123025221bc6d180d71db6000c02580bf003e00cc02b800101450056015818d0017) (ReplayFast.packedGroup 3 0x30cc1ba8844802b000403e80150a6a063c05840138012005c00f800500be015400c8013014a07fc04980ba803f00040018017187a018401587612ad20e84a1a80bf05aa02b4017401d80220214002801c802f001c00f80038006005c622401f80fa007c61e80090dfa00842a2853d065a2a0a010cc3d000a016ca48808a803f002400f80050042008c29685350a5e14dc02a8a81002615bc04180108047000403e8061003e01bc6344021800201bc030807d0272026429a8c68803f00ac004801f02b6032c0168772803f00040158b870012189404a8c2f019615141ae80d71b91007602d8176802b00042b1800700f6))) (q (ReplayFast.packedGroup 2 0x1b2009c01d18fd003600e8c88800300ec0004007801a00160158001800200740c68d2e80070634000c01f000e01f4000801100062a0c8928c330ade0302001c01f0022021400294972cee05da000c0010026007c0018017000e029c1d093251202009a009c07d003e1cf40038091001e15bc08f8013002a) (q (ReplayFast.packedGroup 1 0xc009800b00190006000800f00a5000600480a500020062007c011013a001c30c8097001e002400a801901f600d40124015813a03fc00d802b00a2) (ReplayFast.packedGroup 0 0xa00ac0009497000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38003 : (runProg 6 (evenMask 217) (s38003,get4 s38003 0) p38003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h79 h81 h82 h88 h90 h93 h96 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s38003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R Z7471 u82 82),(R u1 Z3 1)⟩,⟨(R (R Z1041 u82 82) u88 88),(R Z4889 u112 112),Z7851,(R (R Z1041 u82 82) u88 88)⟩,⟨(R u107 Z1830 107),(R (R Z5741 u93 93) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2671 124),(R Z6913 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z184,Z3827,(R Z7568 u88 88),Z184⟩,⟨Z1185,(R Z5015 u96 96),Z1185,Z1185⟩,⟨Z2021,(R Z5846 u112 112),Z2021,Z2021⟩,⟨Z2835,(R Z7004 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z371 16),(R Z4496 u112 112),(R Z7665 u88 88),(R u16 Z371 16)⟩,⟨(R u26 Z1325 26),Z5391,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2202,Z6514,Z2202,Z2202⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7197 u82 82),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4795,Z7744,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R Z5545 u96 96),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u49 Z2491 49),Z6801,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3272,(R Z7400 u82 82),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7492,Z35⟩,⟨Z1095,Z4944,Z1095,Z1095⟩,⟨Z1873,(R (R Z5763 u96 96) u112 112),Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,Z7592,(R u65 Z239 65)⟩,⟨Z1204,(R Z5034 u126 126),Z1204,Z1204⟩,⟨Z2050,Z6010,Z2050,Z2050⟩,⟨Z2853,(R Z7028 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4572 u96 96) u112 112),(R Z7682 u88 88),(R u26 Z475 26)⟩,⟨Z1391,(R Z5449 u112 112),Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3093 124),Z7222,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z941,Z4822,Z7762,Z941⟩,⟨(R u79 Z1618 79),(R (R Z5653 u93 93) u96 96),(R u79 Z1618 79),(R u79 Z1618 79)⟩,⟨(R u49 Z2523 49),(R Z6828 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R Z7417 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7515,(R u1 Z91 1)⟩,⟨Z1111,(R Z4964 u126 126),Z1111,Z1111⟩,⟨(R u109 Z1918 109),(R (R Z5784 u96 96) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2779,(R Z6967 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z330,(R Z4032 u112 112),Z7625,Z330⟩,⟨Z1224,(R Z5056 u126 126),Z1224,Z1224⟩,⟨Z2066,(R Z6306 u82 82),Z2066,Z2066⟩,⟨Z2874,Z7086,Z2874,Z2874⟩⟩,⟨⟨(R u107 Z554 107),(R Z4676 u112 112),Z7703,(R u107 Z554 107)⟩,⟨Z1413,Z5474,Z1413,Z1413⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6725 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3143 109),Z7240,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z985 u81 81),(R Z4852 u93 93),Z7786,(R Z985 u81 81)⟩,⟨Z1647,Z5681,Z1647,Z1647⟩,⟨(R Z2574 u82 82),Z6857,(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3434,(R (R Z7433 u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z7538,Z161⟩,⟨Z1152,(R Z4997 u112 112),Z1152,Z1152⟩,⟨Z1972,Z5819,Z1972,Z1972⟩,⟨Z2815,(R Z6986 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z355 16),(R Z4328 u93 93),(R Z7644 u88 88),(R u16 Z355 16)⟩,⟨(R u26 Z1309 26),(R Z5366 u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2099 u112 112),Z6418,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u113 Z2934 113),Z7142,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4744,Z7726,(R Z613 u80 80)⟩,⟨Z1467,(R Z5504 u126 126),Z1467,Z1467⟩,⟨(R u45 Z2330 45),(R Z6779 u82 82),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3238,Z7270,Z3238,Z3238⟩⟩,⟨⟨Z1003,Z4870,Z7825,Z1003⟩,⟨Z1774,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1774,Z1774⟩,⟨Z2647,(R Z6890 u70 70),Z2647,Z2647⟩,⟨Z3517,(R Z7450 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R Z7476 u82 82),(R u1 Z18 1)⟩,⟨Z1063,(R Z4894 u112 112),Z1063,Z1063⟩,⟨Z1850,(R (R Z5748 u93 93) u126 126),Z1850,Z1850⟩,⟨Z2677,(R (R (R Z6934 u70 70) u82 82) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z188,Z3854,(R Z7574 u88 88),Z188⟩,⟨Z1189,(R Z5020 u96 96),Z1189,Z1189⟩,⟨Z2028,(R (R Z5855 u112 112) u126 126),Z2028,Z2028⟩,⟨Z2839,(R Z7008 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z4516 u93 93) u96 96),(R Z7669 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1330 26),(R Z5401 u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2212 43),Z6546,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R Z7203 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4802 u93 93),Z7748,(R u16 Z795 16)⟩,⟨Z1576,(R Z5550 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3279,(R Z7404 u82 82),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,Z7500,(R u1 Z40 1)⟩,⟨Z1099,(R Z4950 u126 126),Z1099,Z1099⟩,⟨Z1878,(R Z5768 u96 96),Z1878,Z1878⟩,⟨Z2749,(R Z6952 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z270,Z3885,Z7602,Z270⟩,⟨Z1209,Z5038,Z1209,Z1209⟩,⟨Z2054,(R (R Z6054 u70 70) u88 88),Z2054,Z2054⟩,⟨Z2857,(R Z7033 u70 70),Z2857,Z2857⟩⟩,⟨⟨(R u78 Z496 78),Z4592,(R Z7686 u88 88),(R u78 Z496 78)⟩,⟨Z1395,(R Z5456 u93 93),Z1395,Z1395⟩,⟨(R u107 Z2240 107),Z6686,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3097 124),(R Z7228 u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z959,(R Z4839 u96 96),Z7768,Z959⟩,⟨(R u16 Z1631 16),(R Z5663 u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2527 49),Z6838,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,(R Z7421 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,Z7520,(R u65 Z116 65)⟩,⟨Z1115,(R Z4969 u96 96),Z1115,Z1115⟩,⟨(R u109 Z1931 109),Z5790,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2784 u126 126),(R (R Z6972 u70 70) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z4076,Z7632,(R u79 Z335 79)⟩,⟨Z1254,(R Z5329 u93 93),Z1254,Z1254⟩,⟨Z2076,(R Z6330 u82 82),Z2076,Z2076⟩,⟨Z2883,(R Z7108 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z565,(R (R Z4704 u112 112) u126 126),Z7711,Z565⟩,⟨Z1418,Z5480,Z1418,Z1418⟩,⟨(R u45 Z2301 45),(R Z6736 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3179,Z7248,Z3179,Z3179⟩⟩,⟨⟨Z990,(R (R Z4857 u93 93) u126 126),Z7795,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),Z6869,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3472,(R Z7437 u82 82),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z167,Z3794,Z7550,Z167⟩,⟨Z1156,(R (R Z5002 u93 93) u96 96),Z1156,Z1156⟩,⟨Z1986,Z5824,Z1986,Z1986⟩,⟨Z2819,(R Z6991 u70 70),Z2819,Z2819⟩⟩,⟨⟨Z359,(R Z4349 u112 112),(R Z7648 u88 88),Z359⟩,⟨(R u26 Z1313 26),(R Z5374 u96 96),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6434,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2953 26),Z7166,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4749 u126 126),Z7730,(R Z617 u80 80)⟩,⟨Z1489,Z5525,Z1489,Z1489⟩,⟨(R u45 Z2335 45),(R Z6783 u82 82),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3250,Z7281,Z3250,Z3250⟩⟩,⟨⟨Z1007,Z4875,Z7833,Z1007⟩,⟨Z1780,(R Z5719 u93 93),Z1780,Z1780⟩,⟨(R Z2653 u60 60),(R Z6897 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3525,(R Z7455 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7481 u82 82),(R u65 Z23 65)⟩,⟨Z1071,Z4900,Z1071,Z1071⟩,⟨Z1859,(R Z5754 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2694 49),(R (R Z6938 u70 70) u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z192,Z3873,Z7579,Z192⟩,⟨Z1193,(R Z5024 u112 112),Z1193,Z1193⟩,⟨Z2038,(R (R Z5864 u112 112) u126 126),Z2038,Z2038⟩,⟨Z2844,(R Z7017 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z4536 u93 93) u112 112),(R Z7674 u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1371,(R (R Z5410 u112 112) u126 126),Z1371,Z1371⟩,⟨(R u43 Z2223 43),Z6582,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3082 124),Z7209,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u14 14) u15 15) 16),(R Z4811 u126 126),Z7754,(R u16 (R (R Z799 u14 14) u15 15) 16)⟩,⟨Z1583,(R Z5567 u112 112),Z1583,Z1583⟩,⟨(R u113 Z2511 113),(R Z6818 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3290 u60 60),(R Z7409 u82 82),(R Z3290 u60 60),(R Z3290 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7505 u88 88),(R u1 Z44 1)⟩,⟨Z1103,(R Z4955 u93 93),Z1103,Z1103⟩,⟨Z1884,(R Z5773 u96 96),Z1884,Z1884⟩,⟨Z2758,(R Z6957 u70 70),Z2758,Z2758⟩⟩,⟨⟨Z300,Z3996,Z7610,Z300⟩,⟨Z1215,Z5043,Z1215,Z1215⟩,⟨Z2058,(R Z6110 u82 82),Z2058,Z2058⟩,⟨Z2864,Z7045,Z2864,Z2864⟩⟩,⟨⟨(R Z509 u90 90),Z4620,Z7691,(R Z509 u90 90)⟩,⟨Z1403,(R Z5465 u96 96),Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R (R Z6716 u70 70) u82 82),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3101 124),(R Z7232 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z969,Z4843,Z7776,Z969⟩,⟨(R u16 Z1637 16),(R Z5668 u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R (R Z7425 u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7526,(R u65 Z126 65)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),(R Z4974 u112 112),(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨Z2795,(R (R Z6976 u70 70) u88 88),Z2795,Z2795⟩⟩,⟨⟨Z342,Z4092,(R Z7636 u88 88),Z342⟩,⟨(R u26 Z1261 26),Z5336,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2082,Z6350,Z2082,Z2082⟩,⟨(R Z2891 u88 88),Z7118,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z593,Z4735,Z7718,Z593⟩,⟨(R u26 Z1425 26),Z5487,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2314 109),(R Z6749 u82 82),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z7255,Z3183,Z3183⟩⟩,⟨⟨Z994,(R Z4861 u96 96),Z7807,Z994⟩,⟨Z1755,(R Z5701 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6873,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R Z7441 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z176,Z3810,Z7556,Z176⟩,⟨Z1160,(R Z5006 u93 93),Z1160,Z1160⟩,⟨(R Z1993 u70 70),(R (R Z5830 u112 112) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2823,(R Z6995 u70 70),Z2823,Z2823⟩⟩,⟨⟨Z363,Z4368,(R Z7652 u88 88),Z363⟩,⟨(R u26 Z1317 26),(R Z5378 u96 96),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2155,(R Z6450 u88 88),Z2155,Z2155⟩,⟨(R u124 Z2986 124),(R Z7188 u82 82),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),Z4787,Z7734,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1523,(R Z5533 u93 93),Z1523,Z1523⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6788 u82 82),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3260 u111 111),Z7286,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z1023,Z4879,Z7837,Z1023⟩,⟨(R u43 Z1789 43),(R Z5724 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R Z6904 u70 70),Z2661,Z2661⟩,⟨Z3547,(R Z7460 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7487 u82 82),(R u65 Z28 65)⟩,⟨(R (R Z1090 u81 81) u93 93),Z4940,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1866,(R (R Z5759 u96 96) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R (R Z6942 u70 70) u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,Z7586,(R u1 Z200 1)⟩,⟨(R Z1197 u88 88),Z5029,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2046 u111 111),(R Z5970 u82 82),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2849,(R Z7021 u70 70),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z440 65),(R Z4556 u96 96),(R Z7678 u88 88),(R u65 Z440 65)⟩,⟨Z1385,(R Z5421 u96 96),Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z6602,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3089 124),(R Z7215 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4816 u96 96),Z7758,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1596 u15 15),(R (R Z5579 u112 112) u126 126),(R Z1596 u15 15),(R Z1596 u15 15)⟩,⟨(R u113 Z2516 113),(R Z6823 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z7413 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7509 u88 88),(R u65 Z70 65)⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨Z1888,(R Z5778 u96 96),Z1888,Z1888⟩,⟨Z2770,(R Z6962 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R Z324 u15 15),Z4024,Z7618,(R Z324 u15 15)⟩,⟨Z1220,(R (R Z5049 u112 112) u126 126),Z1220,Z1220⟩,⟨Z2062,Z6206,Z2062,Z2062⟩,⟨Z2868,(R Z7071 u82 82),Z2868,Z2868⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4652,Z7696,(R u107 (R u79 Z545 79) 107)⟩,⟨Z1409,(R Z5469 u96 96),Z1409,Z1409⟩,⟨(R u43 Z2251 43),(R Z6721 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R Z7236 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z980,Z4848,Z7781,Z980⟩,⟨(R u16 Z1642 16),Z5674,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2551 113),Z6849,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R (R Z7429 u82 82) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7532,Z141⟩,⟨Z1148,(R Z4992 u96 96),Z1148,Z1148⟩,⟨Z1964,(R Z5810 u112 112),Z1964,Z1964⟩,⟨Z2804,(R (R Z6981 u70 70) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u79 Z346 79),Z4108,(R Z7640 u88 88),(R u79 Z346 79)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5353 u96 96),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2091,Z6398,Z2091,Z2091⟩,⟨(R u113 Z2921 113),Z7136,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z606,(R Z4740 u93 93),Z7722,Z606⟩,⟨(R u124 Z1448 124),(R Z5494 u112 112),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3232,Z7263,Z3232,Z3232⟩⟩,⟨⟨Z999,(R (R Z4866 u96 96) u126 126),Z7816,Z999⟩,⟨Z1770,(R (R Z5709 u93 93) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z6883,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R Z7445 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z180,Z3817,Z7564,Z180⟩,⟨Z1166,(R Z5011 u93 93),Z1166,Z1166⟩,⟨Z2006,(R Z5838 u112 112),Z2006,Z2006⟩,⟨Z2831,(R Z7000 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z367 16),(R Z4404 u112 112),(R Z7656 u88 88),(R u16 Z367 16)⟩,⟨(R u26 Z1321 26),Z5384,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2178,(R Z6474 u88 88),Z2178,Z2178⟩,⟨(R u43 Z3018 43),(R Z7193 u82 82),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4791,Z7739,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1530 26),(R Z5541 u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u16 Z2451 16),(R Z6794 u88 88),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3264,Z7291,Z3264,Z3264⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R Z4884 u112 112),Z7843,(R (R Z1036 u82 82) u88 88)⟩,⟨(R u107 Z1818 107),(R (R Z5730 u93 93) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2666,(R Z6909 u70 70),Z2666,Z2666⟩,⟨Z3563,(R Z7466 u82 82),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7472 u82 82),(R u1 Z4 1)⟩,⟨Z1042,Z4890,Z7852,Z1042⟩,⟨Z1833,(R (R Z5743 u93 93) u112 112),Z1833,Z1833⟩,⟨(R u124 Z2672 124),(R Z6916 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z185,Z3829,(R Z7569 u88 88),Z185⟩,⟨Z1186,(R (R Z5016 u96 96) u112 112),Z1186,Z1186⟩,⟨Z2022,(R Z5848 u126 126),Z2022,Z2022⟩,⟨Z2836,(R Z7005 u70 70),Z2836,Z2836⟩⟩,⟨⟨Z372,Z4500,(R Z7666 u88 88),Z372⟩,⟨(R u26 Z1326 26),(R Z5392 u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2203,Z6526,Z2203,Z2203⟩,⟨(R u107 Z3037 107),(R Z7200 u82 82),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R Z4797 u126 126),Z7745,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1572,(R (R Z5546 u96 96) u112 112),Z1572,Z1572⟩,⟨(R u49 Z2493 49),Z6803,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3273,(R Z7401 u82 82),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7494,(R u1 Z36 1)⟩,⟨Z1096,Z4945,Z1096,Z1096⟩,⟨Z1875,(R Z5764 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2726 113),(R Z6948 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3882,Z7595,(R (R Z244 u70 70) u77 77)⟩,⟨Z1206,Z5035,Z1206,Z1206⟩,⟨Z2051,Z6026,Z2051,Z2051⟩,⟨Z2854,(R Z7029 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u78 Z486 78),(R Z4576 u96 96),(R Z7683 u88 88),(R u78 Z486 78)⟩,⟨Z1392,(R Z5452 u126 126),Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3094 124),Z7225,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z953,(R Z4824 u126 126),Z7763,Z953⟩,⟨(R (R Z1620 u93 93) u96 96),(R Z5654 u93 93),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7418 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7516,(R u1 Z100 1)⟩,⟨Z1112,Z4965,Z1112,Z1112⟩,⟨(R u109 Z1924 109),(R Z5785 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2781 u126 126),(R Z6969 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4044 u126 126),Z7626,(R u79 Z331 79)⟩,⟨Z1225,(R Z5317 u96 96),Z1225,Z1225⟩,⟨Z2067,(R Z6310 u82 82),Z2067,Z2067⟩,⟨Z2877,Z7098,Z2877,Z2877⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4688 u126 126),Z7704,(R u107 (R u79 Z556 79) 107)⟩,⟨(R u26 Z1414 26),Z5475,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2277 107),(R Z6728 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),Z7242,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z986 u81 81),(R Z4853 u93 93),Z7790,(R Z986 u81 81)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5682 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,Z6860,Z2575,Z2575⟩,⟨Z3436,(R Z7434 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z164,Z3773,Z7545,Z164⟩,⟨Z1153,Z4998,Z1153,Z1153⟩,⟨Z1975,(R Z5821 u126 126),Z1975,Z1975⟩,⟨Z2816,(R Z6987 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z356,(R Z4332 u96 96),(R Z7645 u88 88),Z356⟩,⟨(R u26 Z1310 26),(R (R Z5368 u93 93) u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2100 u112 112),Z6422,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u113 Z2937 113),Z7144,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4745,Z7727,(R Z614 u80 80)⟩,⟨Z1477,(R Z5508 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R Z6780 u82 82),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3239,Z7271,Z3239,Z3239⟩⟩,⟨⟨Z1004,(R Z4871 u112 112),Z7829,Z1004⟩,⟨Z1775,(R (R Z5716 u93 93) u96 96),Z1775,Z1775⟩,⟨(R Z2649 u60 60),(R Z6891 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3519,(R Z7451 u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7477 u82 82),(R u65 Z19 65)⟩,⟨Z1064,(R (R Z4896 u112 112) u126 126),Z1064,Z1064⟩,⟨Z1853,(R Z5749 u93 93),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R (R Z6935 u70 70) u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,Z3861,(R Z7576 u88 88),Z189⟩,⟨Z1190,Z5021,Z1190,Z1190⟩,⟨Z2029,(R Z5856 u112 112),Z2029,Z2029⟩,⟨Z2840,(R Z7010 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4520 u93 93),(R Z7671 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1333 26),(R Z5403 u112 112),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2213 43),Z6554,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),Z7204,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4803 u96 96),Z7749,(R u16 Z796 16)⟩,⟨Z1577,(R Z5554 u112 112),Z1577,Z1577⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3280,(R Z7405 u82 82),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R Z7501 u88 88),(R u1 Z41 1)⟩,⟨Z1100,Z4951,Z1100,Z1100⟩,⟨Z1879,(R (R Z5769 u96 96) u112 112),Z1879,Z1879⟩,⟨Z2750,(R Z6953 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z271 u14 14),Z3886,Z7604,(R Z271 u14 14)⟩,⟨Z1210,(R Z5040 u126 126),Z1210,Z1210⟩,⟨Z2055,(R Z6066 u70 70),Z2055,Z2055⟩,⟨Z2858,(R Z7035 u70 70),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z498 78),Z4596,(R Z7687 u88 88),(R u78 Z498 78)⟩,⟨Z1397,(R (R Z5459 u93 93) u112 112),Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),Z6690,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u124 Z3098 124),(R Z7229 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z960,Z4840,Z7772,Z960⟩,⟨(R u16 Z1633 16),(R Z5665 u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2528 49),Z6839,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R Z7422 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,Z7521,(R u65 Z117 65)⟩,⟨Z1130,Z4971,Z1130,Z1130⟩,⟨(R u109 Z1936 109),(R Z5791 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2785 u126 126),(R (R Z6973 u70 70) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z336,(R Z4080 u93 93),(R Z7633 u88 88),Z336⟩,⟨(R u26 Z1255 26),(R Z5330 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2078,(R Z6338 u82 82),Z2078,Z2078⟩,⟨(R Z2888 u88 88),(R Z7109 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4708 u112 112),Z7713,(R u16 Z577 16)⟩,⟨Z1419,Z5481,Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z6739,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3180,Z7250,Z3180,Z3180⟩⟩,⟨⟨Z991,(R Z4858 u93 93),Z7796,Z991⟩,⟨Z1731,Z5694,Z1731,Z1731⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R Z7438 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3795,Z7552,Z172⟩,⟨Z1157,(R Z5003 u93 93),Z1157,Z1157⟩,⟨Z1990,(R Z5826 u126 126),Z1990,Z1990⟩,⟨Z2820,(R Z6992 u70 70),Z2820,Z2820⟩⟩,⟨⟨Z360,(R Z4351 u112 112),(R Z7649 u88 88),Z360⟩,⟨(R u26 Z1314 26),(R Z5375 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6438,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2964 26),Z7169,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u45 Z638 45),Z4750,Z7731,(R u45 Z638 45)⟩,⟨Z1519,(R Z5527 u112 112),Z1519,Z1519⟩,⟨(R u45 Z2337 45),(R Z6784 u82 82),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3252,Z7282,Z3252,Z3252⟩⟩,⟨⟨Z1008,Z4876,Z7834,Z1008⟩,⟨Z1781,(R (R Z5720 u93 93) u112 112),Z1781,Z1781⟩,⟨(R Z2654 u60 60),(R Z6900 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3542,(R Z7456 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3606,(R Z7482 u82 82),(R u65 Z24 65)⟩,⟨Z1072,(R Z4903 u126 126),Z1072,Z1072⟩,⟨Z1862,(R Z5755 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R (R Z6939 u70 70) u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z193,Z3874,Z7581,Z193⟩,⟨Z1194,Z5025,Z1194,Z1194⟩,⟨Z2041,(R Z5865 u112 112),Z2041,Z2041⟩,⟨Z2845,(R Z7018 u70 70),Z2845,Z2845⟩⟩,⟨⟨Z406,(R Z4540 u93 93),(R Z7675 u88 88),Z406⟩,⟨Z1381,(R Z5411 u112 112),Z1381,Z1381⟩,⟨(R u43 Z2224 43),Z6597,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3083 124),Z7210,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4812,Z7755,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,(R Z5572 u112 112),Z1585,Z1585⟩,⟨(R u113 Z2512 113),(R Z6819 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3295 124),(R Z7410 u82 82),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7506 u88 88),(R u1 Z45 1)⟩,⟨Z1104,(R Z4956 u96 96),Z1104,Z1104⟩,⟨Z1885,(R (R Z5774 u96 96) u112 112),Z1885,Z1885⟩,⟨Z2760,(R Z6958 u70 70),Z2760,Z2760⟩⟩,⟨⟨Z310,Z4004,Z7611,Z310⟩,⟨Z1216,(R Z5045 u126 126),Z1216,Z1216⟩,⟨Z2059,Z6118,Z2059,Z2059⟩,⟨Z2865,Z7052,Z2865,Z2865⟩⟩,⟨⟨Z512,Z4624,Z7692,Z512⟩,⟨Z1404,(R Z5466 u96 96),Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R Z6718 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3102 124),(R Z7233 u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z971,(R Z4844 u112 112),Z7777,Z971⟩,⟨(R u16 Z1639 16),(R (R Z5670 u96 96) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2532 49),Z6844,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3378,(R (R Z7426 u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7527,(R u65 Z127 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4975,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1956,(R Z5802 u112 112),Z1956,Z1956⟩,⟨Z2796,(R (R Z6977 u70 70) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z343 79),Z4096,(R Z7637 u88 88),(R u79 Z343 79)⟩,⟨Z1266,(R Z5338 u126 126),Z1266,Z1266⟩,⟨Z2085,(R Z6354 u88 88),Z2085,Z2085⟩,⟨(R Z2892 u88 88),Z7126,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z594,Z4736,Z7719,Z594⟩,⟨(R u26 Z1427 26),Z5488,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2315 109),Z6751,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3184,Z7256,Z3184,Z3184⟩⟩,⟨⟨Z995,(R Z4862 u96 96),Z7811,Z995⟩,⟨Z1756,(R Z5703 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6876,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,(R Z7442 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z177,Z3813,Z7558,Z177⟩,⟨Z1161,(R (R Z5007 u93 93) u112 112),Z1161,Z1161⟩,⟨(R Z1994 u70 70),(R Z5831 u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2827,(R Z6996 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z364 16),Z4376,(R Z7653 u88 88),(R u16 Z364 16)⟩,⟨(R u26 Z1318 26),(R (R Z5380 u96 96) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2175,(R Z6454 u88 88),Z2175,Z2175⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7190 u82 82) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4788 u93 93),Z7735,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u26 Z1524 26),(R Z5536 u93 93),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6790 u82 82),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3261 u111 111),Z7287,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z1024,(R Z4881 u126 126),Z7839,Z1024⟩,⟨(R u43 Z1792 43),(R Z5725 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u124 Z2662 124),(R (R Z6905 u70 70) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3548,(R Z7462 u82 82),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7488 u82 82),(R u65 Z30 65)⟩,⟨(R Z1091 u81 81),(R Z4941 u93 93),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1867,(R Z5760 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2718 113),(R (R Z6943 u70 70) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,Z7587,(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),Z5030,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2047 u111 111),Z5978,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2850,(R Z7022 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),(R Z4560 u96 96),(R Z7679 u88 88),(R u65 Z446 65)⟩,⟨Z1387,(R Z5426 u112 112),Z1387,Z1387⟩,⟨(R u107 Z2229 107),Z6630,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3090 124),Z7216,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u26 Z898 26),Z4817,Z7759,(R u26 Z898 26)⟩,⟨(R u79 Z1615 79),(R Z5580 u112 112),(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨(R u113 Z2518 113),(R Z6824 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R Z7414 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3682,(R Z7510 u88 88),(R (R Z87 u70 70) u82 82)⟩,⟨Z1108,Z4960,Z1108,Z1108⟩,⟨Z1889,(R (R Z5779 u96 96) u112 112),Z1889,Z1889⟩,⟨Z2772,(R Z6964 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z325 u15 15),Z4025,Z7621,(R Z325 u15 15)⟩,⟨Z1221,(R Z5050 u112 112),Z1221,Z1221⟩,⟨Z2063,Z6230,Z2063,Z2063⟩,⟨Z2869,(R Z7072 u82 82),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),(R Z4656 u112 112),Z7697,(R u107 Z547 107)⟩,⟨Z1410,(R (R Z5471 u96 96) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2270 107),(R Z6722 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3108 45),(R Z7237 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z982,(R (R Z4849 u93 93) u96 96),Z7782,Z982⟩,⟨Z1643,(R Z5675 u112 112),Z1643,Z1643⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3388,(R (R Z7430 u82 82) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7533,Z158⟩,⟨Z1149,Z4994,Z1149,Z1149⟩,⟨Z1965,(R Z5816 u126 126),Z1965,Z1965⟩,⟨Z2806,(R Z6982 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z349,(R Z4116 u126 126),(R Z7641 u88 88),Z349⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z5358 u112 112),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2094,(R Z6402 u88 88),Z2094,Z2094⟩,⟨(R u113 Z2924 113),Z7138,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z607,(R Z4741 u96 96),Z7723,Z607⟩,⟨(R u124 Z1449 124),(R Z5499 u112 112),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),Z6760,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3234,Z7264,Z3234,Z3234⟩⟩,⟨⟨Z1000,(R Z4867 u96 96),Z7817,Z1000⟩,⟨Z1771,(R (R Z5711 u93 93) u96 96),Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R Z6884 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,(R Z7446 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z181,Z3823,Z7565,Z181⟩,⟨Z1167,(R Z5012 u96 96),Z1167,Z1167⟩,⟨Z2017,Z5839,Z2017,Z2017⟩,⟨Z2832,(R Z7001 u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z368 16),(R Z4472 u93 93),(R Z7657 u88 88),(R u16 Z368 16)⟩,⟨(R u26 Z1322 26),(R Z5385 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2196,(R Z6478 u88 88),Z2196,Z2196⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7194 u82 82),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4792,Z7740,(R u79 Z767 79)⟩,⟨(R u26 Z1532 26),(R Z5542 u96 96),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u16 Z2455 16),Z6796,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3266,Z7292,Z3266,Z3266⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z4885,Z7846,(R (R Z1037 u82 82) u88 88)⟩,⟨(R u107 Z1819 107),(R (R Z5733 u93 93) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R Z6910 u70 70),Z2667,Z2667⟩,⟨Z3564,(R Z7467 u82 82),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R Z7473 u82 82),(R u1 Z8 1)⟩,⟨Z1044,(R Z4892 u126 126),Z1044,Z1044⟩,⟨Z1837,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1837,Z1837⟩,⟨Z2673,(R (R Z6932 u70 70) u82 82),Z2673,Z2673⟩⟩,⟨⟨Z186,Z3830,(R Z7571 u88 88),Z186⟩,⟨Z1187,(R Z5017 u96 96),Z1187,Z1187⟩,⟨Z2025,Z5849,Z2025,Z2025⟩,⟨Z2837,(R Z7006 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z373 16),(R Z4508 u126 126),(R Z7667 u88 88),(R u16 Z373 16)⟩,⟨(R u26 Z1327 26),Z5397,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2204,Z6530,Z2204,Z2204⟩,⟨(R u107 Z3041 107),(R Z7201 u82 82),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4798,Z7746,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1573,(R Z5547 u96 96),Z1573,Z1573⟩,⟨(R u49 Z2495 49),Z6805,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3274,(R Z7402 u82 82),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7496,(R u1 Z38 1)⟩,⟨Z1097,Z4946,Z1097,Z1097⟩,⟨Z1876,(R (R Z5766 u96 96) u126 126),Z1876,Z1876⟩,⟨Z2734,(R Z6949 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z268 u14 14),Z3883,Z7596,(R Z268 u14 14)⟩,⟨Z1207,Z5036,Z1207,Z1207⟩,⟨Z2052,(R (R Z6042 u70 70) u82 82),Z2052,Z2052⟩,⟨Z2855,(R Z7030 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z489,(R (R Z4584 u96 96) u126 126),(R Z7684 u88 88),Z489⟩,⟨Z1393,(R (R Z5454 u93 93) u96 96),Z1393,Z1393⟩,⟨(R u107 Z2238 107),Z6678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3095 124),Z7226,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z957,Z4825,Z7765,Z957⟩,⟨(R u16 Z1628 16),(R (R Z5658 u93 93) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,(R Z7419 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z113,Z3710,Z7517,Z113⟩,⟨Z1113,Z4967,Z1113,Z1113⟩,⟨(R u109 Z1925 109),(R (R Z5788 u96 96) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2782 u126 126),(R Z6970 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z332,Z4048,Z7630,Z332⟩,⟨Z1226,(R Z5322 u112 112),Z1226,Z1226⟩,⟨Z2068,(R Z6314 u82 82),Z2068,Z2068⟩,⟨Z2878,Z7102,Z2878,Z2878⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4692,Z7706,(R u107 (R u79 Z557 79) 107)⟩,⟨(R u26 Z1415 26),(R Z5476 u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6729 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7246,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4854 u93 93) u112 112),Z7792,(R Z988 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5683,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z6862,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,(R Z7435 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,Z3774,Z7547,Z165⟩,⟨Z1154,(R Z5000 u126 126),Z1154,Z1154⟩,⟨Z1981,Z5822,Z1981,Z1981⟩,⟨Z2817,(R Z6989 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z357,Z4336,(R Z7646 u88 88),Z357⟩,⟨(R u26 Z1311 26),(R Z5372 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2101 u112 112),Z6426,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2942,Z7147,Z2942,Z2942⟩⟩,⟨⟨Z615,(R Z4746 u112 112),Z7728,Z615⟩,⟨Z1487,(R Z5521 u93 93),Z1487,Z1487⟩,⟨(R u45 Z2332 45),(R (R Z6781 u82 82) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3241,Z7277,Z3241,Z3241⟩⟩,⟨⟨Z1005,Z4872,Z7831,Z1005⟩,⟨Z1778,(R Z5717 u93 93),Z1778,Z1778⟩,⟨(R Z2650 u60 60),(R Z6892 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3521,(R Z7452 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7478 u82 82),(R u65 Z20 65)⟩,⟨Z1065,(R Z4897 u112 112),Z1065,Z1065⟩,⟨Z1856,(R (R Z5752 u93 93) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2686 49),(R (R Z6936 u70 70) u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z190,Z3866,(R Z7577 u88 88),Z190⟩,⟨Z1191,Z5022,Z1191,Z1191⟩,⟨Z2032,(R Z5858 u126 126),Z2032,Z2032⟩,⟨Z2841,(R Z7015 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4524 u93 93),(R Z7672 u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1360,Z5404,Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z6562,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3079 124),Z7205,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4805,Z7751,(R u16 Z797 16)⟩,⟨Z1579,Z5560,Z1579,Z1579⟩,⟨(R u113 Z2508 113),Z6815,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3284,(R Z7406 u82 82),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7502 u88 88),(R u1 Z42 1)⟩,⟨Z1101,Z4952,Z1101,Z1101⟩,⟨Z1880,(R Z5770 u96 96),Z1880,Z1880⟩,⟨Z2754,(R Z6954 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R Z272 u14 14),Z3890,Z7607,(R Z272 u14 14)⟩,⟨Z1211,Z5041,Z1211,Z1211⟩,⟨Z2056,(R Z6078 u70 70),Z2056,Z2056⟩,⟨Z2859,(R Z7036 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z500,(R Z4604 u112 112),Z7688,Z500⟩,⟨Z1398,(R (R Z5462 u93 93) u126 126),Z1398,Z1398⟩,⟨Z2242,Z6710,Z2242,Z2242⟩,⟨(R u124 Z3099 124),(R Z7230 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z967,Z4841,Z7774,Z967⟩,⟨Z1634,(R Z5666 u96 96),Z1634,Z1634⟩,⟨(R u49 Z2529 49),Z6841,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,(R (R Z7423 u82 82) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7524,(R u65 Z118 65)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),Z4972,(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z1939,Z5792,Z1939,Z1939⟩,⟨(R Z2786 u126 126),(R (R Z6974 u70 70) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4084 u96 96),(R Z7634 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1257 26),Z5334,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2079,(R Z6342 u82 82),Z2079,Z2079⟩,⟨(R Z2889 u88 88),(R Z7112 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4716 u126 126),Z7715,(R u16 Z582 16)⟩,⟨Z1421,(R Z5483 u112 112),Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z6742,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3181,Z7251,Z3181,Z3181⟩⟩,⟨⟨Z992,(R Z4859 u96 96),Z7797,Z992⟩,⟨Z1742,(R Z5698 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2603 113),Z6871,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R Z7439 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3799,Z7554,Z173⟩,⟨Z1158,(R Z5004 u93 93),Z1158,Z1158⟩,⟨(R Z1991 u70 70),Z5827,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2821,(R Z6993 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z361 16),(R Z4352 u112 112),(R Z7650 u88 88),(R u16 Z361 16)⟩,⟨(R u26 Z1315 26),(R Z5376 u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6442,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2965 26),Z7171,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u78 Z716 78),Z4784,Z7732,(R u78 Z716 78)⟩,⟨(R u26 Z1520 26),Z5531,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2360 109),(R Z6786 u82 82),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3255,Z7283,Z3255,Z3255⟩⟩,⟨⟨Z1009,Z4877,Z7835,Z1009⟩,⟨Z1782,(R Z5721 u93 93),Z1782,Z1782⟩,⟨(R u124 Z2659 124),(R (R Z6902 u70 70) u82 82),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3545,(R Z7457 u82 82),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7485 u82 82),(R u65 Z25 65)⟩,⟨Z1078,Z4937,Z1078,Z1078⟩,⟨Z1863,(R (R Z5756 u96 96) u112 112),Z1863,Z1863⟩,⟨(R u113 Z2712 113),(R (R Z6940 u70 70) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z194,Z3875,Z7582,Z194⟩,⟨(R Z1195 u88 88),(R Z5027 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2043 u111 111),(R (R Z5868 u112 112) u126 126),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2846,(R Z7019 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4548 u93 93) u126 126),(R Z7676 u88 88),(R u1 Z414 1)⟩,⟨Z1382,(R Z5413 u126 126),Z1382,Z1382⟩,⟨(R u43 Z2225 43),Z6598,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3085 124),Z7213,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4814,Z7756,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,Z5573,Z1587,Z1587⟩,⟨(R u113 Z2513 113),(R Z6820 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R Z7411 u82 82) u88 88),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7507 u88 88),(R u65 Z63 65)⟩,⟨Z1105,Z4957,Z1105,Z1105⟩,⟨Z1886,(R Z5775 u96 96),Z1886,Z1886⟩,⟨Z2763,(R (R Z6959 u70 70) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z322 u15 15),(R Z4008 u93 93),Z7613,(R Z322 u15 15)⟩,⟨Z1218,Z5046,Z1218,Z1218⟩,⟨Z2060,Z6126,Z2060,Z2060⟩,⟨Z2866,(R Z7068 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u43 Z522 43),Z4628,Z7693,(R u43 Z522 43)⟩,⟨Z1407,(R Z5467 u96 96),Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R (R Z6719 u70 70) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3103 124),(R Z7234 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z972,Z4845,Z7778,Z972⟩,⟨Z1640,(R Z5671 u96 96),Z1640,Z1640⟩,⟨(R u113 Z2549 113),Z6846,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3380,(R (R Z7427 u82 82) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7529,(R u65 Z128 65)⟩,⟨(R (R Z1146 u70 70) u82 82),(R Z4977 u126 126),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1959,(R Z5807 u112 112),Z1959,Z1959⟩,⟨Z2797,(R (R Z6978 u70 70) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z344 79),Z4100,(R Z7638 u88 88),(R u79 Z344 79)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),Z5339,(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2087,Z6358,Z2087,Z2087⟩,⟨Z2893,Z7127,Z2893,Z2893⟩⟩,⟨⟨Z599,Z4737,Z7720,Z599⟩,⟨Z1430,(R Z5489 u112 112),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6753,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z7259,Z3211,Z3211⟩⟩,⟨⟨Z996,(R (R Z4863 u96 96) u112 112),Z7814,Z996⟩,⟨Z1768,(R Z5707 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2613 113),Z6877,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R Z7443 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z178,Z3814,Z7559,Z178⟩,⟨Z1163,(R Z5008 u93 93),Z1163,Z1163⟩,⟨(R Z1995 u70 70),(R Z5833 u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2828,(R Z6997 u70 70),Z2828,Z2828⟩⟩,⟨⟨Z365,(R Z4380 u93 93),(R Z7654 u88 88),Z365⟩,⟨(R u26 Z1319 26),(R Z5381 u96 96),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2176,(R Z6458 u88 88),Z2176,Z2176⟩,⟨Z2999,(R Z7191 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R Z4789 u96 96),Z7736,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u26 Z1526 26),(R (R Z5537 u93 93) u112 112),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6791 u82 82),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3262 u111 111),Z7288,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z1025,Z4882,Z7841,Z1025⟩,⟨(R u43 Z1793 43),(R Z5726 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u124 Z2663 124),(R Z6907 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3550,(R Z7463 u82 82),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7489 u88 88),(R u65 Z32 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z4942 u96 96),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1869,(R Z5761 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R (R Z6944 u70 70) u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,Z7590,(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R Z5031 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2048 u111 111),(R Z5982 u88 88),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2851,(R Z7025 u70 70),Z2851,Z2851⟩⟩,⟨⟨(R Z455 u77 77),(R Z4564 u96 96),(R Z7680 u88 88),(R Z455 u77 77)⟩,⟨Z1388,(R Z5429 u126 126),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6638,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3091 124),Z7217,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z906,Z4820,Z7760,Z906⟩,⟨Z1616,(R Z5582 u126 126),Z1616,Z1616⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6826 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3321,(R Z7415 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7511 u88 88),Z88⟩,⟨Z1109,(R Z4961 u112 112),Z1109,Z1109⟩,⟨Z1890,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1890,Z1890⟩,⟨Z2773,(R Z6965 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z328 79),Z4027,Z7622,(R u79 Z328 79)⟩,⟨Z1222,(R Z5052 u126 126),Z1222,Z1222⟩,⟨Z2064,(R Z6298 u82 82),Z2064,Z2064⟩,⟨Z2871,(R Z7073 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z548 107),(R Z4668 u126 126),Z7699,(R u107 Z548 107)⟩,⟨Z1411,(R Z5472 u96 96),Z1411,Z1411⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6723 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3115 45),Z7238,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z983 u81 81),(R Z4850 u93 93),Z7784,(R Z983 u81 81)⟩,⟨(R u16 Z1644 16),Z5676,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2554 113),Z6851,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3432,(R (R Z7431 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7534,Z159⟩,⟨Z1150,Z4995,Z1150,Z1150⟩,⟨Z1969,Z5817,Z1969,Z1969⟩,⟨Z2807,(R Z6984 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z353,Z4120,(R Z7642 u88 88),Z353⟩,⟨(R (R Z1306 u81 81) u93 93),Z5362,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2096 u112 112),Z6406,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2928 113),Z7139,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z611,Z4742,Z7724,Z611⟩,⟨(R u124 Z1459 124),(R (R Z5501 u112 112) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6762,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3235,Z7265,Z3235,Z3235⟩⟩,⟨⟨Z1001,Z4868,Z7821,Z1001⟩,⟨Z1772,(R (R (R Z5712 u93 93) u96 96) u112 112),Z1772,Z1772⟩,⟨Z2626,(R (R Z6886 u70 70) u82 82),Z2626,Z2626⟩,⟨Z3506,(R Z7447 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z182,Z3825,Z7566,Z182⟩,⟨Z1169,(R Z5013 u96 96),Z1169,Z1169⟩,⟨Z2018,(R Z5843 u112 112),Z2018,Z2018⟩,⟨Z2833,(R Z7002 u70 70),Z2833,Z2833⟩⟩,⟨⟨Z369,(R Z4476 u96 96),(R Z7658 u88 88),Z369⟩,⟨(R u26 Z1323 26),(R Z5388 u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2197,Z6494,Z2197,Z2197⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7195 u82 82),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4793,Z7741,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1534,(R Z5543 u96 96),Z1534,Z1534⟩,⟨Z2456,Z6797,Z2456,Z2456⟩,⟨Z3267,(R Z7398 u82 82),Z3267,Z3267⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),(R Z4887 u126 126),Z7847,(R (R Z1038 u82 82) u88 88)⟩,⟨(R u107 Z1827 107),(R Z5734 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2668 124),(R Z6911 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3566,(R Z7468 u82 82),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7474 u82 82),(R u1 Z11 1)⟩,⟨Z1056,Z4893,Z1056,Z1056⟩,⟨Z1849,(R (R Z5746 u93 93) u112 112),Z1849,Z1849⟩,⟨(R u124 Z2674 124),(R (R Z6933 u70 70) u82 82),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z187,Z3831,(R Z7573 u88 88),Z187⟩,⟨Z1188,(R (R Z5019 u96 96) u126 126),Z1188,Z1188⟩,⟨Z2026,(R Z5853 u112 112),Z2026,Z2026⟩,⟨Z2838,(R Z7007 u70 70),Z2838,Z2838⟩⟩,⟨⟨Z386,Z4512,(R Z7668 u88 88),Z386⟩,⟨(R u26 Z1328 26),(R Z5398 u112 112),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2206,Z6534,Z2206,Z2206⟩,⟨(R u107 Z3042 107),Z7202,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z794 16),Z4801,Z7747,(R u16 Z794 16)⟩,⟨Z1574,(R (R Z5549 u96 96) u126 126),Z1574,Z1574⟩,⟨(R u49 Z2505 49),(R Z6806 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3278,(R Z7403 u82 82),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7499,(R u1 Z39 1)⟩,⟨Z1098,(R Z4947 u112 112),Z1098,Z1098⟩,⟨Z1877,(R Z5767 u96 96),Z1877,Z1877⟩,⟨Z2748,(R Z6950 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z269 u14 14),Z3884,Z7601,(R Z269 u14 14)⟩,⟨Z1208,(R Z5037 u112 112),Z1208,Z1208⟩,⟨Z2053,(R Z6050 u70 70),Z2053,Z2053⟩,⟨Z2856,(R Z7032 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z492 78),(R Z4588 u96 96),(R Z7685 u88 88),(R u78 Z492 78)⟩,⟨Z1394,(R Z5455 u93 93),Z1394,Z1394⟩,⟨(R u107 Z2239 107),Z6682,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3096 124),(R Z7227 u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z958,(R Z4838 u93 93),Z7767,Z958⟩,⟨Z1630,(R Z5662 u93 93),Z1630,Z1630⟩,⟨(R u49 Z2526 49),Z6837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3340,(R Z7420 u82 82),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,Z7519,(R u65 Z115 65)⟩,⟨Z1114,(R Z4968 u93 93),Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z5789,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2783,(R (R Z6971 u70 70) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z334 79),Z4068,Z7631,(R u79 Z334 79)⟩,⟨Z1227,Z5328,Z1227,Z1227⟩,⟨Z2069,(R Z6322 u82 82),Z2069,Z2069⟩,⟨Z2880,(R Z7107 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z558 107),(R Z4696 u112 112),Z7710,(R u107 Z558 107)⟩,⟨(R u26 Z1416 26),(R Z5479 u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2300 45),(R Z6730 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3169,Z7247,Z3169,Z3169⟩⟩,⟨⟨Z989,(R Z4855 u93 93),Z7793,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5688 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3471,(R Z7436 u82 82),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z166,Z3793,Z7549,Z166⟩,⟨Z1155,Z5001,Z1155,Z1155⟩,⟨Z1983,(R Z5823 u112 112),Z1983,Z1983⟩,⟨Z2818,(R Z6990 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z358 16),Z4348,(R Z7647 u88 88),(R u16 Z358 16)⟩,⟨(R u26 Z1312 26),(R Z5373 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z7151,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),Z4747,Z7729,(R Z616 u80 80)⟩,⟨Z1488,(R Z5522 u96 96),Z1488,Z1488⟩,⟨(R u45 Z2334 45),(R Z6782 u82 82),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3246,Z7278,Z3246,Z3246⟩⟩,⟨⟨Z1006,(R Z4874 u126 126),Z7832,Z1006⟩,⟨Z1779,(R Z5718 u93 93),Z1779,Z1779⟩,⟨Z2651,(R Z6895 u70 70),Z2651,Z2651⟩,⟨Z3524,(R Z7454 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7480 u82 82),(R u65 Z21 65)⟩,⟨Z1067,(R Z4899 u126 126),Z1067,Z1067⟩,⟨Z1858,(R Z5753 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2688 49),(R (R Z6937 u70 70) u82 82),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z191,Z3868,Z7578,Z191⟩,⟨Z1192,Z5023,Z1192,Z1192⟩,⟨Z2035,(R Z5862 u126 126),Z2035,Z2035⟩,⟨Z2843,(R Z7016 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4532 u93 93),(R Z7673 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1365,(R Z5408 u112 112),Z1365,Z1365⟩,⟨(R u43 Z2222 43),Z6566,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3080 124),Z7208,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u14 14) u15 15) 16),(R Z4808 u112 112),Z7753,(R u16 (R (R Z798 u14 14) u15 15) 16)⟩,⟨Z1581,(R Z5561 u112 112),Z1581,Z1581⟩,⟨(R u113 Z2509 113),Z6817,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3286 u60 60),(R Z7408 u82 82),(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R Z7503 u88 88),(R u1 Z43 1)⟩,⟨Z1102,Z4954,Z1102,Z1102⟩,⟨Z1882,(R (R Z5772 u96 96) u126 126),Z1882,Z1882⟩,⟨Z2757,(R Z6956 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z273 u14 14),Z3976,Z7609,(R Z273 u14 14)⟩,⟨Z1212,(R Z5042 u112 112),Z1212,Z1212⟩,⟨Z2057,Z6102,Z2057,Z2057⟩,⟨Z2860,Z7043,Z2860,Z2860⟩⟩,⟨⟨(R u78 Z503 78),(R Z4616 u126 126),Z7689,(R u78 Z503 78)⟩,⟨Z1399,(R Z5464 u96 96),Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R Z6713 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3100 124),(R Z7231 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z968,Z4842,Z7775,Z968⟩,⟨(R u16 Z1635 16),(R (R Z5667 u96 96) u112 112),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R (R Z7424 u82 82) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,Z7525,(R u65 Z125 65)⟩,⟨(R (R Z1143 u82 82) u88 88),Z4973,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨Z1943,(R Z5797 u112 112),Z1943,Z1943⟩,⟨Z2787,(R (R Z6975 u70 70) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z341 79),Z4088,(R Z7635 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1260 26),(R Z5335 u112 112),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2081,(R Z6346 u82 82),Z2081,Z2081⟩,⟨(R Z2890 u88 88),(R Z7117 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z589,(R Z4732 u126 126),Z7717,Z589⟩,⟨(R u26 Z1424 26),Z5484,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2311 45),Z6747,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3182,Z7253,Z3182,Z3182⟩⟩,⟨⟨Z993,(R Z4860 u96 96),Z7806,Z993⟩,⟨Z1754,(R (R Z5700 u112 112) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,(R Z7440 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3800,Z7555,Z175⟩,⟨Z1159,(R Z5005 u93 93),Z1159,Z1159⟩,⟨(R Z1992 u70 70),(R Z5828 u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2822,(R Z6994 u70 70),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z362 16),(R Z4364 u126 126),(R Z7651 u88 88),(R u16 Z362 16)⟩,⟨(R u26 Z1316 26),(R (R Z5377 u96 96) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6446,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2975 124),Z7172,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),Z4785,Z7733,(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1521,(R (R Z5532 u93 93) u96 96),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6787 u82 82),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3258 u111 111),Z7284,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z1010,(R Z4878 u112 112),Z7836,Z1010⟩,⟨Z1784,(R (R Z5723 u93 93) u126 126),Z1784,Z1784⟩,⟨Z2660,(R Z6903 u70 70),Z2660,Z2660⟩,⟨Z3546,(R Z7459 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7486 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z1089 u81 81) u93 93),Z4938,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1864,(R Z5757 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R (R Z6941 u70 70) u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,Z7583,(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),Z5028,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2044 u111 111),(R Z5871 u126 126),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2847,(R Z7020 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),(R Z4552 u93 93),(R Z7677 u88 88),(R u65 Z434 65)⟩,⟨Z1383,(R Z5417 u126 126),Z1383,Z1383⟩,⟨(R u107 Z2226 107),Z6599,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3087 124),Z7214,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4815 u93 93),Z7757,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1590,(R Z5577 u112 112),Z1590,Z1590⟩,⟨(R u113 Z2515 113),(R Z6821 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R Z7412 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7508 u88 88),(R u65 Z65 65)⟩,⟨Z1106,Z4958,Z1106,Z1106⟩,⟨Z1887,(R (R Z5777 u96 96) u126 126),Z1887,Z1887⟩,⟨Z2764,(R Z6960 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z323,(R Z4012 u96 96),Z7617,Z323⟩,⟨Z1219,(R Z5047 u112 112),Z1219,Z1219⟩,⟨Z2061,Z6182,Z2061,Z2061⟩,⟨Z2867,(R (R Z7070 u82 82) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z542 107),(R Z4632 u112 112),Z7695,(R u107 Z542 107)⟩,⟨Z1408,(R (R Z5468 u96 96) u112 112),Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R Z6720 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3104 124),(R Z7235 u88 88),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z979,(R Z4847 u126 126),Z7780,Z979⟩,⟨(R u16 Z1641 16),Z5672,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2550 113),Z6847,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R (R Z7428 u82 82) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7530,(R u65 Z130 65)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R Z4991 u93 93),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1962,(R (R Z5809 u112 112) u126 126),Z1962,Z1962⟩,⟨Z2803,(R (R Z6980 u70 70) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z345,(R Z4104 u112 112),(R Z7639 u88 88),Z345⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R Z5352 u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2088,Z6382,Z2088,Z2088⟩,⟨(R u49 Z2902 49),Z7131,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z605,Z4739,Z7721,Z605⟩,⟨Z1447,(R Z5492 u126 126),Z1447,Z1447⟩,⟨(R u109 Z2322 109),Z6754,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3220,Z7261,Z3220,Z3220⟩⟩,⟨⟨Z998,(R Z4864 u96 96),Z7815,Z998⟩,⟨Z1769,(R (R Z5708 u93 93) u96 96),Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z6882,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z7444 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z179,Z3816,Z7560,Z179⟩,⟨Z1164,(R (R Z5010 u93 93) u126 126),Z1164,Z1164⟩,⟨Z1996,(R Z5837 u126 126),Z1996,Z1996⟩,⟨Z2830,(R Z6999 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z366,(R Z4384 u96 96),(R Z7655 u88 88),Z366⟩,⟨(R u26 Z1320 26),Z5382,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2177,(R Z6470 u88 88),Z2177,Z2177⟩,⟨(R u43 Z3015 43),(R Z7192 u82 82),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4790,Z7737,(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1528,(R (R Z5540 u93 93) u126 126),Z1528,Z1528⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6792 u82 82),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3263 u111 111),Z7289,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z1035,Z4883,Z7842,Z1035⟩,⟨(R u107 Z1815 107),(R (R Z5727 u93 93) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2665 124),(R Z6908 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3551,(R Z7465 u82 82),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3620,Z7490,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1094 u81 81) u93 93),Z4943,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1870,(R Z5762 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z6945 u70 70) u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7591,(R u65 Z233 65)⟩,⟨Z1203,Z5032,Z1203,Z1203⟩,⟨Z2049,Z6006,Z2049,Z2049⟩,⟨Z2852,(R Z7026 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4568 u96 96),(R Z7681 u88 88),Z459⟩,⟨Z1389,(R Z5444 u96 96),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6646,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3092 124),Z7220,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z936,(R Z4821 u112 112),Z7761,Z936⟩,⟨(R u79 Z1617 79),(R Z5586 u126 126),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨Z2522,(R Z6827 u88 88),Z2522,Z2522⟩,⟨Z3322,(R Z7416 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,Z7512,(R u1 Z89 1)⟩,⟨Z1110,Z4962,Z1110,Z1110⟩,⟨(R u45 Z1892 45),(R (R Z5782 u96 96) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2776,(R Z6966 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z329,Z4028,Z7624,Z329⟩,⟨Z1223,Z5053,Z1223,Z1223⟩,⟨Z2065,(R (R Z6302 u82 82) u88 88),Z2065,Z2065⟩,⟨Z2872,(R Z7081 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4672,Z7702,(R u107 (R u79 Z551 79) 107)⟩,⟨Z1412,Z5473,Z1412,Z1412⟩,⟨(R u107 Z2272 107),(R Z6724 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),Z7239,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z984 u81 81),(R Z4851 u93 93),Z7785,(R Z984 u81 81)⟩,⟨(R u16 Z1645 16),(R Z5678 u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2556 113),Z6855,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,(R (R Z7432 u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3764,Z7536,Z160⟩,⟨Z1151,Z4996,Z1151,Z1151⟩,⟨Z1970,(R Z5818 u112 112),Z1970,Z1970⟩,⟨Z2809,(R Z6985 u70 70),Z2809,Z2809⟩⟩,⟨⟨Z354,Z4256,(R Z7643 u88 88),Z354⟩,⟨(R u26 Z1308 26),(R (R Z5363 u93 93) u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2097 u112 112),Z6410,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u113 Z2930 113),Z7140,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4743,Z7725,(R Z612 u80 80)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5502 u112 112),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨Z2329,Z6763,Z2329,Z2329⟩,⟨Z3236,Z7268,Z3236,Z3236⟩⟩,⟨⟨Z1002,Z4869,Z7822,Z1002⟩,⟨Z1773,(R (R Z5713 u93 93) u96 96),Z1773,Z1773⟩,⟨Z2628,(R (R Z6889 u70 70) u88 88),Z2628,Z2628⟩,⟨Z3512,(R Z7448 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z183,Z3826,(R Z7567 u88 88),Z183⟩,⟨Z1173,(R Z5014 u96 96),Z1173,Z1173⟩,⟨Z2020,(R (R Z5845 u112 112) u126 126),Z2020,Z2020⟩,⟨Z2834,(R Z7003 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z370 16),Z4488,(R Z7659 u88 88),(R u16 Z370 16)⟩,⟨(R u26 Z1324 26),Z5389,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2201,Z6506,Z2201,Z2201⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7196 u82 82),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4794 u112 112),Z7743,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u26 Z1537 26),(R Z5544 u96 96),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u49 Z2490 49),Z6800,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3268,(R (R Z7399 u82 82) u88 88),Z3268,Z3268⟩⟩,⟨⟨(R Z1040 u88 88),Z4888,Z7848,(R Z1040 u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z5738 u93 93) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2669 124),(R Z6912 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3569,(R Z7469 u82 82),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38003 ok38003)
