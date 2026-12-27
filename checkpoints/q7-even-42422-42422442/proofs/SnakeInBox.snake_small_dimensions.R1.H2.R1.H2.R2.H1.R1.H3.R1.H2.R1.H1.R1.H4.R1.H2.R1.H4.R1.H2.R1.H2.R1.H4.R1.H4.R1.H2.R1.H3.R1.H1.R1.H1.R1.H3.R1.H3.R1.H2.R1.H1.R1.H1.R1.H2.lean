import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1491107) (lf 57349) (lf 57349)) (node (lf 1044936279962452104) (lf 1135012671428460608) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 120960037978252) (lf 11409817642) (lf 120960037978252) (lf 120960037978252)) (lf 132507192090831)) (node (node (lf 110512261111941) (lf 1117004870861127756) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583834129) (lf 14966784056) (lf 7583834129) (lf 7583834129)) (node (lf 974871) (lf 1044926379995037734) (lf 974871) (lf 974871)) (lf 16577880247)) (node (node (lf 88520417992841) (lf 954857684640038936) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819341483) (lf 1044923083876270092) (lf 12819341483) (lf 12819341483)) (node (lf 15101305037) (lf 12751568958) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 123708011454609) (lf 116561118134336) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 846764700808478740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527) (lf 3490145))) (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 8855355999663247949896) (lf 7315234853) (lf 7315234853)) (node (lf 44535523156041) (lf 12751994942) (lf 44535523156041) (lf 44535523156041)) (lf 7584211049)) (node (node (lf 13624500363) (lf 92368640737296) (lf 13624500363) (lf 13624500363)) (node (lf 4094107685) (lf 6936615357632695353352) (lf 4094107685) (lf 4094107685)) (node (lf 1777753) (lf 127554758180906) (lf 1777753) (lf 1777753)) (lf 136905641107641)) (node (node (lf 5704425477) (lf 94568603549726) (lf 5704425477) (lf 5704425477)) (node (lf 1548349) (lf 765688909715030028) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 16375513196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927)) (node (node (lf 3020234789) (lf 123158993305676) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 6789203541226405904404) (lf 5302198343) (lf 5302198343)) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1044957718224109576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 6936741473815424745508) (lf 62128917192777) (lf 62128917192777)) (lf 16577880243)) (node (node (lf 918813498284261508) (lf 9150341744470226436112) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107859607) (lf 6936714436824497684488) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 134152364916786) (lf 16711885001) (lf 16711885001)) (lf 2089211)) (node (node (lf 31337759285257) (lf 112161460944936) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 882782500026875916) (lf 12953575583) (lf 12953575583)) (lf 1876131) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 131956428636256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 107762072190996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9150666052579048063144) (lf 3383707))) (node (node (node (lf 13356032135) (lf 112163273752652) (lf 13356032135) (lf 13356032135)) (node (lf 368657) (lf 1004393987374891044) (lf 368657) (lf 368657)) (node (lf 134705007206597) (lf 104464611000356) (lf 134705007206597) (lf 134705007206597)) (lf 139104664461525)) (node (node (lf 113810124955783) (lf 12885426200) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639529) (lf 9127690248) (lf 8120639529) (lf 8120639529)) (node (lf 1827019) (lf 12348915768) (lf 1827019) (lf 1827019)) (lf 139104999932092)) (node (node (lf 34636696870935) (lf 136350985551916) (lf 34636696870935) (lf 34636696870935)) (node (lf 106115691421857) (lf 91268994875406) (lf 106115691421857) (lf 106115691421857)) (lf 7315693637) (lf 3457359)) (node (node (lf 7046897705) (lf 9298086841542593069086) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 11007164452) (lf 13893197963) (lf 13893197963)) (lf 68727060930605) (lf 918841536031588368)))) (node (node (node (node (lf 1138821) (lf 13087801408) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 1008922876978135124) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100948774286038799349235726) (lf 1098976176351641650) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773485263)) (node (node (lf 7379454313395251101828) (lf 1135023667417153620) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308920467) (lf 1728592) (lf 16308920467) (lf 16308920467)) (node (lf 1777863) (lf 97867943788586) (lf 1777863) (lf 1777863)) (lf 2039929)) (node (node (lf 87970662170764) (lf 109963377180696) (lf 87970662170764) (lf 87970662170764)) (node (lf 16845873331) (lf 6567779557548658819084) (lf 16845873331) (lf 16845873331)) (node (lf 16980353229) (lf 13154222148) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 1008911880453079184) (lf 138551351017536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 10738630676) (lf 112713432342661) (lf 112713432342661)) (lf 15503777959) (lf 3195235))) (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 9298276015816687157320) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 1310800) (lf 53331750412361) (lf 53331750412361)) (lf 7584194641)) (node (node (lf 9887652990688889487364) (lf 109960827043856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852204069) (lf 666607517010395144) (lf 7852204069) (lf 7852204069)) (node (lf 5973385241) (lf 6936804531906789441586) (lf 5973385241) (lf 5973385241)) (lf 9187586568371679461560)) (node (node (lf 116558232961156) (lf 112160789856286) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107757) (lf 801717706734059532) (lf 8389107757) (lf 8389107757)) (lf 123709958095064) (lf 3195173)) (node (node (lf 125905424130181) (lf 139651667968076) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503843527) (lf 6936804515414115024916) (lf 15503843527) (lf 15503843527)) (lf 128108608430249) (lf 3449251))) (node (node (node (lf 13221798021) (lf 878307491057238046) (lf 13221798021) (lf 13221798021)) (node (lf 352271) (lf 1004396184787566604) (lf 352271) (lf 352271)) (node (lf 696403) (lf 6789203550022498926628) (lf 696403) (lf 696403)) (lf 8389566579)) (node (node (lf 918828891648401540) (lf 9150485859658302554128) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015642742935) (lf 8560036922513145774088) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 855785089639366712) (lf 1007709) (lf 1007709)) (lf 68727329366077)) (node (node (lf 84628054252196339615170568) (lf 131952670539816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200686117023) (lf 1098955282677858316) (lf 140200686117023) (lf 140200686117023)) (lf 1990891) (lf 3195205)) (node (node (lf 31338833174565) (lf 136355548954736) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 127553281785876) (lf 128106595147913) (lf 128106595147913)) (lf 9150666052578913616040) (lf 3506559))) (node (node (node (lf 40133852209159) (lf 138551552819324) (lf 40133852209159) (lf 40133852209159)) (node (lf 532497) (lf 122606553235492) (lf 532497) (lf 532497)) (node (lf 9003002018649834406084) (lf 1071946878650515492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1117027414004498644)) (node (node (lf 927828394321764490) (lf 14227767320) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 66524816023577) (lf 78074720927756) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 107764756545596) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777367054) (lf 13423263816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194305118368) (lf 103363622961166) (lf 869299194305118368) (lf 869299194305118368)) (lf 16443580645) (lf 3424597)) (node (node (lf 128104447402149) (lf 9150449844055423057960) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 882796797167697958) (lf 44535388872717) (lf 44535388872717)) (lf 110016824881924623630630956) (lf 1144021517400522768)))) (node (node (node (node (lf 1138823) (lf 13690830915) (lf 1138823) (lf 1138823)) (node (lf 3020251149) (lf 9150539929242110165056) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 1098979474886524984) (lf 113813078204559) (lf 113813078204559)) (lf 1080995317913796814)) (node (node (lf 2885787659) (lf 1144046259834699888) (lf 2885787659) (lf 2885787659)) (node (lf 3825623061) (lf 5239505895649074839560) (lf 3825623061) (lf 3825623061)) (node (lf 2023635) (lf 846770195682263082) (lf 2023635) (lf 2023635)) (lf 13872496543863466033208)) (node (node (lf 10403094675) (lf 1116998268757737496) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 9002749775282748817420) (lf 12819194011) (lf 12819194011)) (node (lf 1040479) (lf 130849266565200) (lf 1040479) (lf 1040479)) (lf 3326221)) (node (node (lf 319523) (lf 116561655005256) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 738671709997269012) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 2483200005) (lf 16643981347) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 9298167931624653324364) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 1310828) (lf 53331750412305) (lf 53331750412305)) (lf 16175186152)) (node (node (lf 9887797121270128132100) (lf 123154966773776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236821) (lf 765699906710355976) (lf 7852236821) (lf 7852236821)) (node (lf 8120901705) (lf 103366038880306) (lf 8120901705) (lf 8120901705)) (lf 8523849851)) (node (node (lf 2080579607) (lf 131951999451166) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472877) (lf 828739304498331660) (lf 139101174472877) (lf 139101174472877)) (lf 123709958062240) (lf 3162407)) (node (node (lf 1026913085091496068) (lf 136353267253326) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 828743702544842772) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593) (lf 3187075))) (node (node (node (lf 9597689991) (lf 1080971123556745246) (lf 9597689991) (lf 9597689991)) (node (lf 909351) (lf 122605076611086) (lf 909351) (lf 909351)) (node (lf 1728659) (lf 6936804524210208047140) (lf 1728659) (lf 1728659)) (lf 8389566565)) (node (node (lf 5301739535) (lf 9371873810140984098832) (lf 5301739535) (lf 5301739535)) (node (lf 9076626847213796245654) (lf 846751502105542664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 1044936275599687736) (lf 679963) (lf 679963)) (lf 14020088513050138345532)) (node (node (lf 2080595987) (lf 12215222316) (lf 2080595987) (lf 2080595987)) (node (lf 140200551833759) (lf 720657313769357326) (lf 140200551833759) (lf 140200551833759)) (lf 1990819) (lf 3375433)) (node (node (lf 7046766631) (lf 139654620758136) (lf 7046766631) (lf 7046766631)) (node (lf 1044945627757707400) (lf 134150351650836) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943819) (lf 10939924496))) (node (node (node (lf 40134926016521) (lf 1144021520621748288) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020234769) (lf 1044957720237375526) (lf 3020234769) (lf 3020234769)) (node (lf 9003002017000365523092) (lf 765703203366191142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079)) (node (node (lf 1140973581) (lf 16912449560) (lf 1140973581) (lf 1140973581)) (node (lf 136901614297257) (lf 6936642381429482881036) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 1098981670956924988) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 8191075032088930599054) (lf 15033876576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 1071934784022380558) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3359063)) (node (node (lf 101716168319113) (lf 9150485875051465343020) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 1098969579281874982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1957999) (lf 139651063988248)))) (node (node (node (node (lf 1204363) (lf 14227767331) (lf 1204363) (lf 1204363)) (node (lf 59927477723179) (lf 9298276011418640646208) (lf 59927477723179) (lf 59927477723179)) (node (lf 999912930287337614) (lf 103364831313980) (lf 999912930287337614) (lf 999912930287337614)) (lf 1974385)) (node (node (lf 13624254603) (lf 9663873040) (lf 13624254603) (lf 13624254603)) (node (lf 7852236851) (lf 8559919828922833928200) (lf 7852236851) (lf 7852236851)) (node (lf 2023623) (lf 882798992701292586) (lf 2023623) (lf 2023623)) (lf 136905775554793)) (node (node (lf 1220629) (lf 1008922871206674456) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187482) (lf 6567806579146423091212) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2089183) (lf 1071984262045859944) (lf 2089183) (lf 2089183)) (lf 3490073)) (node (node (lf 1368227) (lf 138551887888456) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 91269397528596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807456308923179341512744) (lf 3309933))) (node (node (node (lf 10000343173) (lf 16912449571) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 9298239993616737894484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 8560036937906308562980) (lf 44535388905489) (lf 44535388905489)) (lf 1974504)) (node (node (lf 95117487743109) (lf 139647641436176) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107957911) (lf 1044923083607834632) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 8781695112063214223410) (lf 14564368585) (lf 14564368585)) (lf 16980599019)) (node (node (lf 12282224791) (lf 94569274638376) (lf 12282224791) (lf 12282224791)) (node (lf 8523358271) (lf 846753703007846412) (lf 8523358271) (lf 8523358271)) (lf 1892581) (lf 3350935)) (node (node (lf 127005875314855) (lf 131955623329876) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 103364025614356) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 10134610055) (lf 100066833752104) (lf 10134610055) (lf 10134610055)) (node (lf 4228210727) (lf 10738098256) (lf 4228210727) (lf 4228210727)) (node (lf 102762089264516544363790356) (lf 101166076067876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 87420906365063) (lf 10603446296) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543145) (lf 104462731952136) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 8781695115361749106744) (lf 1810643) (lf 1810643)) (lf 139104664395965)) (node (node (lf 1302683) (lf 113261241024556) (lf 1302683) (lf 1302683)) (node (lf 4362592313) (lf 87970460336142) (lf 4362592313) (lf 4362592313)) (lf 7852597349) (lf 3391821)) (node (node (lf 2751766537) (lf 7600923336363444011038) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 846766900637040676) (lf 13893214411) (lf 13893214411)) (lf 1126030764498567338) (lf 878294295977984016))) (node (node (node (lf 79791760605869320014209030) (lf 1135017070347386952) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7583670289) (lf 14161428530) (lf 7583670289) (lf 7583670289)) (node (lf 729111) (lf 101166210285606) (lf 729111) (lf 729111)) (lf 17114800375)) (node (node (lf 5435957261) (lf 100066832744472) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 738678309214519308) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820749) (lf 882809985938522174) (lf 6241820749) (lf 6241820749)) (lf 1148553160883421374)) (node (node (lf 8191210140077751713934) (lf 17047142526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 747685509006147604) (lf 1613893) (lf 1613893)) (lf 16040927463) (lf 3375457)) (node (node (lf 828755251310133384) (lf 900825490804768832) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 990904631520952460) (lf 882798996190953514) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584211023) (lf 13087604776))))) (node (node (node (node (node (lf 90117) (lf 1491011) (lf 90117) (lf 90117)) (node (lf 10994736873683535806474) (lf 1135017069474971720) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 828760198708920370) (lf 1695823) (lf 1695823)) (lf 140203907735783)) (node (node (lf 110512261177481) (lf 1135019269370642508) (lf 110512261177481) (lf 110512261177481)) (node (lf 11216124835160998084624) (lf 14161510460) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 103367511432038938879508502) (lf 1098969576329019430) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783975)) (node (node (lf 88520417976457) (lf 1008900880973791256) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819341467) (lf 87970326347788) (lf 12819341467) (lf 12819341467)) (node (lf 16980386013) (lf 130854635290686) (lf 16980386013) (lf 16980386013)) (lf 3547567)) (node (node (lf 105563922088080) (lf 123158187999296) (lf 105563922088080) (lf 105563922088080)) (node (lf 97926681115943859833552900) (lf 882793497827508244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 15033720928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 8265069196502723313736) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412365) (lf 1044942876427747396) (lf 53331750412365) (lf 53331750412365)) (lf 7584211025)) (node (node (lf 7453250302387237781643) (lf 94567664025616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107669) (lf 78074452492296) (lf 4094107669) (lf 4094107669)) (node (lf 6510288981) (lf 1098971775352274986) (lf 6510288981) (lf 6510288981)) (lf 1121531563521933528)) (node (node (lf 10000416900) (lf 12215107614) (lf 10000416900) (lf 10000416900)) (node (lf 4362575917) (lf 9002776796880513089548) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 134156391448686) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473695)) (node (node (lf 88255274378863047984037892) (lf 131955086458956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 801722104780570644) (lf 13893181639) (lf 13893181639)) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (node (lf 103365704188044) (lf 1004392886252634124) (lf 103365704188044) (lf 103365704188044)) (node (lf 53331750363153) (lf 765702103854563364) (lf 53331750363153) (lf 53331750363153)) (lf 16846315699)) (node (node (lf 7527046280383705464964) (lf 7600923328666862616592) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 8560027915313891016712) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 846777892263657528) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2056435)) (node (node (lf 10330428896601853558792) (lf 113260972589096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114341567) (lf 107761535320076) (lf 17114341567) (lf 17114341567)) (lf 1925351) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 136354475212896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877768) (lf 9932767252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8855486620552901755048) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 123158390030432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 925741) (lf 1004396186398179364) (lf 925741) (lf 925741)) (node (lf 121510330671253) (lf 11006509092) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618513108)) (node (node (lf 711647915559436422) (lf 13422362648) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120639513) (lf 134149546344456) (lf 8120639513) (lf 8120639513)) (node (lf 2056415) (lf 134152767569976) (lf 2056415) (lf 2056415)) (lf 1139548161054572732)) (node (node (lf 10551960965571011592206) (lf 138550008840236) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691389089) (lf 93468018163726) (lf 106115691389089) (lf 106115691389089)) (lf 7315693605) (lf 3539279)) (node (node (lf 7046766601) (lf 9298113863140357341214) (lf 7046766601) (lf 7046766601)) (node (lf 8634004080183119200394) (lf 765703206855852070) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129722466349) (lf 1008913528579162128)))) (node (node (node (node (lf 1204357) (lf 13423108168) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1144037462869262432) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 11946688562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452495)) (node (node (lf 900812293645844612) (lf 1144030866671910996) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 1826924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023641) (lf 828755797172748330) (lf 2023641) (lf 2023641)) (lf 66528306077753)) (node (node (lf 87970662170760) (lf 112162400469016) (lf 87970662170760) (lf 87970662170760)) (node (lf 12684976283) (lf 6789140486433576091660) (lf 12684976283) (lf 12684976283)) (node (lf 1135030266232471756) (lf 134153572876356) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3195149)) (node (node (lf 1008911880453079184) (lf 139650862661696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 6272631656766815633428) (lf 125908377215173) (lf 125908377215173)) (lf 9076870068535266164902) (lf 3309923))) (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 8265069198701746569292) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434569) (lf 127554087125096) (lf 62127843434569) (lf 62127843434569)) (lf 7584161873)) (node (node (lf 9887797105876965343236) (lf 112159850332176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852204053) (lf 8559955857719852957704) (lf 7852204053) (lf 7852204053)) (node (lf 6510288969) (lf 828760195219259442) (lf 6510288969) (lf 6510288969)) (lf 1121531562716496056)) (node (node (lf 116558232961156) (lf 113260301500446) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 9002812825677532119052) (lf 12953559213) (lf 12953559213)) (lf 1013431976714764448) (lf 3227941)) (node (node (lf 774711505958748292) (lf 116562057658446) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893165191) (lf 7010591491709087449108) (lf 13893165191) (lf 13893165191)) (lf 136905372803301) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 900827138461597726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 909355) (lf 950363984375562252) (lf 909355) (lf 909355)) (node (lf 1745107) (lf 801730900873592868) (lf 1745107) (lf 1745107)) (lf 68727597867093)) (node (node (lf 1171471) (lf 9298059812248247402512) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 91268592222216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 855785091518414904) (lf 761883) (lf 761883)) (lf 14020088513050675347548)) (node (node (lf 10330573028832560988168) (lf 136350717116456) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 9396125708) (lf 12819292319) (lf 12819292319)) (lf 1925315) (lf 3227973)) (node (node (lf 57727112241189) (lf 138554572243056) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 1071938082557493268) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3539327))) (node (node (node (lf 40133852209157) (lf 139651064447102) (lf 40133852209157) (lf 40133852209157)) (node (lf 925761) (lf 14161313828) (lf 925761) (lf 925761)) (node (lf 8117540287063797563540) (lf 1098968476817391652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513980628)) (node (node (lf 927828394321764486) (lf 15033171992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524279021593) (lf 6272559594774731063308) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 12617121852) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 88521357615247) (lf 13691699276) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115624304800) (lf 104463134605326) (lf 106115624304800) (lf 106115624304800)) (lf 15638241477) (lf 3473749)) (node (node (lf 101716168335497) (lf 7822320299542938452008) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 1044926383753330726) (lf 59928820162573) (lf 59928820162573)) (lf 110016382146554406048989228) (lf 1335320)))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 9298113881832055013440) (lf 7315234859) (lf 7315234859)) (node (lf 131405532717199) (lf 12349341752) (lf 131405532717199) (lf 131405532717199)) (lf 1144046262788374734)) (node (node (lf 9597722763) (lf 1135043458626453624) (lf 9597722763) (lf 9597722763)) (node (lf 7852204083) (lf 720652915320127496) (lf 7852204083) (lf 7852204083)) (node (lf 1827015) (lf 9002857878166480322602) (lf 1827015) (lf 1827015)) (lf 113643491687329514818043960)) (node (node (lf 12013707411) (lf 954873077803057176) (lf 12013707411) (lf 12013707411)) (node (lf 16845889707) (lf 90169349013516) (lf 16845889707) (lf 16845889707)) (node (lf 778271) (lf 884816) (lf 778271) (lf 778271)) (lf 3375385)) (node (node (lf 352291) (lf 123158724870216) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 9002749779680795328532) (lf 125907840311429) (lf 125907840311429)) (lf 62129453998121) (lf 3178861))) (node (node (node (lf 4630683653) (lf 16644333688) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 9298113889528636407886) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 15973220462) (lf 62127843434513) (lf 62127843434513)) (lf 16175186152)) (node (node (lf 9887797121270329483268) (lf 131951059927056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852040213) (lf 801728703729385480) (lf 7852040213) (lf 7852040213)) (node (lf 5973286937) (lf 855781792983531570) (lf 5973286937) (lf 5973286937)) (lf 8523833451)) (node (node (lf 10671546515) (lf 136350046027806) (lf 10671546515) (lf 10671546515)) (node (lf 138551351550124) (lf 9002839847275296391180) (lf 138551351550124) (lf 138551351550124)) (lf 843877) (lf 3227943)) (node (node (lf 1026915284114751620) (lf 138552290541646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9002839851673342902292) (lf 40136939708425) (lf 40136939708425)) (lf 136904835899561) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1134996726899245086) (lf 10134560903) (lf 10134560903)) (node (lf 516111) (lf 116008409726996) (lf 516111) (lf 516111)) (node (lf 1744981) (lf 8560118002699601379364) (lf 1744981) (lf 1744981)) (lf 8389566549)) (node (node (lf 5301854223) (lf 9150539902853831098384) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651826838) (lf 846751503984590856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 101162318168120) (lf 1007691) (lf 1007691)) (lf 114852565098911132447113276)) (node (node (lf 2080595979) (lf 105564659515436) (lf 2080595979) (lf 2080595979)) (node (lf 1144019871287656606) (lf 747685508603494414) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 8929278100447367282850) (lf 3408201)) (node (node (lf 57728185999399) (lf 139654889193596) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296258696) (lf 765702107344224292) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943787) (lf 9664225296))) (node (node (node (lf 40134926082057) (lf 918844288233209928) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583670313) (lf 122606955888682) (lf 7583670313) (lf 7583670313)) (node (lf 778329) (lf 93469628776486) (lf 778329) (lf 778329)) (lf 8523800691)) (node (node (lf 1140973577) (lf 17046683672) (lf 1140973577) (lf 1140973577)) (node (lf 136902151184553) (lf 666609717912698892) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321749) (lf 12617351228) (lf 6510321749) (lf 6510321749)) (lf 1148555360443678942)) (node (node (lf 8191210140627843104918) (lf 16107618416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 9530114062) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3424599)) (node (node (lf 128105521160357) (lf 8265060173910305767468) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713566560397) (lf 11141382182) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574827) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 14228414548) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 9372081002112122585152) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 1098981673909780540) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129856946281)) (node (node (lf 10403045515) (lf 954842291477086224) (lf 10403045515) (lf 10403045515)) (node (lf 3422855189) (lf 630578721870413832) (lf 3422855189) (lf 3422855189)) (node (lf 1630359) (lf 107763548586026) (lf 1630359) (lf 1630359)) (lf 136905775554745)) (node (node (lf 1677893651) (lf 1135023662652096536) (lf 1677893651) (lf 1677893651)) (node (lf 1126004373065121946) (lf 6789167508031340363788) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1826975) (lf 15570141288) (lf 1826975) (lf 1826975)) (lf 3522841)) (node (node (lf 1400995) (lf 139651399532616) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 6936741465019331723284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807751488355205487591464) (lf 3342701))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (node (lf 103365704237220) (lf 9298240000213807661152) (lf 103365704237220) (lf 103365704237220)) (node (lf 62128917192781) (lf 91270471270436) (lf 62128917192781) (lf 62128917192781)) (lf 7852679219)) (node (node (lf 112709673787525) (lf 7084261372214724771856) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669491) (lf 1098966279136378888) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885013) (lf 1071954575231909938) (lf 16711885013) (lf 16711885013)) (lf 2072827)) (node (node (lf 12282159239) (lf 12215189544) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 9002857861673805905932) (lf 69823350956063) (lf 69823350956063)) (lf 1925349) (lf 3375425)) (node (node (lf 819747502366670982) (lf 136353669906516) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 855765300309114900) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081) (lf 3441021))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 2886000655) (lf 14966587500) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726248130400632852) (lf 8560136017098110894116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104933028069)) (node (node (lf 113809185431687) (lf 11274616856) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362543129) (lf 882780299124572168) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 127555697705016) (lf 1810635) (lf 1810635)) (lf 139105000128732)) (node (node (lf 1269907) (lf 116559775957036) (lf 1269907) (lf 1269907)) (node (lf 4362575929) (lf 1071944681774759950) (lf 4362575929) (lf 4362575929)) (lf 7047258181) (lf 3457357)) (node (node (lf 7046766629) (lf 7822284265248361283614) (lf 7046766629) (lf 7046766629)) (node (lf 15772262603) (lf 1044925284241702948) (lf 15772262603) (lf 15772262603)) (lf 68726792478797) (lf 107214598701072))) (node (node (node (lf 79791760605869320014209028) (lf 1144024269602144328) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4362412049) (lf 14966734898) (lf 4362412049) (lf 4362412049)) (node (lf 778263) (lf 103365233573926) (lf 778263) (lf 778263)) (lf 16712130791)) (node (node (lf 5435957257) (lf 864783491727163416) (lf 5435957257) (lf 5435957257)) (node (lf 136351858475176) (lf 747685508469276684) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369941) (lf 107764890763326) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 106113677910161) (lf 109964048269376) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412161093) (lf 765699907515662356) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3408225)) (node (node (lf 1044936279962468516) (lf 927847088569040960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 112713499443340) (lf 1044928582776586282) (lf 112713499443340) (lf 112713499443340)) (lf 8523735147) (lf 11544059948))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597622) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1135019268498227276) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 846774597218435122) (lf 61028331806735) (lf 61028331806735)) (lf 132507192058063)) (node (node (lf 756683911430455428) (lf 1144026468625399884) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282388627) (lf 14966816828) (lf 12282388627) (lf 12282388627)) (node (lf 1777875) (lf 11140956198) (lf 1777875) (lf 1777875)) (lf 17114783927)) (node (node (lf 720655664502898824) (lf 1080958476085461016) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041835) (lf 10738565132) (lf 12685041835) (lf 12685041835)) (node (lf 14832804045) (lf 13153992772) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 123156108132496) (lf 131954281152576) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747322053) (lf 1044923084413141012) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 3539297))) (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (node (lf 7315365933) (lf 8855365006862502707272) (lf 7315365933) (lf 7315365933)) (node (lf 62127843434573) (lf 107762877825092) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695761)) (node (node (lf 1155085) (lf 12214992912) (lf 1155085) (lf 1155085)) (node (lf 7852236857) (lf 720657313366704136) (lf 7852236857) (lf 7852236857)) (node (lf 5973385289) (lf 11409391658) (lf 5973385289) (lf 5973385289)) (lf 1121531563521933496)) (node (node (lf 116558232961156) (lf 105563719991326) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389140541) (lf 93467883945996) (lf 8389140541) (lf 8389140541)) (lf 1585320401457348688) (lf 3490079)) (node (node (lf 95119098552453) (lf 136353133035596) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 9002812830075578630164) (lf 15503794375) (lf 15503794375)) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 11074183301) (lf 100066498166814) (lf 11074183301) (lf 11074183301)) (node (lf 352295) (lf 950350790235832332) (lf 352295) (lf 352295)) (node (lf 62127843385361) (lf 9002776810074652622884) (lf 62127843385361) (lf 62127843385361)) (lf 9224480056519836713138)) (node (node (lf 918828891648401546) (lf 7822320286348798918672) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015642841255) (lf 738665112927502344) (lf 105015642841255) (lf 105015642841255)) (node (lf 778333) (lf 9002857885863061717048) (lf 778333) (lf 778333)) (lf 2056427)) (node (node (lf 10330573011789929414664) (lf 116559507521576) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372703) (lf 9395896332) (lf 106115691372703) (lf 106115691372703)) (lf 1990887) (lf 3547567)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 1044916484659019796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150634525732254580904) (lf 3441023))) (node (node (node (lf 1122313) (lf 136351656992888) (lf 1122313) (lf 1122313)) (node (lf 532521) (lf 1004403882979688484) (lf 532521) (lf 532521)) (node (lf 134705007206549) (lf 1044925280752042020) (lf 134705007206549) (lf 134705007206549)) (lf 1135043461982863588)) (node (node (lf 7600770206283894702214) (lf 13690830872) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953443865) (lf 720654015100207116) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 104466221613116) (lf 1728715) (lf 1728715)) (lf 139104597278908)) (node (node (lf 10551960982613777399830) (lf 139649520484396) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171361) (lf 101164599672846) (lf 106115557171361) (lf 106115557171361)) (lf 7852564549) (lf 3375445)) (node (node (lf 101716168335525) (lf 9371954882630858309662) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 828753601639153702) (lf 1679437) (lf 1679437)) (lf 68726792429645) (lf 1080971122617221136)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 3020251173) (lf 9298077853035035983936) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929432590) (lf 846777895753318456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372026984762366017742)) (node (node (lf 900812294115631238) (lf 1135030264486920288) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4094107699) (lf 16376291444) (lf 4094107699) (lf 4094107699)) (node (lf 1777815) (lf 101166478721066) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312)) (node (node (lf 87970662154376) (lf 123157516910616) (lf 87970662154376) (lf 87970662154376)) (node (lf 16845873323) (lf 6936714439023520940044) (lf 16845873323) (lf 16845873323)) (node (lf 794719) (lf 127550597431376) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 123158188531856) (lf 112163608428616) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111478853765) (lf 6567779561946705330196) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 3211625))) (node (node (node (lf 2483134469) (lf 16107044931) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 8855365009061525962828) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523123217) (lf 1099005863165591656) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488510992464)) (node (node (lf 81000834017446539126980612) (lf 113259361976336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4093943829) (lf 81372987424776) (lf 4093943829) (lf 4093943829)) (node (lf 8120967257) (lf 9002839868166017318962) (lf 8120967257) (lf 8120967257)) (lf 1121530463204868280)) (node (node (lf 14228299908) (lf 116558836432926) (lf 14228299908) (lf 14228299908)) (node (lf 16980123837) (lf 97865930522636) (lf 16980123837) (lf 16980123837)) (lf 1013431976714764448) (lf 3309861)) (node (node (lf 1026915284316102818) (lf 123159127523406) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 828743700665794580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789388489) (lf 3506553))) (node (node (node (lf 1006706695) (lf 918841536971112478) (lf 1006706695) (lf 1006706695)) (node (lf 516135) (lf 1004407179904008204) (lf 516135) (lf 516135)) (node (lf 1728707) (lf 9002812838871671652388) (lf 1728707) (lf 1728707)) (lf 8389599349)) (node (node (lf 2080514063) (lf 9298077826646756917264) (lf 2080514063) (lf 2080514063)) (node (lf 9076653869361651925158) (lf 765686710691774472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 104465953177656) (lf 680011) (lf 680011)) (lf 14020088513050675347516)) (node (node (lf 10330573028832560971784) (lf 138549740404776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325175) (lf 130851279847436) (lf 17114325175) (lf 17114325175)) (lf 1925283) (lf 3293509)) (node (node (lf 3825541159) (lf 139654083887216) (lf 3825541159) (lf 3825541159)) (node (lf 1044953874296258756) (lf 1098959680724369428) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7315742763) (lf 107212047581200))) (node (node (node (lf 22541666230281) (lf 918841539252813888) (lf 22541666230281) (lf 22541666230281)) (node (lf 925713) (lf 14966620196) (lf 925713) (lf 925713)) (node (lf 9003002018649834406036) (lf 11006738468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135043461982748884)) (node (node (lf 927828394254614662) (lf 16107044888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106115288719529) (lf 6567707499954620760076) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056347) (lf 1044938474891575356) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 88521357582479) (lf 13825917006) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115624272032) (lf 882783597659455502) (lf 106115624272032) (lf 106115624272032)) (lf 15638241445) (lf 3490133)) (node (node (lf 128105521160359) (lf 9150485872852442087464) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 91270203408422) (lf 59928551661581) (lf 59928551661581)) (lf 110016824868412175078228012) (lf 1597464)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 9150593972437638709312) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 882808891795603516) (lf 131405532684431) (lf 131405532684431)) (lf 1144046262788341966)) (node (node (lf 10403029131) (lf 1144050657881211000) (lf 10403029131) (lf 10403029131)) (node (lf 4094058533) (lf 6051162634893771505672) (lf 4094058533) (lf 4094058533)) (node (lf 2023647) (lf 103365502009386) (lf 2023647) (lf 2023647)) (lf 13872496543862660726840)) (node (node (lf 12013723795) (lf 1117002666804314136) (lf 12013723795) (lf 12013723795)) (node (lf 855787295240175770) (lf 8560036924712169029644) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843423) (lf 15972810832) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 417827) (lf 131954818023496) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 90169885884436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500509225) (lf 3195245))) (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 8855446074954330406990) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 16375873652) (lf 53331750395977) (lf 53331750395977)) (lf 1974510)) (node (node (lf 95117487743115) (lf 136349106503696) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015777091763) (lf 828750301493657608) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 104465550524466) (lf 8120901657) (lf 8120901657)) (lf 17114833147)) (node (node (lf 12282159251) (lf 138549069316126) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 101164465455116) (lf 1564735) (lf 1564735)) (lf 876647) (lf 3162411)) (node (node (lf 10847144904496058220550) (lf 139651802185806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 101165002326036) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1135014319085289502) (lf 11208302727) (lf 11208302727)) (node (lf 909375) (lf 122605479493652) (lf 909375) (lf 909375)) (node (lf 64327135043605) (lf 828752498637864996) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028083)) (node (node (lf 87420906365067) (lf 9298113855443775946768) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653868811560468630) (lf 103363220307976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 12348686392) (lf 614427) (lf 614427)) (lf 14020088509751603462204)) (node (node (lf 10671579283) (lf 109962706092076) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 765699907113009166) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3424585)) (node (node (lf 57727112241161) (lf 7379454321087469649950) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 801730904363253796) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16846250155) (lf 13087408144))) (node (node (node (lf 79791760605864921497911300) (lf 927851487487967304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362444817) (lf 116010422992946) (lf 4362444817) (lf 4362444817)) (node (lf 729159) (lf 801732000385220646) (lf 729159) (lf 729159)) (lf 8523800679)) (node (node (lf 5435957263) (lf 756691601501437976) (lf 5435957263) (lf 5435957263)) (node (lf 105565532897448) (lf 9002677717688710758412) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321741) (lf 130854501072956) (lf 6510321741) (lf 6510321741)) (lf 1148555360443547838)) (node (node (lf 8191210140627843104910) (lf 16644489336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 9530343438) (lf 1630403) (lf 1630403)) (lf 7449944167) (lf 3490135)) (node (node (lf 128104447385737) (lf 8265096202707324796972) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 801734202898137130) (lf 121509793800333) (lf 121509793800333)) (lf 69826572574799) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 14227767363) (lf 1597579) (lf 1597579)) (node (lf 4094009381) (lf 7600977402648716738632) (lf 4094009381) (lf 4094009381)) (node (lf 1071978770998018190) (lf 12617777212) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856946257)) (node (node (lf 11476787339) (lf 1116971880478343184) (lf 11476787339) (lf 11476787339)) (node (lf 7852154917) (lf 76974940848136) (lf 7852154917) (lf 7852154917)) (node (lf 2023575) (lf 11409162282) (lf 2023575) (lf 2023575)) (lf 136905641238745)) (node (node (lf 1677893637) (lf 1135043453861691416) (lf 1677893637) (lf 1677893637)) (node (lf 1126003272882405530) (lf 6936741460621285212172) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1843297) (lf 134155988795496) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 1466531) (lf 113263388508236) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 765693307761541140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751488355205353373736) (lf 3457393))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 9298276037806919712880) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395921) (lf 6567806592340562624548) (lf 53331750395921) (lf 53331750395921)) (lf 16577896691)) (node (node (lf 112711552868493) (lf 9297870661063897497616) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091751) (lf 10738532360) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1098976173398786098) (lf 15101272265) (lf 15101272265)) (lf 17114816755)) (node (node (lf 819742003734659206) (lf 105564391079976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 103363488743436) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3408193)) (node (node (lf 1035927981128999074) (lf 138552693194836) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874249) (lf 104463537258516) (lf 57729796874249) (lf 57729796874249)) (lf 136904835670185) (lf 3506557))) (node (node (node (lf 13355835527) (lf 1144021519011135528) (lf 13355835527) (lf 13355835527)) (node (lf 368681) (lf 1728672) (lf 368681) (lf 368681)) (node (lf 102762974708232082422267924) (lf 9002857874867945439268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104933028053)) (node (node (lf 113810124972175) (lf 11543085080) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120705081) (lf 107761266884616) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 1071957873766793272) (lf 2056413) (lf 2056413)) (lf 139105000128700)) (node (node (lf 1269899) (lf 123156845821996) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 10738581518) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258149) (lf 3359055)) (node (node (lf 57728185999397) (lf 9150449838557864919070) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 90170691780644) (lf 13758980235) (lf 13758980235)) (lf 62129722662989) (lf 878307490117713936))) (node (node (node (lf 92918464454791) (lf 927853686511222860) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583834153) (lf 1044957721445335096) (lf 7583834153) (lf 7583834153)) (node (lf 974919) (lf 104464745218086) (lf 974919) (lf 974919)) (lf 16712130743)) (node (node (lf 79724190736521) (lf 954855485616750616) (lf 79724190736521) (lf 79724190736521)) (node (lf 136352328261800) (lf 765699906978791436) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389369933) (lf 12751339582) (lf 8389369933) (lf 8389369933)) (lf 3252619)) (node (node (lf 123705863954577) (lf 112163071557696) (lf 123705863954577) (lf 123705863954577)) (node (lf 55530505183301) (lf 801728704534691860) (lf 55530505183301) (lf 55530505183301)) (lf 15638257863) (lf 3440993)) (node (node (lf 1044928033423917192) (lf 1008911881861857344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120960038027404) (lf 93469226663978) (lf 120960038027404) (lf 120960038027404)) (lf 8523735119) (lf 13087637548))))) (node (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1135020368009855054) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 1044932980823097394) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735759)) (node (node (lf 900799099506311300) (lf 1117009268907638868) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16308953267) (lf 14161526846) (lf 16308953267) (lf 16308953267)) (node (lf 1827033) (lf 801734199408476202) (lf 1827033) (lf 1827033)) (lf 16577781943)) (node (node (lf 79724123619464) (lf 105565330604056) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685041819) (lf 6272631652368769122316) (lf 12685041819) (lf 12685041819)) (node (lf 16980353237) (lf 127556503011396) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 123158188531870) (lf 136352327729216) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840344261) (lf 1098966279941685268) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927) (lf 3162467))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (node (lf 7315234829) (lf 8855446071655795523656) (lf 7315234829) (lf 7315234829)) (node (lf 44535523155985) (lf 13154648132) (lf 44535523155985) (lf 44535523155985)) (lf 7584194665)) (node (node (lf 42334217707533) (lf 105562780467216) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825508373) (lf 6789068426640514777096) (lf 3825508373) (lf 3825508373)) (node (lf 8120901717) (lf 134151828045866) (lf 8120901717) (lf 8120901717)) (lf 1121531563521802424)) (node (node (lf 14228299922) (lf 109961766567966) (lf 14228299922) (lf 14228299922)) (node (lf 68723839311917) (lf 6789203536828359393292) (lf 68723839311917) (lf 68723839311917)) (lf 1585320401457315920) (lf 3522847)) (node (node (lf 125905692598437) (lf 138552156323916) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 97866467393556) (lf 13490512007) (lf 13490512007)) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 13221666949) (lf 107214598815774) (lf 13221666949) (lf 13221666949)) (node (lf 516139) (lf 1004393985764278284) (lf 516139) (lf 516139)) (node (lf 62128917192721) (lf 93469494558756) (lf 62128917192721) (lf 62128917192721)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 8855337954478412857360) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 90169080578056) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 103366441533496) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 10330573028832560988180) (lf 123156577386536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117047) (lf 127552744914956) (lf 140200686117047) (lf 140200686117047)) (lf 1892547) (lf 3178821)) (node (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 128106595147973) (lf 8781695095570539806740) (lf 128106595147973) (lf 128106595147973)) (lf 9150666052579047833768) (lf 3473791))) (node (node (node (lf 22541666164743) (lf 138550680248444) (lf 22541666164743) (lf 22541666164743)) (node (lf 335889) (lf 1044957720103157796) (lf 335889) (lf 335889)) (node (lf 134704470204565) (lf 127554355527716) (lf 134704470204565) (lf 134704470204565)) (lf 1135043461982863572)) (node (node (lf 927820697673220230) (lf 13825064984) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524816023593) (lf 639588118269378572) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 882808888305942588) (lf 2056403) (lf 2056403)) (lf 2089087)) (node (node (lf 10551960982613777399822) (lf 12886392896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 846754800640425998) (lf 106115624304824) (lf 106115624304824)) (lf 6778560549) (lf 3391829)) (node (node (lf 92919941079177) (lf 864791195288076328) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 846768000148668454) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005) (lf 1135014318145765392)))) (node (node (node (node (lf 1597573) (lf 13690830883) (lf 1597573) (lf 1597573)) (node (lf 4094009387) (lf 7822347334334842257472) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644899552838074382) (lf 1044936279357980728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1144046262788374758)) (node (node (lf 900812294115631236) (lf 1117024662070427760) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825623077) (lf 16376389748) (lf 3825623077) (lf 3825623077)) (node (lf 1728711) (lf 7231970447087142141994) (lf 1728711) (lf 1728711)) (lf 13872496543863466164280)) (node (node (lf 10134659219) (lf 136351656640536) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 738667311950757900) (lf 12819259563) (lf 12819259563)) (node (lf 778319) (lf 1071984262045827152) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 303139) (lf 113263120072776) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 6789140490831622602772) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642313) (lf 3228009))) (node (node (node (lf 4630618117) (lf 16107724912) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 8855446073854818779212) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192783) (lf 15570567272) (lf 62128917192783) (lf 62128917192783)) (lf 16175186152)) (node (node (lf 9887797121270329483274) (lf 116557896908816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7852236837) (lf 747685508200841224) (lf 7852236837) (lf 7852236837)) (node (lf 6510288921) (lf 101167015591986) (lf 6510288921) (lf 6510288921)) (lf 2056315)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 6936804511016068513804) (lf 16980091053) (lf 16980091053)) (lf 123709958095008) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 131955220676686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8560117993903508357140) (lf 1646665) (lf 1646665)) (lf 132506789388457) (lf 3539321))) (node (node (node (lf 2617319431) (lf 954870333990141982) (lf 2617319431) (lf 2617319431)) (node (lf 319503) (lf 122604942622732) (lf 319503) (lf 319503)) (node (lf 1990867) (lf 97867541135396) (lf 1990867) (lf 1990867)) (lf 8121131093)) (node (node (lf 43432789811215) (lf 9298086833846011674640) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651925142) (lf 101164197019656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 107764488110136) (lf 1007699) (lf 1007699)) (lf 14020088513050675216444)) (node (node (lf 1269787) (lf 139649252048936) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 134149814779916) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 3342661)) (node (node (lf 2751782921) (lf 138555109113976) (lf 2751782921) (lf 2751782921)) (node (lf 972888033719779464) (lf 9932996628) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846282987) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 1080971125838446656) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362444841) (lf 1004403883113906214) (lf 4362444841) (lf 4362444841)) (node (lf 9002984002601856041108) (lf 134151425392676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 1187857) (lf 16643981336) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 6789068428839538032652) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 127555966140476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 105014166282383) (lf 14228570196) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115490054304) (lf 107761669537806) (lf 106115490054304) (lf 106115490054304)) (lf 16443547845) (lf 3539285)) (node (node (lf 128104447402121) (lf 900819992575541292) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 1071947981517602854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016824881924623227781164) (lf 107213658325016)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 9298167925027583557696) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998051014) (lf 1044938478381236284) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1144045712696983758)) (node (node (lf 11476770955) (lf 1144052856904466556) (lf 11476770955) (lf 11476770955)) (node (lf 4094058517) (lf 6124949611188743929864) (lf 4094058517) (lf 4094058517)) (node (lf 1826967) (lf 104465013653546) (lf 1826967) (lf 1826967)) (lf 13872496542763149099064)) (node (node (lf 7748434236364146507923) (lf 954876376337989656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065187498) (lf 91268860657676) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827023) (lf 16375513168) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 1351843) (lf 136352864600136) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 747678909252026388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 108807751488355205487820840) (lf 3244397))) (node (node (node (lf 9463472261) (lf 16644595832) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 9150666041026793046100) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 6789149506826970382372) (lf 62127843418185) (lf 62127843418185)) (lf 16175186152)) (node (node (lf 112709673787531) (lf 138548129792016) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957927) (lf 846764700003172360) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1044932977333436466) (lf 15101272277) (lf 15101272277)) (lf 16980599027)) (node (node (lf 10671546503) (lf 139648580960286) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 7231970430594467725324) (lf 4362592287) (lf 4362592287)) (lf 106994141370981130044981282) (lf 3211569)) (node (node (lf 100616656707719) (lf 123159530176596) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 846758101054357524) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1144021518340046878) (lf 13355786375) (lf 13355786375)) (node (lf 909327) (lf 122606553661476) (lf 909327) (lf 909327)) (node (lf 102762974726248130400632900) (lf 9002839860469435924516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641320661)) (node (node (lf 113809185431691) (lf 9298275985030361579536) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 855758701360300040) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 1044936275868319800) (lf 1007643) (lf 1007643)) (lf 139105067245757)) (node (node (lf 10671579275) (lf 112161729380396) (lf 10671579275) (lf 10671579275)) (node (lf 4362592317) (lf 801728704132038670) (lf 4362592317) (lf 4362592317)) (lf 7315726437) (lf 3457353)) (node (node (lf 3825541157) (lf 7379472335485979164702) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 828752502127525924) (lf 5302231115) (lf 5302231115)) (lf 15772246187) (lf 878288798419763216))) (node (node (node (lf 79791760605869319544422404) (lf 1117002671837872200) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583834157) (lf 122607492759602) (lf 7583834157) (lf 7583834157)) (node (lf 974937) (lf 8560118003799113007142) (lf 974937) (lf 974937)) (lf 16712130803)) (node (node (lf 1140957193) (lf 900806791724777496) (lf 1140957193) (lf 1140957193)) (node (lf 1116998273120780456) (lf 81373255860236) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389402717) (lf 134153036005436) (lf 8389402717) (lf 8389402717)) (lf 1148555359906676926)) (node (node (lf 8191210140627843072142) (lf 16912924796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 738678309751390228) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3318163)) (node (node (lf 128105521160329) (lf 8855446056262632734764) (lf 128105521160329) (lf 128105521160329)) (node (lf 120960038027460) (lf 828755800662409258) (lf 120960038027460) (lf 120960038027460)) (lf 8523751535) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 8265060189303468556360) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 1044939577892864062) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211053)) (node (node (lf 13624270987) (lf 86871082516496) (lf 13624270987) (lf 13624270987)) (node (lf 7852154901) (lf 720654014831771656) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002143725928598) (lf 1044928579286925354) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641238713)) (node (node (lf 5704458261) (lf 92369580261406) (lf 5704458261) (lf 5704458261)) (node (lf 1126004372394033306) (lf 7231889365801174908940) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 15972810860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 93468420816916) (lf 1630279) (lf 1630279)) (lf 136905372803303) (lf 3482023))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (node (lf 103365704237196) (lf 1004392885984198664) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843418129) (lf 6789167521225479897124) (lf 62127843418129) (lf 62127843418129)) (lf 16443662515)) (node (node (lf 774698310208405636) (lf 7822176171160722800656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505339063) (lf 6125057697579801018376) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 11946262578) (lf 16711950553) (lf 16711950553)) (lf 17114816747)) (node (node (lf 31337759301641) (lf 109962437656616) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 104463000387596) (lf 12953575607) (lf 12953575607)) (lf 1876163) (lf 3440961)) (node (node (lf 1035920284480454790) (lf 139652204838996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 882786896194338836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063176) (lf 3359103))) (node (node (node (lf 11208417415) (lf 107215270101056) (lf 11208417415) (lf 11208417415)) (node (lf 532525) (lf 1826976) (lf 532525) (lf 532525)) (node (lf 134704738771093) (lf 103365099356196) (lf 134704738771093) (lf 134704738771093)) (lf 136905641205973)) (node (node (lf 113810124955787) (lf 1490968) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825541145) (lf 9127460872) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1098979471933669432) (lf 1810587) (lf 1810587)) (lf 1139548161054572732)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 90169483231246) (lf 106115691421881) (lf 106115691421881)) (lf 7852630117) (lf 3440975)) (node (node (lf 3825541129) (lf 9298023791147809767454) (lf 3825541129) (lf 3825541129)) (node (lf 15772278987) (lf 1098968479770247204) (lf 15772278987) (lf 15772278987)) (lf 68727060930637) (lf 900827137522073616))) (node (node (node (lf 92918464454789) (lf 1080976073842098252) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583637521) (lf 122607895412792) (lf 7583637521) (lf 7583637521)) (node (lf 581655) (lf 107763280150566) (lf 581655) (lf 581655)) (lf 17114783987)) (node (node (lf 88520417992845) (lf 1116985074618007576) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819341491) (lf 846764700271607820) (lf 12819341491) (lf 12819341491)) (node (lf 15101305045) (lf 1098982770468552766) (lf 15101305045) (lf 15101305045)) (lf 3293443)) (node (node (lf 123708011454623) (lf 113262583201856) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 828750302298963988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 3473761)) (node (node (lf 1044936279962468488) (lf 1116998272918945856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 990904631520952460) (lf 1098971778305130538) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203907735787) (lf 1490979))))))
set_option maxRecDepth 524288 in
private def p27627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14543d042cd8f721e92165c2cb093a0b32737c1311ba534e669c81649cdb1a1472ac5191ca939ae26e84df063139a61a687a09bef146c6fb4e678a2a14ba732c59d0f49398e16e8e618c9e1a426ecc6711bb1397e224837b08ad39763d286909cb738143d147718f821dc42414e598cfe1a0c2a947458a2a12f429447438e8a1d0a72bc7c70ec31e7c3b04e558d6a1bd2729c06f029539462818e3e9c9f19343484e4d8dd6381c2914d759aea0c6a262c51b069e1312725c4b11c93163c34a4e478a220cf46f64e458556051228fc4ab0882147a721c0dd1a99390622784ee9c7f0cb469f4e3d80de051271dc48d1c2538e635c86da9c6f15b40d64e138a36384a71ac4ab0886148224ac495093a384e1a084c488db141c236471d8e761d043e087830e3a1e0470981649b4f112c6d34e339be604c43c281650e4f1d143934e318a0214aa717c77d1c5b1ea438b4e2b8cf619dc2a94dbb9b760592714c73b0e821f043c1871d0f02059426585228d7f14641a4817309da1bd235ec6bf0d7a154a713c03f024600640634e25889e1af43224e238a321b041a786fa9c43037420c4e1f889611b270ec38508d1386e1ec83f89c33112c2344d3b8f061e02047cd3b028d02360468007011d385e28186de9b8f16ac6e34e158a2603340b44e1388f2148a708c6790a32195432d86b50de6383e2ff86030aa5377e1928dde9b9f144429187790f821c743df8dce9bd314446f44e0d82ae03540b8471585b61c526e9c4a90892374a705cd3106ba1d9e3c087830e811c5622484a90262047c0a387130e2a1f043dc871d0ece0594265845a9bfb13cc6fe4e09898216dc3554dd59baa1d9a703c7791c0b1f043df4e038b6e18e2700c6bb1bff14243704dfd823e37726fdc1590a36131418c813302720a2a6fcc7791a6137de1a58139098937d626586ce9be712bc2914df18dd61efc3e08def8e760d726f6c5f70dd937ae19d85131bd313dc6db8dd90f6e11dc3dc877b0a4514b628a852c9bcf0e8c1e94de59aa21b3a6f1c7b90f6d37863b687830f7a1b3a3a9c7670f721d4a6efc6cf1aa234c23b4c7a90ed1377622484a308b6376e6aa8d309bb314443588db70dd6375e3db8dd58f721f0a6e9c45b028e37463b387b90e29373e0b284810dd5373636086791b9714641a186f48a5b12fc2964dc98af21bca6a8cd510f6d371e33c85190b3e154c35f85ff0de5371632a865b0aa51c963c187249b8719f4353452d8a0614b26e0c49d0d4d36fe3488dbd8f021e0c3d64dbb86ba1c743e0873a9b73146433c86f49b6f1ac43674d6f8a2a35ba6dac4bb0d4d068e01a81a29b6714141c2846a9b630ba425a814a8b13025c6b945878b12161c24f4da38ba6183a3d0c6c10d5b1a1437a42f7833216243d042c383320bdc161849f0b12368a17bc199037a0bdc33d86ac9b5f00fc0634dad8f5a1c663c187189a57025c05f47378ade119c33647298e6e1ca2064c57f1a5503160628009019136ae2b7866480b3038c02c849e9acb12242458d649b5315e43074da789fe11b26d2c67d098216f43544da380c206fa6d0c37107da0e0a6cfc4ef012a0fcc0634d9d800e038a6cdc19d0c7e0a2a3a6c7770e9936660898d97807e048a6cac57b0aa517a630d85e89b270dc422a83809b2312e424f4d8f8ad2170a3d0c06103811ab62c4849e8d4b1a9424586ac8f1f1e843c74d8d82ba056c0114d2b80b6070a3c9c7a10f2d1c6e0cb8d2a8e07052c372c7030e3517a62e585750bd214dc3c987b10f0d1b7636e84dd0dc90e761b9839c9b17018424f4d898af2170a6c3c197008208dc0d5479b80b606fa385c70b0e6f1ecc39b47018e021e6a398c7b10e6135c604883ed1ae2080a399c197009215cc0d845ed8abe0dc401783ed0706194c2f646fd8dfa1cca6c2c13b05a5360e0cb85710c7e06cc005828a8e6b18fc33247098e6a1c226c0c373009215cc1cc4d7f86e601242b9839a8e6b1ec439a4401891a0b4a1fdc40109b60fea6bec7990e1f1ddc3874d7b8e1a35e63d0874a9aef065c0248573035d1cae3d0872a9aeb02746b9c5d3041135c62f587350f621e4a6b7c4ff096e14aa6b6c7c10e3903ae2b585be81d303a400880ea91af18fc33448d391a6194c46b4d6b9a3a348430d8d229ad302842774d678f4e1ea439f4d658a2a1bcc27484168eaf1e7c3ab45c98a2a12f429545c78b9214e42e34ac383a2071c5614d638a2a12fc2964d4b8a2a352a6a3c5171a8d35862e986108bab17541044d5f8c5618a466b4d5d863a356e36286c30aa5356669a817907ab055c01143d187aa12241e84d578ba2173c2774d558ef616763dc87668b371674299859a9aa7055c0514d518f721dea1f8c3d707e1353e25e85151a8a136c294447b890211ec3754d4d8a2e0e8c6a5c3d90831352628a8d47874610726a2c3a30a2a10626a1c6c10ded350628a85010a5134fe35d86e28c2b0f641fb46138c2a150c3094d3d8a2612d409882e902d2052c69dc71d0f821c4a69cc6eb1a6f1c943c187c8862f175c2774315862e13b418a4d35826605540bc4d338ad216fa262c15902e511ce2248473098a116a698c50d094613cc2914d2f82e60554091490f921e0b6c4ff4d2d895e147a04ac095013213ba2a6c54d0a7634ae02281b29a53044c1454d27831e068a692c03f018131a62b0856718d1) (ReplayFast.packedGroup 6 0x105a3bac5cb0aae16642f587750f193c7633886b1090606d43e287ad1e393cee3588f398ce21ba279bc0cd067a05a469b86ea9e6b00640914753806e0fe21e2c3c50ea6115a799c09d1ae53cc6390875f0f613cbe33886ea9e5b17f43774f2b9aae104c1f14f2987461062793ce890d721b7a792c6711c993c8e1d084088a43165c290878c9e4300f41cb4f1f87b613ba3d9c093018d04ee09d87b29e3b1ba434685f10b1a18ca78dc7c91e331c940b44f17891214a278ac6711ce53c4e0ac81789aab355422b4f11810613042de8de68eb70dec22c83ef0eb61daa787c4f30c9e3bd2786c40d1cae1bb2785c4590b3a1dec15c4e7d874239f2784c13300453c1e3388f058d621baa781c4af0a4d2e0e1bd8b829e0315bc1cc4eff9cca115a77ec3d9082d19b61d0840c8ccf19b429e86669cbb12a432584fb08b6374c2ce84811cb93bee25f85308e53349c39482829df30f5c2044ef789aa102277ac2b91aaa116a779c133022d001600287729de317dc3774eef8d0a1bd2776c5bb07a13bae6e881449b0b06dc6c243bf877e1a32774c4ff096e14a2773c5df0c593b763ac8edd1dc20de432384709dcb01242b981b29dc736f429343bf88fa0efa770c58f0d2d3b7e3bc85269dbb1d543ac858f077e11f434a4edb8d6a1bca76cc3d7080d3b5e02383989d8b03741ec84189d6f374422c4e35897e3502714c6b11c8d377e2b583949bbb1cb438780b29b430e8406987b09ae316dc6acc3a3079934be01c803d08d5015e02b849e95870e3c70c47b987460f3a3d9c13500451ec62878ec48f5315846b847a789ee377a286c50d1c511c76286871c8f3f146c6ac47958a3634ba3c5c4f31bb91c5628987148f130ac475b47878a1a38d20d1c56703451e0e2b08da08eef073c56141678a26059a293c50d0a4d080e0c9820286ff0dc41bf438186e20e021c1c37107051176224845c8813143c204445b8892116a22bc44908ad149628685248dd7144437541638a26058a0b4c51302d11bb628886ec8dd3144437446f18a221bc2207c50f081d1036287840c880f143c203440b8a1e102a0dac783036914863d985208e931ecc3a447758f661e523adc79f0eb5120e3d484828eb31ea43d3474f8f721d6239cc7390e9d1c163bb87048a6f1ec43c385368ee71e2c29b45218f1214da241c773090506d63ba8482832306440da451f8a1a147a0b2c51302c90ae62868520822b18fc08a82b90515387625c85051c391bbe28886ee8717141c1c54dc98a32372276ac1811ccd03260cc80c89b4b0bc46d2479b83321e6a2c4c19b0b11235e2b888d69da716146b045d5833617526a1c5191a8506ce0cb81b28363065c0d8439586e60e521cdc373073519162278644822f114408b41ad832e06b20d7c197035d06ae0cb81aa838306640e041c38332070a295c5150a5506fe0cc81be837b06640de41bb833206ea238c44b08e111ae225846a88df112c23743e386ee0f8a1cbc373072d0e661b983988833145c20c45318a2a14c21d6c375075908260cd82088837145c20d44178a2e105a20ec5170839107e28b841e8df7146437d46f38a321bca37bc5190ded0a2e0ce828a9a53067469441778a3605da0b8c51b02e105ce28d817282eb146c0ba46f58a321bd237cc5190df139fe1a58e7e9da31ad46dc4e6d868e39b2712c67f1c493b3e25e8d409a6b146c69a4ecd807a02120bcc51b02f13b2e1d2849e9d9310ec763c5df1a253b160b184d508113b0e00981289a5b12bc286814b1c5e34b2760c3d907f91c0e38187849d7f16dc3514ebd9cb61a42756c4f70d6219c4756438b889619841c54dc98d06372275dc6b50d593a6e08f8e9a9d73145c1d1849e9d6f0aac1598c509c1b146c7064e9980ca0de41e74e31869604e416747938a2a38c23a5c7930e9537ce224865308b51e063b687bc8e2f14346f987810efa1e0c3d487ad0e2e3a6275ac0d501b2008a74cc4b505d601cc2ca8e988a4714342914ead895a3ab2759c2cd0d9d3ac61ec8eaf8a020fda756c7b70d9d3aae289813102c938de0cb8e368d731ae435b85529d53164433886948eab1ea43aa4ea79c5e050a752c3210dbd3a8e28185289d43140c2974e999d32052a74fc5030e891f0634a87a30f7f1f0428887bf0dd537b62888dec9b9f373c23c84771a7114be28a817d0a5d388628d83a31c411ab628d83510d591d463ae87509d3b02ec01144598892116274dc64f1ba53a66240869488db12ec2364e978cf21a9a37fc2ff0db9001600287770dfd38ce2898e329ae7066c6b94e958262051a749c06d02951db63c1876c9d23140c747c4bf0a531454294475d8f821d72746c037017d05362818e668287053423c81429b8f1a8c7128dc69d17051c716873e88db112c2364e1d889638726d9c44b1b651e8628d834b0f411e763cf879c9b8312346e04e898cf6167c35144698a121b6a1c5c38b08d135d63428d751c4511b632e846c9b77144c6dd47b78d220b3616687b69d0f378c39e4d758d820d340ac8d751cfd34e62888d389b5b12d46d64e8585c61a42741ce650d2137c62888df09d030d1c28c87a09cff146c09c815902f139f62c783c29cf7126c24c82ce9cf30f642774e698a3239a273bc6590aa539d634882b1028d39ce2568d310c9e36fa726c50d09ee1ac47264dad828e36b43484e71867e)) (q (ReplayFast.packedGroup 6 0x1b961a0836a8763411481e902707624124814864f09e6047c22d859d0f4a1dbc3728f58a02f15243344eed81063bb2602cc05202e0a6c14b8bd8980b2df460282ad17a94126176896e9ceb148c3be87591c5a39d2823c155026605ca822c2f305da25d2821c6530f153bce0aa8ef2a0830d040ba503f8266384a81ed02705da25c281dc59900ea1c143c8503982aa13ba81bc5af0c7140d601b80c0a067108c817c3d7081536b63238daca04f0b5c17682f3204e25d40bf902f1246144c4b788df12f2129c327811f204a19c46e9814909f225a4767896aa05f0b5c17682f3204e0d944ba817f205e25dc326896f11be4094761c11f1d8540c635d8318a05f140c815502d82b60a2a815c6b50dc13c2609b8f08a04f409c814c2ed11bd409e176896f024e047c5c450258262248a811c67112f140867bc852b0d7f122c24686be9ef3137c26e83491ef223461a486f48a1f144428788d0a03f049c5c4501d8c963a0a80dc5011ccd40663ac86949d073a0c22b501797020a545bb4e6f89f639ba761c4fb1ba537863338c349883378422d49199232083410f821d1639246648c8b0704463102586c20d0442087464849198422083c58647af8a8a19a23b8c0071d851a4e02284738ae206ca1d8c4ad1231052622483b10eca1dbc2ce87710dca1e940a483b50d25023e098808f1d550ece35b86e087631124239845d0766052438986e50ee21ebc1d843b387660eec3b887a30d2540562648522a027381c15c4919894e12d448c457b8afa15ec24f50118ad21b723dfc7bf0571403e32784f91f0511661bd84588f031e046db500d8c9a3af63588ebd0dd5402e34890099b7a0ae2803c6711415401625a87591c5a1a542408146a00718fc6945001801208227ffc4cb099234e27fec2070aa5246e327864d12352a7e57280f7153d3fee22385249ff314341ae4ff79fb60f327fac2ef0cfa38223dfc7bf0ef104b628483f6824f04b400581269fe70bbc7ef4ff186820d9a7f7c4c11ae13fb632586909fd713042db83cc9fd315fc0e14fb9850e19aa775c4bf1b870bbc6e1475b894a1d6a754c041017d130e04e8022878b254c2618fb9030205fc451892111ba257c4ad813109520f142818e9f12aa01bc35d832d1c7e37fc3238957023e13e477543c5924204c44518963078a25844a88e711d5225921e2c96309f612a425f8d4112ae2544177867d1c121a9c35589550c8e1634037837b08720f127f2c4db0a513ee64a98fb911ba256c4ae89511cda25947f289611fcf19c41718e729fcb25447f1c2ef1fc30cb47efc33f06cd3a4e1758e929fbb025c1044fdb807a0e727ecc37709dd3a163268e849f9f0bb41b343b187621a4a7dec33506cd385619e8e149e6f13cc15c49038c0e105a261c953098605fc49088dd12b604c44818e9112c225447368fcf12c9240e4a984c311ba256c0bf89210302228c4b18951120625847638e7112c93b1e0988ea98d6219c479b490392c613ec25f82ef0cfa1a9c35586470b1a3aa448189549d5312a4222806f078a0dec6a089569207258c7678957120310fc76344c392ba23744a98fb912062544736890112b62554279844105723aa43bd859d1fb2130c7de4fd9920219f44ad8fbd091a0cfc1678285023e049c5e14fd78af21af27eac49d02f13f1e2bc85690aa53d0635e86f29207254c7e3848b09823ee446e895b12ba25847ea89651e82240c2238f0e9e8319c40988f409fab0d0c72a4fd38bae08227e8c5d7014208227e3cfc712b93f3e3388f409f8f254c7dc8fc71202256c2798d310ef616747dec95b11ba25447de811f08b53ef64ad86470c9e3ef27e6c04103653f2e33886909f9316a42da85529f8f24047e3895d1d53256c698877d0eb20b5c4a882ed05de24e44b28ea912c13f1e73689509f73256c7dc89628ee71dcc3a6837e9f8b1b0418c4fc38e32052a7e0ce051c513efe6bd837e9f7b370c4b04f89819e3e242054fbb8b7a1aaa7dcc90112ba34c43bd859d1be623724fac5df12ad240e451817b124124064818901095e27d2481c4a90946240a7dbc7390e5d3ed630586090aa50eb61d6849e9f67115c732868c9f6306d43d64faf89061f127c6cf8d02c53eb62a286649f5715bc1ca4fa98f5a3e9e69d85229f4b024c05f4fa38746105a7b9c5df1ee60fba1cbc043072d3e861d08ed89e1713cc251843506f63c2a7cfcf710dc53e7633c86aa9f3703fc20c4f998d6a3e5e33c86f29f2b0a1c3224f938b66154a7c8c57307393e3e3b0877e9f1b11fc2044f8b88463b627c4c4d502c53e1e25e85309f0b14046b14d59870a35627c1ce8308b53e0602183989eff1e043654f7d880e395c3744f7b9c5a3cc27bcc49d02e53dde1d080cf1eee3cc2775ceeb08b53dde3aa83c29eeb047c7758df29ee7134c3654df389f6047c6f94f7189d20ffa7b7c67d0d553db601e80869ed71aec36d4f6980a2021a7aac6b10ce23d527b3c34f1ec13d960438f638026048a7b0c6c10de93d7e3b087229ebb047c6e94f0f895e047c7874f5b8d621ba27acc2e3028e3d5e24086909eab17d43744f53807a00dc1fd4f5187ee010c1cd4f4f807e02fa6e8cdd102853d361ed85529e931d747028f489e970f6c1fb4f49880e3d1e26986e89e8b135c3754f4381020e341e74f4185c6193c08f8dac9e7f154c79ec3df0c02) (ReplayFast.packedGroup 6 0x19c4741469799c62ed422a8cce8bbb0f4c1e7856b07390fbe2538e6080f7206c40f802280f320144008022800301e4000807a86fb10dc2ee837d07dd1a3e34784770d2d44863778eff9cae40ba423ceff0d2d211642288470045214e429885500453a0e25884f906f6193c741511f8d0a19fc145511d89fa0dec80e500f896a047c807510b891214aa6afc52b0912123420c84eb02e1116627c845899a3357c6684ec38ca63b0a7bac4a91ee93a4e25a8e929e57136c7954ee189563b823d3c6530f4d433e179910a944328745104a1f885e287a77ac4f31de942c615590ce9e8712e47a14a738ade29ca164c05f059137ce04b90b08f0712fc74b41a3895237ca0c7c18f03451bee01787828c8719042a485450c22190c37d4a7d896e29f2810c17f20410e2e25c838aa2371a0c33f86bd1c1e1bda6c8c44b1b21101e21483a1080d44662778f2b813e3caa3dbc6710f6e36da88bc1590a361aec28484ee945b0f5c51651158c9e19344444c418ca63102889c7c31bc61b2a888c4b709fe3862887c3770a960dd42a3910e9a1f0dcc1ba85470a7e12f41e683cf01061702686cd0d0c3e343a887c60f082d427e5c68bb3051e2e4a20fc60f083d2b2627686e0957f13d484f4777957e1ddc61c81d915914436375816589020592885c5b903fd4426198836ea20f003c00e9101018d0c4618884eea20b0a3c881c20d0442322a43ec6bb0dc121d643e8423086a21d243ec87d085221ca880c37306ee04b287fcb3104262c6a87ec37706ea240a7f5c37306ea3faa87dc4bb08d543e608f881ea1ef04e4169505b827a127a7c9cb7d053a2dda445c88510f60dec4454f7f85d2416a06bc0d707c21062796c4fb1efe116a53ec4ff08d529ce233839a94e3169c7c946d58af2173c2a946cd8d9a132436a4a6f8e4e1f2c7964a678992135c7194a658ef22986702907494b71c9c3e586ec947f43c451f49e1885225ea322c007001203b20eec0cd01a227820e9c19d03360c720e5c6450aa507260e581d314ce072453841d383a6077453041cb94de29f40e58a6494af15b402081ae949f295c1108a5a949329cc5248217149d29ce10a822d14e5298e5218a63043629a287ac22714fd43ce15e8352a1e315fc0de50ef8ada07d401d81ae948307bc8774a3f947e29040ec8a66947f076c51f50b987ae1ac485c50ef8afe43b602a81c0947f078c51f50eb8b0a06f2874c05b0375439e2e585eaa1cb01540df50e380aa06ea870c0550afe06fa86fd0b50dd9373e3588dce949b01542c281be948f291c1268a4ca1bb013c0c850db877a16627a4c6711e91436607780e8a1af145c28c8612a1ab15d42cc50d38126039279bc4a31e6d43462c2879aa19f0a8c1538c5ca19b130404540ab805e0dfc6bd80aaa19700a469350c9805a349a29acd81073200f410045338a6614d42f54ba1a1922e841568c48a1930a5c14a8b8ea0eb17f43764a2d874210a420442c9893a1bcc37a85850592070a512c03701fa41d2510ca25144210a45164a1d8876287250fc4250856287a50ec42f08822872512c423086a2892863cb8917c20a9c60950c58976141c32e8e18a18718141d48416a18314141ec838f07ed0f2e1e5856b007a0e6a85fc4ab08520ae285ec4ab0a4d17a62ab85e89e9312ac1d084290bfa149c7a48778a177016c83150b9885e17d485a86e908ee11f415c90b79f1e101a85ac7c70f921d8469d840708ea0ae2859c5b30d51334e01e856b07960e62668ccd30c4e3342858c2330082031a857c82f0b1e2032856c2e105c623e272dc6711cb542ae3ce877ea153141c284839ca14f15bc36e50a5932a164449f50939292163c49f4abf83b607440f18abe9cdb424c73650a3a146317c10f8b3ca14708741118b129cdb0cb41b383b11da239b417d4d9d9b3a0302849c5072125428601c808a989b0024626509f895a10ec805409b82d6026c071509d803a003c063509b9cd61b8277ac4a31de942662b881aca12f01040d5509587620bea849c32d20553116622821318d52c46588822718d5424614e8bd0a11f2c4c1138c6ca11b0a3c5f0508b992e084c6805009a0121a52656cc4f044232fa61ecc3d042608346254c4d803204aa61ecc87044230f25d2c095209202fa5c6ccad174a31341558b8c974b0aa41538ba4995b32b45d082b31891422600f80211cb1421e01f812aa10b12b429150838a0e198436d5081881641fe26382b8a0fb04646d9507b89ea0ae283cc4f508760ae206fc0e101be008a83bc04320eb024c0605073812e0302838c199032e07f2837c04508e141b6022804908d541ae2a3854b0c2141a62a0800d0aa2048c3328e1ea0cf15e42df90658a761842831c1c30d06161437d4ee3870a3bb2724c4ad08823b8c72450618972379a82fc4f7057141760ce819b0629416e25a8146a0b3134c20350539c32414c70f505782b2061282ace1f1c32044c829c0470245414626e84df0635396e3488e5b0dd1413e20e841b0936413627581789b6712e46d9504b8412174c31a4bef849e2fba2a1c5430b7d412601f804308d50f5682383d49d6b1ae437043d59d6a411c0bb8175026e0f5203fc07f00fa008a7a0c09301cd18de30383d90c6e105c2d185af09323d0281ec4af0a45372e3608dcaa053020c08546e582f61b92813c15902e91dbe1d580db0831))) (q (q (ReplayFast.packedGroup 6 0x483c13589c0a053482483e9215066e097c13288db095a020c81480cb22621de429188dd09ea477447252159cd2237a909c24f17e544c689888f2a0fb41f490451e9823e26fa83eca0d05d21a2490791e9207a452c69884cb20fa484613589b8a0fb0ba4256833704d6023c83e89a2a3d30ba4256877d1c5a3a548f4826b023e26e28f4c4ad05d204c43be8e2d0296019474a81190eb2141c25c8e1f0c8e1a3c2c68de70ef235b419b826b23d205a21ced0a70739483e60982fd241b16ec31c520b9cd225a2904c8e31efe481e4b48e691335480635a84689d33145c1ec90c12186356c277876f1b19285e19e816687830e8421083c0942739a44b34a0d941a475c4704a0da3ae3a649038a17203628323b1c7630e4e058a506ce9923ae481c50b8a0d1ade3a6c509519f8eba44f288ec499091616ec8cf4e999d32475c4b34e99a40e482480d91d724020b8c8eb9207241219c46b7897d096a04c428984fd1302192c88e8e9912f548268eb8982a40f475c4c491d712ce12d48e987791c0a475c8a69200a40b108c069902ea407259c33892019cd2262a8fed1fd0f5947fe3ac868ca3fb34ec8f051fb844e43fa8fcc39107f147b619491ec988313ec6204e3389ee38ca8a4c4f722913fb62538fec9ee7192c1df48d589fa3dca466c9bd13320dec4d348cb91aa232c1bd88cca3ef405479751f586a630828f9c265129946e68dc835c871f0e3c23851f1823240128f7ce6912d547b62f086cc9d3312f474c405b80b6038a7d6c37b1f5a3e828f5d049018147a606989ae80970e34697904920da012a8f3c265129135966b2860709b6137420b84990de54796104831e9f4310847d051e3895a0cec3388131226a299c8eac77923aa34e28f0c4ad23a5475e8eb91cf23bf23c47bf89d2a3bb02f4086510b8a02442c77e51db83e2361a8eccd8d09dd475e8e791c69acf359c1ae51d58996148a8e9c4f70a4542de26983a1085242da805c4ad2015474632783370e2945968b2868ea39f0cdc8a04e5d823e39728e6c1311d854506192864d05ba0d7439f87591eae45042658dba9eaf11e47ab51b9a37236ea80cc481203136ae2358dab1c3d472e0698a2ca3932af40ec8be0a3731cfc23c91b8a38f39a44bb43bf886e0efa8e2c5df13813be62118ef8a387181c7d951bf85c246f27d6cfad237d47061bd91be877f13e41bd858f077d46fe25384f908ad3b2e3438eca818708cc0614fb38d0a0d3437c43bf89620efa3d2c3a30bb91dae2538fb2877f115c3b5859d0eae1e941df51bd8b221a3a2ebc5d707c546ee6ad84eea3731d647ab51b78c9645d26d3c4b71b4d46d623e8ed88f7312f43dc51a1876a120a7d8d1a102d13a6622484b51d321a441cf8fb0a36719c472751b1896e41248c751af8ce244da7fbc3a3097a3fdc89c4e99896a1a443d287ad0b3a1c6422b8e99029544fe89f87a4a35b135c0b14d658c0e359429451ab8b7618ca620c11f1881282e19d8a0aa353192c367407d80fa008a8d3c33d1e0d469619d86710f4635b470286ef1e5e095c8a151339ada381489951a38cc21b8a89ec42501a644f28d0d0050e4101f609d81b700fa036c1d58062a33f020c1e94fad8ec21daa662c04122cd32a629c8fac98a333141568c5697432e846288ca905362ea28cec53f0a9e199251cc64d0c9e28e2064c1f90192080220fc54706ea152c1bb841e9f07129c7c148fd81260144071489b91fa01c444d519b9c0a1bba7c8c0491f2146668538394a32f01140d85195810607fa8c9c1bb037a017c2c3519199e20874635518f896e369c7808a7ca31b06fc02f82cea3170874636518980fa06dc0fc4239832e066c11c518784023f248c15185852e32ba8c1c20103f215fc6995165a2ca1eb28c0c113063145fe245848d059d45f629d85490cc945ee0678408a2f3014404251758d6245d2777c3471ddd337629d85490cc5335e66b862119b945460fd9151040145de34286f8a2eb444c7835173890e13ba8b8c63f22a545be1eb84230bfa42d4377516d884641ea061c09701854536338833d229945ae102831aa2d30cf480651678ae206c2806c6712019459638c8e949d271c847168e92a2c70d8c60e4d918a2e0e8c6c8500f85c6403a423c59509f20dec42351618686350a8afc33506d545761568c62a2b703445b94dbf8c9a19c46df51598cce2eca75cc6810aa23ae2200c48b080108666758c9d0432344a8abc20f180145561a183669eb312b4291877d0eb238b47ac40d78746035a6aac43506f6355415c4eb987463ae406b813aa2a715c43324d698a321b046b4831a9d370b8c74d515180aa070a8a7c1a117c1405e29d9016a29b299c375514b89ea40f28a4ce95228f38bc81e51458c8e1b8a8a1c4d702cd4506192835d1b761cf426b913f9bc60c9432686ce9d37403c2408e9aa27b17e4817513b800e00240715139897a379a7bfc1310ce20cec7bf91359ada381489a5137867636ec26b8df09eff0ba439d8f7f06b93a6e27c8e9a9eff0ba425a87a30e261a441588f7ea26b0cec899cf2f09ae3aaa898cd6d1c0a059c26b8f2ea25f12d41748694a25b0b34365512b8c9a193c50950a586ea113424f5093a14a16548495129816a02e40114847894e211a893cb4f053a2cb2892cccf19c20fb459a4c45988a08841068ca2a24706b42b886da9cc3) (ReplayFast.packedGroup 6 0x13dc2924f5f8862006e77b87791ebd005600a801b01c52b0e32f84bb1585425684a82f89abf05f46af4f2b89d63caa8cfc32d1c0141a6251919e9f2b1a047ca4459894a116278ec5111e3905262598148974b112c5d24dfb803e41a23d4d05d1bf5064e0c987a8a4bb11f4378525b8cba387292ac4bb24a9496631f866aa4af1de48a1c33d2285495632e8dc2a4a713dc257877d1c5a1dec6f186cb0da248e41588e94a49703a45b95247867a17dc9235241867617d4922517b867634c42fe9246a28f14648a34fff888e3fec7ff8526a28735b48a192409ebf033c218924b0a4e132c263847502ce3d7c8bd405b813a016a3b1c4790ec5450e0669142a4a3132c2924763819e1d8c2054fff88f211dc7ff524f88623bda23dc16702d2135c23d524d888642f28b7c5f122dd492e21885251dee1de2924c5a520ff0e941e64ef581a644d23d8c11f1de91e1e21880cf09561e1c1d0877920fe1d743d852478ef249166b68e050dda1bbc26b8164a48715c4335501586761cec3a0850d1c0a34ec80a847aa48338146b6833d08f6385291fc67b0d5548f63bc852493d729c410048bf917e01bc4f5523b8ada1c6a0a2ce2f02890e3e239838f036548e636582a50da148de2f092318d621b42722ce4502952b9e07b8ae693db0cf491848c1918201bc4f6523588a2113c145515da2ba33aa74bc6791d2e1a8c2dc82f4a46735b490cc0d3243148c635890751e321f2423c922f9a76474a78cd0750f92034c78c522d8d621bb2912c7131c5a35b43be9224a4573e3c2045229867a17dc53386ed0f92489e69d8725244b40f42658eaaa44712bc8a45221867a41d290fc017003a0dd407184189def1d746b680cf02d2059c23f8ef6a43b04c40b4521b895e474a8dac4232369475617189068ecf1d9c2934a0b895a282a8dfca67026212b4338913323a916b62d691be818701040615219866e05a2907c5db23ef179400251f1826239d28dfc5a10aa5028e1ee80a29fb311347ec4ead9d5a1f228ddc3250d99469616e835c8c5b163c31651a389ee36da8cfc4f308ad393e16e8e4e9d5b34ec2934e7585c619c425684f70c9a39d4756519b8b760f328b7c0cb22cb0f6420d511b8896145c1ec90c3223539e628b8e7887230e4423548cf81a6233a6d6cdb31c3a04646d64edd895a163c7d884410efa47c476e48d586f223528a6c7490f193e260678f8908fe10328a3c3d90c16390283fc7231ada1d843bc907f0811451628b90c31c8144d637986f50be20cd483e81670996135415c8f8f08153e3621884f505721de46b6875d1f19446e86091ba9c83154c6ad8e40a103132c15c4f8d87ae033c7c6507d8e4635b43b08779210140a61ec89029e970ea420e4f0f89a6101a771c285022d372628483fc9b6313d48b74d399b7a46fa52cd19f0ef128367c782b893c3163431644cf8bea25fa0adc00d003e048a04ac095018d01f669c901b099e01f44c28d3911c220244038f0f141a260c814898b0ce2056c4c0863712f60b8c72446378a12020c70e83850cb20f447a58fc880fb283469c8509099e238425a81311e1e144c0a689830c6e262c33889670d7601f44c0815b9b6234c203ec809100e3b8c4bd807d12fe10a41d090bd14b2120c3be407d8896145c1ec861507fa13bc1c880b702b601f231bc14d1306202440386370c7230a44bf85bb13c134e62679029131625f44708d391b9140a62678a12a00b446c37a4f5989e6047c3278f589e1f133c34482fd182623ee17182e111f537264c1914b1b631de4702914c9a7305345064d3397c2071c5f94a738226011409546e39b9234cc36d4047808e29ca031c1b700c5133e16e907d0dc640a450684cf11da23cc338833b1c961e8c69c919a899f12c426789cd0b1e36c44e38d6f137e47a432791649b63163c25884411f623c3c3be89bf200a141c08c8edc899f04c425885130ce20cec89a84cf0f461c4c26884d71b621a5283ec68905ba41f2803c64f0e292416135825f12093ec622085268dc70b743714faf86b630727d4c69114171e8c8fb87ac8f8315cc1cd46e3941a053481484b10a26486437187c1138e282c4759007026244d426787a30e26134426b912f1b6336c479783b51f5d1f06371921912f2478c46f46e3a432483c506814d20521b8c4e38f7f11d51b8e35d84b1066e1b8c8f1867124120d741908e73234a23a4348850722891b8e3e083370b1a1aec25888f3108621040988fa70a1a47a41ae85070642468c37186591f52034c4da86330c0218142a94fa9826205a469e8d6d077a1de485e4fa7811e3a5426591468f8312c419b8fa70f823ea46078c1f056a0af46038beb11e6093c09882971f613ea625883371f4e0c843e08c130b4616bc35d81f311e6210c420825f12ca08ec10382430aa602f43408f951352196474d89be9f4f0d747d38fa8a4331a2483e5019874242f43bc875d1f153ea61ae8dbb20321cfa3e0c6710f821a542648fa88f8319c43e051a1808a06aa69cc5f711d9133e17481310962144c3389135067634e43d187131d56133c34a8db123421c82907d20f0d120bf4609521784b63002907c2e705d2236a904c4ad0e761d048fbce051a7647da7d3c74109963e9a814ca0d029a40a283ece6905f2304a6d3c6471b4d40a681488eb205241f490451319efe271a83ec2e90d12)) (q (ReplayFast.packedGroup 6 0x15b45fd86270d16166c3c6874900662dec3838ab101064bec70e8126806700cc6c94be3a61a2f4c5aac20b1dc91f063a4870683230a7c5fa828b056e2f8c027857703aa064239cc50520dd05069868bd304164be457e80410356082c9868bd325f22bf4020847317fe157c5aa8ab1038a050438d856d0ae62fec5fc83bb0c4e1c1c3a6879126264c0c2cd470780560eec1c08ba908a60f94095c12b003236ba0a0c20b261a2f4c97c8afd00822d545588b7b00022fe46c087c107ea0e3a000c027038a082c9868bd325f22bf4020847317fe157c988874d0e721e44383931317ee050400083bb17f64c562b68fcca62707140f281f317c62fec2bb83bb0c4e1662988c02704164c345e992f915fa01042398bff0abe364c1dd8bfb0ada06ca5aad30d17a6082c01d92f915fa4c3c0f38be3049e2d5407e8fa4a61f082c03bc03b035500460438011017d000603b8001009a03bc7d28b54a61b085c600530b841615c47e692fea6131cc486e53078a9219aa982c8b5014e2692981c68b17ed4c0632688b6a5ff4be458252fd8416031297dc20b25f2031457e52f9844e08445fe52f79132029c4724afd9606084c57e43c38786394a97acd7708dd4bce0be8df6a5e30cec92252ef898219f41788fba9f6f159c1c0818f9f6e063a976c4b901194b969728458a0df012483752eb86621b82954cf09093d10361d0842d08193c362fe8f0c9b8f134c9544a2d8cf2371a506c423141a28b275ec4a70c9619c475e52e98a0e197436d52e7830e01f2972c7650eba3e82971c6791ec14b860c08d6ea5bf05ec1b752dd8d461a9c53882f4a5b700dc04392d98022030296bc17f1ccd4b5625f817f0a6129861ae8a610e754b4e35891b4a5a3141c27752cf8bfa30ca966c50918194b2e068840aa593033450b52c7867236c21f1c5d107c54b1623c91d2a58715ac35150df89ea108c86f52c1871249946d9438989d6137c1c480bb07f13e7e2848f9ea57f0f646a683a307f203f41e752bd89820f4a95dc571232d4ae60ce819905954ade4a7833d123e37dc49d4ba98ab62ea28c9c1590d820d3c18d45958ce21bba173c2e70b2a19c48044dd989f6192c6ec4ea79d4e148a7c1c64f05c63e0a895c28f197944560ce819b063d28e688a8a38947b027c07348d391a6193c4574a11a25628643298a109473221c3298892946f28e451e8653146d314633883ee941b13d4506478999ee1a2c67742af855e1e246284e6d868639b27c4c6011f4510ce2198f8885830b048c9504182fe410295ac75d1c0a3b6423e86e89b7b19c46de52b385de19f416752b19a7640f2957c33d1e494ab619e91be9bdb1ac46f650df8bfa0f5c86f4f25895a3c92955c33909ee47fe25785230f0a1d0c8ff52a988fa103a953c0d303122d72952c33b22814a8e2458f669e3f3c7c2a9406180c206fa80ac6791ecd3d1633c92628e3b1cec80a871d1c0a11dc7a252a18bee4912697c67105d237c260dccf318be085c64a476785b612bc3b3835c9823140c606c6bb065e1b825f7c4ff1a5e463a3b9c3710ee5231633c86f8917f22fc5c08c1b0556303245fc8bf16fe0a945c348bf85460ac4608489b913622fc039806d1189226e44d891297bf15ac1cd45c187ce0ee41bf42f78b8e15a408a863f0b8215ec25c866885870a6c14f8bde85830b04161420381221734101405f85ee070402f849e96b7187c6194b5396a62fbc5ad4b5384ae09445a9529f80220024044529d80220024042529b8c3e439a5ccc1c717314a6630e90e6a0ef41dc51283cea52f13b40bc4e538966394a94ac3491cd94a4e0288f4082ab05540b84dd19ba21162948c11f1ba2068a947d28f054e0a6c657528f976a0a3c5d3528d97120a6c6054295a51a0a545ca8297189d0a561568295174d4a3662f8bb9053632c2945cad5077633a2944c5690d321992943c0130032039a463c62b077a231a942c4f309ea267a941c09d047d4a063388abea01312b48044a3f947e464a937c32b06dd2f6e9378bdaa4ff0d3c0ac8f611a86127479981789b7b12b42c7851f1b7a1a3293ec03b210715b40d84e778a0e420c73b86daa46b10c492f4fd5a2323f521e1c47908fe0f0a831c17d1f0d04de83190bb026e05e209fc4b308fe04fc1e1404b8972012a53cd23514f149ee256852688171d74702840aa4f30b6c7614da78232369a93bc6071f3146d6702875d0bfa46d43745275882e106c1d580e2a4e735cc00881bea4e319ac87d8664a193076c8644c5398a6074461b4bdb97ae07845ed4b8f971e0a7c62b526f83b6075c60743ad8b0e0eb2936c35505ba243a935c4f5087a1492934c5070d6a1b6a933cbd119c60a9c63752658222048a928c44b089e19aa7a3c35500f9102e206840b08fa3d1a6afc285056e008c0d281fc8ec703746af817d09b6137c20c849b02e11bc62188f890ef249443b1416782d2059c23f848109aa135c2078e570de1493e218924f20fa1de484052638d821bca5d4c3bb06fd0abe5d48bb3055e2e3a71fc5070cba38fa900c325067647fe16d835c91ab10ec46a47bf89ee12b43388f070f7e45d43e2862523fd463616585450d02463223dc33b08f538467089200a4c316c42d286bc88f738146b6847aa10305a40b3847921013e263ae8d6d1f1141f6391907d0ec211d420647638a4a149c2638762a4bf) (ReplayFast.packedGroup 6 0x1e1e7f58875102e17c47f59019101905862558fa10eba4c5200dc079106e205c3ea8c0325962d64068801b0be2205c21881610cf23d8419a924f109a21548178f8f246905862f8881708621bc4426885510ae1ac45b6401b8862006c42a8f4520fa225a00dd0b500363d1442b401b89ee10c47a28885259e006c4358ff510f612ac3c381611f194b3e2188871066e006a85ac43120fa1ac4218884d0bfa2db627a83d7216a4ad4374877908ee0ae25acd2cb002e007407287d5102e0dcc2188feb0fea033c5b68b5906e6431428e81891b9a41f444552cb902e1f5496792cb019e21441408848a597005c00e80e5102e4b2c3ea52cf802e007407288170faa10c46e692cb019e214498b8856a59710c45b9517b8a3a42e67c5930c980720dc80a8843106e42e403c8373218a4a143ea8817086214943bc8c03259542e641b807921724c8c434515b8b7a021285cc8170faa4054991886110d610c427b852525a61de283ec0d30bfa0cf483e81669f1706346fb47e989ea42e23f3cf8b08fa4b1a03cc83722b601e496787e70fd2467c3ee47e980f24cac3eb881706e64b3c3f390c5115e4cb48bd87e8a65b01e473487daa59f005c03c801d265603943eb851d102e034c4f687e9259e2d72995c07906ee113488b87e70f9a12bc8e9877b0b3a068c99388aea59f37340c4515b906e01e400b92cf003a456c986532996364c32967c0790a3a205c00e801701ca06143fa8b8f819e2d7250bc0d3142d01e6967851d00f24c4440b8b8f108614943bc85fd067a491203cc0790fe94c9e1b9800f0042048c87dc50521f54b3e2a3854b0d823e5c308801d00f2005c07680170cf2373428c851d001e061c6cf810b203e433203cc8170a96151c03c90150c2e37dc967886aa64b17d468a407986e60fec0078021003a005c07f8e7f00f141060ac9040a647007400b915b81ce39fa86fc4b90a0e0dcc0078021024611aa446c42722b5220e446888321be225a990c3731dd234141bd881ea63f05f480d47ef90b61fba98ecc95042633ca98dc0bd07f54c6653e86932221466e1b98375097a466a757c37306ee3aba42dc06f00da216a7ddc4c105e63eea6aac4a31aa94c5e40b854b0a8e18642fa860d1a29315e1a48f26971f10a4217880d1fd620ba5c6cc57171a0a4c14e8b8ea62b1de48b64c038bfa205a429c2a71805213e1b9800f0042007400b884f218a214a988c82709ee4c42989c86d03021f82988c4f326154c360078021003a005c03c530b86e6003c010801d002e01ec862883ea607140c7ec52f98cfa4be27ecc6bb1fb14bee25483251881429619c8f2ea13f12ec33e90a49b3f39a47b38d9e9fb3146c0ac8fd898af2e3484f82910536315a97cc515097e429293ec1f524f92c6e33e8b1aa5930dcc0078021024629f258dc51b0272429210bcb0b1636085c5984ac989be2b2284dc6bb21354af61718f5c9eef141c70c455982623dda019c559077600ca92ac4bf0d452a4e2b892588ea307c48b340f181e22a4a204d1670d450f061d0837b07ae0f043a8840882ef05dc1b990c4a3af474c23b8f0482ef12ec0bb4fe983f23fa4100518f8a1239e2899c32d0dc9416606e8958a03f16e431c4fd39bee25426d3c7c70ec23e82681c6bb25d11eae35d865d0dbd027e4a8809f0eaf39a44b246e38d6a1b8a38cc3a1085617d482c8f38878701bc2c784451c961eac3d687570e320f0a5fcc06f17f1027e04f88dc95fb140c76a47139a6e4b2204fc963013e1c4c57e83391dd2256c803892095fb258c74889608f830bac567471392c6254c3e083c515fa495419e89610ce244cc3d1871305c612d474a8da70d211f066b787c1203d027e04f8a879562254a04fc3390dce140c28a86bb069639fc0ac8a8709de027c7e98c9704ca0914125893918fa340c0dc84131aae185a8bbc4bf223719f42dc82f10d5537e627583f697ef1a0414382ce93e34bc46fc49ef884a177c35892310bea4ad43da49d79f0e2fdc4a98efb13e205348eb89d71bee27ba095c03f02552fde4aa835517ed38ee71d853089a305f477d448389a2120a5fcc2db17f13f6e16d811f1d29382625f87450b6e382427f86a509323f6a71ec4b31c793dee1a891769ca7033c21683a102623dec72950eb8c963eb2870d06d08e53dde259806f1eed3f6e1e692bd0ade3f6a79fc4990cee3cfa1d6cd8b075940e6010800f0246463a7ebc45120710c5e18b831e83df07bc8704f818a1218527b2c67b0b3e1aaa793c17b06d93a4e01c8f649ba3114c3e04ba980562ea26cfc017004204f48524d9389761aaa63bc1db18ed231633c88c51fae1bd25ffc2bd21d52fee01c812897f3047c6e84bf79f0e1d1427f83c489db141488d4177a18a197428390a71e4d05d60bb8175093a13b44684bf58a8a17125f1d0990db92f4e7498e1495fb05fc4904ab182fe37da3e0c11f12b51cc61d883631add1c1e0218d9e8b3715ac7c0419184164c520a0c11302450006109859b17ee2f8c5fc856102824c345e9820b261606440f881f315624be45fd800115fa1c1c989419197fe15841d781ab035a002c022803b0a7a15b45bd8ab117f600cc3a387310321166e9868bd30416166c9858bff035601141558b7a8e0f1e345bd80410f81166e9868bd317c62fe42b08141075e071410592f915fa01042398bff1f9a)))) (q (q (q (ReplayFast.packedGroup 6 0xe0e01a8382881b1ba472b840c912314e42a2867b0b4e364c335488b982607345f946c38d863e523a5c1f322cd1bee84c92f48bdf156c1f686fb0c4e1d2c2f748838ac6349a43fc3071aad21ee110822715f121e614d829f18dd0e46282839090eb31541138b0a90e721cc0e381cd18a521ce43981d718ed21ce61b81e1187121c629d930690db42445ca485395de2bd41498aec902f158c86547e9968a089c68947d98536214a30ecc3318521874618478793be276c32589dc8ebf131424e8e2285d70d0406e902681db0ce46f640e5867a3c6200dc7d900360dcc41f82eb104e0394323864b2222207a072c0e5102e006c3af80ed05d6209c0698813101a10841d087ed02623cc43b491c12072207a072c7e905d6209c07688130fb220fc3af815f00361a2440b801d002e1e1c4178d0f0bbe03943ea80cf16e90bae3f6801b095a205c07688130fb220fc8b6877d0eb2108c27e875f06e6003c0108375003a005c098887310da203443a8eed0ff20bac6968065079e0f4425c887090eb204c256916d0ef21d7489e882e90db108c43648738a3a1d7c0af8817003a005c43940ed8ebe057c40b801d002e3abc076887381ca1f540c28b8e81db1f6441f8eaf104e006c3af91e10efa38b43ac87ed026212b440b8373001e008400e801701da10bc214882f101a3bb43fc82eb2292052c08c80651b660f44438c07b0b1a192c34740ed8ebe057c40b801d002e03b40698b7290db20fc8f087790eba35b43f681311b411fa640487d90ebe006c41f87ef254a210a3ecc75f102e1f644368871101239b441387e9108521c6880881290db1aec28187d910120cb4370486b8a06216e0c18e668fb3205c3ec8e9f2202204c406842126411f6600e875f02be005c07683550036205c973835502be4a9a3afc75f0fb2209a3afc7f5003a005c9868df70ebe39fa3f3c49d1ecd1d7e0be80e68e331d7c3e287188fb31fd43ec885b02f61f9a434d19d10c7048c238485b8682007400b902701ce37dc00d868910b642541a08f2690b7384c246885d10930dcc00780210246467423747e7a64620123ecc7f510121fbc421884910ba006c40b885b09721f643bc91e1107d1f661b983751c0a45ec3ec8df70fce39fa3ecc7d910d1216e424885d0036216c427887890bb141c7ec485b902e3d2400d484f86723c92424c7ef00361a2440b800f0a96153c010801d0a8e14fc00b88490cc6210c41f884f00f521462fe83390ddd213e32586170bfa348a424c80906ee113488b87ef1086204c00d8671258e205a3f8c18d204d1fbe73488048fcf04041e747d98bfa3cea3e6c3391bb11e1e25e8373001e0dd400b8f8723360f3c0c080848037006c3fa88370fce12fc28a87870f9a1f6443886791b3d1f663e688371b9a210a3e6c7870fce006c41b88170a9600742a380170dce1fc42808849109e217407287d90f9a18342fe80d316e11f6627f85030a9e14fc3358eea8f9b20dc3f8884910a2217400780170fce021c00e85010182006c07288170f0e213c2a381c3219e2b7c3ec87ef0f9a033c57347ef90b601cc3ef47d98fde1f6242fc28b1cd521763f388371092215e0c08efa90a31f9c424885110ab06047c348518fce20dc25f8373001e0dd400b8850909f12fc1b9800f06ea005c77d8181109e21461e6915b079d213e4279313085a21ca427c42708421f7a424c78710111fc641b8e8f0fcd1e1e42488370fce201440b87f10c321e1c42147f186e6003c00b8e690fe2224471a8feb22ee221443d885d011610840398ee911162b6a424c8370fce2124748883e90931f9c41b8805102e1ac419d92f9025e3c623c3c8370a96151c33c861124c5006e00d8787109e21241aa8f8b10c5213e41b884d897e4ca2424c787106e1f9c42484bf1636217a424c01d002e039c8204787906e1344424801b0f0d21260be87e78036209a3c3cdf710c501e6280817d1ac5006e41b881706e6003c010807900361e1c3f38423109221347f59015109e2c6c25d81230fe2222c87c8bbe909f4054435484d8fce405440b8891084617e480c887b09822c6c4354849906e01e400d87870fce205c21184f50bfa21149638db1066a2124065884b881648f2424ce7f204e05ec42f4845884613d423b847d05723e3c76c47e78fce205c21788751fd621fa3f3c7e7202a22123f3c817108a21fc7f5887310921f9c4364849a17a1de43ae8e050bfa0ce47879074908b205c3f3886d0bea1b9c19c88450a4a21843bc8e7f0196102a422c51d09e2132427b8fd911051f9e0bd8df710c11e1e03c88370f0e1f9c422881710fe10bc83e906b110a3ecc4304845906e01e43c38845109241ac7d989729093205c21187e7108a41f44484845902e108c27a87e714b214923f4c42320f91f9e010800f002e0074422854b0a8e214440b884d1096212430884231f66215c3f485f5109e3cdc3bc875d0fcd212e2a5854710a2205c2118dcd0c1a4c9442b478780f220dc40b8feb10ea1e1c42588551e8a17f442b4855902e20dc03c8feb10ea1e1c7a28feb112e12ac42a916d0ef21d748e54855a0fa2212425c84b16b212ac80c907d10a92d667f58f45112f41f443d484b9fd6212a3c3cfeb10ea205c2f887871097213480c884a8f0f3fac3c38873095621d440b854b0a8e2154373861690ab221433c86c11de9) (ReplayFast.packedGroup 6 0x2e2222ec45d18b20a746714cc3809e15dc81d425b84b618e2633c07f03f9310e9478c6703c62b1a60dcbe103b630ba5afc37724cd2a6626f831c84b7096c54c90111dd63f3458e4a9984b62d7c8088355078a141c3fe8a990dc12d7e877836f1986043212dceeb1e56306c48c8b5f1272310c5af825b1dd63cac1b190f114812d7e12d8eeb183607b40fb810d06c629065208c7d048e31ca520c245049a325a12dceeb18362464795835506de0f143fe850703ae24e475a81011482441c9658c4716be096c61d52cba59609241508c94a5970a845b45107991a2d9412d8c7883af441c9478a4103ae071c63c510798b2077c0e68ac7148230ea60dceeb06aa306c1b7910702062c341e285071d6a24e4961d28f18b2077c563528f83b2075c5674eb5a022168c0fc81991d69310e6998a412391105e1ba8377082e006a60dcf2b0dba1a7c17d909b07612c3660d8b0d041e08946214cc383e6295a54cc197153206b2597cb2f044608945984b2f965e089c6614eeb865a21f42838eeaa507174c30b4eeba5060d5431a8f330b12041c0848eeb251d4aee17986a4a54f105c952cf331fa21062947d0a307894a2616b901ca507066c19886e5182239b4103928306621b749448f2b12f2248c402833d237e25d42cf8638a5133cac46f52839e5625c26f6c4f91bd949c631a85790c71499e1ba841900353cae795909b8a0e2e3a7c4c19d1f113cae19686dd0c7240447f0909b050e3caa649ca0b1f952c8e4dd92ad11d12c5658a8b3b0422324a58ac223041e2c8a54cc5a30d712a5e54b81d1039e2a6254bca9703c62c5284dc33f21353bae93e863899230bb47f04b2189d2430c35c4b1d963a2c841088eea96432c74648822316412c76112822704262c7292acc0104922d72927c0190016031a91ec56d0c7148d622592d0a45f361c0d5803b0209487e1108ca4a3f730fc6234c49989208846554bfd800247ec0008bfca3f708345ee487b90f62f7410f8b02a1c300ec87784730d493dde2838ee521c23dda881c50708e143d6108821315e531868708e18987f08341098c6c94ff440c53f4b91848e318253fcc3f04263152534cb8b04262e42521ca6914fe290a80ed28f203a2e5253fc22114ee0a3c53f4a69a1ea47ec1138a68a3f70a3c1168a76a39708845e751c18af617128d8c019001602fa8cec0971b5d466e01c81228b3f167c6e25187844e31528bdd26722e745cc15482ab172945ce5da82b318b1456e2b88fcc9b8337049594b8b973a08845c54a9b80862f7a54aca9b0442089c54a4a9b958a087c54d4ae781f603cc573508fa11e088410f8b4aa2930d0c1b549d580de27528a3c15906350ab68a38bd7055a2dfa8a3c2a105462dda89ece691b9a0bea895c50509763862786c0d11e19401636090049dcf10ec77351198992396a759c17d0a593996360831e98df13ec35882e90ce2192c7598fec88bb0a3c1498c6e82bb08247e8815d09dd0fbe32783ef1cca1172887c217043608b461f4fd589223f5287fd11902f143f626086791d7d439e1798a710d4937661a78dd8a19f186c873437f8ac200bc1bf47758c361dd2865c8eb087623b2864d2510d4542d625d839a8397066c18781caa16300045818bfd042a2f72848c5051cf1421e26083cea0fb07a4868506b944a2b52820d053024d32d6630828f19693d067d280071e813d8e0038f62a07302f41fe501d98b20a446274f51a5763d4280cc1b905a53cd60048f34a02709645f94fd9823e410a620c4a918813f1e08f89809f8b0b8c08f864f17653ede2b585691c313ec60c38c1c9f4f0c946724fa18cf212fc3c185690d553e561488bb89f1b047c4754f8982b60a527a8c7330ae249c27a4c04521053c161ec8f511d8105960b28f049e6303dc0594bff83ca2ffa226c44f089a3f1a056c70901593cb60f990829e570bbc3344f27857a438a78cc04d01e601d25fdc44b08a22fea787c44b08a2421a77ac48522e53bae1078b389db3082c109871b15d53ae68fd90ff0422322a587cb0f043e089c1088c42961f2c1c587820d16412c1e1098221160d3a16154912a9cbf12a47964de9864a37a272bc5390a76183a708c017003a038a6f6c4a51cbd36563258d16968b2d145a18d0507d63422208c517091e10442774b45968a344c1f48b4a968b0f9c1f68b4497270274071431390d60622157c2af21620a841528b9286230c4c18846818d0236526ecc1591f89233e06688ce9b630e547d592c29b4348bc3e44d9f89ee12b48098f3a9b27381c79d4d698c964702437cd6910de09b43ee4d6984d609a43f2438187760e0238ec33b0e39231e07d88c69ac7024c94147bf8d621efa601c4fb180505d61a48174806b00d47db4bef896e2fba6aad1011c2117062b085c09a5b087c864456789ea35520c9c21b03250e0e2b383829a4f19e492a48fd81fa23f2691c3df1f1118f631e928895eb0ddc57a441f883e006a63bd10f00351d462728f2a8baf00ec3a840a18142175a561c5051585314e87e801a987309a4130895293d727ac8c346098c12451a61bc44f1d71300e253901c871f14141c74b8f865a21f25bac4b51d092dc62578fa696db05746b4475b89f21d6a0c9c5cd03252d6605e824295eb487c00d4aef89563ec2576c4af1d2923ee16e88fa94b3140c37049dd89fe46c244bc0450245)) (q (ReplayFast.packedGroup 6 0x17f4292506da09241b411e4f2387ae3c8a9a4c24919294cfe3308d3e9c73197471c4e0f8cf24cfc32b8e0f1e894d1e6ad83170aa54d1689481069d13431432e83731c7312ec74485071c721aec73b53438522302a576c2db15d949a632e9268a68307140c7533f8976197c2d586a2a13f006c28b909ea6674ccc23d533d82620b6c6dd4f2388423c8a99dc6071e8940b618a902d06354a1e9438d3495b30ce456c507382b2146c83953398c0e3e5a839c67d20e5161e2c3903388962b0c2828f1f9ab63c7a292c4230a4a40ca99bc03f08dd0e361c6846e9f1f19f425d844b1f1e0b3a745c67d05e236d2240cdf106ba120423b8e8aa58f17f46d39074908b17f442292c694c30b6c19c8a609f1f0b5417882c08a4b3e3c2924d53817a03541ee82051aa50f06252842107814cd628083fc95ff0c0418282ce845b08b457f4dc7867217f46e38850a0e741cc73f533384ae4bc26e3cdc70dd9386e2848e1a9e9b0fec1fe83871e993c162808f0480c3127c2c38060a6631ac497d4d8f8d4e363c355532f8332065c0fc445b8f02116a8b7c32f0db90e4e284839307ed456629c85af22a10d666728359198d096612c8b16a1ef114c363865322b135867b38d6126553dee7bd813906a21a1487b858522dd35863418d60a65b34d414550f78d0a0d4487b5323831a1f9a711d3231c454cae1a78d42a6530374992cf6726470d3c24e8f12a53f0d3c0ac831e959300dc94f80c083a72b240e953178476441c11f53158476331411f513581a610a489a53079bca474a92bc54524ad1af635e8f96a5b3137c0b852d3a02a4b3e0c18efaa4af1524308521181ba4592827c6c71822027a77fc60701ba413a3f8c5fd084e3bfc79d47a3869e1fc2219c4330f45194635d8503069e39549088650a05f10948174e7d9c0a03b2697c3391a5d111622287190eaa39f2839c383093d0e261c48d8c9cfb12d40378e7c9f830f7c2ec4ea786560d9a70ad07304752c8e2f189629563495c935462d9f821ed2286cb230a1a2ac44b7450d96461434316825b115e3044967462d93724b645918afd0a1b23a44968131137a143475388af0c5a26fc70a87270f96469c4dd92d31fea25ba753cb2311d2060442b8ea7137626fc3389297234d14364dc850d25b309b4457462d964639c44b7450d925a2c8c0c089bd0a1a3e1c4c8450d93722c8c0c08ea7137e14344cf85df086e17dc71487c70f3a18b477d89baa5a722bc474850d133e26440378439203e023456f52d1a0163fa289ed2710c2d402e00392d89fe70cfc1b54ea786860db41d8913c96473a9c591832d1fe625ba753c96f16463a9c4dd89b711d237dc0bd88af0a1a267c27a843d1cda26fc33882e32016191c19686dc9d4f2c8c73692d2964723a44db8b2312de12bc2868df702f63a9c45792d1260d2c8e4b788e9136e12bc2868ea70ef6378c4de899f09ea0cfc73489bf0d622c8c177836706420cac36885e712b54b4e4df92d3136d4c1e3be8759137a4c1c4dd4b23925a26dc7348b23137d1b9619586e4a627136c27486dea14f1a9433b866a96433e048538b20a52f1f143ac8b748a1b4a5c286901a9c0f49c431a8a9b07b2381a286c50d065a4a5c280887c8a1b4a5c280850d1d1e26ea986c3430d821bd4908c48b1a8114364b79297030222bc1f2850d1ce223a44df92111d8e26f297ac7b5255738148d3529787ca14344db4a099cd2282254dc63907ee2a6c1fe5211936e05fc496516f8dea1e6c94b4f7189ba3dc27f1c63524e2381e1ed8616903f4c6c1e586389037381c92f4347868e4b8a2cfd31b0e662d62286c99f12de23a47f189810a1a26ec97a82e9095e0ce49048a0b1e4a0d747e589bd0642191c2848d3e8a1b3f8c4c088e90a1a26f42cf8325255640544df459f91d214344de892d22de4bd2286cfe31302206c40f851d0d7639a42868df71cfe063407f859f242114364df88e9130212bc4968131067614344c082db06ba0c8c966895a9fc723a42578fe31376467c4de91d30efa1d64983d2f525f319c45ba52f59cd226fa969cb2312593f8e7f18df702f622bc968cff306564b3e130895a9fc737344df8fe3137a23a4496916f895e474c3bc8d6d067a27b4922921d22de26aa2cfcdc90c7211a41ed859e9d3b02dc74e52a1865649fa7eac33d25411f9e3f384c49d2b1b043284e4582fe38ea328c1590a360d3c7b38fd51a851926098833b0d624804324865105b61cec39e873f1be236ec6b692f11bc638b423b867502a2054c90e92311c8a3a542e5804d004e0012965c4790e4a3852947c3390dd9499e0508310947b0c3418580a109dd10462808e788707017424784ef082228f20c7c18f0705443e06e8e7e9e9718147a551078082420a7c4c1971f1143c616d82d911b53f1e7e388e0a07710d485e4f959b8a1b72795cb5f00fe042a775cd9b20393a9e942852293cf07b431c48f993ce0b6c47c4e8583ae21ca483c2df120d32be47d82db05b223fa62ac607069e413a10bc4af1d4d08568878c8b042e085462a42eb82f60baa625c8fb121d2c465888b0904423a12588c28f05262c4222ec45d195e313c1548cc096132c241138c4a97eb14f45fa425b84b63bac198823f01721b74564823b0d76303418e850711ae407c8b3428d9e560a347ca4f2b99620a8c5d3425b865a096a75acc350566) (ReplayFast.packedGroup 6 0xc38780ae808f00b4014804719e633d4018863919de189c014802d06b203f4511803b03ce45e2023ca4d18f6091464a82330b1100c6016927d005100b667983bd07ca317c1108ceb03da33bc0188b3d01f200b46ee855c8063317c0f68cef03b618e46798ceb0c5200a40188c7b049e2da407e88b3129209a412681fb22c62612018cc5f03da18e46798ceb0c5200a41de8f530442015401880470476257a023c5850ba6070c734860e806300a402a8cef03b633ac31482210ac60ef41f28cf506b24a643ba857501fa1e5c1d783b701121cac3c78ce903d6220c2cb8cc700621e240238bb883db33cc675862918be08842b18029077a0f940f68b3d04860fec07c802d079602cc9c585050e2233d41fe870107ba17ac2e68d73192907b601483bd1ea6317c0f78c7b04a233d41278b6903da3ccc1de80bd0052101466381f722f110161268ce5061e32c21acccf519d60ef45b49165080907be0f7802980522b541de83e519e60d6459e8025044e03dc059870d0e221e3c3808ceb07f618a4299856119de155c0f190da8ac32cf41138025077a0f9407b80b30e221c0438686fd19d618a4299856118f6073c86e456183d21cca1acccf300520d64105931d0b1233d47728ce90ac22b541de83e50b8233bc0f1928b1752453430d45c194ae07a4511435999e633ac31485c112be18d431c83590051170656a8ceb01f633cc3148029077a02f411988b3192a18d431c935b118e00a21acca5703d231ec2c481ed848a3252014cad518be076401483bd07ca33cc11088830e5a1c3c0f68f31167907b61de83e519e6317c2b1822115aa00a40ec88830e5e1c0494d8cf50e5a1d345418a8519d618a407d85c10bd61ca467485cd07ea0fcc64a8589062202f467283591166228412681ed0c710fae4ab842312b107b60f68c7a877b0ef459e8cf3044e33ac1f5938112ae18e4121927d077a2cf4679822719d60fac4ab8243270218e42b68635102e03bc56a8107004a41f40598c7b0e1a073c6bc89410b8206942dd839919d1205e1de8b3d19e633ac51883eb11550ef61de9383077a28945b480371bdd0ef61de8df3008232549c48816918f41f46bd4817918e03021decad519e6317c01481d90442205c396874d0e0a3efc1de83af1e324e1a7dfcad519e6317c11081d9102e1cb43a680c50476025c9ba4d7b848a31ea463c09326b50ef66798ceb077a170478c8ce916d2166c60e8cef0c7203fc463461b8c3643521f4c02f01f20fa47df80b286ff00bc11383ed06fe35ec0594a4d83ce2932055c3b701554e2e0598d7d253102ae1f4855b01550ef61de83b919de166c674538984924e1e5b480ff18394e161358982a707040c60e4405880a26ba9c0c3eb0c52268a9bfc26b13011c26454837b115d02a638480a8a6fb0ce44d4537b9142236c037893ea6f33ba47c8537780e226629bac0c1008633a42e08ceaa6e722cc4ca806f11d9243616d890ca69312a47ed4e878c9236dc7439200a56b0d74978873a9def4ad44744def8182025c9a44a2b806e45e2511c25118f5133e267898a943f03444bf49d984da09ac45345f98bee17e24eaca1f144610dc51548f780fa23ba47ac4271dee37ba461c8c311ee01c447a48c380da275245dc8bb019a034c46148bb917603444ec4a3181f203d407d8a30a6e3252c75e894ca6df269c75e89a4a56b23bc4798ebd11e1471645088db1286394c49f506b9252249c1bd892c971724c4499858f124d17e64e685f913692c8e4c3864b130128ee27e923094632da48358b3c943317dc45c49f593ea257c4d185e7139527d64fa809f0bc6269a4fac5e113e927ce4f98a3b164628c24fbc9c5238a26824f9d36f13ee177c4f949df943201f44ef4a6994d208345c55181884a4ad2658c28f19613066091926523012f660008c18845b30641168bd8802300dc008536f8bc2179c517536d8a0a41229b5c6b1188130ee0e78c3aa0e712fc09c92f320e54da67748126a30f087c8c34a6f867a29bc50b53678ca6246c48e5365824e2f429b1d05520a604d49595361998e458e8b18ce4a2d736340118d5b22d54d7e0c09108a6bb0c0c18382cea05f17d4817535b84922da2709ce13207e123408a9052a6a3356c9a8535982f637da2c3c44b0b0d4d5e1958fdea24317f421380d122414066774850c8d0f1a1c80c5345912e0e3a4f2c13b1b2101fe19b833913c9018e03f8063268943fe28d90fea27b355c89e5159834e4562797c32f1a7d2e9600d80dd16bd242e062850517492426484837b12151c4e3898f2ea6ab395c782445b894e192c22d535382fa1f9a9a6d34d0e454d467fe831aa69f13fc3a2529fa5e625ca8cec58f19b52fbe7498bee93bb12dc27f904901823cd44ee49ef89fa27ba61bc54f186d074e35d81d2995f0d5465750cf8aae433a583c227160d41c607f8fa4855f0c8415743818ab60e0237dd1a10df53e66360929e9c1308d48ce437f87da0dfa696ce351c11170601585c08abb157469649818a1a26023a8c4e10ea13e0e30185ff0c0e006c2a94f3f9f3217fc3019277003637126afd0711abd27ae99789ea8cf719ec79f42f78d3e0bda2f7c2270bdd2a7e08f8f828eeb15d43ba4559885a1562078ca9f01e603c29a6c7611e454c6677293189b4f17f46d388509f8318041038fc0909710c42fe884aa697))) (q (q (ReplayFast.packedGroup 6 0x1ac448a8f3a827f14341b281270cce3f12070c0e10136226409f88e68627122c6e5413f865a3b3c471842d11de23c46a084b70a1a192c3338d1681c3038445a813f013509d62c98aaa836b0cac4b0413f9d9e265c037901b1a8205fc19684b71266273c28681311ee9038604d832d0626026c13a80e1027e3a04452413f827e39c44b6413fa0420fbc740892281c3026c1898275096a140476780e1078622cc456850f1172163c1d0842b0ce217d438c86b11eaa3df43ac87550f921334725813f03690f0e96b83dd135e26d433882e307850f761ee893107df0b8c72943dd8b1e11142ac893684eb12d47678995133222a44c783dd1336408449382750a1a35bc1b086c10dea1bdc171864d0cde17c4219869087bb19c494b8f548627026c767901b1a8205fc1b0848b096e0c4c7b0850d08920cb425a83dd113e22dc45688b90262192c1d08f1c87bb1434196832107ba26cc9b589b487bb14341968365085a199c0938d9515050c4e286832d02fe2664493827589f6192c0f6c1312579026e2808ecf013607b413a80af1a82399c77483130912122c6a5816f1caa4d5213ac1ed01363b3c13a897f12f623844538987130a133c222898b1d76259a13ac1ed01361b1c966809f04ea1f3c45941ed8a023b3c6a084b703da0f6454d41eda036026c1898d41096e140476783ef09161214453897b12fe10b4470806f181a445c7b3812707ba3f1c0f643efa036026c1898d41096e122c24285011d9e0fbc45a8997136210b4477806f1376303488b8f67024e0f7408f81ed83da2aa21f7c09b20360c4c6a084b70942122c24286c70a023b3c60691171ece027c1ee81ed07de09d444c43ef824e0ba413a88b9115222bc338811f17860fbc1dc8aac83db3a340f644cf92f62384453898712fe261456889248137026c80d8d412546060a1fec4cf1309026e04d898b01363ba44c0832111c24dac4c4409b813600c21e5ca91137503864e589cf13a6266447888b7088a26ca04dc3212036350424483cb090a060c6a580e10136104435787531e7a0f641fe8ee91d5e140476786d11082274445c89bf0c2a451432585630ade2b8a368c3212036350424483cb090a060c6a580e101361044357875307fa3ba476786d1206e3c123a9c9cf13a634bc47843cb9d9e3ba428083ca8da3049c65782fd0da2226c56743fd9a82122477485011d9e0f2c1ec8d4b00a23da47b6875287973f8c54d41ed87fa3d4c1fd83db07960e6c0f6862e943b13ec50e4459823e116254fc9d911e128ee25a8671153e193c88c47cd8f9a23a203cc92500f228ea3dbc32f013d01364e982db00991d6e97a86ce8da31edc4f2445989fa11643ad876909a61eec3684a919522273a59bce9d07f52bc68ea890e95a3163c2ac4aa185c623ca548c8ef26d62742161c2c318120acc5ea45438a76150a526ca4d12f92a165088667024e2eca541cfc511e127964e788ef023e43da06bc0d713c918b63169230949b18b42404a3b924a25f44c587630bbe28ec358897f099e46043da4811824e23b47e289b8900727248e789308fff248c40187ff06f9203e416882911da1f4e1be89308f9f09dc14088a28e7f17cc27e87cf05021cfa3e7c281113d1cfe45c87d30f9e3a1a2f9c9a91022203c1be892889ab068c457437d86760df2240c5df14750df674384cb2679013619d8131107a20e489b8dbb06ba11dc33986750996135426b815102a61cec39e873f090235b492092f10e9e38b490e89b30be217cc0a580cb009a009c6a49165000a26641be89a6946b27347bf893094630a2418f491193121ac448887b525562492517c33b05b6047c514d33d09ae1202513c6b10ce244fc7274a239bee237a510c8d918de24b250ec4fd133d276617489d313b224d207cc0f501f22a424ecc131235d27564be8d6912f524566eb891189f646a247fc3371a79232620e841b0912136c295489d93a217f44d84071913a01b40388914913b2324039889c9197265c03988ee9183230447f47b789f6192c25387b6870300ac1c048c781fa4a4a461ca21144e28bc2108a34912328744ea4883811a45e4260803d0799205e01d81b082ab04cc0aa47998d7648d2204c03b08111e5e5788b3708aa2cea3c7c5b905e607ea3c4c58b1b891dd62c2927288134334204474d84160822397c0970e5b040c81a472b870a03aa394c04123624d12387c09704663aa202bc05300ad1bf601d916680eb137c6fc404f809e01d236ac1132335086e0d681ab0a76400202cc21b00b11ade9bb88ca8c3723ec65782df1221170635b90110da9165e06688c28ac723cc037899a8ac325ec4c3897d13023eb44bf455da3ce2612018c9d90061155e883927d020d14ce32b8db4880b471448f4399873209a413288a0877b14147db4399927a099c45342c98a3207e47f482c91b150d6644886a484a304c493c421b8a364aa20bccf0902f107be08f8b8083db14e430b41db8af215b42e24047808e2b4407a8aa082770bc47b740b382760b42057cefd09123502001c0af000602ca03ac02500e903ce0378a28816308846764089875e0e62023c0fb01e62d9a018c8b304d22612016c5eb1afa024410d80b0805300a41de83e519e600b40188cef0c4e33ac31c8047167a089c07c808919ea293463d824f16d222cc0808c1c8113155c867938b0f32) (ReplayFast.packedGroup 6 0x22640da804d078615bc42b889f026212fc19688b720323b0c16f88a5223622821e1cee9009a108404d88e5059a238c1e5832107861432210c26d08420f2c02680ef059a15bc04d893126e604c47ba850d17de2774195895f26322a52210c3cb009a0b340da84a502623ba428680ef1eea407c21044a5894a03bc166856f036a026c493806f08723ba4267901f20d6023456d41ed9dd21434093811f03d912961e582cd0ade013404d898d125201bc0988f7520310f2e026832d059a0f2c25289ca87970134196809b134e266421c85931dd2133c28688cd024e047c5df42cd87960b34026885511310f2e1e585f3059a143c48088ec87970b341e545f3859a164e026832d11e112961958279013d0b3602681b50a1e0b34296809b06561292166c04d06420b343a284ff26d61432166c04d06ca0cb4166850f10aa06d44e588b7087e1d1427f850d024e047c5d682df12ee4bbc4a642cd809a026c190832d134e1d1427f82cd0a1915be02692d50369158e7d58ddf0d49156673f932c899f377c31c404d836a3a44026427b85b6237a026c1b504f601344e9898b09a23ba4253c8f3126e01e612889be809b01340da827b06422624253898500f2026c52644a789a23ba44708925130204c44b39177127a0b7c76144a593ea30c2026c321094a013446f87ff12ed013619084a5094e013413588ec809b0134135880e894f06d425f867d0642026c25284a70a523ba4278850f099e238c47883c311d1133e267936b10322074743892c8a1f380c0da44cf937a24d419d871507de191c75f8998894f269c2f988e4894b06d4268827a889323cc2b1806d25de253a222c11908da3f1a219ce91036909ee0da8e9104f6226413d826911c10f0e27e83c287df12cc1f7427d95ae3c8467c427b836a4b3c13e898b12f222e40da84a504f6253a13ec32104fa26249b5837c84fb06d404d832104fa060c6b7844908661112224c449009b272c026893488931cfc40744338cfa35bc25f8f8722ee02346d88449157a309c35b936b113509f60da843304fa116e135897284fb129422d88b304fa228222dc27b08b5129633e84bf05e238c435586a7061216cc7dc925109fe41ca22dc281129111264a6936b128910ce1908433116e4dac2534433836a0c842198ee9088b25dc9b5896e88670d2c8bb8e03011a2b64210c06d26f50f2e04d88e4859b4dac4d441ed88420dec22992e5177e17c46ef862e836b0c8404d81b503da22d41e582cc87df13e408f837b1d6e3f6a1e5c5030e8a3ba41e543dd85b60cec95a43cb932e23bc4d289bb024e047c1bd8bc11f563daa166c9a5139e13f44e882cd10aa4b844cb89bb07870dec25286530f02115a166c9cf09fa274441a8831130e23bc1e58e871ade05f449941ed83da0cb40f681b501360c841e192e1115622e498088b7113213f43388db7059a2dd21e1c43303da06d404d83210a1a199c1e183ef07ba274a1f7c8550a1a19c422d83ee886739140f643ef8866269a1e1c321117222dc9b5889883db026c19083c303da140c3a28ee907de26a44df8e9b11e50fbe33883ef12fa260480788e087df19c416e83ef088a0cec6f8913709ae04c48dc864f11d111164938e8312590fbe4948f7f11c907b619083c307de3ba4333844903da0f76326844483db07b43e643c3836a026c19084cf25e625e4831817d1ade3a84287896b07862c8c1ee43c382fa35bc1e1450f931226644e989a7137a0b7473044cf917219c404d88ab099b226480784a79dd222ba22dc3551302192c2538a1d1b6e1ed43de8e050eda115c8d3906a8893262c488898087df2a7c4c443c38ec605f48318671144631bc4c88da7135506d6774809b089228741f783c3064214344e889a511de1ac432981a30ed21eec36985e7036911261e183ef065a273a1f7c3c3065a0f0c28683ef0cce274c3258445824e23cc8f48bd087df0f0c286867107de0c8427c844508661ac4325875a888b0fbc27c867107860c84219864b08b637840bf811f11b110ce80788f087df0f0c196809b1352026c4cf832111ca4dac4d343dd92fa26244c084f90f022752067c0cf24950f0e134898704d22384134809b12fa3a6c1becee91301038640189ca8137350425f80e111de038404d901b02fa0604774832111b22384474837d11e6038490a437d85ba0cec6b38c508293485447940e18136350425f8ee9064203844dd8d41097e406c0be8181130e24cc51789d1027f39a44ba40e181363ba407086c71a82122c80d817d03023b3c966809f027e2604492897b023e193c17185130262480c0a4413f827e39a47b083351246401c4b7413f827e47447bf89be827f0ba44968937147609dc2f886351261038604d8d41097e406c0be81811dd203844dd89cf130e094449940e18136406c0c08d41097e122c242817d1dd2140419080e103da39a43608f61066a0c0c73c813e83db07b44c0892d137e206440e837c83db13ec32581ed124a288449b40e18cce049c4de80e11cd20be4541413f92ce4094174835d0e7635b44b69219124503864ec8911143502be17192908137140474785011d9e026c6a08e671dd2122c0bf832d01c202bc477850d1266273c4cb88b5026201bc7ba40e186c23d82057c0e1013614047338ee90a1a0cb405785f1064204fc47883c311e504fe196813e8787)) (q (ReplayFast.packedGroup 6 0x13dc19e88df244e1c0c8128ec30f9227b403280730a1a38a44b6896912e616dc83040058692058c00288db129e252c956891e800b0d24013816306560b5c20980050bb724cc49b82eb11b100162ed859f0009176e27b88f313a21c0c81e864d0efa1d640f1868e892b0b5c46889c2804f273c4e987a91269001627b86b1255e23bc41a8831134a12bc911903d0e06494c19e8e4d004e046c03385db0bca38cc33a867302a60012209c41313860b5c4e788b512661254477441385ae104c468c8eb125e27144e38803896a45a2209c2d7082624dc46c893505d719c417544138826274c3d4d2ad11e1104e27b91e10ef238148d388f3082622e237bd0e3147d190e28689c3139e3f6447744c583a22aba1a4ce690691125627b841380da1c0a1a4cdcd02eb0bec0b1c3b11dd20ec40b185070d764baa0b1c2ed05e625d4176897102c60bb40ba902312ee237c175d1fd16e905d61a082ed07620cac3608dd92326081c1a4850502ea0bac0bd88d1091619fc88f90891a52069c4ea89dd08dd05d6360817485d70ec41958dd90d820d242829193040a0d0482e851b0896131424a90270f520bac246849b022a153c02c81a513aa4cdc12143498d820d040ac851b0762112c17984ef069205ec46886f71d2a4c94209880282c70bb4179897502c60bb44b886431cda0bb446f92ad12f1058e17682f302c625d449188d592e2237c09889771cea25e20b1c34313c2058c321c2ed1245058e82282ed07620b5c4b888df0262190c2788505207a25ac3bc897712e6177c6b6925309ae299c12981628c8712b44bb89732446474c3268edd02321dec4b4874f1bc612e46d9846b11aa25aa1a4ce13076105d60ba834885d71b043d482eb0c852786195905d18a640dc80249dd8a0a39ac6cd89d98016211a4eac8470086090a48dce11083d2456143918c922345c431f89ea8e0712bc0988703207905162578131028a40f206bc3a31e86035a487c43b1dce42ac92f490197aa0a445eb48f58c8e1082461c4bb26c5226e1c28e1d0e3a195c7a64891895e108242ac78b176a0a945dc47cd8c8e1b244f086a88d8b1b143e6484b81a2212a423ce15048520468468c0a901f331436e47bb8a3a3e2a1a4c34911a21bdc3039287223e1eea401d287093a122c282880320a63d8c79a81230e6e039c824904d07fd200e245867f1b551ffe02080c08fe32174283933f0aa51f360d385528f773e649508dd88f6f112c84843e382720d1428d84bb05de19f488d83e305a51afe30286011f2905d61a492e302f6411c94a86c118a6315c7bc8eef11a205d435f82fb212a19fc06a90bb20a637ec8a9863d18cd1ebe2848ec5091e39e23c0c6470a0e3a923b6c10103191da61718e5c8eb70b8c51d461b838a186a1acc5a706b11d5622993668da31b446ff462f892218ba2fac2270be91d4e9368af08e7f224446146c58d8a3f0238ec4c124911c56026836e8e0f03f451545338cee14ca379c04d14b1192619286488397174c0e546e3a5663e3a369c4f526951b468808b208d6f075466143178d8a0c5a317c485219117d676c8b068a4b13d4292449381a21fc21c1c493070517ce1778dc08b27128c25788e88a1f0cec287456f809a25c21fac3f50e0d158602689c68a1f1cec38e8d6d1c0a132c264910c894b061c6104459a1962392219c19d03363e62210c4f7260d0f8e22584bb00c10f0e25d86a2877f09a4458438d82be4b9a189c4b9071900060008c30860730fc65242cd84223292140cb35044e338210ac847127107b6189853081c31d946b440998c9e4af2026c0e101322bf4026409b8a721eba026c0e101320604026809b1df64b84333850d10aa1b047778127212a07b410a88e511de23b448d83bf11c508567e2897483db1b04777885525c2143484a81270cce06046b2853109161bcc2f881ed059a23920f6cfc5134a265c0f689b0813303841e1850301323acc02686c11cd249a4971833508421b6a04cc04d01320f0c28187450dc639a417c8215130e47544c2897b1dd2163c0938fc7175d08561e185030e8a026402686e31cd20be413d897312d246744ba4099809a35941e185030a52122c72a86c10136121428a8edb24ce17c47488ee90e8a39a4140832f0606425477a83e30012026436d864708e6158413d82148787013407083c31cd2116c4b343c39cd24d4c77483c3097e4b8c74b83350843191c4b3892311be1c544b743c3824e39a417c83c3121e27944dd43c39cd210844bb91cf1245038602683c301c210cc19584499b9a2582219c04d1cd222940268e6904d2259a1e5ce69202a25d2070c04d0d82038477783c306562542070c3c3009a39a414080e111490a0636387b681c30134734809b079647bc21989670d120a0407044339cd21a2474a82f909fe199c408843f08420b7466a44218d120be48ea8fc715090f2e0268e6901360c846b291ef0796248c4b382dd066e23d48a089b2879701343608f67069e0564995867f222a3e0c81b839887870134734826111490b3647788f111d2239c87588e2836b30041228bf2809b06d477d82cd036a013421989d30ade24dc0c088f3117204c480c88f31eea11244bc42cd836a3bec1e583c3059a013404d8321065a060444c88b7115222ac45984370bbe116428689dd0656228c98c908e87970f0c0da804d10ae) (ReplayFast.packedGroup 6 0x47c7374a3b8a1a1de451d893513a63f544e54a3b8ef616743bc8e0514fa1ac45418e4714752a0e0d188d894fb068c4794a4d8466322a059c00b0042044c059492b924613dc3e088de8a6b13dc479893713aa14d481e47c1a07a491c4b9441391be0b7c20947bf8f7e27744ba47bf9436074c0028367066a0dbc0c087bf13a624d44e291bf11e11efe0e9800506ce0cd41b781810c9a1efc4ee88d48f7f24c449b87bf125d15ee60c847089cf0334068892a89c7139c271857b0d71107e03687c083a7074c0028fe1083d28ae0028fe0883f107c5158a4d02fe248a20fc1d31822057c20f4a4d800a44240e9481b896a206a48dc4bb22351f363e686ca90370b8c80646978ca6047c72f46778d62206c723453594ce494a1acc3e722e9074e4ee897713ba074a146c5a7247d074e5158a4d000a074c25f835915220a342dc8e3522b214d454a8a7d17de3d8c0e181fe851b28ac77481d3000a28ac0268a4d153612fc38a8a9122aa05fc48d86770486158c093850d06ce0cd4329869715260a349b09185176919de1ac92db1506402c99781a7034a08cc6c68d5b01820c7400c8a93051619dc3534a9b945638d45264a95a14e1aaa548ca2b149a074c00283590b7a3eec8a886a50cee069c9a7866a949b28ac7748a4c8d2f1a5c67b8a8585462f42541d2db25a129661ba837307992936286800514990a266ad8d8d0512008a526c1270cce25d47e288de85130c641449350947f25d48f0877d11be1d6497c4a3b834623b2517d05d034e06948b54a2b9442107a511d24d24be111c4ca41d393ba074a510c00506823a9a50dc343000a3a9a0e9c1d312752776002935683a70cac0e949d9916e276445c441f830a107a0e9c0051fbe074a4ecc8b111320bac45a480fa4be474c22384af11d9200e8f087790efa38143ac8f3b0bee4be447647f185c246ca3d4c0051fe11c1e45888b5095a1c1a3c4c9cd228624c23adc8ef05c21ea2383c8b7116222cc45a91d3260234e237ec00506dd162e4a3894d1e4a253a254cbf3242e2d7220fc00524dd0ea608f8216870712bc25a89c283b30cc428681bd8cba1b720a3c1c517e634cc0e786fd1579005621e8447134500160a3801506560cfc002817583020daa002c0051cda005412d81bd028e0bbc0ba82d70c8e076415dc5071819076628681d91bfa0aea0bad2cd0009051e00a800505ae05d40a381810a59051e71f850d2266237c4b89025028e34c215dc2bb11d506ee0dd894a86c7106420d83a91b45051e254877d1c5a047c0a342f7926627247ea89d0857723b447788f311ca193c94041d991d6271c4e180af0eb5074e13388a482c72de40e88b84802b001460881d3002a0cfc195836b000a4b340de86bb05de061482b83190c7e058c97585070cd2404431c4163802a001435d832b067e0c6415b82bb0c7e0c6c103816305de252c09c8e7f0a36417473681bb0896141c17b87f0837706ec28641c7838e076461d41d3800a304400a833f06560dac00281bd05de1aec0b1818520ae39fc18c82b703a6141c97542f7a1fe0e0c17b858a83a718fc46b866920221ddc3838242837b45bc00241bb91b6253c7f38946802b001435d81630656467c975916f037a002c6cd8e6b06820cac0b18005002a467c8b781bd001e4c5410381d3037649c47ca41bb8656058c002919f22de06f489d81ba837b459c42341bb800a1aec975832b233e45bc28381bb1cd60d8c0b19315040a06f420f80f11149107e4078d25180906f681a86fd048506ee6cd88d713b1005600a81631275005600286bb065600540ac8341063206ec00581bc8377058c0dd80050656467c6b180c10dba459c12140158656058c0dd8d6321d20014736913b13ba246c00a80e900ba4b34060823f040e0bec71f81271d2206141b58a1b083e0cac9899274883f1a7c34d87888377001435d832b037605641a08d35063206f66cd86dc8377058c4018363083e06f487181bb0a72001c0d891c8883f05d4002880306c638fc0938e6d083e058c1958b53143608ec407823e9437395c86b86bb0336081c1878da31c56160c60281b10dba1b84003800b0d42136482d4803800a0cac0ba836b1d220612057c5f7138100160578e45000902be00280af03023bec1958005015e06047f98005015e0cac0c0914905ae25dc4bc892325c214344ba833d1d7902be0028163143639c417780af11b6253c450891f129a3b1c4a540af9442286c17780051ce20b5c401806d144624d449980af2031288e0988a2313a62f4c4e74a2385ae473480c4803916a22e444f8803116d288650d82ef000a39c416b889911de23c446c88f3234e0cf43e492cb2019286e00282d711be3ba428690251d8625da4facae315ba115455641c7958e071c56549eb9d9e140470349e5a6e2253a4f0ce591ec127766b180e293ab26a44e685df13a51b9629e828a8a8b06f40dd85450693004c1454005800a0d240b1894712e24d6413388b086930d2400282ef02c624ec17782670dca2292468c2ef12f10d26002816306920bec9ac88d1129a099c45b48d185ae1ea425791d30efa1d6497c894b04ce22d23d4c4f711de12b46df9084869300141a48163129e0bec9ac82671171125633886b10c9644b47f64005800a0d2424a82ef12e100161a4816305ae001417785e59276104e491897712f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c1e341a9800a1bec06bcdf71cfe4d64002908f018a4db48384095929609cc4e4406780ce0474002809512be1fec3fe8961124223748f0864d05c6488c09887790efa046473a875d0eb225948de8ee10d0a3ecc49c89550be2035c6d98959240a255a04ac11d012a0bb474084f7059e0f1c19481a1035209cc25c89c90e2e26520d4c0050df6317c1b28368812b3a0404a4153a2e207e204ac6c7023a019c1de80950942474c3bc833f22fe0a142468bf70d0e122c6c284872572001417b836718ee2bfc9ae81a91006054a0d4c44b0a0a3a7478f8b0f03524d1204ac09508410ef608e83bd09723a042e384f7059e0f1c16f8cdb21262e2c4658702878f1d6c47943bd867e019c08e80050df63a04167831386da423c08192c2859f253c48f88db23e2252a0fcd06f10c5025619f8005012a031e77283e309ba137c063846f1e6a225c2a6811323c9031e8be917108e6400418f40959d02001419f82ed257221248c4908f020603fc10081f90afe0ef4713924f0a6a16d46ad809508de1b0c8298313078e3f2426d80c7012e106430985d8812b112c8be863d122239ec16783cf1e86125c23080948a6b07e4100857f23061bf21ded2b90a0a3a741de872b1c3204d45fb866488430cfc209c2ed06d90f8e7728c6086d3001437d834797c208846184331860a1dd416540679d020474002806712c224844b291f111b9019e08e86c70a3a061427b806713b21de43bd833f1bc60cc41768c1306d20c8417b8789246e2a82198c27103a50cae0898896854719344d24279865200a20e9c94904f22282034c4f70d8e14740e9870714461dec6f1806883a725244a7894b1b7a24fa0ded171161d047608e83e30cfa0bbc08e8db50c8e12ec88d8e811fea0cfc0a284f706ce0c8421086b111e624dc4a7899b05be01cc3814145895e12ac471411d800a0d1c08e895f11da273425783290d6223d40e9411d823a0d141a384bb0cfa0bbc002814512ca17dc0de86a911861634282890f12ad06f6002811d068e05144b286b1027212ec1a282ef0cfa0b4c95c8b1b0cae06f42ef89570a3612ec0ac8586828b04740e9864723da4d640a241bd823a4d6427b86470d9605163de8d3b00cf13dc033411d868e00140e98647028a05440de88ed023a27320ecc6b1084106f627b85e1065247b40de87bd256223ca0e9c4bb1b8506f627b862c82a71b1c29a88f282a323744af922912c90516490893711b20476194806b8d622242034c32923da468c4e64067901e40f444c4005800a04744ee8970800b00144ee81bd03a6096c4bb400580ce001480f81bc800b0cac3d4800522aa176c00281d3037a096c08e84f700ce0cc43588413067e4ae40ec89ed067a3c946e78831106a23bc32189971362054c0a884af207a39343bc92530cea19cc9228145106e053c27680690bf601ac8fb89a4828b12bc27b81450e060a8c155842083b3001419f92b9065606f40e98eed223a16ec041919506e636140ec8200882728fc198c32b000a074c0de915504b6047427b806713a223cc550884110862354326903d0e060cfc3be80650eb22dd4347866f0b1a361410081ff03b306940d381b905120064517406793ba019c08e897080cf28844ee893b03b2074c0de825b00ce286c2f241d985be237a033c067023b074c002811b83021c52033c06703a606f412d89c5128e270c170811b1d02271c08e900d067a2884497411d938612d4475411b92e2019e0e981bd04b6286c19587a900ce252c2c5891f067a253a033c1d3037a096c19587a9004e13dc2cf81d911de24cc4188835134a274425782df244640f4381833d0d62373c726811d0236019c92981530cea19cc90741d9a3c21df47168759095a1fc4170864d11e63d5c34781e3029506f620980051fc206f4209897103a600149af41bd88260cc42c881d9037a049c002833110aa047c7f088de8b23104c515897512e61e74338859111be0b8c72489688b231e7433884130662074c002859101064cbc3da850d21be18dc46f82e30f7e191c55f896a8f7f141c69f47b59eb2237a2c8c413095a1e743388331000a24ec85685910d2a3ef4505479d882628ac2098e6d12f11dfe05e850511351bf6075846e88270cac2094677895e417a209c1d3000a4b7c20944598cae1b0a209c45903a61bf40c087bf082637344e289c70d62268427e892f138227dc0028971067e0cf47ea87b52472332a22cc4130f7e373422c893511e2274c4d389cb248e452a22cc4f703a61bf40c087bf1b9a104c00288730cfa116425791d30ef61dfc6f1879d0a6a1ac451d84bb0cee24c449485df0bee10ec3e684808cef12bc8e987791ada0cf49228257243914d625791d30ef235b44ea89370a6a04c492982532359116646c88f311da116433b4873925625e23e0c935150623c2209c87303a602f437e81810826271c4e088eb138a24bc35881310f82143428280e51d8226b23e0c1a31faa1d92209c87303a6104c3df89150f8224d4541c9d32452272a3e0c9dd124613dc3e08978922b236447988ed11e23f5427b89ed0ef2239c28f8f1111c521ce6e687be8def1bdc43944138f7e3734541850503a61bf405e8181000a104c19f891511863d441214a91870a1c72209c971082624ea541c1d30dfa06043df8dcd0a1a28ec698894711d62714497865305be) (ReplayFast.packedGroup 6 0x25642148e0312a90cc6698877912ca0394198892101ba39fc4a8433193e211ec2f880cb1a8e45944aa843512ad0b4e07287fd0ff610bc21d844105a625644ab8955124214241ec84c11f46496c3b792bf0be2256c1c4838713e218244b242a184f214744a980e505420b44198838d12410cc64b2920912c61aec07281591fa62374174835d0642254473f834b01ba03fc18d83eb1fa23722150c9530d8e0ccc79289650542450449042d381ca10bc21d844112b2255c721895484f30b4c13c895285db4d24576920112b60464236896284f3254413c892105da0c4e25788dc85db149c170d3330ef109e6072827908ee149c3bc875d1c0a39fc06580dd1b8e256213cc0e511ba12bc29387791c0a39fc428905881cb2544176895d002a03947c5892081cb09e44aa88a305da257400a8953249a1de407291430626259213cc27912c2039445184c106d2254c1708779066224848a1896512a20c4e8e18312866309e44b084c105da0da407283a30662145c0c689510272297424f436985da0d9e139895c866309e44b0867d12a10b8613c896105da257407288a324d634c4170895712b6111c1c28d7112bd09e6176827912a21d5c176895d1fa624844a8801512a6478c46e42ed85da0da44b08ee9078a275c1b389650ce208bc04f804d0662254c1bd8c0305ae0dba1b4c2ed1df63ba41e2436785da254c22480e51aca257c176809f1dd208bc1e289d7068b3dcc198d01b12ad0c4e3e7895e85db09a445142eb8d621e9a170cf3724be493493d926b12b6258c4aa896124b6255a150c7fb0541039607282d392ca0b46734895081cb256445180e511b90b3e91082a39a6e059a072c0d10bfa0b3c4ae80e512420a8c21682d2854703442fe82cf12ba039449082a305a21034169c9d702fe30e2168c0d10bfa0b3c4ae80e512420a8c23e8f0d12a20ce454342cf886212bc2058ede85471324358809f10962572072c5fd0de204c44ae80e50d62027a150cd7512a109e64ae818d04e700544a8422f9dd2256a115c4b70f25054e0a98184841f4c741078225194908a619289ca842f20ec41991410fe5071e0cd8ffc83770a8460941a9846a3f720d0c2d305fe0b420c2cd0d0c4618a468c41538c4218ac68841519492298a08ec98b067a249203bc077045608a4581407795f208bc5ee4027841e2bac22a8b1e802b3a0400a82ed00ed0056013833f002a0cb400290991a7e086c8284027800a054408e9359002a096c013415180ee0bbc08e8015065a0cfc28e81512146040c84d812703760a5415b81c682a330845f081a1256d01de7f08014804f05444904015823a01dc00a935902a6407c0134153823a00549ac87c080ef00540028963030a06a44a6821700ee06ac71b804102a62c7431880290eea088c54b4217802a06a44a68185000a258c8a78365161a428c0fcc097209506a60c28015000a258c19f836703f2426471b8d870c621a94198894d03523ae20fcc33f002a04740028963062625320d4c2df05c224720a9c36502a5061600a800512c6253413989ca823b0cfc08e832d233e3f3c196800517c603147f090a305ae228c46e893912ae01b427a843d22ba085a08ec015116e0054002826112c5031e9778998802b031c00280150a1a23746e89042818f3a0400a850d1a621dec2ce8de314fa194c19491a2802b04747408015018d054e55e81e3185d035e0f18ab4818f00144b0896505d6237204ac7290189005600a811d0d8e025406b8153002a0bb4002833f023a1b1c063840103d218e20a9c0051dca39fc6fb833f0df606ac0d68e37000e14e40df840106ca18c4799815281af035c13c4145813a3f442ea84ee81af02546fb8e7f02b24d6419f800506ca035c847917f061206a204ac33f002a3a0408e84f70d8e001428e809505da0d1477282cf030a3bb40a291d30ef21dec7028de303f2054c1b48df3165e0a8c55089d085471ac427b83292472468c2f382a283f33b943638321018e45fc142917103f214141de85e7125226a48d389a4877b48c4366864d13a10d1619f809505da4ae400a811d0d8e001428e82cf030a46241a243919dca0fec31c85af1f99054e18a9051050a054a1b4cee50a0a0fec1fb915b008213a42bd4345a11e483407f863916be18d493885af0b12356c1a28e270b360da42468bf70cca45ea1b4c46f08d6199426f8287063d0d1605d8e9d1b1a0a1418f42f78896141405d91d8859f0cfc20980959d02047404a82cf06ca09e2167c2cf078e12bc8e9877d0eb2001417b86fb00ee12e455e807311964be44cd42f7a29e0b3a0ecc2271609025619f8e81023a001404a836706da0b3c1e382df03b21bec6c3917f060a3ae20ecd2c318b2040c10f8b34812b3a0408e809483a70c1422e40958a3a061416783c705be304a034c4ad0c9a0762033d0a31a562c3200ac067000a00544af935904da228a00ace8104f21b1c033851d26b204744ec813900d20bb41a28e7f02b2001404a848b22fe2bfc142830903522c3c0de8ee503f2141400a41a9818a1edc7a040958d8e019c28e9359023a276428d800501ae0f8c26e85051216005600a87e880d3019c3d080671bee39fc9ac811d000a06a41b281d3097201a4326809483a71bec58690a3013a03147d28f4f072106a636380670a3a4d6408e89d9035212e40e9808d012a)) (q (ReplayFast.packedGroup 6 0x208a0ccc685033206741a8813905a908e60cb819d001a007c091804d0529085643c886c83f7066c0cb823905a5050e11d8b0d013d0496092832d0286049410a835f032e06640fd8e8510b107ee19f82148287085419f8197024a08541af819903f6001404f82730b72050a10ac005013e065c0cc821504c209d43c7827390ce15442a0866504e6219213ac005013e097442c426184c20492139c19b032e19346224261809a00544114215800a027c2a8819b032e007c0068541033a30f40a192b905de1994622829f024629a20a1c19b032e219c4b985e106050496002809f0336065c58640c58a72419205fc73b0e8235b469d92c502d1021e00780d907aa008c15a8ef280f7003c0cd84c2804332341098ce0803b06ac0208312803700544b9401787ca029c2f380c51671003e007807b04e9003e10a801700420d04774800f04b60e340078ba50fe9003e00d80870042003c00e91010182005c774853f017e027c0d9885d065a062485840bf810e0cbc010401b810e008400b801b0a2e0ddc1858798810f00742a580870412005c15d8020810f003c00e80212202030418940218042021c57a4021810e01ec01090b8810f20fc092808716be032c20b85f106ea006c1bb8903174a0d0442187f51e760cec3e48725243a1fb2043c53f017e0d04043854f105e20fc409864d0bbe199469041258042202205fc0170a0a006c1b986148043001400b808706e6003c01080bf213a141443440bf800a003c29f81b305c901ee7748017802e153c043853f024a198c2a38273106e01ec2df90af1a3901ee00b8087017e343c1304017817e3abc40982ed003602fc20b85f11d5e35940a18087001e008400e8017106e2034409884300f60d1679d8dd51ad10bb600d80bf16be0f941b987b9144a2d1205fc2751012049441f80bf069a0d1441382ed095a006c8e9877910c238141ac91c311090bb6176841686b30ce478342ed817e006c3038125010e17c41a6882705da153c29f866306e609cc4218d0b1b3e0ce41ac434d868a209c0438125112622041a68ec9111d0d364138087110e128c1a28881024a224c00d837723a61de4702834d1f4621dc51c8566869b021c00d85f10c0e2254358928e868b0d0400d834506ea40a44138275024a202441f884f10850d162a58547082e1fbc3074341810e20da176c12509e613dc4444273824a021c51c4143907e04961768273068a003c010801d002e210c03d87f5104e0494404814313e10bb613983732202053457a82ed168a204a139c273000a00742a5832d0d760d02139c2732606209a139c345001e008400e8017108601ec0438837095a2024698877d0eb209ca1a2ce6d1012314c05f434184120d048a342ed81fe2d7a172c005211e027a043c2e5010e152c2a384171b9a183a172c087042b202405fc26b105d021e0438c53082e2d7c5d285f1019602fc42b8e9110121fb43fa8843107e0cec3588214817f02fc4048275904e049600a8804817f1fb405f8827010e2e9413a87f4817f314c4214087810e209c3ea81251fd638d4406881308724c82043c7ed017e12bc04382e505da1f7413a91d30fae1dec2ce87db163612ec26a42ed817e09a440442e59086049499d801a810f006c1b980871f0220fa043c08708a64c2a043c51d024a3fac3f68087115e047c17640879026003c00b8021003a01ec3f6800f002e04947f5808706e60b94037837b15b90b960928feb101909d619d922714ce1f2437681438be2105a092c7ed0faa049408c882f21f202fc3ea880906e6114c25d92c9264e11bc985834d1026191c3bd85df1bc646ea092c0bf00360dcc00780210a8e14fc00b8345010a202441787f905ca01b40a18e2d0efa0d3496487b9024a20342e18274869b209c98884af088e0ae21a2c00f002e0d1404384c10b7a29621a2c0bf068a06344268182868b006c1b9800f0042007400b8345259212fc3c987b9024a01ec4098b8310190d16417837306ea209c9888ffb0efa38b44028345210e20321a2c00f004201bc71e8aa5025e427c09240bf8a96001400e8209001e02fc002809f001e14fc0d98b0e8663455c5ec4313963a08fe11f809e84c321bc002809f04c2098c3f242ed8fc222bc3f18f0b0fbd090612082d39232027a168c50f06764692150c50f06760d7213cd28d17c109ce3388e62842b296c90e40e5864a331a04fc95101ca254c04f83390ead03960728215124205ec7e94215842a2542117c18103d9085610a8e8112c9085619e809f84f20d9c04f82a11df5027e150821512be2584139895d013e275c1a2822e84e709cc13c42a184f203940c08366842b09e41b380e504b6258c02692e10302215c80d895b13ae25841b7836b12ae192c16b8731042909e613c895d013e254c16889650d623ba446e92fb12b509e6150896104f2254c169896306622594176895906261ac453291d285db0cc44b2895304f20a844b080e512a22374176910f12410bb616989630626474c3c287430efa38b4176433192a609e4150896105a60ccc07287fd0ff61b0419889592672257c21d844112ae25541ec8fa31a9a1dbc799838906360d344a8433185a6258c3fe87fb085210bc4aa895f098216dc87e8f9d1c1e0b5c4ad83251c150b4e3fd82d312be0cc493b8d5507d50cc63fe87fb05a6257c71c895b0662) (ReplayFast.packedGroup 6 0x51204fca4d013d071e0e3809e8723082c1c8459f8b3e027a1f1c20b07c5019e105806685130a2404f459b8b36027a3c7d039013d1e26423809e800b001404f43f584160fd2008c20b00211dd610587748437082c10d4095841602523bfc20b13e51c6e105871a8eb7082c84b475784163d3a3a0c20b2631154e2a9809e8e63477404f406380c6027a395cf2f013d1ca6836809e8e2f354c04f4715a62e027a383d315013d1c0e10587b28257082c09546fd8416493a37dc81f013d1bde10592a48de3082c95346cd841648ba365c20b24751b16105915a8d7f082c754415d8416057235ec20b21c11ae61058f768d27082c8d0468b841638da340d31b013d19ee10590988cc7082c7e64643981a027a31bc20b24fd125e24b809e8c5b082c7e8460996b2027a1c7c20b071d11ce10584728bf7082c48244318862027a2fac20b21dd17961058a568bc7082c79945e1841635ca2edc20b2095176610586928bab082c6ba45c38416389a2e0c20b1b5d162610585888a9b082c6bb44e38416360a199c20b0a9906960d2809e8367082c0d94237846e027a197c32f013d08ce119809e846b08d404f42318462027a103c207013d06b610581ac835f082c0d741ab841606aa121c243013d08f611e809e834f069c04f427184160cca05ac0b5013d02e605c809e840b081404f422ba59a027a114c22b138222cc4768271105220b44e684e3139608a494f87d289c712fc02685031d661d146a08931132a268c1f787ab137109c600b8984845722cc00b89c1045605f44e488ed146a2612115c9c1002e272403e822a817b02f404f422ba53e24c200bc9c10236273413884e311da05fc4e586b11166001404f804d0652310400b89b90456268a271c11b139a09c449889cb0d6222cc002809f009a0ca400b89a311da04c462089b909c638d44e444e391da12d497c867105c636b43d693731f8509c608d88b304e232444b94271800a027c138894888df001404f846f09c516fe213912108fa3c32038c0711181138e28682d385a6088c1128b41169211545794027962a009c3cb82111736115464740278446009a1f5cd77212e0faa169c797044e2edc673845519e108ee10d801c83f30b4c002809f03f208ea169c005013e07e42718a7f054e0b4a2dacf632141138e002809f03f2138a2d6c5d304b50b4e1698c5883f30834172800503f1138e5878e2714d1003e00784e285ef003c17b41c7801e071a2cfc00f0efd0a2600782888b37003c36240df801e037a2c8c00f13c1162e00786be8b0f003c2e04059801e01620bcc00f02f115ee00786bc8aa7003c9a84063801e018a2a8c00f1e3d153e00793468a97003c7074547801e40ca2a0c00f1d3914fe0078f948a6b003c87341cb801e072a27dc00f200913b6007868089ab003c33d44c3801e2312251c00f1459125e0078d5e892b003c73b447b801e16b223bc00f24c111ae0078e4088c3003c8a24449801e13b2219c00f0c6d10c60079128885b003c5384421801e36321eac00f07a9107e0078fb4882f003c35c440d801e356a19fc00f0f3d09760078d5c84b7003c2a94023801e008a0bac00f0a0a112c74c411b82364b8412d9095009a0cfc0ba425b8236234442b92e102360ec416b850d0302013412e840d04b6457c4f2440da5c2046c1d8825d05ae252c2868181000a027c4a4814d081a2532209c9971d7a2662206c4fb0bc2125217dc3b1067e0bea12ec00504ba027a205c4fb236d0fae7b8912281630fac0588c5a87d708741128c64879f00147ee43c7801e2cda1e2cc5d044a31aa104c241048608221dec3290646262216cc8f905b2241a1c4c3890fb224021c4cb7d16fe0a3c5bb4387838a1bda1bbc8fb195e27a21bac201037d0dce0c48c13031220421b4ca8114da0a3c53d4367a08e0bfc779422d800a027c03bc07704590bb610982ed052217d2176c22716310836002820d009a027c19682ec83b300140ec809e84733ae411c829106990d061a0836719560a7c66f436786820aac1488cbc84732ca41088c86841b30c4106804d000a0d9411c8ce106ce2f3c349871b2476348429e8d1b0d4a0a4c3458cbf1a5200544e14367800a027c15582911a4232fc8ad8305059a2d2a11cc32d000a01344f98239013d0d660028227013d0d3687a8b9c86832f345d1829317610c0e584821f165108360268005013e0cb410682ed93e608e600a82ec841b001404f8c6d211e083465283051c1208e465642ed92e6178c2f08a0485a7001404f908f1c4e407418282bba3f60a9c5344295987a44148fd423b86ca2ff211cc29b2395085e5848b95052221d20adc36510f504965888c49230e2ccc14e8b0a8247003c00692dc817f0b5c6da400d824a201c0ad800d017e0ce442040bf8472048c7c48321032e067410b847704761ac46f480bf1be108ee0068840842f13dc1908197033a148c3c2874325120d72006c00d08661fca006c337033a065c11c81231f120c8410b800d1081085e2878deb06ba02fe32382d7171900360af81231f120c84006823b0472065c0ce82172676205480e80d305ae02fc1ae42759a6238bc9a44273895a0cec649423b84d620aa091c00d1075007e5f08c0b053a30d2006c23b047214740928197003e00340ce812304c3061c13c423b833606740ac86bb063e0d2c40042398472))) (q (q (ReplayFast.packedGroup 6 0x1340c3830b25fd16b62bc85ac8a8f07c49874149952205249608546847f10c411f46218dce24d449b861b8672206a308c2dd05b623ba1bbc61b06ed156e185815c82571b6c2348507025501a60028a130642261c034898a88eb35b43bc87230ec245b423a8ef887fb32d4666431f8ab60c7c03f826b12610c7e002855b130a0c7c1fe85fb985e30c43128c2880d7013419088e11306262c03589888b9f0134190807f125e236449b806b1269164e03f89228ac30c1413c455b863e18e21c4c20500450c7e1fe8389009a001418282ff063d151600681271e6a3d8c182811308ca1ca4011440d9022304a1c4c5450b72169c34e85b307fa00341c481270cae1194216840d038e1ca4932855b0036297c6188d5716b5156e28c8d571f2d0e2634f83fd071208c40f4855b2686304a2adcb79048a2dea2a6c54d1f8e2e222a6c04d00fe24bc46c8dfd125915162d9832f24a1150600d85098a12188c3148d1e8a13344c30f8d1489f713ec30f8627178e32e41488cd889f7335c27d8291178a18845e544fb996e188465d431f863e1292263c04d0319111617a85b905f10fa60f582c0876f0edc2ad83e888670ce44bc442b86961b8a1fec04d000a061a08ac115060e0bfc0b943f9856e15121e3c2ff14810b0e1618f93170d0d8e1a58a40863f091c6004317923e01fc49e429d94f229ac14e8a8c85ab29ec536829d151d0ae6026818684f7103418f42158d0a0b52105c215189e082c66042779d6a2f8210ccc631a2e0acc5e1420b85662e9a0b2c07f1305052632b8e1c815f1cec39e8d6d1c0a378c6fa816480ff02bc03f80bf84be0cba03fc07f017e052447440bf80fe34c413a877b11e2237c2ce82eb1cd229f203fc04d12e2057c02683211cd201fc2b088eb136e0b6c7c68a28815f0cdc10580af017e086402680bf11d5086610c804d138639a48984219801a01347448e69138a0c8416d835d0e7a378c99e84d7099601343678821104a19244e3420b817e15ba057c0bf009a25c402680bf11d639a40268321138e02bc1ee40bf817e052619b820a817f052405f832105a223bc478800d065e3a242fd40bfa39e23bc46f8e6911be19f419080bf11e5082e19084af02620b6c7fc41af865e27120bdc39f1df105c62b681578cc60c4a09bc637232503b613d896680eb028c03a819702ae1b040768271017a08c40ac834f0e2e39940b880d907f601240118285026e29020b8ce7f1e2634d424d828b1d8a495a076c0a301da142403a817b0b9e18443418f6682bb0c5c0ae415782ae028c0bd834f02e105ee99280a282e3028c03a8d6102e203fc189417181b2065c1ea90470c65055e99480a281db0f643b780a30a121ad43d781570d51028e03a801b014617c490885f8814701d400d80a301da09ac4c540ed82f601d400d931f014605c4076820b130606bc309897f085e34520d7d31f1306006c06e916507b20d8c71081af12f602f422082710431082e0bd80750146065c105801b1cfa1de427b851f2436238c8e9908504ee164c2cf88ee81db03b4105d31f270a006a076c505003603b4470898104161dec2ce81a2841713c426d851f0cee25ec2178e2112fd03b62c98da101d905ee0b88075014605ec4c441af9d82184a0b8d31f02e201d40bdc26b003505c6051898302e21abc1158b5507f61b1423441718a12028c03a819704562d54105817b0cc614e429d856d0c2a18340b8417b8036386c4bf817b085e261c8628445024e2f0a0bdc4ad1316006c1fe897f1e7210bc3e387c90ec234ec79b82b91302131c219840712f5028e05180750c2605ec00d85f91865028e0bd807501ba0f64762876f06c6055405183f909364b620c2c185135a10ac4c94185888210bc4c74171803604260a98627030901d60d78075017a041c05b80750df502de0fa863880eb06bc0cb84fb02f60554084810b0a8206bc0cb83c702e2153403a40a3816e055c051454180a6150227dc1af1cfe097c4b343c7821202dc0aa8f2a835f06bc28284fb01b214241e3873101fe0fec189854d1afe178c8d5473181b206bc28484fb078e18d42f18330878f065c1388b5502f640fc1e344fb835e14143408d7f241a1bea0d7c4fb035e1bee39986808d6f1bec39841af89f61adc005923d035d1ade06a80d9032e1ada27dc0d501b2065c27d86b7804618ce02483c689f7065c27d86330b4615b435b83db04b613ac27481f501aa036400581b30e6205bc3c044fba4e2173c1c881a701ba065c30b863909f649f40b787308f030a241188a308d6f1e3c5aa83f68b9f035406c85d10b9e1aa628d8fd707f3065c011854100920fe228bc55b07761ada1f5cb2d15ee0a7c5a743ad9bb641a2114d01f05e905d628290c107b21dbc8618517081a05d417b91f8817f37ac287833b0c8e02fc1ae401b8222006c00b4111801e2612059c671095a3ea2007c9cd06721e6411489cd001e272442789cb05ba12b43388a0b241239cc348835d13721aec3c0400f8aba25cc3cc8229139a20ac33e82f1001e272c6f482eb0c8e36d44dc400f85e219f41f588ed0f3a112c28384bb08da431432e905302323cd46d286a9216602cc09a811116e23b5c00789310f6e146c1d6479d91da26e40938275023e24c41a58baa8f3303bc01843eb85b623b2105c20b07d508ee105823a803b082c00e41458416) (ReplayFast.packedGroup 6 0x49c3338a111f8e2f42061c0590a02216c1ec80051a82122437840798c5a1bc4244853080b318e40268059000a18b497e8ee90de212241d583a31726377c20d85e1001231340de847308dd01860d085e7115501660268059037a018489d878880c30184176841880c31224205405d887225ea02cc05b0186016431685f50de20eac5c9805c80b3016493e80c300b6017607c88a680b321ac6b2804d03360274071805d1e7a01842d185b903e6166c02c84b70cce1dc40c188be80b3113c071805d227615b4026851500b213b432083531cd6060c2954061a276420a02dc06104fa0274140807901c6017479e874d2276016c026878926f209a45a288aa85db136c42d428180b60f6499a40798c7201e4774819b0502377c02d827d1aca18d42f88b451352269c472835b12510a0602686f30b0e18d210ec42108c1044610e8990811f0134851407980c2036c02d809d04fa0d540cd8d230e9a01e40808f8680f3348c25e8d65009a44e43dc856b08f6168403c8049048501e61448c3706a5016e030827d11fa016c25e83a30f72010c76790770f4a03fc6b7405b80c209f447e835500f214041ec83f70086023c387818300c209f41ec805b0a020fdc1aa8d6f17be07f41cc408f81fe02f42f1910a80f3018413e8d6501c20274065804d1b3a03fc77d814d1ade0e5c1aa834d00f2018c50e807d139d01e61aa834d00c604c403e8169139e26944cb89bb0e3e12cc1bd859d184a3054364845680c70bb449b406184be0a0413e8d6501c20184031840113a5018e6b2827d01c2018403183a3073e0a042888079090619c477481110be216543e187c50f921674392808f126a24a44968d69124d023e7748413011d120e6b2827d01c2018414089cf00f2269427e8933106a20c447780af8d620c9432480af2401104e09884b509063aaa03cc27d00c612241aa850107b21e4c3c7818280c304442f8806307463ba471a84cf050209f46b28515203e018449b88f300f2274a030c49b09121264247806123e61ac437687c90e4a099446d8941128a247c49f837b243a093c63f440b830614c2200c937239e27421eec1a50485018e20c84db00c614a21adc32507b90d3647b88d885db18844994063896e12f4250848d0916106426d8e8f083a18141f08d4b050209f46b2804d1cce13ac274835503060384176861100c5038619b8339126d018e19a8062811f23cc46c88f111de238c47488e525e20382031c35506a6133c77b806316de333c12790f318fd018e83588cd143a018c13289e51289018e098830f0be2066c81b80630396045c3238119011e374c26b89bf1cb626ea176c35519ca2dac1ad824f199a31f44f382fc85033a8c08884890dee413a13ec27d028b3a8c0a684850912051420c84e90de50516281851502d60514827427d84fa3ba43b18d6504d2226445c9331115d09f61408e8f09b63ba471a87631aca274c45b88f1137a269c19c827d1a8a2fe44cc427d9c6a269c77d88f10ec622dc774816f05da2664466806f087209f2176cee91c6a16dc1d18ff7227240dc441428185021d8c163c26911690a061408d650ec609a444c861b11710a063b18269116d08e69b789a8843b104c4cd41e983d208841128ac083d32b1410e8ad2837b0134851806725fa010c75841a1916e22d445c840b115d044620e841b09123f92007c5d90222003c0d08a932486152414082d708e6002436281bc8343003c0258b550bb243ec138820d0096176425d811105020b5c239803b00121b1433d85b903fe446c27181a1047103e607c8ae715bd068616b81e90bc218c427d8972801f044414082d70d8a1764163800f0c5a08e2007c2c709c21394196804b0caa197436c81110d8a19ec2ec8571032e138c18281a11cd20d340f481b904b63f1c43f86390212003a163c04b0db21b5c088828105ae1b1433d85d9058e138c18381a10cfa3bd40f486aa858f0b5c11c82c7061613bc53b829114a90b1e53a829114a5012e08882810d8a11cc2ec804b22e245f416342cd85c6237a163c2d7001206f63a682388097044414082d70d8a176402582390c660cb43a9404b8db21b5c088828105ae11cc33d804d0bb215c40cb863f09c60c1c17f88d708961ae40258487091a100477a868703d2096c2a883df0c721cfc689411185021b1433d8571032e0b3417681bd0c7e138c17f82c703d206e412d865704e219dc36c88d71ec2112c08886b88cef195c2b882810d8a0b34176863f032e06f433d84e30372096c0f482c705fe0b5c13886d91da21aac2428111890e21fc31881090221195e16685710502176436282ed09c62d5433d804d065a00548b8925921f6246c3bf463388e6002418282d7060245fc3a686b9202d188e318854d92e639a400d41bd85020b5c362857105da138c17f8401034206f435c88d6834317642b8847305fe0a0416b84e3080219ec01d81ff16aa191c34c85b9034204e42a6925921f60834138454d865a1ae415c854c859b0c1414086c50bb2089c596829115ed0a0631982710d8a19ec311828103ca1b5c36c82cd060a0b3418086571a02093464246578cae05741138a45049a292a32bc227148d0b3631b8227059918de5928213169518ce14083650d8a1896582822718610a06362828081f32b9c07c46238c460c2c3628eb906ca4bfa311c6c502b2)) (q (ReplayFast.packedGroup 6 0x7be4c2897d084a25fa0f4c33d0471072e31c81db0c6904be22a899e817722dc1cc88b8816313cc1d440a7997e0a7c5e7407199122e7c14f8ca6809f0eec3c687910e921c145d480a7009d018676781a1000a013405d803703d23ba41d885c700e2424c05840199b961a1433f8005009a1b041a19161025e174c3a680610032217a097c04d06861b046e586850cfe40b2091cdcd25a63ba411783cf097e14a426e8f970c16048c26d876f09e2136477d81ef1a823a443238679009a146473481c305920b5c34f82f51e2236c42028a930bae09f46f98107082a127c09781ca880b090c0a1872f03f90b2673483cf097e14a426e8f970c16048c26c8efb03de35047488679009a3e8492c827d080a090c04b872d01fe0b246a78d8e880b048c1e784bf0a5213747cb86790d5613c426c81ef1a82191c28c8f911be649f40838415093e04bc07681cb92e6072c7ae937e879f1b040f78e9102463e5c92b80c50cd50b663b0840e83972d1447241238f06349c006804d024607cc2d385b30af6072c2e981428397003469381230b66130c3c181f3009a10b4712830f0285048e0e58d2703de19e425f86c11f2e36246e68e690a7614f409141cb8cf2349c2d885a5001a11dc261857b039616f40268143079e0c4a114c077064a22ea0f7cdcd082e101480a8229009a22647748183024e07bc45742299cd212fc6b2804d1dd2049c114901f1cd2405417a82d91f3a2e842ab8645210508a625f8e971e8a17fc301819d04523e8220bc417097e39a4006823f12ed105e6e68e69064a259a202d0151b9a03bc96743cf998a441c693439986aa0f3c44f833b239e22d445282eb1bd222bc3238e8b07310f3e45283550f7500561e788a5002a01340c68df7113e01fc45343cf809a22c2120d27d079900ae07b8263005507b621d844711550776182801e830306044c684431155060621e84351151030e27e89c4810b0adc876407783ba233c45e405780ae0212030cd430dea17842488b6c80b30134281887c804f030c026836f0186009c0f6811a804f009c0618d6f034201341b5833500c207b402c406180ee394202cc0050d12018445b4027818638ec0d0800501de4bf403b80c31ade01340c08059004d06060618f8701de35bc1d8808d0342001416b80e90302090427380ef01d22a8a120c0ef25fa01b42cb92f715c90606077840480ef030c6b784170d120014026814d19ba050c1e7807681870684002804d03024bf40618241082e428a120c1810342001497e80c3009a428c0028355009a09044c08f91076210e634982d284831d040024027848200141aa89811f220ec43498026882f001433d87410761030e0c081a1000a4bf4026817f0626030c31a92710ba6455430b440b835606b400586e482ef3fbc2db84c11bce00f40bb86d10739100688f8f6687ef0cf41fb415782ae2c321fbd1430ef2421426584c90e250fbe323872a872f025c3a6433787ae108c19b80d308ea05a4840847f24550e5619d8ffe86b7474c8eb84791e3504b61c28e1d025a0e2c32c83db04b502be77480ae869b10a47569074823b39fc3b68df681c3038408e402b8056145a176c75b00090b3e2a386bc833306642ea42b5833616b2151c04d1c2d08be117811a84bf2c3c11e42518e9a00120cec19d0c7e096a11fc6b51b723cfc37f84a2841313fc4964111a0ba154a068c5f90035033e1348062815f02bc06880cf0d6226ac97d88e681a301340d08063019e0d540778f8703060ce47d3816f069622344b540cf9f0e3a7c03181a1134e02bc4d98427019e034419c8cfc81a305bc0688b72819f26cc07780cf126902be7c3806301de0d540c1874509b6351402d84df09ba3e1c026816f0635018e05780631d2222dc3588ee9115e4bec44c40af80c602bc7488ee9137a0d54268893511e206844d3811100b612fc29486e7009a414413e8353056a34b41f78998815f018c2688ee90d6202bc46c92fb125902be1aa8063097e134429484db02221dbc02d86e7009a02bc3f5825f20a209f41a98285047d02be03184d11dd212fc29484f10dce0384128881d103202ba088c6e709a2038474884bf0342044470182090d6208e44b6911b04ca250a11cc0d30bfa0b3a104c9a711e226cc4cc80d3054504462688e911dd2236449693311269018e37381a1009a0bb41a68ee906b6018c297817d0ec6137c298848d20c638340b9833504120fdc7d788cd0d621b9c11c8111258e0dec4d542099f220e5c1ca853b04110fde0be8c26847308e44cf406380c623621adcee903423a8446c8929126624b4338900e869b068445588b50ce21332176c2ed1efe19c419d86e703423ba447288e90c223a0c77b8e9f11c50bb619d81a1134a20c441a8ee911de26ec27c82ed132e3a7c05789ce85db23bc77489bb03420fbc4d242a3a69a4872140c4170dc1090e851824284fb137454c40d181a226ca0d0cd41034212dc4f541bd867a17f415186ee834306846a0848b0a024c347b3885a8343140476a8a13009a14043a28ee904be05163408d7f0c11038e734893a80f32b5457186c915c10176061814500f23ba402d80e31c6a049c0d08fc707462f0c453805d12f90686061814501c63bec74784db09b212fc28a819b083205b424f84d50b5618e2071c0c300f23ba402d80e280f300140bf807881c7) (ReplayFast.packedGroup 6 0x110480f89b880d701347e388eb11d223cc17588f100d6236c7e3826b203e006a035c26f065d019e1328944808b01340c38045024e0d045c44045808a0c5c026818700ce09c40568be100da2e2415985cf00d502b661887331b0e08c46138b051802064c13f80ac808b01340c3808f008a11b45c48271063e08c461a82ab053e304c60581e5078d023e0268187011e11b41d48276811f01340c38be1038a12ec22983c5184e4314138831f031e30c400f83ed1b322c12022c04d030e225c02281131816023c239831e811f30d41498c1305e207945f9824d23e901b6026818700ce09c452f83170976112c036854506a20b040a3406d809a061c154801e80cf12ec32e8507218a4154399801e80c326049b28061024e2ee44708067172a07cc399910724fa24f45e089f515ee2f3c039806d06fd019e0268983033e082c03385b90b7a26144bd84410431019e49e82f5056e2e62030c3211302194c36e8988803325044a1894d13de253a00bc0cf094d00464e980cf131100261218143012e176a003c04d0032046c00380171f0a002400292fd0459002600380170a5a12fc6b78011000a013438d81ad00120ec40b88a94802f001c6b7804d06de0bec1b540079dd20044002804d024e001c0ab8009802200140d68061002e004400281b3001221c41284061802200143318b550a1a01341698004802f140c1d88011001a013436e8017045e12fc1464017809a140c1404007800e006408d8005009a019c121814300124bf42808b8f10e21d32003c12702fe006408d8005009a019c12183730dba001c01b804325fa140475890d31d1e234c03082af008d0046002808f0e82049c00c851d0652005c176804d011e15c436e856d000a2d543a0853b0a72046c28683db25fa3ac4767860d002203ca1edc005011e1d04286804d0ae22d5416940f39ad6234c4fa87550ca6193c079432985da013404785710dba00145aa87410032046c0d080270a1a4bf498281270f2e0ca44e742ed809a023c2b8800516aa1d0429e853b001a14d417684390a19023e29d8005009a023c1cb8b0c811f023c00243cf99c60ac45da4203832218e2054c0a904050f16233846320aa007a1e1cb3f1a0233ec0568c96876734243138d06815b00bc048820307da02b20c9cc27032630c21d4c271063d0e060938e1d0b690dce8c8822107890dc6138823082cb01340b2892e82f315bc190896712ee13dc46f843323fd02d607f80b5017205e21b0c1a503f90d6625784ad11dd0aee02682bb00fe24bc49989371e2a24b215dc2bb130d0d067e3807f11b2047c49642e58c263452096c4b9025a0e142d0907e82a3290c182815084c7142431a801a83af0cbc01ac03508ba0aa41814035809a00141a083030c8e15a439b86670c7a1cd43328359006a38c41b98e31000a173c1728262806b114c002803517ea07143a98c5919c2333c0c783e719a900d600283af0b76312c0eb803486b30d048be8ca90036183c284403598b200d4667434186061b041958005009a0d0431e8f6706a3061c206434186061b0422e832b82260bfc88f86f4860745ec2b4901d0e6a1b64321421586a20852172c04d071a249215dc04d13020aec4c5413382664102171c611130e0b8c47042bb9e2a260a034c04d130601a44c44263809a285403489ce844f0d04113826310a5085609c821485530c146cc825e852b164c4b342919e6a1d32111c26b139506ae05c83dc8253011479683c302510656847802b0c6e2d2c0ca8225169a2cf42f1830115d2094c59f402b844e088c1088cf3194a003c690802b008a0c14053402b844e088c6798b551a12003c6908211194a06cc0d5856d060a346c65f829319c2151c0f28ae1005632120cad08f0c6e2d2c30f85cb044a2cf40078b55169e2d0c2af8371052a071414881b30ada0c145a38b2d0aea0654149863b166a148429b81f10c9e1d1c1c08a9c8523011414842958d260a4618283ea8473018c45c421f847209c210bc21f042d08e6148803306ca407414a803305220d94172830d041a3c3c09383690a0a08e210fc21f04422cc41478302852300cc1388365060a29fc12f8d990575054e019827106ca074c13883650066311453f82a923f500ce007827106ca0cac14881530066089c182834082a709c4195829102a60d9400786cb0d4a0eec1ac8d2082a70cac1488b5504e208347b88361001e14141d983ff08e2122c1ec83db0e361b2c37a85390c1a006c1ac8152865709c41b0820d16aa003c006875b0cc614e429d853d0ada14d419583a9077614141d9861509163d84306810887771434329864f139d0ece28283e28753006c51b8dcb0a0a122c1f1432b8cc609c4007856d068616241958d20868745846b5801a8657003c1098ca6852318dc1388365001e0c145a78b3505262cb2131c26316560a44599426385560a7c59341d58682079413181d51906093467f4263977609345cb41d5853e31d41268cb2809f07cc34540338422089c6518033173a2d5464c85650d26013c75c82930656321a027cb551932151c0278acc80672d5464c856505560a7c6458c870a8e2b34027868b0816327c15b803318e21d1c2bb81d52611013e0e281f303ca327c63883bb0aee013c1318598867b2a2c1108a6c8593458430e801a84fb1aec11cc301060a156a117c3b30cd1)))) (q (q (q (ReplayFast.packedGroup 6 0xd417f8b3f001e2c9417a82b704b100fe007825e8073003c01f402f801e00bc01c803505fa00fe0028547161d00e6017803f05f2013c0258d97021e049c01c81550f2a03f446382bf1b223a4a027c103098d012e017803f05fa07ac00788fd057212a201fc00f000a0d942a38bfc805f003c017803f000a0bcc9878b0f0702170a01fc02f17f600e401f804b1b2e3d8c0938023021e12ec33c86a3093e0f24089404b805a00bc01a82f50cfa1b548938b1324fa10240098128806b003c0f8825e805f175c01782f3024e008c033834f011d00be2eb8039001e003401a800506be0bbc58790030b8600bc93281270b6a1c74561827a806b1a8434d85d717f600e400782f5007e0fa401a80570572040c5878545042a008a01acbfb0d4200b434d85d7007200d458280fd1b2e049c0aa806c807f1464011403594be015a019c2b7202500be2338126805b00b4052800f161e00b4052800f047900b6052803b24fa065401981b122ce1ccc2aa8035005a03bc01f8b45005d00fe07780911a3634240558d12805b02940ca8005098e00d493e80a500760654019873303621554016402f8b9a000c38687111af21c042f5803f076500b66188c2f184e1734313802f07da00b201fc5cd0c4e17b468e403580661ccc052819524fa003c6508c9b076e3272019c0a5032a003c0f3803318e6093c5b18c01020200142634033848a08440f3800f049229045b08bf3000a01340b78101031100ae0f88816801f003c197800f0462001402683050066098400780050602019c11883050066407417c8e69005632a4103804d1cfe37dc0c680dd0c2e098a019c00f000a00ac18080670cce112c11a804d08ce119401f851b0066063401a82f91cfe03741fd8a3c806b003c002802b0602019c3338467007e3d8c65483050462013401a804b023a0dd4165404b801e0c040028067046200d4015866708be119c2258453046a1d4c1c38c59224a063c6674033801e0014015830100ce199c233803f08be0c2c0b98df7093a0be4019403f801e0014015830100ce199c2298305046208d4026818706a230c45f08b05184e0bf41f693408067003c002802b0602019c333844b19520c14118803507fa0da48a88c4b00be093463c400f8066003c01f908e806700cc015403f806600ac01f80330602019c80b81a8807f012c02786610cb200fa027c03304e1012e025804f060a087c0078278809f112c00786d9067a09f2025c44b001e0c34182846506020c2c19e815c807f18d415a86388067012c019800f02b600cc007804b007e0034196830506020c2c0a8821706da049c10f844b0a66119425d865f1eca153a025c301007e02b4196809700960db42ed821e8097003c04b830d001a0d942b085c10eae049c7b1862d149e0bda01fc0330096423c019832d22fa06a2019c305006600fc04e85e3009e02c407f83650eae2e32058c635059100fe0198305007e013e0ad8124807f00cc182804f012e02c401f85c10eae3d8c0938e1d01e60d94085811383ee022a079c03303a502c619680b10c72087a058c03303b9013e5c68365058500ce056802b000a00cc02780b10226178c0794113865a00143188343041a0eec39c838e81e700ac0198365000a044c36680f2822702c4015803306ca00145aa830506020ec423885051be607640ea40f3800a1c3c312403380560014196830506020db40198203044e1b2c31880051e6a1782058c02b01620012056c02b015a0344002830501e61a94365822681e700ac056800505e6086a068c0051b0e064495d40ad80560c0418285f3000a0c34185820b05aa0a7484781271c120fd4895402b8602019c0568231005602c61998290805702b4118802b016102fe0c380a3031902c618680bf08d202c205fc371015902c605683051be60faa056c305009a11740568e690d860bf40588df71cfe063406e80bf0c26150205fc6390c6a40dc15a40b1809a061c00f40ad860a0be422e406b8ba61642033d2e3004501865968b1305362bda011c0ad00ce0184022851b001a01346818271016201ac0c6816f02da03bc07f80d501b205e43718305050a097c0118049168a4df41e1406b808a0184681806a816301140308d031cfe05e2056c061008a003402685051a0609c4058859f017a02b4760801b030a034417240b1809a01140308d03031a01ae6fb817880cf0134033818d008a37dc4b3406780c20114033898b1a0626240358e0312f602b44be903b0ef21ac48da897f221e259a056c1590896146c006850502ea44f431a406b808a019c4c5800d00c2340c4c486b109ee2384257851b06422614056897d0a0a0524035897b0c8e379428f40ad8902354483c406b808a018425d8e1f20aa04cc4b3851b0855019e026898280c301ac0308067015a0bc44b7804d12e2410c05f8976815b019c030804d024e01ac5c4818d008a2ed407682db25de23ac47488e30f163c2c8b980a311c9019e030806b024e019c8788bb480cf01840338321009a02b44e388eb128e4dac13781ae815b0b5c1908e0b04ca0ce44a7406180d6049c02688e11302260c6fe8647015a24f416f8bb5016201840f18bc8815b011402688e11306259c6fe8b89031a0bc4977917312f6028c785897c80d73f1c035811f00ce0c84035811f009a26dc7e391e912de4bbc4c883390ece) (ReplayFast.packedGroup 6 0x128433c81231cd24054360933901ca00140aa89f902a605420aac00513f9054e00286c102a6283c89a89da82a7001447080050ca61ec421489fa82a3001450040e58cf2498c2ff8603001a03920a4cf3f003d051e00283bc816b06144ca89af08522702035c32305a10136035800502be062405a91cf077e477c00f864704e60132035c0050719013613488b8808b4cac1a7806b009500de002834f030d001601b8045000a013404b874d0a76198a022c005005f051c0178044828f08948c5400f801e06aa0a2c00f1f61050e007839c8273003c0bb4137801e051203cc00f00f1011e00780468267003c818412b801e04da094c00f047504960078f9e823f003c815411b801e182200ec00f0039045600781fa8227003c1444111801e1e22087c00f0b15042e007811081ef003c38a40f3801e1c1a072c00f0a7d034600783128193003c6ec40bb801e090a05cc00f1c0102d60078fae8163003c82e40ad801e4662055c00f20a102a60078198814f003c12e409d801e1b7a04cc00f19d1025600786e08123003c0a1408f801e0c6a043c00f063101fe0078be680e3003c55b406d801e0c72034c00f0629019e0078cea80c3003c663405f801e33da02bc00f16d100be110802e809f003c60e404d801e083c002404b801e464a013c00f1bfd001e01380070096048c45a4027804e00b4025c239114d00a60078028808b003c62f403f801e081c0198dd8807302ec45840358bca08ca019c569033900be0078cf2805b39a44524025801e0d5417c80e48047003c60b4021801e01040d9853b072e0cc200fc00f0db900260078008803304c404c4015887e10f44e0400f803e00140078067002a0092007c02d0696005400f802d000a003c00c8753191a09245b2816f1825006600f802d000a006200ac01f005a0014017801505f200661a78022802b00bc00f8021003204640168005002a00343d0802305fa069401c80d502de021a017c01f0042001403382f905fa07cc01a402180320464016801f000a0054006803f005e0084779843101b2003c7cc8e7f00460be2010c015003e00fc05c802d001a008417f83d48043005400f802d004200fc017800501fe18e473f8444805f00b400a801f004200fc00c8119000a40748bd802f0f42008c1818638805f0c1c0068d9b05fe02d41b340218066005400f803f0032046401680050042003402287a100360b8c01782fd009a0adc0db8ef308610116019801f000a1d4c17c802e806700b400f800500650066016801f000a0064019d01500450066019802d00321e8409c801f000a0054010800d05fa011401f80b90096006c02682bd036e0f5407f833e809b07f402685431b521422026c5a90a12184c30785d11c41012e4f3802d001e0d8a022c01f000a00cc17e8019034a3cb401ac639006900e673f802c806b00b43d080150042007c00282fd046e0694796801b0212184c06e81068067007c0028025802a03bc010800f05c633845678c8d005e08dc0128b34805f007c010800503ae080431c8cd10ab9006600f80050ea600bc019803500320be46704035803e00143a9802105f22b3a019c01f000a1d4c00782f91919006600f8005065e00540778249004a0be400f80050ea62d9400c8b34804b024401280a8803300b400a80dd003e00841908237017a03240eb8c43003218e44a4402f803e00143a9802d001e1b047cc82f906562ed2016c01f000a00b40228e69052900b600f832f003e0014016802f124a059449a884f126e39a42c9402f803e001403f832f00d100b6499807f130d007e0ca802f00721b14019801f0096084c053401f803e00e401680410e06198c29e86fd001e0bfc14585591cd203848454033805e007c13880390d8a2d54881802d00821c0c331853d0dfa003c0388ca7173e0bfc14582ab00ce156473482ba805f170c016c195003e09c435d84690d8a00e200fc32d003e08340fc82030329007e01c8195001e1b146c3839102a6000200ac01f006e131c00f8021160a2af407b8014803f007c002832d00721b1404a80d10776012a00fc00f009a063400f802d000208da016c00f1802013413b90c704f2045417f84a500ce00cc17c401f809a06340108f35024e36643ab8d2508a608dc1f291c917c2007c0c78467184d00860178035005a008402b804f1b32103202bc021005e407402b802f001e323417f82471999015e010802f203a003c02b8c4705fe2e4202bc2a7001e2e7c010802f203a0bfc1238bbc804300b4017800f046e008402b802d046e1b1402582ab052600d45e78cbf04e20c240954057805a08dc362804b05560a4c331853b0a7200d4007800d04262e7c644827106121254539402d806a00bc016800f164a2cd402b803b24fa091458b81e722ce1a941bb4057805a00bc59a8b13054e0a3c57b86d5165900d601a8037832a001201ac005006e00d436282cf0096015c35f92fd1e6a0e3c19683ba80af001400781030001012e0078ca70426348201ac039000900be01a91db005e00141b280568073003c8fd8c3f243d00be01a8039005e476c025810304f1015e0078bfc80970bfc01a8039020603f40338b5d05fa07ac9094039801e00e417f806705fa07ac5204039806a131c8ed802f04f100d6017802d006a00e402585d707d60bfc03382fc809700b401780610072)) (q (ReplayFast.packedGroup 6 0x9604a89c31266100c4198025139210bc1728d15018a0112012c93301d202a44998095004a0ebc4e18403106220cc4e88339108a269408780df10a248b483a86750ce6273c35786b312ea04b42348159069626ec3239017013604cc3c583ad0c2e048446b8c690ee5043e41984f709e6273c09689ba81bf1f2469d89c306b2148a012c9c30152013401284290956274419c80de81d712ac21480df869a42dc2934095815224cc05a8095004a02be06789d0812b02a405789d1012a25d205ac9c904d602a2058c0d303d2285c53784d30e4611f416c40a9800a261a04ac0250e8a1374356407d9f46013203dc6bb012901e6002807c804b0094328807b00f225c203dcebb004901e603c8025804a471a03cc3cb0d1203ac03c80eb069e00fc1e58689009a01ec6fb90270ebe037483389730b1e307c1ab802280f701ec28e834f0162013405a84350882037c4d1407b800a03ac01f83cb0a3a03240258689009a043c22d8e7f015204a408e828501ba036403d90671da60d82087d0bd0efa1d643bc875d069e1b0425886f91c460b7433780cb01ba04043488e490d2a26bc56f8647076a3be423489a281d71474002932280f3043c992403f9cd200c60028966804b39a40938031026e00fc1e582dd0246009201fcf67000a1a1409189ff000a229c01f8267019900fe002834f0162011409581a70d0a1a0c091803f05f2454201fc005114e0d3c05880450256069c99586830922048c02581590d8200fc2d7906701d6104405d911125b6260403c864b01f6345a09bcf670d0a25c2093d015264a049c087c34f01621f9c02280ff206e072c05d4031821e00c4093c34f0162350c992804501ba0312018c10f000a00c2087c10f069e03249958607250e1002087c4f7009a043c85f92150ef21e143a1812707960c94174835d04aa1d7421482530cd9049e002875d0852049c2f8866d019639fc4b34127800a3ecc4b3410f869e3bfc3d0896c81d31e844ba40df800a0d3c0ac86c10f5e463c1ec87a30922114422786f901be0e4c20f406b864a47fa02fc64705450136903805f01d20134035405f81d2017c067899480bf09ac074404d821e266402689971326007402f899b067213dc8ff88e2821f01344c9899701722634405801d133621144c7810f0c690136344804d02be482c09b404d824e25a44938ebb009a2662093c689024e09a44544137824e265c4c9899b124e0fdc4544127932e049c09b8005071a249a09bc0dd1cfe25a2093c993132e263c026899b133202e4422898c81c7034c0de40c786ae33f2035c26b1329013602689932416213c4cd404d9dd2238c3b48990806f00140c6401b8036013401b8507116a01ac16e83ef04e500de026801b02be00dc1fb832304562ac44d2404d8036057c3738037064a01344e7401b800a057c0c480e30036031c3bc8127028a3a2c09b41458676191c6f44127a28622da063c4ab249a474c45b401b800a057c0c480e309760cec09380c70ef2006c74586471bd222dc4cc8f5f24d616f44d98d59134d006e19d86e7029205144cc8181101622a427b8dcf088e053c224801a828b052425d85bd0289052619d8149116e3d7c4d9414986760e647af896c828b0e8c1e68977070a486c1cc926b11c9049e002815f0312038c0938779018f031c09bd1431149031e002815f0312038c19d8e8b0c8e37a40634127a4be3c0c47840e381c61de48a18fd5024d038e002865d0676057c373813701c636948fa4137a49a2bbc093c7d11d1222ca071c6e71152202c7448395003503360938947026e038c4a783390292247c0a888a122862ac41fb80cd0ef225044a5835b1a6249340a2894c82a300140938947026e038c4a78149123e143c3fb81511292054c4a288db071a252c74492011299054e09b8149123e049c071894f128e0b8469841518292247c09380e3129e251c91488da829324ec00280e3129e049c4a38df71cfe063406580dd01fe250c3698941017e02ea0a2c93f24b62512094c005025104de002893c824f001449e80e3129e033c093412985fa3dea093c005129209ac49e40f7800a2622074c00512f5039600284bf003a03bc2688ea31dd2005c7e34099856e0d240e0407781e603dc351401780c6005c4e9405f800a25ec1928998806f001402f4027879e0a94542401d801a009c11f86790246146499d8f4525c6180c2ff801d1f3a1a9c2dc8033089a152c093901d0e6604a466283fb01ee142c933401da5c6009c33c800d006e1a8c25185b9061e024400e80f6806f00140918037202a051201bc005001a009c11f854b1cd21a7c9718f452676048c0a3901500ee0bd4093803704f2069c5ff862f013203a41148b57052e2d4204cc037028e146435b850b24ce06d203bc30f1526024202fc189009d009e0068149004e048c4e2812301ca0c9401384bb00ee194c02f86a100c239a4486407782462822013d33b202a1b0407284c1097600347cb8db90be20cd403b8027250a267c04c91ff064a05244f18337146502664898161122d009e03b80e50976048c0138151064a26f203bc00501ca130425d81230132009c0a88325064604dc0c580e900ee2d720a8c005028902666dc83351f2e17c407284c1097600340a48e6901320c945038a0502c2280a04cc4f323fe382c16b856312120262072c4c10976) (ReplayFast.packedGroup 6 0x13d4061402f805e01b205bc3af073501361e9804c816b0f3402640af8b760132056c5b70099020e041804c8147168402640a1874e013204fc3a500990276260804c8127144c209408f864e00a2046c4e909d60284047408b826a3b8a040c503023d00b633883a10b1e12c438c8f7d0eb21abc016407d8d5e1ac4379801a80f701f42a6405d8152043c33880e280a701242b990a900f500f60838006802b00f40a1801519a60204066805300ba040c00f865d01be2f6a02ec0150175014e04080cd0a0e112c00a8cd3005e4a7404692ed1d9a47ac1c5801300a601547b1825f20a611b432c80df0392071c765805c8103005401e802f0222141c01e80831e023daa00acd81002a020c39940159f22334c7748639002a00dc614407581d210f407c4015800e00544d081ed134501ae31c854c807313dc035401b92ee020400d8025011624d403a803901ee0cec7a38671000e024c4e28009034226cc89089a68127022c49a80f70036009401c8f4707ee001a00dc8f100ea39a44e980f7019e27140458935003609d44de401b81ee00e403a8e6913a6033c4e2808b126a0cec41e883911e204c491384af244a299c3e486eb0dda19cc04980cd0b720bc400d82db15da0a840a58c0f0232051c12580650bd20ab404f810c8127099407b408b807237da03ac22301ed00e64bb803900ea05f407b8269000d01d6096803700da39fc06e89b30196271404589d31f6617c429289a700ea046a045c0f70dce21144d380a3023500e649a80f702be04b409480ef0072018c040ce6913a501f6017801f203e01f4079402f803e00bc362819480fb007c32a865b24e2071a03cc1eb1e4d01de1008c43019901ce2be8579083901c66148629186101b60a3802880bf01c40f1802280bb0484775405b80e22acc14c8aba80a304140788006808f0e8c0264007800e053a016c05f0d19001e0168007007309ac2a6402d805a00e4023802d029e1f44028854d1d1202e445588b9116221144568139015a06043848d0480a3011c35d802d029e22e44588051113e28644f892e9115d014601b8df71149011e012802d029e0b7445c8671116212b435d8339141639cc7e588af0c8e141c04e4033897a0132013c7450099004621b807c801f014401e8112801702bc27e80e8801306846b2800b001e0024003809100b602ec07e80b5020617c477d814d004a004420c84db02a900460128d6f0ec60e8c026813700f224a449b892d026602fc6f6400981de003c00581a100124a7481a80ba8013004402680ef001e002c0d0808100120442008c3af01de003c00581a125b602ea007c027009a18d4774800f00b635940d08033091212fc37b80251302413c31c858d015203dc50e864b0ce20042019c00f008e14a426f805d0c72003c31a800b0176162430083ab093618140cd843126d23b8c08b8145006645ea023c00b0176011c294853109b63e6a023c05d001d009e774800b03420e8c25e87b90bba010c05d40118ed60dec074400f8122002e005802700ba0342005c027001e13fc281800b203e034402d80108017003c26d876f0ec601b4023804d004e13640cb8515019a034431c86350396041c02d856d056a105425f84d5093e420c7a480e5001602c409e807305be1b0c34f8aa680db003c26d807708320eac036407780a201b601d8047016e022a023c1a1001e13fc7c883a3097a09043dc40278342003c27f8f9109b6009c7948a250f71009e0d0800f09b6140c6b2804d004e289420d85f1008e1d8c0818efb004a01e44948937126a0d1410440478342009c05b8ac8804f359401380ef0ec6011c07f8efb004a01e449b806301b5011e01381a11be6003c26d841b0c021d8c86184df09ba065c6b280470c71009e0d08df300824bf40608093004d011e2b6806c804f003c26d84190932126c2448007008e13fc28184d9189a18e401385b900ed009e2b68515238207cc333802682ab1d8c6b785c900f201344948937126a0d1449640bf9baa3cea002c005017d054e00282e282a300140f7414f800a229a08ec005023905260028a1e828b00142224075800a01d2076c00501d9038600280e0827f00145914137800a277a099c0050f0d04b60028186825300140c14127800a062a090c00505f1043e002897e81f300144c140e9800a25f206fc00505f9036e0028924801f18e474781a10e8a003c06d83e101be001c07481f50ffe03e2074c56d0b8a076c2be841c81bf003c06d83df09d613a40d087450ada3a3c0cb8d650ec63d2c2e281f5020e37cc036c06d04b5036e78b8418801f1d142b68e8f032e068431a860103b61d4473380df01b603fc06885e3001e087206fc6351cce068430286010ada14540028751032e060c0b5846a802300140128d65002226043b480b080db0014036808f050e0d4a062c77703fa033205ac0fd02062322058c00511c102be35891131eb502a6002898a8073001401c88a68137130485a4021868e0084312409587a20132012c0a9004a26c404a80b51aca02ba04ac0b501520b1c04a8933004a26c406e8e7f12e9025609f809b1376270c05489d1058e02541ac80b0812b00944d8883309ea0252058c0a905c2148a04dc9c3015234c43bc813f2666274204ac175134900960128403027e22744e881e909ae02c2012c0251266100c44e85f12655))) (q (q (ReplayFast.packedGroup 6 0x1b4c0874019817e003c006851d025a005e73f8030801f00ec00c896b001a005c81d87790eba02d4006851d001e0064096897912da030c02f400f801a003c0128019059a005c338803909ea40ec21a8779201238142c68339009a165200cc03b002e003428e812d02b2003c01284ad1cfe04741a580cb01b2030c06080cf1cd2065400c801f133a0ce405c401f8ce213d481d843505ce1de43be80cd0eba38143ac8f2311ce429419c82e9225e1abc664858d092e021a00cc03b136a28344d440178076003428e812d002e00a400c834b1cd226a421180c700cd006601d896b001a003c0128017095a13d4211916d0ef61d3c00c8083003e02541bc83f1014a1fa40154029802e00340148845007100a637380170806003428e812d1cfe047406c819500c202ec02280030c2e00a404a40178076003428e812d001e009425680171cfe030c4ce88e709ea148c3bc877d1c0a1d6473489b50ce20ce489785950b1a01362f88622802f25b4006851d025a003c01282cd0186011c02f80eb083217c426d8979002e006c7b58647067202ca00bcd9323c1003e007801711bd00e601d896a802f003c0068e69002e00e442288f28073003c01c8e7f0186239a01cc00d0a3a04b200bc03b11ca003e01d800d0a3a01ec00d921b025a1de480a8e05001e26a419c86b112d641d400b400f801a14740969015001e00e400bc00d0a3a04b480a807b003639fc0618017136900e603d801b12f2005e19c8038801f003428e807b0036486c3bc875d025a40541eb800f1e46101c0658e7f0bfa25e2007c00d0a3a01ec00d921b0ef21d74096809d015a005c02a808f00d6013400780030142070c06240558106006613280cc802f147473f811d019605ec026400d80ba003406a80590032048c7748016803300340128ee9001a015406a80590031015602e800d00b2006c06a805500da39a41668ee911be00ec4b5803b143a25bc098800900ca35a43b2923312d9019632584b5026200244b680d3243223fc38f872100ca16743ac84570d1e0de42c6809480db24dc734892280c3081c068400d825a25c40069015138e01ec00d86b111d6017473f80c3135a0c94530400d801a0094030897100761aec47581590a36268473f834b0186023474d9235136d018601d89c700ba23ac01283831342006c0368a2680bb018406d807101f2009401f800900b901c607c803b0012048c07480e10152043c03e85fd07ae034c0b387230e4e1d843e5925d081d01ae056809480d3043c2fe80a880c3035407c40198076006c50e8017130202c400c80da8077018401d80ef0045018e071800080c309b401d4035806a153200bc0170a99017e62a854c80b718640a8405580c61532029c6191b450146303854c809f16e42a640498c32183a022c6350a99010e19280308077010c017803a808700bc05e403b87f600ae00180ba8053028c2a640079bee00c2002c5f70151000e0018573009200ec6a093788007014c00d8733038a01242b9802300520f9405e800503ea00ac0038cd500c2336c59a862b064a000c3858282800f03b40a9809b027500160118029017a15cc0cb8007025a011400240298e66014c0248573011200a405786388053006c2a68029064a03e476480e8808306dc0dc8421038e029c162810a806b03a403a8427006900ee01984b7016d009e2c08583093e146c86c84e714a1008e01b80008043140c013400980121532007c09f0099003673489708003008c038854d004200040669037015e003c0068be0801f30a40fa81a5157a03ec1dc8007184e02f4044400d801a008c038854d0002033405785a3004240dc0278c29033e024405d800f184e0ee455e81f70375003e04b8a5f14ba30a402180b70112141405e83f301f603d455e8b5d0622003a01ac009021d008e2fd806a803f02bc2a6400180022af401181cf17e5000600080231a65000600080231115000601d80010e96007c00d804f18621b2461a402380020104000857f038a1e6c00080510046071401a9254808315fc0e290e480470714000857f21ca4722000cc1b0002008c03f80d700820154119807900d1015602080010046071406880550076065c871838900aa00ec0cb842121ca022c29c91968083008c03f81c500be010407b805080830714020916700b6078c6168299180d000601181c500021dd4079402381ae02142eb8099004603fc0e880fd17d903fe61580fd8d92007c00d407f81ae07141fc80850bae01fc04ccbf103a230b203fc0d7038a01fc1fc8647038a1ccc0118085007602646158b0118461b241f6801b024a05045c29103025d026601181d115f62fa45f686c90bde114c22a8a7302c501fe0e280d7008206c429c807f0132021604281e30989026629e8539013102165f581cf157101fe06b81c51b3202140b182b1004701fc0e8802281ef434407940d7838a03f40f081d101ae03dc5f240fd981e077c0e68ab917d603de02a81bf0b0a03ce0848622815b02b42a640b582c2095c7914015816a005402640f1806614aa077c1a10a99007600e854c81d7011c20e40e7808e1062072c0ef01cd038e0778126806f03bc01b40dd81de04a2003c10d000d020e0418006817b02f400340d981fe001a06ac17d000d033e06c80068187037400340c181aa001a05fc101000d02e62fe80ea80db) (ReplayFast.packedGroup 4 0x11c00a4001800a0002016c02d0001005601d801480230044000400b8076002a01ec0010076016a01cd229000100d68178000805f3bc4000402b9c960002014ce290001009e01d87508047014c00040218bbe000200fc4370001007621d8000803310fc00040138b1e0002007c03b01d100361368000801309ac000400380920006001803b001a00d40004003807600340588001000601bc07480230012043c0a483c106f9000e01d80011852037400680230012043c00180a900fa03a4019800f004a3a3c54481490bfa16fc5b98d15066a05b401392830155003e01d800d01d200040118021003600240878003092602a2006c2690001000e0018001264a0324025834f265604ac7b0820500a20394009911e8007000c031800080070204734801b0002002427390d90086015a000c001001a147400180d9001e39fc09640038006003e00780308007000c0078025003a39a400c401d8c8e1934327801b1302141c7b540198076009400780a9001a03a427a84ad0a461df43ac81531f95000e01d801d001e03a400c8115005e003402782f100ee07fc00181a7034a010404a86c308b2191c2b38980803b00ec00780e9001a1474014801d015204b473f80c30196007a014c019007a0034007803b019603a428e812d01be3dec06180a9003f)) (q (ReplayFast.packedGroup 3 0x4c12785851901006e00786710be21b9c374802f0d5e00c40708e7f02b2009c91a900f130100660078e9100360084689400b801e19c4344801b0042002c774813e8023003c00386e70032007c01e80d5008e036c09880291d220014012867100220f7c011841d00e6000a011c0db0dce032c07081691a6e00ba008c00f003e006400880e70af2036401180d080533ba4007801b0d62008434b8980800f00e400380db0056006c01487c30b3a35bc0d1898080571b9c01c800701c21b1c281852d007619c401787c501e21d640a9802a8073001c06d803901f100ee00d852d0049005601f80a8801f002400740058066) (q (ReplayFast.packedGroup 2 0x3e4096801d095e41ec3bc875d002e003c06580c3006a043a000c0110dce0004034810f0006009400783d700163a8c01680328007004400c40018006004437380011a29000e2f880110a2a001c3738019004a19c4005801b0f8a1f24392800d01aa036c070813101264874011839f08320f7c0018579000a) (ReplayFast.packedGroup 0 0x480150162003c0038001006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27627 : (runProg 6 (evenMask 217) (s27627,get4 s27627 0) p27627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h118 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4142 u14 14) u27 27) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),(R Z5670 u27 27),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1995 u104 104) u118 118),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,Z2816⟩,⟨⟨Z183,Z4640,Z183,Z183⟩,⟨(R u24 Z1221 24),(R (R Z6568 u64 64) u128 128),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u43 Z2224 43),(R Z7552 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z384,(R Z4960 u76 76),Z384,Z384⟩,⟨(R u93 Z1494 93),(R Z6927 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7814 u64 64) u118 118) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩,⟨⟨Z823,(R (R Z5151 u14 14) u78 78),Z823,Z823⟩,⟨Z1755,(R Z7179 u16 16),Z1755,Z1755⟩,(R u113 Z2612 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4169 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),Z5792,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2050,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2050,Z2050⟩,(R u24 Z2847 24)⟩,⟨⟨(R u65 Z239 65),(R (R Z4752 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1318 26),Z6739,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2242,(R (R Z7626 u64 64) u128 128),Z2242,Z2242⟩,Z3094⟩,⟨⟨(R u26 Z479 26),(R (R Z5058 u14 14) u78 78),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1519,(R Z6967 u118 118),Z1519,Z1519⟩,⟨(R Z2457 u16 16),(R (R (R Z7851 u64 64) u118 118) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3463⟩,⟨⟨(R u26 Z894 26),(R (R Z5167 u14 14) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),Z7238,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2660,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4186 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u118 118),Z6012,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2066,Z7414,Z2066,Z2066⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z295 u78 78),Z4796,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1394,Z6784,Z1394,Z1394⟩,⟨(R u107 Z2276 107),(R (R Z7732 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z579,(R (R Z5080 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 Z1601 93),(R Z7018 u118 118),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2510 113),Z3618⟩,⟨⟨Z986,(R (R Z5183 u14 14) u78 78),Z986,Z986⟩,⟨Z1859,(R (R Z7277 u64 64) u128 128),Z1859,Z1859⟩,Z2676,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4484 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z6296,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨Z2198,(R (R Z7467 u64 64) u128 128),Z2198,Z2198⟩,Z2989⟩,⟨⟨Z344,(R (R (R Z4911 u14 14) u76 76) u78 78),Z344,Z344⟩,⟨(R u26 Z1428 26),(R (R (R Z6880 u64 64) u118 118) u128 128),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2319 109),(R (R (R Z7765 u64 64) u118 118) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z736,(R (R Z5099 u14 14) u78 78),Z736,Z736⟩,⟨Z1654,(R (R Z7094 u64 64) u128 128),Z1654,Z1654⟩,(R u49 Z2528 49),Z3684⟩,⟨⟨(R u24 Z1007 24),Z5296,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1931 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2749,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4152 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u87 87),(R Z5693 u27 27),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2018,(R Z7351 u16 16),Z2018,Z2018⟩,Z2827⟩,⟨⟨Z190,Z4688,Z190,Z190⟩,⟨(R u93 Z1299 93),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2228 107),(R (R Z7587 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3052⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4993 u27 27) u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z6935,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z7829 u64 64) u118 118) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3372⟩,⟨⟨(R Z827 u78 78),(R (R Z5155 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1770,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2617 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4173 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,Z5814,Z1112,Z1112⟩,⟨Z2054,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2054,Z2054⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z268 u14 14),(R (R Z4759 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1322 26),(R Z6758 u104 104),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2246 43),Z7688,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3102⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5065 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1537 26),(R Z6988 u118 118),(R u26 Z1537 26),(R u26 Z1537 26)⟩,(R (R Z2482 u104 104) u128 128),Z3489⟩,⟨⟨Z925,(R (R Z5171 u14 14) u78 78),Z925,Z925⟩,⟨(R u107 Z1827 107),Z7248,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z6052,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7434,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u26 Z2953 26)⟩,⟨⟨(R Z299 u78 78),Z4873,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1403,Z6801,Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R Z7742 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3176⟩,⟨⟨Z589,(R (R Z5084 u14 14) u78 78),Z589,Z589⟩,⟨Z1608,(R Z7032 u118 118),Z1608,Z1608⟩,(R u113 Z2515 113),Z3633⟩,⟨⟨Z991,(R (R Z5187 u14 14) u78 78),Z991,Z991⟩,⟨Z1873,(R (R Z7286 u64 64) u128 128),Z1873,Z1873⟩,Z2680,Z3885⟩⟩,⟨⟨⟨Z150,(R Z4508 u27 27),Z150,Z150⟩,⟨(R u24 (R u23 Z1209 23) 24),(R Z6336 u118 118),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2202,(R Z7483 u118 118),Z2202,Z2202⟩,(R Z2996 u90 90)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4915 u14 14) u76 76) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1432,(R (R Z6900 u64 64) u128 128),Z1432,Z1432⟩,⟨(R u109 Z2325 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5129 u14 14) u27 27) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1674 u128 128),(R (R Z7144 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨Z1019,Z5379,Z1019,Z1019⟩,⟨Z1956,(R Z7313 u16 16),Z1956,Z1956⟩,Z2756,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4159 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1098 24),Z5776,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2035,(R Z7360 u16 16),Z2035,Z2035⟩,(R Z2836 u87 87)⟩,⟨⟨(R u1 Z200 1),Z4720,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1310 26),Z6713,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2233 107),(R Z7601 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z5018 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1506 93),Z6944,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7837 u104 104) u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R Z7198 u118 118),Z1775,Z1775⟩,Z2646,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4177 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,Z5830,Z1126,Z1126⟩,⟨Z2058,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z2058,Z2058⟩,(R (R (R Z2888 u88 88) u118 118) u128 128)⟩,⟨⟨(R Z272 u14 14),(R (R Z4763 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1326 26),(R Z6766 u16 16),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2250 43),(R (R Z7704 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u43 Z519 43),(R (R Z5069 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1560,(R Z6997 u118 118),Z1560,Z1560⟩,(R (R Z2486 u104 104) u128 128),Z3498⟩,⟨⟨(R Z933 u90 90),(R (R Z5175 u14 14) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1840,(R Z7253 u118 118),Z1840,Z1840⟩,Z2668,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4240,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z6148 u104 104),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7444,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2964 26)⟩,⟨⟨(R u23 Z310 23),Z4888,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1410,(R Z6850 u104 104),Z1410,Z1410⟩,⟨(R u45 Z2308 45),(R Z7754 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5090 u14 14) u27 27) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1617,(R Z7037 u16 16),Z1617,Z1617⟩,(R u113 Z2519 113),Z3652⟩,⟨⟨(R u24 Z996 24),(R (R Z5191 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1886 u104 104),(R (R Z7292 u64 64) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2719 113),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,Z4588,Z160,Z160⟩,⟨(R u24 Z1213 24),Z6384,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2206,(R Z7497 u118 118),Z2206,Z2206⟩,(R u43 Z3005 43)⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1448,Z6908,Z1448,Z1448⟩,⟨Z2329,(R Z7792 u118 118),Z2329,Z2329⟩,Z3237⟩,⟨⟨Z772,(R (R (R Z5133 u14 14) u27 27) u78 78),Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7160 u104 104),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2557 113),Z3716⟩,⟨⟨Z1029,Z5478,Z1029,Z1029⟩,⟨Z1965,(R Z7318 u16 16),Z1965,Z1965⟩,Z2787,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4165 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,Z5786,Z1104,Z1104⟩,⟨(R Z2044 u104 104),(R (R Z7366 u16 16) u118 118),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2840⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4733 u14 14) u76 76) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1314 26),Z6726,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2238 107),(R Z7614 u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3080⟩,⟨⟨Z459,(R Z5042 u76 76),Z459,Z459⟩,⟨(R u93 Z1515 93),Z6960,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7843 u118 118),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5163 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R (R Z7214 u64 64) u128 128),Z1780,Z1780⟩,Z2651,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4181 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z5858,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2062,Z7406,Z2062,Z2062⟩,(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128)⟩,⟨⟨Z285,(R (R Z4767 u14 14) u78 78),Z285,Z285⟩,⟨Z1389,(R Z6774 u16 16),Z1389,Z1389⟩,⟨(R u107 Z2270 107),Z7724,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5073 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1581 23),(R Z7005 u118 118),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨Z971,(R (R Z5179 u14 14) u78 78),Z971,Z971⟩,⟨Z1850,(R (R Z7264 u64 64) u128 128),Z1850,Z1850⟩,Z2672,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4266 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1159 23),(R (R Z6269 u16 16) u104 104),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2177,(R (R Z7452 u64 64) u128 128),Z2177,Z2177⟩,Z2978⟩,⟨⟨Z331,(R (R (R Z4904 u14 14) u76 76) u78 78),Z331,Z331⟩,⟨(R u26 Z1424 26),(R (R Z6862 u64 64) u128 128),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2314 109),Z7760,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3203⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5095 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1630 24),(R (R Z7062 u16 16) u104 104),(R u24 Z1630 24),(R u24 Z1630 24)⟩,(R u49 Z2524 49),Z3672⟩,⟨⟨(R u24 Z1001 24),Z5270,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1918 109),(R Z7298 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2731 u118 118),Z3988⟩⟩,⟨⟨⟨Z166,Z4616,Z166,Z166⟩,⟨(R u24 Z1217 24),(R (R Z6530 u64 64) u128 128),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u43 Z2214 43),(R (R Z7530 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u24 Z369 24),(R (R Z4940 u27 27) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z6917 u16 16),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2334 45),(R Z7797 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z776,(R (R (R Z5137 u14 14) u27 27) u78 78),Z776,Z776⟩,⟨Z1731,(R Z7174 u16 16),Z1731,Z1731⟩,(R u113 Z2602 113),Z3758⟩,⟨⟨(R Z1036 u88 88),(R Z5663 u27 27),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1991 u104 104),(R Z7325 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u23 Z2797 23),(R (R Z4128 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4143 u14 14) u27 27) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1067 u29 29),(R Z5678 u27 27),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1996,(R Z7343 u16 16),Z1996,Z1996⟩,Z2818⟩,⟨⟨Z186,Z4644,Z186,Z186⟩,⟨(R u24 Z1227 24),(R (R Z6598 u64 64) u128 128),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u43 Z2225 43),(R Z7562 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z390,(R Z4961 u76 76),Z390,Z390⟩,⟨(R u93 Z1495 93),(R (R Z6928 u16 16) u118 118),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R (R Z7816 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3339⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5152 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1756,(R Z7181 u16 16),Z1756,Z1756⟩,(R u113 Z2613 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4170 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1109 24),Z5797,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2051,(R Z7378 u16 16),Z2051,Z2051⟩,(R u24 Z2850 24)⟩,⟨⟨Z244,(R (R Z4753 u14 14) u78 78),Z244,Z244⟩,⟨(R u26 Z1319 26),(R (R Z6747 u64 64) u128 128),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2243 43),(R Z7628 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z5061 u14 14) u27 27) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1530 26),Z6969,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7852 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3464⟩,⟨⟨Z906,(R (R Z5168 u14 14) u78 78),Z906,Z906⟩,⟨(R u107 Z1815 107),(R Z7244 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2661,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4188 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1147 u88 88) u118 118),Z6044,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z2067,(R Z7419 u118 118),Z2067,Z2067⟩,(R u113 Z2937 113)⟩,⟨⟨Z296,Z4861,Z296,Z296⟩,⟨Z1395,Z6788,Z1395,Z1395⟩,⟨(R Z2294 u76 76),(R Z7737 u118 118),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z586 u16 16),(R (R Z5081 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1602 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2511 113),Z3619⟩,⟨⟨(R Z988 u87 87),(R (R Z5184 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1862,(R (R (R Z7282 u64 64) u104 104) u128 128),Z1862,Z1862⟩,Z2677,Z3882⟩⟩,⟨⟨⟨Z139,(R Z4496 u27 27),Z139,Z139⟩,⟨(R u24 (R u23 Z1205 23) 24),Z6300,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨Z2199,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2199,Z2199⟩,Z2993⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4912 u14 14) u76 76) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1429 26),(R (R Z6883 u64 64) u128 128),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2320 109),(R (R Z7768 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z746 u16 16),(R (R Z5100 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1657,(R (R Z7106 u64 64) u128 128),Z1657,Z1657⟩,(R u49 Z2529 49),Z3688⟩,⟨⟨(R u24 Z1008 24),Z5301,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1939,(R Z7307 u16 16),Z1939,Z1939⟩,Z2750,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5701 u27 27),Z1095,Z1095⟩,⟨Z2020,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2020,Z2020⟩,Z2830⟩,⟨⟨(R Z191 u76 76),Z4692,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1304 u90 90),(R (R (R Z6700 u64 64) u118 118) u128 128),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2229 107),(R Z7593 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3067⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4994 u27 27) u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u93 Z1500 93),Z6936,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R Z2381 u78 78),(R (R Z7832 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3373⟩,⟨⟨(R Z828 u76 76),(R (R Z5156 u14 14) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1771,Z7189,Z1771,Z1771⟩,Z2626,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4174 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,Z5818,Z1113,Z1113⟩,⟨Z2055,(R (R Z7388 u16 16) u118 118),Z2055,Z2055⟩,(R u24 Z2859 24)⟩,⟨⟨(R Z269 u14 14),(R (R Z4760 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1323 26),Z6759,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2247 43),(R Z7693 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5066 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1547 93),Z6990,(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R Z2483 u104 104),Z3491⟩,⟨⟨(R Z930 u90 90),(R (R Z5172 u14 14) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1828 107),Z7249,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2665,Z3862⟩⟩,⟨⟨⟨Z87,Z4220,Z87,Z87⟩,⟨(R u24 (R u23 Z1152 23) 24),Z6070,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7440 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2958⟩,⟨⟨Z300,Z4874,Z300,Z300⟩,⟨Z1407,(R (R Z6805 u64 64) u128 128),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R Z7744 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5085 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1610 93),(R (R (R Z7033 u64 64) u118 118) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2516 113),Z3635⟩,⟨⟨Z993,(R (R Z5188 u14 14) u78 78),Z993,Z993⟩,⟨Z1879,(R Z7287 u118 118),Z1879,Z1879⟩,(R u49 Z2682 49),Z3886⟩⟩,⟨⟨⟨Z156,(R Z4512 u27 27),Z156,Z156⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z6346 u64 64) u128 128),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨Z2203,(R Z7484 u118 118),Z2203,Z2203⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4916 u14 14) u76 76) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1433,Z6904,Z1433,Z1433⟩,⟨(R u109 Z2326 109),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z752,(R (R (R Z5130 u14 14) u27 27) u78 78),Z752,Z752⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z7151 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R u113 Z2551 113),Z3712⟩,⟨⟨Z1023,Z5384,Z1023,Z1023⟩,⟨Z1959,(R Z7315 u16 16),Z1959,Z1959⟩,Z2757,(R (R (R Z4050 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4160 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),Z5777,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2038,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2038,Z2038⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z221 65),Z4724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1311 26),(R Z6715 u16 16),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2235 107),Z7603,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3076⟩,⟨⟨(R u65 Z440 65),(R Z5023 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1507 93),(R (R Z6945 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R (R Z7839 u64 64) u104 104) u118 118) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5160 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,Z7200,Z1776,Z1776⟩,Z2647,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4178 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5841,Z1127,Z1127⟩,⟨Z2059,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2059,Z2059⟩,(R (R (R Z2889 u88 88) u104 104) u118 118)⟩,⟨⟨(R Z273 u14 14),(R (R Z4764 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1327 26),(R Z6768 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2251 43),(R Z7708 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z551 107),(R (R Z5070 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1571 u78 78) u90 90),Z6999,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u49 Z2490 49),Z3501⟩,⟨⟨(R Z934 u90 90),(R (R Z5176 u14 14) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1841,Z7255,Z1841,Z1841⟩,Z2669,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4246,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z6218 u118 118),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2155,Z7448,Z2155,Z2155⟩,(R u26 Z2965 26)⟩,⟨⟨(R u23 Z320 23),Z4891,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1411,(R Z6852 u118 118),Z1411,Z1411⟩,⟨(R u45 Z2309 45),(R (R Z7755 u104 104) u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3183⟩,⟨⟨(R u45 Z633 45),(R (R Z5092 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1623 u87 87),(R Z7054 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2521 113),Z3653⟩,⟨⟨Z998,(R (R Z5192 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1888 u104 104),(R Z7294 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2720 113),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,Z4592,Z161,Z161⟩,⟨(R u24 Z1214 24),(R Z6436 u118 118),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u43 Z2211 43),(R (R Z7500 u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4920 u14 14) u76 76) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1457,(R Z6913 u118 118),Z1457,Z1457⟩,⟨(R u45 Z2330 45),(R (R (R Z7793 u64 64) u118 118) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z773,(R (R (R Z5134 u14 14) u27 27) u78 78),Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2558 113),Z3719⟩,⟨⟨Z1030,Z5483,Z1030,Z1030⟩,⟨Z1976,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1976,Z1976⟩,Z2789,(R (R Z4122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4166 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5788,Z1105,Z1105⟩,⟨(R Z2046 u104 104),(R Z7368 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2841⟩,⟨⟨(R u65 Z231 65),(R Z4745 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1315 26),(R Z6727 u118 118),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2239 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3082⟩,⟨⟨(R u26 Z462 26),(R Z5045 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u93 Z1516 93),Z6961,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7845 u64 64) u118 118) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5164 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z7218,Z1781,Z1781⟩,Z2653,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4182 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1143 u88 88) u118 118),Z5864,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z2063,(R (R Z7410 u64 64) u128 128),Z2063,Z2063⟩,(R u49 Z2902 49)⟩,⟨⟨Z286,Z4774,Z286,Z286⟩,⟨Z1390,(R Z6777 u16 16),Z1390,Z1390⟩,⟨(R u107 Z2271 107),(R Z7727 u118 118),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5076 u14 14) u27 27) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,Z7007,Z1582,Z1582⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨(R Z983 u87 87),(R (R Z5180 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1853,(R Z7268 u118 118),Z1853,Z1853⟩,Z2673,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1160 23),(R (R Z6280 u16 16) u118 118),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2178,Z7456,Z2178,Z2178⟩,Z2983⟩,⟨⟨Z333,(R (R (R Z4905 u14 14) u76 76) u78 78),Z333,Z333⟩,⟨(R u26 Z1425 26),(R Z6863 u104 104),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2315 109),(R (R Z7762 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5096 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u24 Z1636 24),(R Z7065 u16 16),(R u24 Z1636 24),(R u24 Z1636 24)⟩,(R u49 Z2525 49),Z3675⟩,⟨⟨(R u24 Z1002 24),Z5271,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1924 109),(R Z7302 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2742,(R Z4004 u27 27)⟩⟩,⟨⟨⟨Z167,Z4620,Z167,Z167⟩,⟨(R u24 Z1218 24),(R (R Z6532 u64 64) u128 128),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u43 Z2221 43),(R (R Z7538 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u24 Z372 24),(R Z4942 u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z6918 u16 16),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2335 45),(R (R Z7802 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨Z811,(R (R Z5148 u14 14) u78 78),Z811,Z811⟩,⟨Z1742,(R Z7175 u16 16),Z1742,Z1742⟩,(R u113 Z2603 113),Z3759⟩,⟨⟨(R Z1037 u88 88),(R Z5665 u27 27),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1992 u104 104) u118 118),(R Z7327 u16 16),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,(R u23 Z2802 23),(R (R Z4130 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4144 u14 14) u27 27) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z5685 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2006,(R Z7344 u16 16),Z2006,Z2006⟩,Z2819⟩,⟨⟨(R Z188 u76 76),Z4648,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z6600 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2226 107),(R (R (R Z7563 u64 64) u118 118) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z400 u88 88),(R Z4962 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1497 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5153 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1768,(R Z7183 u16 16),Z1768,Z1768⟩,(R u113 Z2614 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4171 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1110 24),Z5798,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2052,(R (R Z7379 u16 16) u118 118),Z2052,Z2052⟩,Z2852⟩,⟨⟨Z247,(R (R (R Z4756 u14 14) u27 27) u78 78),Z247,Z247⟩,⟨(R u26 Z1320 26),(R Z6748 u16 16),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2244 43),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5063 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u26 Z1532 26),(R (R Z6970 u64 64) u128 128),(R u26 Z1532 26),(R u26 Z1532 26)⟩,(R (R Z2459 u16 16) u64 64),Z3465⟩,⟨⟨Z921,(R (R Z5169 u14 14) u78 78),Z921,Z921⟩,⟨(R u107 Z1818 107),Z7246,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2662,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4206 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z6046,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2068,Z7421,Z2068,Z2068⟩,Z2942⟩,⟨⟨(R Z297 u78 78),Z4870,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1397,(R Z6789 u118 118),Z1397,Z1397⟩,⟨(R u45 Z2297 45),Z7739,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z587 u16 16),(R (R Z5082 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1604,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1604,Z1604⟩,(R u113 Z2512 113),Z3620⟩,⟨⟨Z989,(R (R Z5185 u14 14) u78 78),Z989,Z989⟩,⟨Z1863,(R Z7283 u118 118),Z1863,Z1863⟩,Z2678,Z3883⟩⟩,⟨⟨⟨Z141,(R Z4502 u27 27),Z141,Z141⟩,⟨(R u24 (R u23 Z1206 23) 24),Z6312,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨Z2200,(R Z7479 u118 118),Z2200,Z2200⟩,(R Z2994 u90 90)⟩,⟨⟨Z348,(R (R (R Z4913 u14 14) u76 76) u78 78),Z348,Z348⟩,⟨Z1430,(R Z6885 u16 16),Z1430,Z1430⟩,⟨(R u109 Z2322 109),(R (R Z7775 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5101 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1663,(R (R Z7136 u64 64) u128 128),Z1663,Z1663⟩,(R u49 Z2530 49),Z3707⟩,⟨⟨Z1017,Z5306,Z1017,Z1017⟩,⟨Z1943,(R Z7310 u16 16),Z1943,Z1943⟩,Z2751,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1096 24),Z5766,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2021,(R Z7353 u16 16),Z2021,Z2021⟩,Z2834⟩,⟨⟨(R Z192 u76 76),Z4704,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1308 26),(R (R Z6710 u64 64) u128 128),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2230 107),(R (R Z7596 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4997 u27 27) u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 Z1501 93),Z6937,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7833 u104 104) u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3375⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5157 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1772,Z7191,Z1772,Z1772⟩,Z2628,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4175 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5819,Z1114,Z1114⟩,⟨Z2056,(R Z7390 u16 16),Z2056,Z2056⟩,(R Z2861 u64 64)⟩,⟨⟨Z270,(R (R Z4761 u14 14) u78 78),Z270,Z270⟩,⟨(R u26 Z1324 26),(R (R Z6763 u64 64) u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2248 43),Z7695,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5067 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1549 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R Z2484 u128 128),Z3495⟩,⟨⟨(R Z931 u90 90),(R (R Z5173 u14 14) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1833,(R Z7251 u104 104),Z1833,Z1833⟩,Z2666,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z6072,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7442,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u26 Z2959 26)⟩,⟨⟨(R u23 Z308 23),Z4881,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1408,(R Z6814 u118 118),Z1408,Z1408⟩,⟨(R u45 Z2306 45),(R (R Z7747 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5086 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1611 93),(R (R Z7035 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2517 113),Z3639⟩,⟨⟨(R u24 Z994 24),(R (R Z5189 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1884 u104 104),(R Z7288 u118 118),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u49 Z2688 49),(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z158,Z4560,Z158,Z158⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z6348 u64 64) u128 128),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2204,(R (R (R Z7485 u64 64) u118 118) u128 128),Z2204,Z2204⟩,(R Z2998 u90 90)⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4917 u14 14) u76 76) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1444,Z6906,Z1444,Z1444⟩,⟨(R u109 Z2327 109),(R Z7787 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z755,(R (R (R Z5131 u14 14) u27 27) u78 78),Z755,Z755⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z7152 u104 104),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,(R u113 Z2552 113),Z3713⟩,⟨⟨Z1024,Z5387,Z1024,Z1024⟩,⟨Z1962,(R (R Z7316 u16 16) u118 118),Z1962,Z1962⟩,Z2759,(R (R (R Z4052 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4162 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5780,Z1101,Z1101⟩,⟨Z2041,(R Z7363 u16 16),Z2041,Z2041⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z225 65),Z4728,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1312 26),Z6716,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2236 107),(R (R Z7604 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5026 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1513 93),Z6954,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5161 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R (R Z7201 u64 64) u128 128),Z1778,Z1778⟩,Z2648,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4179 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z5843,Z1129,Z1129⟩,⟨Z2060,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2060,Z2060⟩,(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128)⟩,⟨⟨Z276,(R (R Z4765 u14 14) u78 78),Z276,Z276⟩,⟨Z1387,(R Z6769 u16 16),Z1387,Z1387⟩,⟨(R u43 Z2252 43),(R (R Z7711 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z5071 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R (R Z7000 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2495 49),Z3517⟩,⟨⟨(R Z960 u27 27),(R (R Z5177 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1847,(R (R Z7256 u64 64) u128 128),Z1847,Z1847⟩,Z2670,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4248,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z6220 u118 118),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2175,(R Z7449 u118 118),Z2175,Z2175⟩,Z2973⟩,⟨⟨Z328,Z4892,Z328,Z328⟩,⟨Z1412,(R (R Z6855 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u45 Z2310 45),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z5093 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R Z7055 u16 16),Z1625,Z1625⟩,Z2522,Z3654⟩,⟨⟨Z999,Z5199,Z999,Z999⟩,⟨(R Z1889 u104 104),(R Z7296 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2725 113),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,Z4596,Z164,Z164⟩,⟨(R u24 Z1215 24),(R Z6518 u118 118),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2212 43),(R Z7518 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u24 Z363 24),(R Z4921 u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R Z1460 u76 76) u90 90),Z6915,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2331 45),(R (R Z7795 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z774,(R (R (R Z5135 u14 14) u27 27) u78 78),Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7169 u64 64) u118 118) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2576 49),Z3722⟩,⟨⟨Z1031,Z5494,Z1031,Z1031⟩,⟨Z1987,(R Z7321 u16 16),Z1987,Z1987⟩,Z2795,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4167 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1106 24),Z5789,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2047 u104 104),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2843⟩,⟨⟨(R u65 Z232 65),(R Z4748 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1316 26),(R (R Z6730 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2240 107),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3092⟩,⟨⟨(R u26 Z473 26),(R Z5054 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u93 Z1517 93),Z6962,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2435,(R (R Z7848 u64 64) u128 128),Z2435,Z2435⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5165 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,(R Z7223 u118 118),Z1782,Z1782⟩,Z2654,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4183 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1144 u88 88) u118 118),Z5869,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2064,Z7412,Z2064,Z2064⟩,(R u113 Z2921 113)⟩,⟨⟨Z289,Z4782,Z289,Z289⟩,⟨Z1391,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1391,Z1391⟩,⟨(R u107 Z2273 107),(R Z7728 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z559 u76 76),(R (R Z5078 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u23 Z1592 23),(R (R Z7008 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2508 113),Z3615⟩,⟨⟨(R Z984 u87 87),(R (R Z5181 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1856,(R (R Z7271 u64 64) u128 128),Z1856,Z1856⟩,Z2674,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4312,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2179,Z7459,Z2179,Z2179⟩,Z2984⟩,⟨⟨Z335,(R (R (R Z4906 u14 14) u76 76) u78 78),Z335,Z335⟩,⟨(R u26 Z1426 26),(R (R Z6868 u64 64) u128 128),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2316 109),(R Z7763 u118 118),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5097 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2526 49),Z3680⟩,⟨⟨Z1004,Z5274,Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R (R Z7303 u16 16) u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2746,Z4012⟩⟩,⟨⟨⟨Z173,Z4624,Z173,Z173⟩,⟨(R u24 Z1219 24),Z6552,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u43 Z2222 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z380,(R Z4946 u76 76),Z380,Z380⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z6919 u16 16),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2337 45),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3322⟩,⟨⟨Z812,(R (R Z5149 u14 14) u78 78),Z812,Z812⟩,⟨Z1743,(R Z7177 u16 16),Z1743,Z1743⟩,(R u113 Z2604 113),Z3760⟩,⟨⟨(R Z1038 u88 88),(R Z5667 u27 27),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R Z7328 u16 16) u118 118),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,(R u23 Z2807 23),(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4150 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z5691 u27 27),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2017,(R Z7348 u16 16),Z2017,Z2017⟩,Z2821⟩,⟨⟨(R Z189 u76 76),Z4684,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2227 107),(R Z7584 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4992 u27 27) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1498 93),Z6933,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5154 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1769,(R Z7186 u16 16),Z1769,Z1769⟩,(R u113 Z2616 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4172 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1111 24),Z5807,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2053,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2053,Z2053⟩,(R u24 Z2853 24)⟩,⟨⟨Z263,(R (R Z4758 u14 14) u78 78),Z263,Z263⟩,⟨(R u26 Z1321 26),Z6754,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2245 43),(R (R Z7632 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5064 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1534,Z6982,Z1534,Z1534⟩,(R (R Z2460 u16 16) u64 64),Z3467⟩,⟨⟨Z922,(R (R Z5170 u14 14) u78 78),Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R Z7247 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2663,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4208 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z6048,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2069,(R (R Z7422 u64 64) u128 128),Z2069,Z2069⟩,Z2946⟩,⟨⟨(R Z298 u78 78),Z4872,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1401,(R (R Z6792 u64 64) u128 128),Z1401,Z1401⟩,⟨(R u45 Z2299 45),(R (R Z7740 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R Z588 u16 16),(R (R Z5083 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1605,(R (R Z7030 u64 64) u128 128),Z1605,Z1605⟩,(R u113 Z2513 113),Z3632⟩,⟨⟨(R u24 Z990 24),(R (R Z5186 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1866,Z7284,Z1866,Z1866⟩,Z2679,Z3884⟩⟩,⟨⟨⟨Z149,(R Z4506 u27 27),Z149,Z149⟩,⟨(R u24 (R u23 Z1207 23) 24),Z6332,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2201,(R (R Z7482 u64 64) u128 128),Z2201,Z2201⟩,(R Z2995 u90 90)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4914 u14 14) u76 76) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1431,(R Z6895 u104 104),Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R Z7778 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3211⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5128 u14 14) u27 27) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z7139 u104 104),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨Z1018,(R Z5353 u27 27),Z1018,Z1018⟩,⟨Z1955,(R Z7311 u16 16),Z1955,Z1955⟩,Z2754,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4157 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1097 24),Z5768,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2022,(R Z7357 u16 16),Z2022,Z2022⟩,(R Z2835 u87 87)⟩,⟨⟨(R Z193 u76 76),Z4712,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1309 26),(R (R Z6712 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2232 107),Z7598,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4999 u27 27) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),(R Z6942 u118 118),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7834 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5158 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z7192,Z1774,Z1774⟩,Z2645,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4176 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z5828,Z1115,Z1115⟩,⟨Z2057,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R (R (R Z2887 u104 104) u118 118) u128 128)⟩,⟨⟨(R Z271 u14 14),(R (R Z4762 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1325 26),(R Z6765 u16 16),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2249 43),(R (R Z7696 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩,⟨⟨Z512,(R (R Z5068 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1554 93),Z6992,(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R (R Z2485 u104 104) u128 128),Z3496⟩,⟨⟨Z932,(R (R Z5174 u14 14) u78 78),Z932,Z932⟩,⟨Z1837,Z7252,Z1837,Z1837⟩,Z2667,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z6088 u118 118),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7443 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u26 Z2962 26)⟩,⟨⟨Z309,Z4887,Z309,Z309⟩,⟨Z1409,(R (R Z6847 u64 64) u128 128),Z1409,Z1409⟩,⟨(R u45 Z2307 45),(R (R Z7753 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z618,(R (R Z5087 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1614 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2518 113),Z3641⟩,⟨⟨(R u24 Z995 24),(R (R Z5190 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1885 u104 104),(R (R (R Z7289 u64 64) u118 118) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2718 113),(R (R Z3977 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z4576,Z159,Z159⟩,⟨(R u24 Z1212 24),Z6364,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2205,(R (R Z7488 u64 64) u128 128),Z2205,Z2205⟩,Z2999⟩,⟨⟨Z353,(R (R (R Z4918 u14 14) u76 76) u78 78),Z353,Z353⟩,⟨Z1446,Z6907,Z1446,Z1446⟩,⟨(R u109 Z2328 109),(R (R Z7790 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z758,(R (R (R Z5132 u14 14) u27 27) u78 78),Z758,Z758⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z7157 u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,(R u113 Z2556 113),Z3715⟩,⟨⟨Z1025,(R Z5445 u27 27),Z1025,Z1025⟩,⟨Z1964,(R Z7317 u16 16),Z1964,Z1964⟩,Z2760,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4164 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5781,Z1102,Z1102⟩,⟨(R Z2043 u104 104),(R Z7365 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z226 65),Z4732,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1313 26),Z6717,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2237 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z455,(R Z5036 u76 76),Z455,Z455⟩,⟨(R u93 Z1514 93),(R (R Z6958 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5162 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R Z7211 u118 118),Z1779,Z1779⟩,Z2650,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4180 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5857,Z1138,Z1138⟩,⟨Z2061,Z7401,Z2061,Z2061⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z277,(R (R Z4766 u14 14) u78 78),Z277,Z277⟩,⟨Z1388,(R Z6770 u16 16),Z1388,Z1388⟩,⟨(R u107 Z2269 107),(R Z7723 u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5072 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1580 23),Z7002,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2505 49),Z3546⟩,⟨⟨Z970,(R (R Z5178 u14 14) u78 78),Z970,Z970⟩,⟨Z1849,(R Z7261 u118 118),Z1849,Z1849⟩,Z2671,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z6236 u16 16),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2176,Z7451,Z2176,Z2176⟩,Z2975⟩,⟨⟨Z330,Z4901,Z330,Z330⟩,⟨Z1413,(R Z6857 u104 104),Z1413,Z1413⟩,⟨(R u45 Z2311 45),(R Z7759 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3191⟩,⟨⟨(R u109 Z659 109),(R (R Z5094 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u24 Z1627 24),(R Z7057 u16 16),(R u24 Z1627 24),(R u24 Z1627 24)⟩,(R u49 Z2523 49),Z3656⟩,⟨⟨(R u24 Z1000 24),Z5213,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1892 45),(R Z7297 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2726 113),Z3984⟩⟩,⟨⟨⟨Z165,Z4612,Z165,Z165⟩,⟨(R u24 Z1216 24),(R Z6520 u118 118),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u43 Z2213 43),Z7526,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u24 Z365 24),(R Z4928 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1461 u90 90),(R (R Z6916 u64 64) u128 128),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2332 45),(R (R Z7796 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z775,(R (R (R Z5136 u14 14) u27 27) u78 78),Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7173 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2579 49),Z3756⟩,⟨⟨Z1035,Z5499,Z1035,Z1035⟩,⟨(R (R Z1990 u104 104) u118 118),(R Z7322 u16 16),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,(R u23 Z2796 23),(R (R Z4126 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4168 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),Z5791,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2048,(R Z7372 u16 16),Z2048,Z2048⟩,(R u24 Z2844 24)⟩,⟨⟨(R u65 Z233 65),(R (R Z4751 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1317 26),(R Z6732 u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2241 107),(R Z7623 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3093⟩,⟨⟨(R u26 Z475 26),(R (R Z5057 u14 14) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1518 93),Z6964,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7850 u64 64) u118 118) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3462⟩,⟨⟨Z883,(R (R Z5166 u14 14) u78 78),Z883,Z883⟩,⟨Z1784,(R (R Z7226 u64 64) u128 128),Z1784,Z1784⟩,Z2659,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4184 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1145 u88 88) u118 118),Z5972,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z2065,Z7413,Z2065,Z2065⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z294 u78 78),Z4793,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1393,Z6779,Z1393,Z1393⟩,⟨(R u107 Z2274 107),(R (R (R Z7729 u64 64) u118 118) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z573,(R (R Z5079 u14 14) u78 78),Z573,Z573⟩,⟨(R u93 Z1599 93),(R (R Z7015 u64 64) u128 128),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u113 Z2509 113),Z3616⟩,⟨⟨(R Z985 u87 87),(R (R Z5182 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1858,(R Z7272 u104 104),Z1858,Z1858⟩,Z2675,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4476 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨Z2197,(R (R Z7460 u64 64) u128 128),Z2197,Z2197⟩,Z2986⟩,⟨⟨Z341,(R (R (R (R Z4909 u14 14) u27 27) u76 76) u78 78),Z341,Z341⟩,⟨(R u26 Z1427 26),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2317 109),(R Z7764 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z724,(R (R Z5098 u14 14) u78 78),Z724,Z724⟩,⟨Z1652,(R (R Z7081 u64 64) u128 128),Z1652,Z1652⟩,(R u49 Z2527 49),Z3683⟩,⟨⟨(R u24 Z1006 24),Z5275,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1930 109),(R Z7305 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2748,Z4016⟩⟩,⟨⟨⟨Z179,Z4636,Z179,Z179⟩,⟨(R u24 Z1220 24),(R Z6556 u118 118),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u43 Z2223 43),(R (R Z7551 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z381,(R Z4949 u76 76),Z381,Z381⟩,⟨(R u93 Z1493 93),(R Z6923 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R Z7813 u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩,⟨⟨Z813,(R (R Z5150 u14 14) u78 78),Z813,Z813⟩,⟨Z1754,(R Z7178 u16 16),Z1754,Z1754⟩,(R u113 Z2605 113),Z3761⟩,⟨⟨(R Z1040 u88 88),(R Z5669 u27 27),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1994 u118 118),(R Z7330 u16 16),(R Z1994 u118 118),(R Z1994 u118 118)⟩,Z2815,(R (R (R Z4141 u14 14) u27 27) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27627 ok27627)
