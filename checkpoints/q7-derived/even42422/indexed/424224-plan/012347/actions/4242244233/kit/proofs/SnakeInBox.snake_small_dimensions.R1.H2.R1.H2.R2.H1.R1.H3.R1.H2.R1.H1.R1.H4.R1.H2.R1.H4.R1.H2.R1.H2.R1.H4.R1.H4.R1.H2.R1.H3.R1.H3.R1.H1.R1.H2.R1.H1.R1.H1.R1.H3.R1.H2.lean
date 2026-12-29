import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29154 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218465) (lf 3589) (lf 3589)) (node (lf 15692244011652) (lf 14588963235864) (lf 15692244011652) (lf 15692244011652)) (node (lf 31325523593) (lf 27699232846) (lf 31325523593) (lf 31325523593)) (node (lf 8741766846058664) (lf 9776970865676) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27017945737) (lf 51167260) (lf 27017945737) (lf 27017945737)) (node (lf 29123111) (lf 33336389660) (lf 29123111) (lf 29123111)) (node (lf 13040393801) (lf 15346760174604) (lf 13040393801) (lf 13040393801)) (node (lf 16271059509) (lf 22026412068) (lf 16271059509) (lf 16271059509))) (node (node (lf 10876100105) (lf 8876926486720528) (lf 10876100105) (lf 10876100105)) (node (lf 16791892478100) (lf 8738252460682270) (lf 16791892478100) (lf 16791892478100)) (node (lf 126663) (lf 15347303863334) (lf 126663) (lf 126663)) (node (lf 129661) (lf 14317562913840) (lf 129661) (lf 129661))) (node (node (lf 78361) (lf 12527360030744) (lf 78361) (lf 78361)) (node (lf 34007775917) (lf 17066903007286) (lf 34007775917) (lf 34007775917)) (node (lf 65119) (lf 34418262072) (lf 65119) (lf 65119)) (node (lf 220447) (lf 9023582441102416) (lf 220447) (lf 220447)))) (node (node (node (lf 9703941) (lf 215971) (lf 9703941) (lf 9703941)) (node (lf 7661178405) (lf 17063668104220) (lf 7661178405) (lf 7661178405)) (node (lf 54368971) (lf 14183080959048) (lf 54368971) (lf 54368971)) (node (lf 61708973) (lf 17611010105356) (lf 61708973) (lf 61708973))) (node (node (lf 40705675) (lf 26213940254) (lf 40705675) (lf 40705675)) (node (lf 25129) (lf 17070110579740) (lf 25129) (lf 25129)) (node (lf 28105872017) (lf 15346492262414) (lf 28105872017) (lf 28105872017)) (node (lf 33484548789) (lf 7331290688813092) (lf 33484548789) (lf 33484548789))) (node (node (lf 19498866824) (lf 5921851526102032) (lf 19498866824) (lf 19498866824)) (node (lf 16930540709030) (lf 8880226900676638) (lf 16930540709030) (lf 16930540709030)) (node (lf 65385173) (lf 28364529706) (lf 65385173) (lf 65385173)) (node (lf 6886012574028586078) (lf 15970863194160) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 41760403) (lf 7188490004479000) (lf 41760403) (lf 41760403)) (node (lf 34410429628) (lf 45153376) (lf 34410429628) (lf 34410429628)) (node (lf 118467) (lf 17622171189328) (lf 118467) (lf 118467)) (lf 202035))) (node (node (node (lf 51726981) (lf 221567) (lf 51726981) (lf 51726981)) (node (lf 14105727497) (lf 24472742940) (lf 14105727497) (lf 14105727497)) (node (lf 53843653) (lf 17345795389524) (lf 53843653) (lf 53843653)) (node (lf 32139496654) (lf 16374323245070) (lf 32139496654) (lf 32139496654))) (node (node (lf 23257750149) (lf 33337213048) (lf 23257750149) (lf 23257750149)) (node (lf 8202250803) (lf 7048440515153950) (lf 8202250803) (lf 8202250803)) (node (lf 6128138514200037396) (lf 14522665423892) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874167) (lf 14315952300070) (lf 64874167) (lf 64874167))) (node (node (lf 11416121877) (lf 13767018582032) (lf 11416121877) (lf 11416121877)) (node (lf 50166451) (lf 17338547093534) (lf 50166451) (lf 50166451)) (node (lf 114397) (lf 58486832) (lf 114397) (lf 114397)) (node (lf 34560406209) (lf 13081949796408) (lf 34560406209) (lf 34560406209))) (node (node (lf 15281266963606) (lf 14041898588184) (lf 15281266963606) (lf 15281266963606)) (node (lf 28641168005) (lf 8740316997789748) (lf 28641168005) (lf 28641168005)) (node (lf 117413) (lf 7328125834763272) (lf 117413) (lf 117413)) (lf 204101))) (node (node (node (lf 9808654857) (lf 14594741413912) (lf 9808654857) (lf 9808654857)) (node (lf 25412589221) (lf 17341499861020) (lf 25412589221) (lf 25412589221)) (node (lf 6020685853485730830) (lf 14523736024072) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25305976197200) (lf 6697969839011860) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 27824824975) (lf 33337176160) (lf 27824824975) (lf 27824824975)) (node (lf 8201194005) (lf 23126932510) (lf 8201194005) (lf 8201194005)) (node (lf 42567) (lf 15347303339044) (lf 42567) (lf 42567)) (node (lf 34559355625) (lf 9021515219640358) (lf 34559355625) (lf 34559355625))) (node (node (lf 14592727393412) (lf 7191375148781584) (lf 14592727393412) (lf 14592727393412)) (node (lf 17205419922586) (lf 25813893160) (lf 17205419922586) (lf 17205419922586)) (node (lf 25475669) (lf 14527773581362) (lf 25475669) (lf 25475669)) (node (lf 199949) (lf 8177093236006972) (lf 199949) (lf 199949))) (node (node (lf 22051) (lf 14044582942744) (lf 22051) (lf 22051)) (node (lf 8106588688450694) (lf 14180665039926) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 119401) (lf 12937530994696) (lf 119401) (lf 119401)) (lf 212309)))) (node (node (node (node (lf 71301) (lf 205711) (lf 71301) (lf 71301)) (node (lf 5299825683971458054) (lf 17062864416792) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 29178038921) (lf 28504539220) (lf 29178038921) (lf 29178038921)) (node (lf 29152811) (lf 5850795049756684) (lf 29152811) (lf 29152811))) (node (node (lf 7047339141565572) (lf 13422887981086) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16537127) (lf 14595394670620) (lf 16537127) (lf 16537127)) (node (lf 13040393745) (lf 29967278092) (lf 13040393745) (lf 13040393745)) (node (lf 6705586425683814452) (lf 16377276031012) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 6581131785) (lf 23123212304) (lf 6581131785) (lf 6581131785)) (node (lf 7664854567) (lf 14044584515614) (lf 7664854567) (lf 7664854567)) (node (lf 111193) (lf 28363485222) (lf 111193) (lf 111193)) (node (lf 13378874296035388) (lf 31165804592) (lf 13378874296035388) (lf 13378874296035388))) (node (node (lf 14955017) (lf 14176633763864) (lf 14955017) (lf 14955017)) (node (lf 16543263) (lf 50419808) (lf 16543263) (lf 16543263)) (node (lf 25473617) (lf 15971287879740) (lf 25473617) (lf 25473617)) (lf 204069))) (node (node (node (lf 9710085) (lf 201607) (lf 9710085) (lf 9710085)) (node (lf 6587436553) (lf 12392068042780) (lf 6587436553) (lf 6587436553)) (node (lf 8247326714725514) (lf 26876624968) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66427565) (lf 8600948529221644) (lf 66427565) (lf 66427565))) (node (node (lf 53302923) (lf 26222880820) (lf 53302923) (lf 53302923)) (node (lf 10774259140945442) (lf 17070915889180) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 28105609360) (lf 15347297571854) (lf 28105609360) (lf 28105609360)) (node (lf 8883537143515348) (lf 8177090014781476) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 27955371144) (lf 13215383698448) (lf 27955371144) (lf 27955371144)) (node (lf 7664855593) (lf 8739764289181726) (lf 7664855593) (lf 7664855593)) (node (lf 65385113) (lf 29975146538) (lf 65385113) (lf 65385113)) (node (lf 6885977045520137278) (lf 17623358165040) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 79499) (lf 8736602387921944) (lf 79499) (lf 79499)) (node (lf 35395) (lf 13769712373812) (lf 35395) (lf 35395)) (node (lf 16661580728514) (lf 17623383081064) (lf 16661580728514) (lf 16661580728514)) (lf 214327))) (node (node (node (lf 37556871) (lf 26222862352) (lf 37556871) (lf 37556871)) (node (lf 31317118601) (lf 27693980700) (lf 31317118601) (lf 31317118601)) (node (lf 54893253) (lf 17350627227768) (lf 54893253) (lf 54893253)) (node (lf 62770382) (lf 6625951826855956) (lf 62770382) (lf 62770382))) (node (node (lf 14038137640068) (lf 14183106911304) (lf 14038137640068) (lf 14038137640068)) (node (lf 8201201189) (lf 8737290388000798) (lf 8201201189) (lf 8201201189)) (node (lf 32941386389) (lf 28358766612) (lf 32941386389) (lf 32941386389)) (node (lf 17345866345) (lf 12941557526566) (lf 17345866345) (lf 17345866345))) (node (node (lf 4974933053049678340) (lf 12388858357776) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 49637019) (lf 17338547632158) (lf 49637019) (lf 49637019)) (node (lf 113307) (lf 28371355696) (lf 113307) (lf 113307)) (node (lf 67498176) (lf 17617452562488) (lf 67498176) (lf 67498176))) (node (node (lf 8141337) (lf 17065555587096) (lf 8141337) (lf 8141337)) (node (lf 7473132551373956) (lf 17066622513204) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 9018487536109576) (lf 118375) (lf 118375)) (lf 216393))) (node (node (node (lf 4758337233298133508) (lf 26212367384) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 45438605) (lf 14043220831260) (lf 45438605) (lf 45438605)) (node (lf 32132931215) (lf 14525346642952) (lf 32132931215) (lf 32132931215)) (node (lf 25305974612016) (lf 8386957150813204) (lf 25305974612016) (lf 25305974612016))) (node (node (lf 7258857692533894) (lf 33874050172) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25414690469) (lf 7260371382986782) (lf 25414690469) (lf 25414690469)) (node (lf 6165082517612825622) (lf 29973573668) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17625670871272) (lf 17615036637226) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 14430743) (lf 14175564766224) (lf 14430743) (lf 14430743)) (node (lf 16793233949) (lf 13766469128232) (lf 16793233949) (lf 16793233949)) (node (lf 24422989) (lf 17620552712242) (lf 24422989) (lf 24422989)) (node (lf 199957) (lf 9023167439884348) (lf 199957) (lf 199957))) (node (node (lf 10280713976038404) (lf 17068239941656) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 9816541705) (lf 24460705846) (lf 9816541705) (lf 9816541705)) (node (lf 27562537) (lf 7331286930716680) (lf 27562537) (lf 27562537)) (lf 221525)))) (node (node (node (node (lf 75399) (lf 218023) (lf 75399) (lf 75399)) (node (lf 31052353159) (lf 12390725860380) (lf 31052353159) (lf 31052353159)) (node (lf 8177645701663940) (lf 33336389728) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 120523) (lf 6625950753114124) (lf 120523) (lf 120523))) (node (node (lf 7048439728771716) (lf 26222869534) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 29120015) (lf 26876612636) (lf 29120015) (lf 29120015)) (node (lf 25469517) (lf 14526153000972) (lf 25469517) (lf 25469517)) (node (lf 34021435093) (lf 8386134664569892) (lf 34021435093) (lf 34021435093))) (node (node (lf 10884489741) (lf 13763241588752) (lf 10884489741) (lf 10884489741)) (node (lf 5588619561984091158) (lf 17068241514526) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 14526159816742) (lf 23374361) (lf 23374361)) (node (lf 34560407285) (lf 15968178829360) (lf 34560407285) (lf 34560407285))) (node (node (lf 20574709896) (lf 17337741752344) (lf 20574709896) (lf 20574709896)) (node (lf 50691767) (lf 26888683592) (lf 50691767) (lf 50691767)) (node (lf 58987) (lf 16795921606716) (lf 58987) (lf 58987)) (lf 197931))) (node (node (node (lf 39129733) (lf 215421) (lf 39129733) (lf 39129733)) (node (lf 14103629321) (lf 14041341775900) (lf 14103629321) (lf 14103629321)) (node (lf 12502469133) (lf 17344721109068) (lf 12502469133) (lf 12502469133)) (node (lf 33884313772) (lf 6626088460504078) (lf 33884313772) (lf 33884313772))) (node (node (lf 9431338016052228) (lf 26222881846) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 32662973107) (lf 33855422492) (lf 32662973107) (lf 32662973107)) (node (lf 109267) (lf 29967806478) (lf 109267) (lf 109267)) (node (lf 8883330578753716) (lf 9023164218658852) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 13383187) (lf 7469963909544976) (lf 13383187) (lf 13383187)) (node (lf 16255315497) (lf 8739901728136222) (lf 16255315497) (lf 16255315497)) (node (lf 47643) (lf 14527771484202) (lf 47643) (lf 47643)) (node (lf 17347443297) (lf 16379155083314) (lf 17347443297) (lf 17347443297))) (node (node (lf 16005645) (lf 6344752262828056) (lf 16005645) (lf 16005645)) (node (lf 100933) (lf 25817038900) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 17624993693812) (lf 30722597) (lf 30722597)) (lf 205113))) (node (node (node (lf 39657095) (lf 26212317208) (lf 39657095) (lf 39657095)) (node (lf 15965644998792) (lf 33868019740) (lf 15965644998792) (lf 15965644998792)) (node (lf 58038981) (lf 14519709476872) (lf 58038981) (lf 58038981)) (node (lf 29151793) (lf 6626364143719444) (lf 29151793) (lf 29151793))) (node (node (lf 10611335695) (lf 14183643782220) (lf 10611335695) (lf 10611335695)) (node (lf 15717393957) (lf 25814973470) (lf 15717393957) (lf 15717393957)) (node (lf 8600134121530516) (lf 15971277393940) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770117435480) (lf 6697972254930982) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 24333593221) (lf 13769702936592) (lf 24333593221) (lf 24333593221)) (node (lf 65896115) (lf 13218342791208) (lf 65896115) (lf 65896115)) (node (lf 108235) (lf 31999188016) (lf 108235) (lf 108235)) (node (lf 205711) (lf 16383181627448) (lf 205711) (lf 205711))) (node (node (lf 25443865) (lf 7049264343574552) (lf 25443865) (lf 25443865)) (node (lf 101959) (lf 14182029761590) (lf 101959) (lf 101959)) (node (lf 64869095) (lf 7329775102217224) (lf 64869095) (lf 64869095)) (lf 216397))) (node (node (node (lf 22722974343) (lf 51206172) (lf 22722974343) (lf 22722974343)) (node (lf 49633933) (lf 17066889341980) (lf 49633933) (lf 49633933)) (node (lf 8389164252632262) (lf 15972884860936) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65923827) (lf 9023986704902164) (lf 65923827) (lf 65923827))) (node (node (lf 14177456166022) (lf 6343651677450256) (lf 14177456166022) (lf 14177456166022)) (node (lf 32930883221) (lf 8878852511131678) (lf 32930883221) (lf 32930883221)) (node (lf 126681) (lf 14527769911332) (lf 126681) (lf 126681)) (node (lf 17625670340824) (lf 8386822664648746) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 40185479) (lf 17336668045328) (lf 40185479) (lf 40185479)) (node (lf 50690741) (lf 8740315387177000) (lf 50690741) (lf 50690741)) (node (lf 24418845) (lf 28374507576) (lf 24418845) (lf 24418845)) (node (lf 214297) (lf 9021518440865854) (lf 214297) (lf 214297))) (node (node (lf 23264053893) (lf 13764321644568) (lf 23264053893) (lf 23264053893)) (node (lf 14112033289) (lf 26893926472) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 7331836686534664) (lf 31333388969) (lf 31333388969)) (lf 218455)))) (node (node (node (node (lf 99987) (lf 203659) (lf 99987) (lf 99987)) (node (lf 15829951401606) (lf 14039999593500) (lf 15829951401606) (lf 15829951401606)) (node (lf 8177645701663880) (lf 33336392824) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772907) (lf 6626088192068620) (lf 62772907) (lf 62772907))) (node (node (lf 37558923) (lf 14594742986782) (lf 37558923) (lf 37558923)) (node (lf 10633247847371790) (lf 17344721098780) (lf 10633247847371790) (lf 10633247847371790)) (node (lf 21271057) (lf 16795909023756) (lf 21271057) (lf 21271057)) (node (lf 34022484693) (lf 15964957601828) (lf 34022484693) (lf 34022484693))) (node (node (lf 19499129481) (lf 19352533008) (lf 19499129481) (lf 19499129481)) (node (lf 33199842983) (lf 7261745772531742) (lf 33199842983) (lf 33199842983)) (node (lf 31765065) (lf 16385209588774) (lf 31765065) (lf 31765065)) (node (lf 34560404157) (lf 16380765699120) (lf 34560404157) (lf 34560404157))) (node (node (lf 29031214216) (lf 6344065068055576) (lf 29031214216) (lf 29031214216)) (node (lf 25819966622) (lf 28499296340) (lf 25819966622) (lf 25819966622)) (node (lf 124645) (lf 17622168043588) (lf 124645) (lf 124645)) (lf 210223))) (node (node (node (lf 43326085) (lf 213375) (lf 43326085) (lf 43326085)) (node (lf 7661177353) (lf 17065010286620) (lf 7661177353) (lf 7661177353)) (node (lf 11687544482993164) (lf 27681931342) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 33349199) (lf 12938336296974) (lf 33349199) (lf 33349199))) (node (node (lf 9434638162336260) (lf 27431632972) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 63794867) (lf 11842340016158) (lf 63794867) (lf 63794867)) (node (lf 109141) (lf 16383592684558) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 9018903879504934) (lf 33353271) (lf 33353271))) (node (node (lf 7400970914441363) (lf 10877037722640) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16255314457) (lf 8740314044999710) (lf 16255314457) (lf 16255314457)) (node (lf 63051) (lf 16795916888106) (lf 63051) (lf 63051)) (node (lf 33880697) (lf 8597929972496434) (lf 33880697) (lf 33880697))) (node (node (lf 16530959) (lf 8737289582694424) (lf 16530959) (lf 16530959)) (node (lf 5840189336935760900) (lf 13768079740980) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196997) (lf 6624300948789256) (lf 61196997) (lf 61196997)) (lf 207165))) (node (node (node (lf 52252295) (lf 26222866456) (lf 52252295) (lf 52252295)) (node (lf 20492642436106) (lf 13768073439260) (lf 20492642436106) (lf 20492642436106)) (node (lf 7754883078391948) (lf 14522662278152) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 33870417) (lf 14313536380948) (lf 33870417) (lf 33870417))) (node (node (lf 21378702987) (lf 27700019278) (lf 21378702987) (lf 21378702987)) (node (lf 15719494197) (lf 14591655979038) (lf 15719494197) (lf 15719494197)) (node (lf 48729) (lf 17622155460628) (lf 48729) (lf 48729)) (node (lf 6777925770114281528) (lf 9020140830095398) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 12389946041476) (lf 25807601680) (lf 12389946041476) (lf 12389946041476)) (node (lf 65889963) (lf 12529526402088) (lf 65889963) (lf 65889963)) (node (lf 104091) (lf 34418262064) (lf 104091) (lf 104091)) (node (lf 200969) (lf 17624968783928) (lf 200969) (lf 200969))) (node (node (lf 25442833) (lf 12527371054104) (lf 25442833) (lf 25442833)) (node (lf 52792967) (lf 17343125714998) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 12937530990600) (lf 62770855) (lf 62770855)) (lf 216399))) (node (node (node (lf 27015844485) (lf 26894700572) (lf 27015844485) (lf 27015844485)) (node (lf 12867087) (lf 27430787100) (lf 12867087) (lf 12867087)) (node (lf 8389164117101710) (lf 15343538936844) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8813030826419378) (lf 7329778860313636) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6581132813) (lf 7258445358575632) (lf 6581132813) (lf 6581132813)) (node (lf 32930876053) (lf 7190140077239326) (lf 32930876053) (lf 32930876053)) (node (lf 108183) (lf 16385209064484) (lf 108183) (lf 108183)) (node (lf 66451179) (lf 9023577340828714) (lf 66451179) (lf 66451179))) (node (node (lf 41758343) (lf 10878086297624) (lf 41758343) (lf 41758343)) (node (lf 66419381) (lf 25817077812) (lf 66419381) (lf 66419381)) (node (lf 66435789) (lf 31999188024) (lf 66435789) (lf 66435789)) (node (lf 213279) (lf 9023168513626180) (lf 213279) (lf 213279))) (node (node (lf 24338844293) (lf 14176638508056) (lf 24338844293) (lf 24338844293)) (node (lf 5912387943877871624) (lf 14595959859276) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33481396905) (lf 9023160460562440) (lf 33481396905) (lf 33481396905)) (lf 211297))))) (node (node (node (node (node (lf 5637) (lf 220075) (lf 5637) (lf 5637)) (node (lf 15692245060228) (lf 17062862831640) (lf 15692245060228) (lf 15692245060228)) (node (lf 31327621829) (lf 17070129475662) (lf 31327621829) (lf 31327621829)) (node (lf 17073763356840) (lf 6624438924614668) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27022140041) (lf 33337176092) (lf 27022140041) (lf 27022140041)) (node (lf 16540175) (lf 33873262620) (lf 16540175) (lf 16540175)) (node (lf 21274185) (lf 14522663326732) (lf 21274185) (lf 21274185)) (node (lf 16807938645) (lf 12941289087012) (lf 16807938645) (lf 16807938645))) (node (node (lf 12853775) (lf 10464720859152) (lf 12853775) (lf 12853775)) (node (lf 16792832788628) (lf 8878989950086174) (lf 16792832788628) (lf 16792832788628)) (node (lf 102039) (lf 28363481126) (lf 102039) (lf 102039)) (node (lf 16809519677) (lf 17616110380080) (lf 16809519677) (lf 16809519677))) (node (node (lf 6564361) (lf 25809664024) (lf 6564361) (lf 6564361)) (node (lf 34006723245) (lf 26893965384) (lf 34006723245) (lf 34006723245)) (node (lf 48671) (lf 14525360274492) (lf 48671) (lf 48671)) (node (lf 198949) (lf 9023994757965904) (lf 198949) (lf 198949)))) (node (node (node (lf 5511685) (lf 219513) (lf 5511685) (lf 5511685)) (node (lf 5513169417) (lf 17338547059740) (lf 5513169417) (lf 5513169417)) (node (lf 61709003) (lf 14595397822536) (lf 61709003) (lf 61709003)) (node (lf 66439885) (lf 14312462643212) (lf 66439885) (lf 66439885))) (node (node (lf 44899979) (lf 26216546344) (lf 44899979) (lf 44899979)) (node (lf 25105) (lf 17344989535260) (lf 25105) (lf 25105)) (node (lf 28105347729) (lf 14522126978062) (lf 28105347729) (lf 28105347729)) (node (lf 34021427925) (lf 8175715625236516) (lf 34021427925) (lf 34021427925))) (node (node (lf 14313150027912) (lf 11840994163728) (lf 14313150027912) (lf 14313150027912)) (node (lf 16930540709014) (lf 13765134815262) (lf 16930540709014) (lf 16930540709014)) (node (lf 56994457) (lf 29975142442) (lf 56994457) (lf 56994457)) (node (lf 6886012574028577854) (lf 16795500060720) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 41760395) (lf 7258858749180952) (lf 41760395) (lf 41760395)) (node (lf 34410429628) (lf 33868020860) (lf 34410429628) (lf 34410429628)) (node (lf 124651) (lf 16386429344872) (lf 124651) (lf 124651)) (lf 205107))) (node (node (node (lf 6907426824589445) (lf 13420736819216) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14107824649) (lf 50419740) (lf 14107824649) (lf 14107824649)) (node (lf 27567950477) (lf 17350626701408) (lf 27567950477) (lf 27567950477)) (node (lf 62772454) (lf 7331287736023054) (lf 62772454) (lf 62772454))) (node (node (lf 27552717445) (lf 33874083964) (lf 27552717445) (lf 27552717445)) (node (lf 7664330277) (lf 7189178004557854) (lf 7664330277) (lf 7664330277)) (node (lf 6128983214411523092) (lf 28358762516) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 15965226033190) (lf 64868023) (lf 64868023))) (node (node (lf 11422413333) (lf 14179335445520) (lf 11422413333) (lf 11422413333)) (node (lf 50166443) (lf 21239480350) (lf 50166443) (lf 50166443)) (node (lf 113363) (lf 28369254448) (lf 113363) (lf 113363)) (node (lf 67500280) (lf 15968178829368) (lf 67500280) (lf 67500280))) (node (node (lf 15281266963598) (lf 14179337542680) (lf 15281266963598) (lf 15281266963598)) (node (lf 30791801541) (lf 17066620928052) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 7328538151626760) (lf 64342725) (lf 64342725)) (lf 209221))) (node (node (node (lf 4757210232804084740) (lf 26212352024) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 23264578189) (lf 24192247836) (lf 23264578189) (lf 23264578189)) (node (lf 6020685853350202382) (lf 28355620872) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 25305976197168) (lf 8386819711858708) (lf 25305976197168) (lf 25305976197168))) (node (node (lf 27824823947) (lf 33874049120) (lf 27824823947) (lf 27824823947)) (node (lf 15719492133) (lf 6415946446563358) (lf 15719492133) (lf 15719492133)) (node (lf 60999) (lf 29973569572) (lf 60999) (lf 60999)) (node (lf 34559355609) (lf 9023576803957798) (lf 34559355609) (lf 34559355609))) (node (node (lf 14592728181380) (lf 13763247902736) (lf 14592728181380) (lf 14592728181380)) (node (lf 17205148865690) (lf 17068244135976) (lf 17205148865690) (lf 17205148865690)) (node (lf 25475661) (lf 15971285258290) (lf 25475661) (lf 25475661)) (node (lf 203021) (lf 8388199470112828) (lf 203021) (lf 203021))) (node (node (lf 26147) (lf 14182021897240) (lf 26147) (lf 26147)) (node (lf 102985) (lf 14592981903414) (lf 102985) (lf 102985)) (node (lf 27577897) (lf 14311925772296) (lf 27577897) (lf 27577897)) (lf 214357)))) (node (node (node (node (lf 75397) (lf 211313) (lf 75397) (lf 75397)) (node (lf 24606232199) (lf 17337742325784) (lf 24606232199) (lf 24606232199)) (node (lf 31325522569) (lf 17070934782036) (lf 31325522569) (lf 31325522569)) (node (lf 28087851) (lf 10189285632012) (lf 28087851) (lf 28087851))) (node (node (lf 7048438653193348) (lf 26217626654) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 11292175) (lf 26868748316) (lf 11292175) (lf 11292175)) (node (lf 21274129) (lf 28356669452) (lf 21274129) (lf 21274129)) (node (lf 34022484723) (lf 17614231330852) (lf 34022484723) (lf 34022484723))) (node (node (lf 10876099081) (lf 12388846811152) (lf 10876099081) (lf 10876099081)) (node (lf 8470687271) (lf 14182023470110) (lf 8470687271) (lf 8470687271)) (node (lf 25473621) (lf 29974097958) (lf 25473621) (lf 25473621)) (node (lf 6849983639570135100) (lf 31972683824) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 5047131659050690568) (lf 14588952197144) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33324599) (lf 33336416376) (lf 33324599) (lf 33324599)) (node (lf 6345578553394901072) (lf 15972898492476) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 207141))) (node (node (node (lf 18098693) (lf 211325) (lf 18098693) (lf 18098693)) (node (lf 14105727527) (lf 12529507520540) (lf 14105727527) (lf 14105727527)) (node (lf 105037) (lf 14183617829964) (lf 105037) (lf 105037)) (node (lf 33884326092) (lf 9023160997433356) (lf 33884326092) (lf 33884326092))) (node (node (lf 7118946179815563) (lf 14594748753972) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 5516420680164066322) (lf 17345794844700) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105085072) (lf 29967802382) (lf 28105085072) (lf 28105085072)) (node (lf 8883537143515316) (lf 8599302482993188) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 27955370120) (lf 7047751441333264) (lf 27955370120) (lf 27955370120)) (node (lf 7664855577) (lf 14040012724254) (lf 7664855577) (lf 7664855577)) (node (lf 48733) (lf 14525087119402) (lf 48733) (lf 48733)) (node (lf 131713) (lf 17624163474480) (lf 131713) (lf 131713))) (node (node (lf 16005659) (lf 8877339877325848) (lf 16005659) (lf 16005659)) (node (lf 101059) (lf 14044590282804) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 16799551514734) (lf 27576901) (lf 27576901)) (lf 220471))) (node (node (node (lf 39654023) (lf 19352536592) (lf 39654023) (lf 39654023)) (node (lf 31317117577) (lf 28499290140) (lf 31317117577) (lf 31317117577)) (node (lf 28105345677) (lf 55361072) (lf 28105345677) (lf 28105345677)) (node (lf 32139496654) (lf 9018489146722324) (lf 32139496654) (lf 32139496654))) (node (node (lf 14041895736452) (lf 14595423774792) (lf 14041895736452) (lf 14041895736452)) (node (lf 8201201173) (lf 11566111543326) (lf 8201201173) (lf 8201201173)) (node (lf 32939281045) (lf 14525081352212) (lf 32939281045) (lf 32939281045)) (node (lf 17345866297) (lf 14315952304166) (lf 17345866297) (lf 17345866297))) (node (node (lf 24333593235) (lf 13218604936208) (lf 24333593235) (lf 24333593235)) (node (lf 65895091) (lf 25814978600) (lf 65895091) (lf 65895091)) (node (lf 114379) (lf 28374507568) (lf 114379) (lf 114379)) (node (lf 34560143552) (lf 16380765699128) (lf 34560143552) (lf 34560143552))) (node (node (lf 8141329) (lf 17340433496088) (lf 8141329) (lf 8141329)) (node (lf 8036082504795268) (lf 17341500422196) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31252071) (lf 11425699351560) (lf 31252071) (lf 31252071)) (lf 211277))) (node (node (node (lf 20573393543) (lf 26213891100) (lf 20573393543) (lf 20573393543)) (node (lf 25412586125) (lf 14180660309020) (lf 25412586125) (lf 25412586125)) (node (lf 32132404935) (lf 14527762571272) (lf 32132404935) (lf 32132404935)) (node (lf 124531) (lf 9021512803721236) (lf 124531) (lf 124531))) (node (node (lf 14175577117830) (lf 10464695169040) (lf 14175577117830) (lf 14175577117830)) (node (lf 32932981427) (lf 7471477617092638) (lf 32932981427) (lf 32932981427)) (node (lf 111315) (lf 14525085546532) (lf 111315) (lf 111315)) (node (lf 17625670871256) (lf 9019454172193834) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 14433815) (lf 14175572630544) (lf 14433815) (lf 14433815)) (node (lf 42428819484) (lf 14041347037224) (lf 42428819484) (lf 42428819484)) (node (lf 32815701) (lf 17622163324978) (lf 32815701) (lf 32815701)) (node (lf 202005) (lf 9023579756747836) (lf 202005) (lf 202005))) (node (node (lf 5263726380768838660) (lf 17343117850648) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 14112034313) (lf 14045667170376) (lf 14112034313) (lf 14112034313)) (node (lf 16267907625) (lf 8175711867140104) (lf 16267907625) (lf 16267907625)) (lf 210263)))) (node (node (node (node (lf 99975) (lf 219505) (lf 99975) (lf 99975)) (node (lf 24471752326) (lf 12528165338140) (lf 24471752326) (lf 24471752326)) (node (lf 7614145052117128) (lf 33873262688) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120491) (lf 8174063136557068) (lf 120491) (lf 120491))) (node (node (lf 3938827) (lf 13770109259806) (lf 3938827) (lf 3938827)) (node (lf 29130279) (lf 14595931543580) (lf 29130279) (lf 29130279)) (node (lf 21273105) (lf 15971275296780) (lf 21273105) (lf 21273105)) (node (lf 34021435061) (lf 8597240898675748) (lf 34021435061) (lf 34021435061))) (node (node (lf 12853769) (lf 14038120544272) (lf 12853769) (lf 12853769)) (node (lf 5588619561984085014) (lf 17343119423518) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 25473609) (lf 15352404156454) (lf 25473609) (lf 25473609)) (node (lf 67500795) (lf 16380497262640) (lf 67500795) (lf 67500795))) (node (node (lf 14863981684872) (lf 20434139160) (lf 14863981684872) (lf 14863981684872)) (node (lf 50691743) (lf 17069318926408) (lf 50691743) (lf 50691743)) (node (lf 6381115388755739682) (lf 17620555333692) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 203051))) (node (node (node (lf 43324037) (lf 219517) (lf 43324037) (lf 43324037)) (node (lf 7663276581) (lf 14178781253660) (lf 7663276581) (lf 7663276581)) (node (lf 11687544482993220) (lf 27413495884) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 33882740908) (lf 8385307078052878) (lf 33882740908) (lf 33882740908))) (node (node (lf 9434636550935556) (lf 14044993460278) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 47539859) (lf 33079324) (lf 47539859) (lf 47539859)) (node (lf 108227) (lf 14525079779342) (lf 108227) (lf 108227)) (node (lf 8883537139837108) (lf 9023576535522340) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 39660179) (lf 10877029858320) (lf 39660179) (lf 39660179)) (node (lf 16255315481) (lf 8880639217540126) (lf 16255315481) (lf 16255315481)) (node (lf 42571) (lf 15971283161130) (lf 42571) (lf 42571)) (node (lf 33881721) (lf 16791473516594) (lf 33881721) (lf 33881721))) (node (node (lf 8194894349) (lf 13216727978008) (lf 8194894349) (lf 8194894349)) (node (lf 11428729413) (lf 17068247281716) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 5005819820644360) (lf 26511909) (lf 26511909)) (lf 198973))) (node (node (node (lf 43851399) (lf 13421544225816) (lf 43851399) (lf 43851399)) (node (lf 31182900360) (lf 45153308) (lf 31182900360) (lf 31182900360)) (node (lf 29715958413) (lf 15346490689544) (lf 29715958413) (lf 29715958413)) (node (lf 33873489) (lf 12251944214548) (lf 33873489) (lf 33873489))) (node (node (lf 20718095) (lf 27431583820) (lf 20718095) (lf 20718095)) (node (lf 15717393941) (lf 13767022252062) (lf 15717393941) (lf 15717393941)) (node (lf 8599858840176788) (lf 16383594257428) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117435448) (lf 7331290957248550) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 28628560517) (lf 14044580845584) (lf 28628560517) (lf 28628560517)) (node (lf 50157211) (lf 12392079583272) (lf 50157211) (lf 50157211)) (node (lf 128723) (lf 32002333744) (lf 128723) (lf 128723)) (node (lf 220075) (lf 17620136927288) (lf 220075) (lf 220075))) (node (node (lf 25443857) (lf 12389932099608) (lf 25443857) (lf 25443857)) (node (lf 20746823) (lf 14594346625078) (lf 20746823) (lf 20746823)) (node (lf 61198023) (lf 8174200038640648) (lf 61198023) (lf 61198023)) (lf 218445))) (node (node (node (lf 27017941639) (lf 26219669532) (lf 27017941639) (lf 27017941639)) (node (lf 12942525941900) (lf 17341768297500) (lf 12942525941900) (lf 12942525941900)) (node (lf 7825252091006094) (lf 16383591111688) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64349875) (lf 11429457447972) (lf 64349875) (lf 64349875))) (node (node (lf 74257) (lf 6414020422152208) (lf 74257) (lf 74257)) (node (lf 25414683285) (lf 12390745270302) (lf 25414683285) (lf 25414683285)) (node (lf 111255) (lf 15971281588260) (lf 111255) (lf 111255)) (node (lf 128635) (lf 9020141366966314) (lf 128635) (lf 128635))) (node (node (lf 48050839) (lf 19360432144) (lf 48050839) (lf 48050839)) (node (lf 50690733) (lf 17065010315304) (lf 50690733) (lf 50690733)) (node (lf 32815645) (lf 29985120312) (lf 32815645) (lf 32815645)) (node (lf 220441) (lf 9023580025183294) (lf 220441) (lf 220441))) (node (node (lf 30781297317) (lf 7473126079240216) (lf 30781297317) (lf 30781297317)) (node (lf 14114132489) (lf 17069324169288) (lf 14114132489) (lf 14114132489)) (node (lf 33481411273) (lf 8388192490790920) (lf 33481411273) (lf 33481411273)) (lf 212315)))) (node (node (node (node (lf 13351210519684) (lf 211321) (lf 13351210519684) (lf 13351210519684)) (node (lf 30917873286) (lf 14177439071260) (lf 30917873286) (lf 30917873286)) (node (lf 8177645701662856) (lf 33873263740) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 18805186572) (lf 61707947) (lf 61707947))) (node (node (lf 40704651) (lf 26213924894) (lf 40704651) (lf 40704651)) (node (lf 10633247847369742) (lf 27413485596) (lf 10633247847369742) (lf 10633247847369742)) (node (lf 25469457) (lf 17620542750732) (lf 25469457) (lf 25469457)) (node (lf 34022484661) (lf 16377276035108) (lf 34022484661) (lf 34022484661))) (node (node (lf 28089589389) (lf 17061789054992) (lf 28089589389) (lf 28089589389)) (node (lf 25683644055) (lf 7472852006637598) (lf 25683644055) (lf 25683644055)) (node (lf 23368217) (lf 16795915839526) (lf 23368217) (lf 23368217)) (node (lf 67500733) (lf 17617720998960) (lf 67500733) (lf 67500733))) (node (node (lf 29031213192) (lf 6414433812757528) (lf 29031213192) (lf 29031213192)) (node (lf 34544647869) (lf 17070929539156) (lf 34544647869) (lf 34544647869)) (node (lf 117443) (lf 15971293122640) (lf 117443) (lf 117443)) (lf 216367))) (node (node (node (lf 51714693) (lf 215423) (lf 51714693) (lf 51714693)) (node (lf 14107824677) (lf 17339889242140) (lf 14107824677) (lf 14107824677)) (node (lf 11687544482990092) (lf 17070915895380) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 65135) (lf 14312731074574) (lf 65135) (lf 65135))) (node (node (lf 23257750155) (lf 27700068430) (lf 23257750155) (lf 23257750155)) (node (lf 63792787) (lf 6344753068134430) (lf 63792787) (lf 63792787)) (node (lf 15726848581) (lf 16385203297294) (lf 15726848581) (lf 15726848581)) (node (lf 65400563) (lf 22294847526) (lf 65400563) (lf 65400563))) (node (node (lf 76309) (lf 13216725880848) (lf 76309) (lf 76309)) (node (lf 16255308313) (lf 8881051534403614) (lf 16255308313) (lf 16255308313)) (node (lf 38427) (lf 17622161227818) (lf 38427) (lf 38427)) (node (lf 17346916961) (lf 9023166097707058) (lf 17346916961) (lf 17346916961))) (node (node (lf 5155429569463331854) (lf 12530070088728) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 28642218693) (lf 14042957649972) (lf 28642218693) (lf 28642218693)) (node (lf 61196965) (lf 7327988395808776) (lf 61196965) (lf 61196965)) (lf 209815))) (node (node (node (lf 70153) (lf 13770107686936) (lf 70153) (lf 70153)) (node (lf 45438603) (lf 14592710305820) (lf 45438603) (lf 45438603)) (node (lf 6020685853485732934) (lf 15347295998984) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33870385) (lf 9019451219403796) (lf 33870385) (lf 33870385))) (node (node (lf 27821153931) (lf 28505325652) (lf 27821153931) (lf 27821153931)) (node (lf 7664323093) (lf 23126917150) (lf 7664323093) (lf 7664323093)) (node (lf 45639) (lf 14522132745252) (lf 45639) (lf 45639)) (node (lf 6777925769845846072) (lf 8175853332626470) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14588969297028) (lf 17068237844496) (lf 14588969297028) (lf 14588969297028)) (node (lf 13081980261530) (lf 13769709228072) (lf 13081980261530) (lf 13081980261530)) (node (lf 128667) (lf 28366630962) (lf 128667) (lf 128667)) (node (lf 201993) (lf 8386962519522364) (lf 201993) (lf 201993))) (node (node (lf 25440785) (lf 8738251655375896) (lf 25440785) (lf 25440785)) (node (lf 60661447) (lf 25817578550) (lf 60661447) (lf 60661447)) (node (lf 64868007) (lf 14311925768200) (lf 64868007) (lf 64868007)) (lf 218447))) (node (node (node (lf 22722974341) (lf 27431573532) (lf 22722974341) (lf 22722974341)) (node (lf 29123115) (lf 27699223580) (lf 29123115) (lf 29123115)) (node (lf 107089) (lf 14519710525452) (lf 107089) (lf 107089)) (node (lf 125557) (lf 8174203796737060) (lf 125557) (lf 125557))) (node (node (lf 10876100109) (lf 7469551592681488) (lf 10876100109) (lf 10876100109)) (node (lf 12943601780884) (lf 7260508821941278) (lf 12943601780884) (lf 12943601780884)) (node (lf 114375) (lf 17620549042212) (lf 114375) (lf 114375)) (node (lf 129787) (lf 9023989657692202) (lf 129787) (lf 129787))) (node (node (lf 48053911) (lf 11565283686424) (lf 48053911) (lf 48053911)) (node (lf 66419373) (lf 24204329012) (lf 66419373) (lf 66419373)) (node (lf 33880910028) (lf 32002333752) (lf 33880910028) (lf 33880910028)) (node (lf 215327) (lf 9023580830489668) (lf 215327) (lf 215327))) (node (node (lf 30783396517) (lf 14588955371544) (lf 30783396517) (lf 30783396517)) (node (lf 31325523653) (lf 27430797388) (lf 31325523653) (lf 31325523653)) (node (lf 17073763371208) (lf 9023572777425928) (lf 17073763371208) (lf 17073763371208)) (lf 213345))))) (node (node (node (node (node (lf 4650039322884967428) (lf 197987) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85543) (lf 17337741787160) (lf 85543) (lf 85543)) (node (lf 28104297097) (lf 17345007384654) (lf 28104297097) (lf 28104297097)) (node (lf 17073762832552) (lf 7328126371634188) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 27022144137) (lf 33874049052) (lf 27022144137) (lf 27022144137)) (node (lf 29130289) (lf 50396188) (lf 29130289) (lf 29130289)) (node (lf 10892382737) (lf 15347297047564) (lf 10892382737) (lf 10892382737)) (node (lf 16807930421) (lf 14315683864612) (lf 16807930421) (lf 16807930421))) (node (node (lf 10884489743) (lf 10877012555792) (lf 10884489743) (lf 10884489743)) (node (lf 93751) (lf 12528184224798) (lf 93751) (lf 93751)) (node (lf 126615) (lf 29974093862) (lf 126615) (lf 126615)) (node (lf 16807934525) (lf 25248690224) (lf 16807934525) (lf 16807934525))) (node (node (lf 14955029) (lf 13764315330584) (lf 14955029) (lf 14955029)) (node (lf 17343127578796) (lf 27699271758) (lf 17343127578796) (lf 17343127578796)) (node (lf 114383) (lf 14526165583932) (lf 114383) (lf 114383)) (node (lf 199973) (lf 9023585662327912) (lf 199973) (lf 199973)))) (node (node (node (lf 9705989) (lf 221561) (lf 9705989) (lf 9705989)) (node (lf 14103629349) (lf 21239446556) (lf 14103629349) (lf 14103629349)) (node (lf 53843595) (lf 17069305282632) (lf 53843595) (lf 53843595)) (node (lf 66439853) (lf 7331287467587596) (lf 66439853) (lf 66439853))) (node (node (lf 53288587) (lf 51216556) (lf 53288587) (lf 53288587)) (node (lf 12866065) (lf 27681922076) (lf 12866065) (lf 12866065)) (node (lf 28105611464) (lf 15346760698894) (lf 28105611464) (lf 28105611464)) (node (lf 34021419701) (lf 8386821859342372) (lf 34021419701) (lf 34021419701))) (node (node (lf 14313150027912) (lf 6344063994313744) (lf 14313150027912) (lf 14313150027912)) (node (lf 16929599868054) (lf 7473126884546590) (lf 16929599868054) (lf 16929599868054)) (node (lf 65385161) (lf 14523744937002) (lf 65385161) (lf 65385161)) (node (lf 6886012574026480702) (lf 17620136927280) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 81563) (lf 7469964983286808) (lf 81563) (lf 81563)) (node (lf 67207870) (lf 13218614373428) (lf 67207870) (lf 67207870)) (node (lf 120515) (lf 16386432490600) (lf 120515) (lf 120515)) (lf 207155))) (node (node (node (lf 69127) (lf 26210220048) (lf 69127) (lf 69127)) (node (lf 22726658697) (lf 26888671260) (lf 22726658697) (lf 22726658697)) (node (lf 53843597) (lf 33319088224) (lf 53843597) (lf 53843597)) (node (lf 32139496654) (lf 8386818906552334) (lf 32139496654) (lf 32139496654))) (node (node (lf 27560059533) (lf 51216510) (lf 27560059533) (lf 27560059533)) (node (lf 7664330261) (lf 7259546749259806) (lf 7664330261) (lf 7664330261)) (node (lf 6128982939130169364) (lf 29969375252) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17075645566134) (lf 16377544466470) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 11422415381) (lf 23123247120) (lf 11422415381) (lf 11422415381)) (node (lf 50166427) (lf 8883525435584542) (lf 50166427) (lf 50166427)) (node (lf 113355) (lf 29979867184) (lf 113355) (lf 113355)) (node (lf 34560143552) (lf 16380497262648) (lf 34560143552) (lf 34560143552))) (node (node (lf 15281266961550) (lf 14591654406168) (lf 15281266961550) (lf 15281266961550)) (node (lf 28642216581) (lf 17341499883572) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 6625950216243208) (lf 64342693) (lf 64342693)) (lf 213321))) (node (node (node (lf 4758337232222555140) (lf 17068642594840) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 45438629) (lf 25817541660) (lf 45438629) (lf 45438629)) (node (lf 32132931275) (lf 29966233608) (lf 32132931275) (lf 32132931275)) (node (lf 25305976184880) (lf 8597925945964564) (lf 25305976184880) (lf 25305976184880))) (node (node (lf 27824823943) (lf 51182688) (lf 27824823943) (lf 27824823943)) (node (lf 15719492117) (lf 13218340169758) (lf 15719492117) (lf 15719492117)) (node (lf 36375) (lf 14523743364132) (lf 36375) (lf 36375)) (node (lf 33484559065) (lf 9023989120821286) (lf 33484559065) (lf 33484559065))) (node (node (lf 77335) (lf 7262018771392528) (lf 77335) (lf 77335)) (node (lf 17205417301146) (lf 17343122044968) (lf 17205417301146) (lf 17205417301146)) (node (lf 32817757) (lf 16383602121778) (lf 32817757) (lf 32817757)) (node (lf 204045) (lf 9021518172430396) (lf 204045) (lf 204045))) (node (node (lf 10277415441155076) (lf 14594338760728) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 10890808901) (lf 17066889363510) (lf 10890808901) (lf 10890808901)) (node (lf 31773257) (lf 15961199505416) (lf 31773257) (lf 31773257)) (lf 217429)))) (node (node (node (node (lf 99973) (lf 215409) (lf 99973) (lf 99973)) (node (lf 31052354215) (lf 11566088993820) (lf 31052354215) (lf 31052354215)) (node (lf 31329723081) (lf 17345812691028) (lf 31329723081) (lf 31329723081)) (node (lf 122603) (lf 8172963624921100) (lf 122603) (lf 122603))) (node (node (lf 7048439726935172) (lf 13424498599966) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 29120039) (lf 17069305270300) (lf 29120039) (lf 29120039)) (node (lf 13040392777) (lf 14525079255052) (lf 13040392777) (lf 13040392777)) (node (lf 33484564181) (lf 12254093272100) (lf 33484564181) (lf 33484564181))) (node (node (lf 12853773) (lf 12526286288912) (lf 12853773) (lf 12853773)) (node (lf 5586648824694721558) (lf 14594340333598) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 23374409) (lf 14525086070822) (lf 23374409) (lf 23374409)) (node (lf 13378874296023100) (lf 34393321520) (lf 13378874296023100) (lf 13378874296023100))) (node (node (lf 20574972553) (lf 20426274840) (lf 20574972553) (lf 20574972553)) (node (lf 17062194719) (lf 50419838) (lf 17062194719) (lf 17062194719)) (node (lf 54885) (lf 16383604743228) (lf 54885) (lf 54885)) (lf 208165))) (node (node (node (lf 18106885) (lf 212349) (lf 18106885) (lf 18106885)) (node (lf 7661178377) (lf 25813864476) (lf 7661178377) (lf 7661178377)) (node (lf 10354461197) (lf 14595934693452) (lf 10354461197) (lf 10354461197)) (node (lf 33884326060) (lf 9023573314296844) (lf 33884326060) (lf 33884326060))) (node (node (lf 72205) (lf 26219692084) (lf 72205) (lf 72205)) (node (lf 10774258872239122) (lf 28487231516) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 108115) (lf 14523737596942) (lf 108115) (lf 108115)) (node (lf 8883537143507124) (lf 9021514951204900) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 13380115) (lf 7188488930737168) (lf 13380115) (lf 13380115)) (node (lf 16255315509) (lf 7473264323501086) (lf 16255315509) (lf 16255315509)) (node (lf 47691) (lf 14525355555882) (lf 47691) (lf 47691)) (node (lf 17347443321) (lf 17624968783920) (lf 17347443321) (lf 17347443321))) (node (node (lf 7612941) (lf 10878111464472) (lf 7612941) (lf 7612941)) (node (lf 102083) (lf 14182029237300) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 17624188387438) (lf 27576869) (lf 27576869)) (lf 198969))) (node (node (node (lf 43848327) (lf 19352552976) (lf 43848327) (lf 43848327)) (node (lf 22726396040) (lf 45137948) (lf 22726396040) (lf 22726396040)) (node (lf 58041037) (lf 15343269451784) (lf 58041037) (lf 58041037)) (node (lf 33873513) (lf 6626089265810452) (lf 33873513) (lf 33873513))) (node (node (lf 73231) (lf 26894712904) (lf 73231) (lf 73231)) (node (lf 15719492147) (lf 12392632707102) (lf 15719492147) (lf 15719492147)) (node (lf 8600134121530564) (lf 14525349788692) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271069753) (lf 15965226037286) (lf 16271069753) (lf 16271069753))) (node (node (lf 28628560531) (lf 12526297312272) (lf 28628560531) (lf 28628560531)) (node (lf 50161323) (lf 23129538600) (lf 50161323) (lf 50161323)) (node (lf 128735) (lf 29985120304) (lf 128735) (lf 128735)) (node (lf 201987) (lf 17617720998968) (lf 201987) (lf 201987))) (node (node (lf 25443869) (lf 23125359640) (lf 25443869) (lf 25443869)) (node (lf 8036632260609156) (lf 13769712898102) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29150791) (lf 11425701448712) (lf 29150791) (lf 29150791)) (lf 212301))) (node (node (node (lf 22720877191) (lf 26216517660) (lf 22720877191) (lf 22720877191)) (node (lf 49633957) (lf 14592978742300) (lf 49633957) (lf 49633957)) (node (lf 27836386959) (lf 15352396292104) (lf 27836386959) (lf 27836386959)) (node (lf 30729779) (lf 9023162071175188) (lf 30729779) (lf 30729779))) (node (node (lf 14177456430730) (lf 5569595485728784) (lf 14177456430730) (lf 14177456430730)) (node (lf 24340417173) (lf 12390737405982) (lf 24340417173) (lf 24340417173)) (node (lf 114393) (lf 15349719267364) (lf 114393) (lf 114393)) (node (lf 17144231350488) (lf 17615036641322) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 40185491) (lf 14587881629712) (lf 40185491) (lf 40185491)) (node (lf 42445339188) (lf 14178793856040) (lf 42445339188) (lf 42445339188)) (node (lf 24422941) (lf 28369254456) (lf 24422941) (lf 24422941)) (node (lf 205077) (lf 9020693807138878) (lf 205077) (lf 205077))) (node (node (lf 10280715586651140) (lf 25809714200) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 14114132549) (lf 14183106124872) (lf 14114132549) (lf 14114132549)) (node (lf 33481412297) (lf 7331424369671176) (lf 33481412297) (lf 33481412297)) (lf 213335)))) (node (node (node (node (lf 75403) (lf 202101) (lf 75403) (lf 75403)) (node (lf 30917873831) (lf 25811237916) (lf 30917873831) (lf 30917873831)) (node (lf 8177095005538440) (lf 50396256) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65920747) (lf 11426236222476) (lf 65920747) (lf 65920747))) (node (node (lf 11278859) (lf 14044987168798) (lf 11278859) (lf 11278859)) (node (lf 29117967) (lf 27405621276) (lf 29117967) (lf 29117967)) (node (lf 25469513) (lf 16383592160268) (lf 25469513) (lf 25469513)) (node (lf 32947153589) (lf 9019453366887460) (lf 32947153589) (lf 32947153589))) (node (node (lf 21242377) (lf 14175560022032) (lf 21242377) (lf 21242377)) (node (lf 5588619561848556566) (lf 25811287070) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 31769177) (lf 15971282112550) (lf 31769177) (lf 31769177)) (node (lf 66451189) (lf 17617452562480) (lf 66451189) (lf 66451189))) (node (node (lf 29031214228) (lf 5921852599843864) (lf 29031214228) (lf 29031214228)) (node (lf 25954184863) (lf 27425554508) (lf 25954184863) (lf 25954184863)) (node (lf 118501) (lf 17622165946428) (lf 118501) (lf 118501)) (lf 204075))) (node (node (node (lf 51712645) (lf 210303) (lf 51712645) (lf 51712645)) (node (lf 6587435529) (lf 14591099686940) (lf 6587435529) (lf 6587435529)) (node (lf 5984022775292528652) (lf 14596203128910) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 122479) (lf 6626363338413070) (lf 122479) (lf 122479))) (node (node (lf 9434638162336266) (lf 26220216374) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 63793843) (lf 33319088156) (lf 63793843) (lf 63793843)) (node (lf 124627) (lf 14525348215822) (lf 124627) (lf 124627)) (node (lf 33354359) (lf 9023988852385828) (lf 33354359) (lf 33354359))) (node (node (lf 40708755) (lf 8736601314180112) (lf 40708755) (lf 40708755)) (node (lf 7664325145) (lf 14177451678750) (lf 7664325145) (lf 7664325145)) (node (lf 63059) (lf 16383600024618) (lf 63059) (lf 63059)) (node (lf 17347441249) (lf 17616110383154) (lf 17347441249) (lf 17347441249))) (node (node (lf 5119330265992800268) (lf 7470652178059288) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 5840188786643076100) (lf 17343125190708) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 119525) (lf 9638992943112) (lf 119525) (lf 119525)) (lf 203069))) (node (node (node (lf 52240007) (lf 13424497027096) (lf 52240007) (lf 52240007)) (node (lf 31182899336) (lf 12531118139420) (lf 31182899336) (lf 31182899336)) (node (lf 53840525) (lf 14522125405192) (lf 53840525) (lf 53840525)) (node (lf 33873457) (lf 19878928404) (lf 33873457) (lf 33873457))) (node (node (lf 8134155) (lf 17344739735628) (lf 8134155) (lf 8134155)) (node (lf 8202250789) (lf 14041900161054) (lf 8202250789) (lf 8202250789)) (node (lf 8600133718083732) (lf 16795911120916) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777925770117427256) (lf 8175715893671974) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 28635902613) (lf 14182019800080) (lf 28635902613) (lf 28635902613)) (node (lf 65896107) (lf 13218611227688) (lf 65896107) (lf 65896107)) (node (lf 108187) (lf 32804497456) (lf 108187) (lf 108187)) (node (lf 222127) (lf 17623358165048) (lf 222127) (lf 222127))) (node (node (lf 7614993) (lf 13218607033368) (lf 7614993) (lf 7614993)) (node (lf 54366919) (lf 25817563190) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 7330049980126216) (lf 61197991) (lf 61197991)) (lf 210255))) (node (node (node (lf 20573393541) (lf 26220194844) (lf 20573393541) (lf 20573393541)) (node (lf 12867111) (lf 24460684316) (lf 12867111) (lf 12867111)) (node (lf 8389164252632206) (lf 17620541702152) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 64874163) (lf 11429459545124) (lf 64874163) (lf 64874163))) (node (node (lf 2285640201) (lf 13214578389008) (lf 2285640201) (lf 2285640201)) (node (lf 32932981413) (lf 13218608606238) (lf 32932981413) (lf 32932981413)) (node (lf 108231) (lf 15972892200996) (lf 108231) (lf 108231)) (node (lf 33356411) (lf 9020278805920810) (lf 33356411) (lf 33356411))) (node (node (lf 41758355) (lf 17061790674960) (lf 41758355) (lf 41758355)) (node (lf 66421437) (lf 17339889270824) (lf 66421437) (lf 66421437)) (node (lf 58043085) (lf 31193878584) (lf 58043085) (lf 58043085)) (node (lf 212253) (lf 9023992342046782) (lf 212253) (lf 212253))) (node (node (lf 24337795717) (lf 14039199553560) (lf 24337795717) (lf 24337795717)) (node (lf 5912387943877872708) (lf 17344202078280) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481411241) (lf 8599298724896776) (lf 33481411241) (lf 33481411241)) (lf 215387)))) (node (node (node (node (lf 68101) (lf 213369) (lf 68101) (lf 68101)) (node (lf 86569) (lf 14589757504540) (lf 86569) (lf 86569)) (node (lf 104011) (lf 7262026287585352) (lf 104011) (lf 104011)) (node (lf 66442957) (lf 12938067861516) (lf 66442957) (lf 66442957))) (node (node (lf 44898955) (lf 17068644167710) (lf 44898955) (lf 44898955)) (node (lf 10633247845796878) (lf 14596199980060) (lf 10633247845796878) (lf 10633247845796878)) (node (lf 28105874121) (lf 17622153363468) (lf 28105874121) (lf 28105874121)) (node (lf 33484557013) (lf 16789594468388) (lf 33484557013) (lf 33484557013))) (node (node (lf 28089589385) (lf 17336668010512) (lf 28089589385) (lf 28089589385)) (node (lf 33201942183) (lf 13765126950942) (lf 33201942183) (lf 33201942183)) (node (lf 31765017) (lf 17620549566502) (lf 31765017) (lf 31765017)) (node (lf 66448061) (lf 14319978842160) (lf 66448061) (lf 66448061))) (node (node (lf 79387) (lf 13215385795608) (lf 79387) (lf 79387)) (node (lf 50691260) (lf 33331146848) (lf 50691260) (lf 50691260)) (node (lf 120551) (lf 16385220598864) (lf 120551) (lf 120551)) (lf 220463))) (node (node (node (lf 43330181) (lf 217471) (lf 43330181) (lf 43330181)) (node (lf 7663276553) (lf 22581628956) (lf 7663276553) (lf 7663276553)) (node (lf 28105348805) (lf 17345794850900) (lf 28105348805) (lf 28105348805)) (node (lf 56911) (lf 8386131711779854) (lf 56911) (lf 56911))) (node (node (lf 27552717451) (lf 28505374804) (lf 27552717451) (lf 27552717451)) (node (lf 16654588274322) (lf 6415121812836382) (lf 16654588274322) (lf 16654588274322)) (node (lf 15725791765) (lf 14521860114452) (lf 15725791765) (lf 15725791765)) (node (lf 65400551) (lf 12941557522470) (lf 65400551) (lf 65400551))) (node (node (lf 11415071251) (lf 11564224630800) (lf 11415071251) (lf 11415071251)) (node (lf 10981448363298840) (lf 14589768542238) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 63003) (lf 28366627888) (lf 63003) (lf 63003)) (node (lf 33880673) (lf 9023578414570546) (lf 33880673) (lf 33880673))) (node (node (lf 25677346447) (lf 25814970392) (lf 25677346447) (lf 25677346447)) (node (lf 27567426181) (lf 14180396604468) (lf 27567426181) (lf 27567426181)) (node (lf 125669) (lf 9776431897608) (lf 125669) (lf 125669)) (lf 222127))) (node (node (node (lf 9808646661) (lf 14044985595928) (lf 9808646661) (lf 9808646661)) (node (lf 61692587) (lf 24184383516) (lf 61692587) (lf 61692587)) (node (lf 6020121941324106766) (lf 28355616776) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 27566641) (lf 12939141607444) (lf 27566641) (lf 27566641))) (node (node (lf 21378702983) (lf 17070935568468) (lf 21378702983) (lf 21378702983)) (node (lf 15718443557) (lf 17065557159966) (lf 15718443557) (lf 15718443557)) (node (lf 61017) (lf 15346766466084) (lf 61017) (lf 61017)) (node (lf 33485089513) (lf 9020278269049894) (lf 33485089513) (lf 33485089513))) (node (node (lf 14592728181394) (lf 17343115753488) (lf 14592728181394) (lf 14592728181394)) (node (lf 17205419926698) (lf 14182026091560) (lf 17205419926698) (lf 17205419926698)) (node (lf 8811378329097370) (lf 14525089216562) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 206089) (lf 9020281221839932) (lf 206089) (lf 206089))) (node (node (lf 18979) (lf 12527378918424) (lf 18979) (lf 18979)) (node (lf 54365831) (lf 13768348176438) (lf 54365831) (lf 54365831)) (node (lf 60657319) (lf 15961199501320) (lf 60657319) (lf 60657319)) (lf 221519))) (node (node (node (lf 27017941637) (lf 27700010012) (lf 27017941637) (lf 27017941637)) (node (lf 16540199) (lf 28504533020) (lf 16540199) (lf 16540199)) (node (lf 13040393805) (lf 15346491738124) (lf 13040393805) (lf 13040393805)) (node (lf 16808995413) (lf 9018628733160484) (lf 16808995413) (lf 16808995413))) (node (node (lf 4464137) (lf 10464712994832) (lf 4464137) (lf 4464137)) (node (lf 16792832795812) (lf 7471615056047134) (lf 16792832795812) (lf 16792832795812)) (node (lf 126687) (lf 17622159654948) (lf 126687) (lf 126687)) (node (lf 128755) (lf 23905461296) (lf 128755) (lf 128755))) (node (node (lf 48049799) (lf 23125309464) (lf 48049799) (lf 48049799)) (node (lf 25953659565) (lf 25817602102) (lf 25953659565) (lf 25953659565)) (node (lf 49759) (lf 32804497464) (lf 49759) (lf 49759)) (node (lf 217375) (lf 8600957656027216) (lf 217375) (lf 217375))) (node (node (lf 15692245061797) (lf 8740313239693336) (lf 15692245061797) (lf 15692245061797)) (node (lf 27030030985) (lf 27430812748) (lf 27030030985) (lf 27030030985)) (node (lf 17073763371176) (lf 9023985094289416) (lf 17073763371176) (lf 17073763371176)) (lf 215393))))) (node (node (node (node (node (lf 69253) (lf 202083) (lf 69253) (lf 69253)) (node (lf 14438951) (lf 20434173976) (lf 14438951) (lf 14438951)) (node (lf 31329718981) (lf 27699248206) (lf 31329718981) (lf 31329718981)) (node (lf 120427) (lf 5780426305054732) (lf 120427) (lf 120427))) (node (node (lf 5921439234722948) (lf 51182620) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 29123087) (lf 14183076237340) (lf 29123087) (lf 29123087)) (node (lf 25469519) (lf 28356665356) (lf 25469519) (lf 25469519)) (node (lf 6705727369736931380) (lf 15964957597732) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 4463113) (lf 11564209944592) (lf 4463113) (lf 4463113)) (node (lf 8470687283) (lf 13769706606622) (lf 8470687283) (lf 8470687283)) (node (lf 8670640303869078) (lf 14523743888422) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13378874296035420) (lf 27938287664) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 7656974857) (lf 14039194286104) (lf 7656974857) (lf 7656974857)) (node (lf 97855) (lf 28504578132) (lf 97855) (lf 97855)) (node (lf 114335) (lf 14527776202812) (lf 114335) (lf 114335)) (node (lf 202021) (lf 9023998784497774) (lf 202021) (lf 202021)))) (node (node (node (lf 18094597) (lf 199555) (lf 18094597) (lf 18094597)) (node (lf 7663276583) (lf 23129509916) (lf 7663276583) (lf 7663276583)) (node (lf 54367883) (lf 17344184238152) (lf 54367883) (lf 54367883)) (node (lf 60136109) (lf 9021511729979404) (lf 60136109) (lf 60136109))) (node (node (lf 44906123) (lf 51206240) (lf 44906123) (lf 44906123)) (node (lf 91699) (lf 28479367196) (lf 91699) (lf 91699)) (node (lf 28105611408) (lf 14522663851022) (lf 28105611408) (lf 28105611408)) (node (lf 32943483573) (lf 8597928093448228) (lf 32943483573) (lf 32943483573))) (node (node (lf 27955371148) (lf 6414432739015696) (lf 27955371148) (lf 27955371148)) (node (lf 16930540702870) (lf 14040004859934) (lf 16930540702870) (lf 16930540702870)) (node (lf 56988313) (lf 28364533802) (lf 56988313) (lf 56988313)) (node (lf 6886012573489609790) (lf 16386402865200) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 79507) (lf 10878103600152) (lf 79507) (lf 79507)) (node (lf 67207868) (lf 12531129150516) (lf 67207868) (lf 67207868)) (node (lf 124611) (lf 16798746208360) (lf 124611) (lf 124611)) (lf 210231))) (node (node (node (lf 10228231) (lf 13421542128656) (lf 10228231) (lf 10228231)) (node (lf 31317118629) (lf 27425544220) (lf 31317118629) (lf 31317118629)) (node (lf 29717011141) (lf 33855961184) (lf 29717011141) (lf 29717011141)) (node (lf 62772430) (lf 9020137608869902) (lf 62772430) (lf 62772430))) (node (node (lf 27560057477) (lf 14045667956808) (lf 27560057477) (lf 27560057477)) (node (lf 15718443571) (lf 11566103679006) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214008076308) (lf 14523739169812) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 127609) (lf 17614499766310) (lf 127609) (lf 127609))) (node (node (lf 4973805503337735172) (lf 13218336499728) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 49637035) (lf 17063669723166) (lf 49637035) (lf 49637035)) (node (lf 128733) (lf 28369779760) (lf 128733) (lf 128733)) (node (lf 67500224) (lf 16792815695928) (lf 67500224) (lf 67500224))) (node (node (lf 7824008685366414) (lf 23125344280) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8036632798268098) (lf 24192270388) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 60132005) (lf 7329637663262728) (lf 60132005) (lf 60132005)) (lf 214345))) (node (node (node (lf 4758337233298133510) (lf 17343520503832) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 49633963) (lf 13768341875740) (lf 49633963) (lf 49633963)) (node (lf 28105873039) (lf 14525078206472) (lf 28105873039) (lf 28105873039)) (node (lf 12956659812966448) (lf 9020138414176276) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 10877042234502) (lf 33337179256) (lf 10877042234502) (lf 10877042234502)) (node (lf 15717386773) (lf 7049265148880926) (lf 15717386773) (lf 15717386773)) (node (lf 60951) (lf 28362960932) (lf 60951) (lf 60951)) (node (lf 9024343486091480) (lf 12942094393386) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 8139287) (lf 14038125811728) (lf 8139287) (lf 8139287)) (node (lf 96829) (lf 25813908520) (lf 96829) (lf 96829)) (node (lf 25475613) (lf 16795918985266) (lf 25475613) (lf 25475613)) (node (lf 206093) (lf 8389848737566780) (lf 206093) (lf 206093))) (node (node (lf 10280715587439138) (lf 25809698840) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 14112034373) (lf 17341768319030) (lf 14112034373) (lf 14112034373)) (node (lf 31773225) (lf 17610473238536) (lf 31773225) (lf 31773225)) (lf 218453)))) (node (node (node (node (lf 71303) (lf 216433) (lf 71303) (lf 71303)) (node (lf 31048683143) (lf 23126883356) (lf 31048683143) (lf 31048683143)) (node (lf 31327621769) (lf 28504554580) (lf 31327621769) (lf 31327621769)) (node (lf 128747) (lf 9017388561344524) (lf 128747) (lf 128747))) (node (node (lf 7048439728771718) (lf 13424767036446) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 29130283) (lf 17344184225820) (lf 29130283) (lf 29130283)) (node (lf 21273161) (lf 15349712975884) (lf 21273161) (lf 21273161)) (node (lf 33484564149) (lf 6626916047021092) (lf 33484564149) (lf 33484564149))) (node (node (lf 21242381) (lf 25807566864) (lf 21242381) (lf 21242381)) (node (lf 5588619561984091174) (lf 25811271710) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 31765077) (lf 15349719791654) (lf 31765077) (lf 31765077)) (node (lf 13378874294450236) (lf 14318905096240) (lf 13378874294450236) (lf 13378874294450236))) (node (node (lf 29165431433) (lf 17062862796824) (lf 29165431433) (lf 29165431433)) (node (lf 33324575) (lf 14183100881992) (lf 33324575) (lf 33324575)) (node (lf 58983) (lf 16385215355964) (lf 58983) (lf 58983)) (lf 197927))) (node (node (node (lf 37032581) (lf 213919) (lf 37032581) (lf 37032581)) (node (lf 14107824679) (lf 13766462820380) (lf 14107824679) (lf 14107824679)) (node (lf 10891856397) (lf 17069842153548) (lf 10891856397) (lf 10891856397)) (node (lf 31466821804) (lf 9023985631160332) (lf 31466821804) (lf 31466821804))) (node (node (lf 10342375949) (lf 17343527843892) (lf 10342375949) (lf 10342375949)) (node (lf 48065203) (lf 33317503004) (lf 48065203) (lf 48065203)) (node (lf 43603) (lf 28357193742) (lf 43603) (lf 43603)) (node (lf 8742593090398388) (lf 8600951750447140) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 13381139) (lf 7258857675439120) (lf 13381139) (lf 13381139)) (node (lf 7664849433) (lf 14177443814430) (lf 7664849433) (lf 7664849433)) (node (lf 63069) (lf 14526160865322) (lf 63069) (lf 63069)) (node (lf 33881725) (lf 12943168139314) (lf 33881725) (lf 33881725))) (node (node (lf 16005653) (lf 11842338443288) (lf 16005653) (lf 16005653)) (node (lf 104131) (lf 14594346100788) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 17624990548084) (lf 30722629) (lf 30722629)) (lf 201017))) (node (node (node (lf 52236935) (lf 26210254864) (lf 52236935) (lf 52236935)) (node (lf 31182900388) (lf 33331146780) (lf 31182900388) (lf 31182900388)) (node (lf 54893197) (lf 15343537888264) (lf 54893197) (lf 54893197)) (node (lf 29151825) (lf 9018626585676820) (lf 29151825) (lf 29151825))) (node (node (lf 8135183) (lf 17344202864712) (lf 8135183) (lf 8135183)) (node (lf 7126927893) (lf 12530071661598) (lf 7126927893) (lf 7126927893)) (node (lf 7755433910044820) (lf 14527765717012) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17345860153) (lf 17614499770406) (lf 17345860153) (lf 17345860153))) (node (node (lf 28635900563) (lf 8738250581634064) (lf 28635900563) (lf 28635900563)) (node (lf 50161307) (lf 17065559781416) (lf 50161307) (lf 50161307)) (node (lf 114331) (lf 31197024304) (lf 114331) (lf 114331)) (node (lf 203659) (lf 15970863194168) (lf 203659) (lf 203659))) (node (node (lf 8139281) (lf 13218338596888) (lf 8139281) (lf 8139281)) (node (lf 8036632797480068) (lf 14044590807094) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62771943) (lf 6626087655197704) (lf 62771943) (lf 62771943)) (lf 215373))) (node (node (node (lf 27015844487) (lf 45123100) (lf 27015844487) (lf 27015844487)) (node (lf 45435533) (lf 24452819996) (lf 45435533) (lf 45435533)) (node (lf 32132404879) (lf 15971274248200) (lf 32132404879) (lf 32132404879)) (node (lf 64875251) (lf 9023574388038676) (lf 64875251) (lf 64875251))) (node (node (lf 14177456430726) (lf 11840188854288) (lf 14177456430726) (lf 14177456430726)) (node (lf 32930883237) (lf 8738115021727774) (lf 32930883237) (lf 32930883237)) (node (lf 111303) (lf 14525353983012) (lf 111303) (lf 111303)) (node (lf 17625670865112) (lf 6697972791801898) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 41759383) (lf 17061789089808) (lf 41759383) (lf 41759383)) (node (lf 21732013664284) (lf 14591102855208) (lf 21732013664284) (lf 21732013664284)) (node (lf 32815693) (lf 28371355704) (lf 32815693) (lf 32815693)) (node (lf 211225) (lf 8388199738548286) (lf 211225) (lf 211225))) (node (node (lf 24338846373) (lf 7472851201331224) (lf 24338846373) (lf 24338846373)) (node (lf 10890807817) (lf 14595422988360) (lf 10890807817) (lf 10890807817)) (node (lf 33481412265) (lf 9020274242518024) (lf 33481412265) (lf 33481412265)) (lf 214359)))) (node (node (node (node (lf 99979) (lf 205173) (lf 99979) (lf 99979)) (node (lf 30914203270) (lf 13765120637980) (lf 30914203270) (lf 30914203270)) (node (lf 8177644761352328) (lf 17350644529272) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772939) (lf 11426238319628) (lf 62772939) (lf 62772939))) (node (node (lf 11279883) (lf 14182426123294) (lf 11279883) (lf 11279883)) (node (lf 10633247847371814) (lf 17069842143260) (lf 10633247847371814) (lf 10633247847371814)) (node (lf 13040390673) (lf 16385202773004) (lf 13040390673) (lf 13040390673)) (node (lf 34022484709) (lf 12941289091108) (lf 34022484709) (lf 34022484709))) (node (node (lf 10884489737) (lf 14587878455312) (lf 10884489737) (lf 10884489737)) (node (lf 25683650215) (lf 7191377027829790) (lf 25683650215) (lf 25683650215)) (node (lf 25473561) (lf 16383598976038) (lf 25473561) (lf 25473561)) (node (lf 67500789) (lf 14319173532720) (lf 67500789) (lf 67500789))) (node (node (lf 14863981684872) (lf 11840996260888) (lf 14863981684872) (lf 14863981684872)) (node (lf 50163359) (lf 27693989966) (lf 50163359) (lf 50163359)) (node (lf 120549) (lf 15971289976900) (lf 120549) (lf 120549)) (lf 207147))) (node (node (node (lf 39131781) (lf 211867) (lf 39131781) (lf 39131781)) (node (lf 14105727525) (lf 22573764636) (lf 14105727525) (lf 14105727525)) (node (lf 11686719445829644) (lf 17344989544526) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 56935) (lf 19073622030) (lf 56935) (lf 56935))) (node (node (lf 9434638161548292) (lf 26894762056) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 48064147) (lf 33855961116) (lf 48064147) (lf 48064147)) (node (lf 108179) (lf 15972886433806) (lf 108179) (lf 108179)) (node (lf 31780407) (lf 6626366559638566) (lf 31780407) (lf 31780407))) (node (node (lf 47000211) (lf 8877338803584016) (lf 47000211) (lf 47000211)) (node (lf 16255314473) (lf 14589760677918) (lf 16255314473) (lf 16255314473)) (node (lf 42523) (lf 16385210637354) (lf 42523) (lf 42523)) (node (lf 33881697) (lf 8386823738390578) (lf 33881697) (lf 33881697))) (node (node (lf 81439) (lf 11565298372632) (lf 81439) (lf 81439)) (node (lf 5840189336398889988) (lf 25817054260) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64344805) (lf 9638995040264) (lf 64344805) (lf 64344805)) (lf 205117))) (node (node (node (lf 43855495) (lf 13424765463576) (lf 43855495) (lf 43855495)) (node (lf 87595) (lf 25817016348) (lf 87595) (lf 87595)) (node (lf 58038925) (lf 15346759126024) (lf 58038925) (lf 58038925)) (node (lf 29139505) (lf 12939141603348) (lf 29139505) (lf 29139505))) (node (node (lf 20725263) (lf 27431599180) (lf 20725263) (lf 20725263)) (node (lf 8202250773) (lf 14179339115550) (lf 8202250773) (lf 8202250773)) (node (lf 45651) (lf 17620544847892) (lf 45651) (lf 45651)) (node (lf 6777679273082794040) (lf 8386822127777830) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 28635900549) (lf 14594336663568) (lf 28635900549) (lf 28635900549)) (node (lf 47011483) (lf 12529518537768) (lf 47011483) (lf 47011483)) (node (lf 128715) (lf 34415116336) (lf 128715) (lf 128715)) (node (lf 198921) (lf 17624163474488) (lf 198921) (lf 198921))) (node (node (lf 25442841) (lf 7471614250740760) (lf 25442841) (lf 25442841)) (node (lf 60658375) (lf 17068247806006) (lf 60658375) (lf 60658375)) (node (lf 64872167) (lf 18268315656) (lf 64872167) (lf 64872167)) (lf 215375))) (node (node (node (lf 22720877189) (lf 51216412) (lf 22720877189) (lf 22720877189)) (node (lf 16540203) (lf 26893914140) (lf 16540203) (lf 16540203)) (node (lf 8389164252630158) (lf 17622152314888) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65922739) (lf 6626091413294116) (lf 65922739) (lf 65922739))) (node (node (lf 4464141) (lf 7188076613873680) (lf 4464141) (lf 4464141)) (node (lf 32932981397) (lf 7049402587835422) (lf 32932981397) (lf 32932981397)) (node (lf 126675) (lf 16383598451748) (lf 126675) (lf 126675)) (node (lf 66451187) (lf 9021515756511274) (lf 66451187) (lf 66451187))) (node (node (lf 48049811) (lf 17336668583952) (lf 48049811) (lf 48049811)) (node (lf 49638061) (lf 22581657640) (lf 49638061) (lf 49638061)) (node (lf 66435797) (lf 31197024312) (lf 66435797) (lf 66435797)) (node (lf 210207) (lf 9021519246172228) (lf 210207) (lf 210207))) (node (node (lf 30783394469) (lf 7473263518194712) (lf 30783394469) (lf 30783394469)) (node (lf 5912387943877872648) (lf 14183642995788) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31332864681) (lf 9021511193108488) (lf 31332864681) (lf 31332864681)) (lf 207763)))) (node (node (node (node (lf 3412485) (lf 214393) (lf 3412485) (lf 3412485)) (node (lf 6587436581) (lf 21231582236) (lf 6587436581) (lf 6587436581)) (node (lf 20748875) (lf 14045642004552) (lf 20748875) (lf 20748875)) (node (lf 66442925) (lf 14312462639116) (lf 66442925) (lf 66442925))) (node (node (lf 53287563) (lf 17343522076702) (lf 53287563) (lf 53287563)) (node (lf 12866065) (lf 27674057756) (lf 12866065) (lf 12866065)) (node (lf 28105874065) (lf 14519711049742) (lf 28105874065) (lf 28105874065)) (node (lf 33484556981) (lf 17614231334948) (lf 33484556981) (lf 33484556981))) (node (node (lf 28089588361) (lf 19360397328) (lf 28089588361) (lf 28089588361)) (node (lf 13081309170838) (lf 8739489411272734) (lf 13081309170838) (lf 13081309170838)) (node (lf 56994505) (lf 17622160179238) (lf 56994505) (lf 56994505)) (node (lf 9024618900863164) (lf 17618526308400) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 8141339) (lf 7047752515075096) (lf 8141339) (lf 8141339)) (node (lf 34410429628) (lf 33868019808) (lf 34410429628) (lf 34410429628)) (node (lf 124647) (lf 16795926849616) (lf 124647) (lf 124647)) (lf 197939))) (node (node (node (lf 51718789) (lf 219519) (lf 51718789) (lf 51718789)) (node (lf 14107828777) (lf 24204306460) (lf 14107828777) (lf 14107828777)) (node (lf 54893259) (lf 28487237716) (lf 54893259) (lf 54893259)) (node (lf 33349199) (lf 14312731078670) (lf 33349199) (lf 33349199))) (node (node (lf 27560057483) (lf 51216480) (lf 27560057483) (lf 27560057483)) (node (lf 92725) (lf 13216729550878) (lf 92725) (lf 92725)) (node (lf 6128983214411523140) (lf 14522128550932) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400503) (lf 13491315433510) (lf 65400503) (lf 65400503))) (node (node (lf 7121154581) (lf 25814966288) (lf 7121154581) (lf 7121154581)) (node (lf 10985778093516840) (lf 17063668138014) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 6237280849675981850) (lf 55341104) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33878625) (lf 9023990731434034) (lf 33878625) (lf 33878625))) (node (node (lf 15277104901262) (lf 13767020679192) (lf 15277104901262) (lf 15277104901262)) (node (lf 30791799493) (lf 14592713467956) (lf 30791799493) (lf 30791799493)) (node (lf 117445) (lf 6624438387743752) (lf 117445) (lf 117445)) (lf 202053))) (node (node (node (lf 9808650761) (lf 14182424550424) (lf 9808650761) (lf 9808650761)) (node (lf 31452124810) (lf 17066620905500) (lf 31452124810) (lf 31452124810)) (node (lf 6020685853485732878) (lf 29966229512) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33858097) (lf 17612083851284) (lf 33858097) (lf 33858097))) (node (node (lf 27821153927) (lf 17345813477460) (lf 27821153927) (lf 27821153927)) (node (lf 15718443541) (lf 17340435068958) (lf 15718443541) (lf 15718443541)) (node (lf 45591) (lf 14522669618212) (lf 45591) (lf 45591)) (node (lf 34559356649) (lf 8177090283216934) (lf 34559356649) (lf 34559356649))) (node (node (lf 7471476828873860) (lf 25807617040) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 17205419926682) (lf 14594342955048) (lf 17205419926682) (lf 17205419926682)) (node (lf 113245) (lf 14526162962482) (lf 113245) (lf 113245)) (node (lf 198925) (lf 9020693538703420) (lf 198925) (lf 198925))) (node (node (lf 20003) (lf 13769705033752) (lf 20003) (lf 20003)) (node (lf 60657287) (lf 14043226085430) (lf 60657287) (lf 60657287)) (node (lf 8671741968485542) (lf 17610473234440) (lf 8671741968485542) (lf 8671741968485542)) (lf 211285))) (node (node (node (lf 22722978441) (lf 28505319452) (lf 22722978441) (lf 22722978441)) (node (lf 12865039) (lf 50380828) (lf 12865039) (lf 12865039)) (node (lf 21274189) (lf 14522126453772) (lf 21274189) (lf 21274189)) (node (lf 16808995381) (lf 9018903611069476) (lf 16808995381) (lf 16808995381))) (node (node (lf 6581132809) (lf 8736188997316624) (lf 6581132809) (lf 6581132809)) (node (lf 16792832795796) (lf 12528176360478) (lf 16792832795796) (lf 16792832795796)) (node (lf 114327) (lf 14522670142502) (lf 114327) (lf 114327)) (node (lf 128747) (lf 12943168136240) (lf 128747) (lf 128747))) (node (node (lf 6414433838244998) (lf 12389920552984) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 34007775925) (lf 24472764470) (lf 34007775925) (lf 34007775925)) (node (lf 48719) (lf 34415116344) (lf 48719) (lf 48719)) (node (lf 218399) (lf 9023170124238928) (lf 218399) (lf 218399))) (node (node (lf 15691170269828) (lf 8881050729097240) (lf 15691170269828) (lf 15691170269828)) (node (lf 31327621831) (lf 14596228294734) (lf 31327621831) (lf 31327621831)) (node (lf 16042568028328) (lf 9776968768524) (lf 16042568028328) (lf 16042568028328)) (lf 217441))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe360f32108ab983bc29a00d60d72b5a0d5190d05e40e463f18f8a0a19060d737a895e2878cfa83560878218da183ac2e6839ca460ca60e3257a0df33e8985836c1027cf60d72618fce401906638360d37cd9039833c0ea0358035832cd0236a5be32c39be1831c95e1d9897d830cdea8024f4f41b8f4d7fedffa3d360bf81090353f5d06e3f589d1268ca4626860bb41e8fb34088fb182dcd4a2bb8e3d82cc6fe1d360af2878ae62578cfa385835e26160ab0b7a07d829c2aa26860a328ca09f2f28db16f4cb021c79bd1826c55e17f6097289892a2c560930709b95823c96a2ae608b04d8035821c9c61fb608335f8dd581bc6ea81b43fb2dd83f981fcb0e1c99f2181ecaee2684f033de8f0181dc6223d4d0423d44ee34108ee181ccd7a35d8b5181bcdf638f502b40c902981ac522789606707088e5818c9622ba89a1817c962268605b1dd8999815c96226650034019001048c2f21ec8a0d047c11e0038121347cd1e34f8b51814c55e1ad604f15786bd812ca520ca5bd331d8e495a6cb0e1ca82f60e055732949bb5513c34606c837d3d5cf7a3d5535f4d7944d3f0dbd23f0535f5a6935e55c60473fca04341b906980fcd7e0bda01315786455a5c34a2c39f221af82ea0bd85794d7d69a4d787265a5535f2c39b864d783ae513600b2c08d721c68e457e5cbda2ef5f471ea88316fad05e4165be74189be62614f8b1fc8fc24178f8955cc39a55c5bc72949bc56f9d0423f15be31cb82f67c85bdb4169bd341790716f1c2de0ca4fb73ed90596edc2e60ca5bab3458d2e2d44eff4018efd3bad05e3ba5ba340090064115b8f37a8e156e1c2de7c85b832908dd50f4c05a0f45b772ba877626758db2ee8bb628358d730c8c853d1cbba7d14f0f2ce86db026842d04bcb6a2fe403b6f19fea6e39bb6119812e6f686da6ea868e6f485aa00e8f0a3c3905240c8f5e3da86d613e850a1419ba26f99b822ec80a610d855e6fa83026dd4f2330ca039301cbaa80246db6ed812e3d1403b6f19fea6e39bb611985aa00e412f6ed869a1a086a21a79baa04b84f66f9412f6f19fea6e39bd216a9bb6119803a3c390323da86da3808f064138f2263598da04b8c0e6f89b8622284e504bdfea6e39baa0ee84b204b8c067e5a0116e1cc0e6e18c5980ecbb232160372928a0d80cca520cb5f7b2ec8c327de8435808cf0e40c8f6a7f25beb6f19fea6e385aa182867900edfea6e383ba80883ca00e9be93dbd0123db602f0ec930580acd7e809ca4a2fc8dd96f8ce023159b872ca8c8522bc362058488b22288ae2ae5b770d783626e19b7609b806e0ac479f1ec8035014c75225e876d00ecb7a7fa9b8e00e805a014804a6f89b866dd8756265879d808c3ba2d885c60f3601f04981f2058601b28f8a0d800c07e26582c17d1c0b210c4de301f9f45374cdd22788de17fae0027fa9baa6ed84f66f99f9b2ec9f99805c3520d38035804db82803cbb2802c0a610d60070228035800dfea3014ec34148ec17ffc3661b55ffb41b90357fdcb463215ff33068b517fac4ca6ed9fea6f69ff26e89fee007813a0519b760929b8207c927e1439be62ec872210d5ff36ed9ff205184fe6e05ff31329bb612f8c321409be57fadfee0519fe97fbc4ca7f95feb6ed85066e05fe730984bd7f8cb9e3215fdf0ef86121545fdb2e08c597f5c7561e7c8aa1e747731d48b5e25e87717f4c07a17984057f3ca3e2684f3f22888822ae4ee74138f3d3aaceaa3b95fcb0d886d57f1c21a0585fc31d5879d7efc0b2283502f2e78bf93e0cf82404902d7eec0721379fb72e083fd7ecc0a610b4f1f4138f1d7ebc0822e384017eac4da1015fa701e9fa32e284057e7cc56307cc1e3088ab97e6cc1a3215f976ea9bb630184ee18b9bd97e4cb5200d84222d4803636182fa1935f8f3398d557e2ce323708d553d1c4ee6f64ea33a88f457e1c7560208b8e1e55f831d580822e387997dfd04e3c85f7b00784bd7ddc9e61934ecf3fb8ecd7dccec63dfd0323df5f6f0208b8e0ff5f6b25e9389403d0323c34e9f2e08405319ce9e4038b25318cc622cb8c653bbd06e3bb5f672dc8bf5077c9d23bd90423f741db076801e077572719886764ea569f5a78bd25c95f63129849a2dd8bf57d7c14a2ae5f5b2ec8f933068c95302d0223e44c076e89bb613a9ba923bcc0a2ca8c05203cb0a23b47f720387f62835f5730c8c897d4c6c67d3cdfe37e8b517d2c34600d5c2f1eb87b210d483770d84fe70b482b20d89de20a5f471d589962e1879d30bcc2e30a8ab97d0ca4e0cb5f3f29383317cecff67cdd05e3f04fb74178ff53a9cea63ed5f330aa832d6e5cb0a1ea884224e88e523bc7aa23b4c936e59bae1179bb9323cc922ce8c8d1aeca520cc43373bf900641f43230cd89e60c846b71ae8ab61ad5f2f2db8bf57cacc3a3118b517c9cc3e3128b517c8c34a0e04a5728e866636a49b325789b229589857c7d3d25eb86565d9413704d813e2ae5f1b09b85797c5c3ba0f45f1301b8191) (ReplayFast.packedGroup 6 0x8a6c0b60c8629703f83318a4c57233c613b277a1398a3cd72882628b2fa8b51402cf8e3f690098a1cb8e7f06283282833189fcfb23ff627b0b7833185ad37a293971252196fa04283320b7a16989dc7aa25362732098762266626f8108faa37a8c7239089c6230626b026849d899c76233da055898cfb241e8e4d3e2c7662b48f8a26660ff83f8985897cb020b48d723a6907e390623b88e9079896c8b682e8e41895c0b620b62532fc8bea1e5624f0248111890ce7237a8d6a890624b00882b1891cfb23be613f33da13d890cc723904a032808ddd158cd821588cf188fca72390623b3ec88bd88dcdea35a8e411acc6b22ae4413257883220a87a21d884127cd897d88cc0620444c2f00a82b1237cc2e2378851858c666858622f1ea88e588ac84a22c608701a8791402ccfa2f2a085211c8462ae42fb0be9009889ce2e6dd5f3b7ce897d888c1062928bf286f621f3e88fc987ccac2340a1f1886c8c282e8e49885c99a7cd8ff62c54ea73a99025884c2ea00d620f35aa20b37a8e45881c34a0df62032e1879587fc19a09161fb21088e1359cc7a2304d5b3598b3235661f72b08e7633ea1f32c59f3a261537b5c4937a52161ef0ba827187ac9aa7e18605827ce7e82761e72dc8795876e1da36861e32f287f1877c0822e38405876c9c61fa619f2f28e7e36d612b20f88b5849c55e18f60d701f879541bc842239505f31d871639350532fc8829413cdea6f450432dc878d40fcd7e37650331ea8821408d6fa5215013018806a267409f0278a0d1e1c786815500b0bb8035401cfaa3e54fef291a19d1dfc9621df4feb399a1253f9cd7284a4fe3399a0d50f4cb660f441232c381213f7ca467cc45570f18555154c3c6154455b0f1855912cc3c212c476b1d487691dbc7521db498b25789890f3c3ba0f343db0ee83d922ecafe22e4987257898525fc95e25f498f257898d2c5cafa2c54e472c08e450ddcb060dd4e4b2c08e49390cb023904e532c08e51231cafe23148c32bf88c122dcafe22d48bf2bf88bd0f5c3ba0f543cb0ee83c93a6d0063a6400b40c80093b5d0323b54eb740c8eb53b4d0523b44f0b4148f093e8d0223e849d341089d13f6d04240f4f9b4178fd93e1d05e3e64f3341b8f313ddcf763e14ebb3fb8eb93d8d0123d84edb4048ed92c9d04e4028b2529fcfea29f4fdb3f98a7d274cfde2744e9b3f889d1104cfda274400b3a680090efc3be10460972bea0957e2cb6e7e25b7728f8aea6dd61d70b78381393cb023934a5735b8a55846caee84661d3294a1711dcc0561dc5f572ec9f551e3c7561e3479b1d5879933cc96a33c427325b827126ac96226a499f258899d269c96226948531d788511e4c7561e447971d58795239cb0a23947c31d687c123acb0a23a48e32c288e123ccb0a23c61cf0b986b90e2cb0e0e2437f2c3837d0e0cb0e0e060f71cba0f5872c2da0c961c7150a1810e3cb0e0e361c31eb8a0d86fc7aa250883186ec83e21961b751380350e1cb0e0e161b382f8da986bcb3e2fe61ab0b48625846c962351a119869ca0a0ca61a32c287aa283619f0ca83320a6a0cd513cb0e513619b1d88825865c8022835be71cb82f6191506725e9aa93f3cd0a6f94fc71528ccd3e9c1023e7c2de7cf4983286895e2b987663e989823f38fc640190424198f9e386836221d4fa72b9835e0d68e1a21d90664018fa56f9c95e2b986d26f9613784d90656f9ce160a29be5864ca3a33ea0de8348dad863c1b206e8035837ca3a2b9a0dd862ca0620c618735a8e5a37a8ae61b48cfe4168e1583ac2aa83a4df337c8dee2d44f8f4108f8d860c40e75d617f36c903641ad06e2c0906a3914f4340c8f4185edba236c617734d8dd585ccd7e377616f34d8dd185ac39a56860672c387aa250a065859c662858cd6e36c60a7291a0a5857c18600d499b25789811dfc99a6dd877e317615b2f39e517bcc7667bc61571e987ed3cdd0223cd8535854d03e410901981eca4281e614f3778ba6283614b0408251829cd4a82961472da8b51268c9622bb89a1850c3522128ab95bed7120e696f984fc95e09d898584eca060c961374018fcd3ead06e3ea613337d86f234d8e3d84bcdf61bca04d849cb0235aa12584ac716845612731d8cce393a12381090155bed6fa568607b258a079844c9be26e8625816c95e287828a3408ada2615b77258a0595c6c9626dd56fb6f896f9407d02240756fb5c496fa6e193795c2c9e62828dd55bec34a4de935e5be840e1c3971a35c82de848a1262be8b0e0ec837e49f819a070a1125c2612739b9719848c5424d7611f0ec927d846c77e2665fcf2588aee3529fcd81ecd3281e5b872c39b857c8cb0e7c860a72588aee8294f7b0b78b0e0df83320ca81b23de4c9376184863244f7b0a5a0cd3cecf7a3ce61171038625844cc7e3938536843d07a842d0223cd537b0eb9379841c4ae1b16103258a0a5416cdaa190c64241660ff8348da9837c95e0a0a0dd83ec2ae0a7803583dcb0e0bd834a)) (q (ReplayFast.packedGroup 6 0x647a4cf93483de933a4d692fc39292f64d72c3958e0eb9329933c3de27f8b0e27683320a5a4d6444958e0eca4ce49064d70e68396451a4ce49e64d30f789fe2c389da51b941a43683a20e992f648383320a5a4cf05da0cd92fc39a4db64b712ba4b613da4bd932d46e931d41a930c3a24bd64bf1b383de2a78a9a27f89da1b185da0ca998a6a0835e92ec30a4bd64b792a84de64b64b35b0957e92bc39a51664ab2c28c8d929cbb27ec5aef01283c96a7cb0a2c3814602981e1187c61e6bb9a8211b99d167acbce150866278449cf2948ddd187c61e6a78476671461f119847e67a461b18789ce186411b2928a5204664a30c68edd927c5fa26585f5926c14612f64973068bb2322c8d23225f170129f15924c80a7e1648f3a0a175922cc7e39264871e9890222e648331ea47f24388bd91ecd6a3998e4191dcce615e539752883ae4e5583b248983991cc8fe241983d60ec90e24a983991bcc1a3155cd77359d5a16d9ea591ac0960c6a419919ca422bb8d32815620f396a20d918c8162dc806a1e6643b29482aa818a43a269645f28989022c5645b09a814200d6457289a4532b28b15913d3be6dd93c1912c90e31ca44639089ba2718b1689f88b5911d07a41f8fb240088b626d8b15910ca4603a82a60c9643f289892a0b14beb2fa8dd97f7ccda7f7643b35f82e6376832e90dc06a2dc88161e564333098b821328c5d90bcbce2f296d190acbca43c63fb512a38f0eb93594d4d35259fa38e55753538fe94420eb9351909d01e3ff64232bb8af27f0641f1f18bf55a7d35e2f3969d906c062046641725e96e1904c00e00882b58c6ca2a248a319903c44a1159d05065c02e0068195902d1c22f291997edc0667ed631b39fa31d36bca2a39fa31a36b64072bb8d462dfa055900e31a36c63ff0e595d98fec39a0e8931d8fdc02a0b063f381582c18fbc39a56e63eb01b82c1262d3ba26251ef24d892247b63e70ec92fd8f8c07e00d63df2b18b15388ce222ae63db2b189222c563d707281c600d63d35778d6e57163cf01e808226763cb29c88b58f1cce68f0cb7a35563bb815a3ba81763bf817a05609ba3bb01f82b18edd8da10d571b28f9719863c06e01d899d7d2c38286382f30e0838a0e182f27d240db03b80da00d633b01ca3398ecc10609447cb1f294b11d1c6ea1c987458ebc34a0e163ab2798a0620b63a71ee81be23963a30e894218e7c3a647543830d082ea0e05cd3325871631f9cd18e6c59a18863973c6876987bc34287b63930baa07d190cdaa1908e1d8e3c39250162eb2bca2e98e2c3422ae638723ea38320f88bd8dfce66503637b39992e58ddc3aa8dcc3ae4b6636f33b8579884c2f2884636b1c986e61d1498324789810b3c2d20b394258d9cd6e35a94e9864cd6e86463632d18c5d8bdc1ae4ede2f60dd504b33f8cfa5df4edf09982fd26ccc767b9481b2f28fe91f5ca2a20647cf25787ce3ef8fd27cd8fd63aa903a0c587d636b498b35c93b51f4e0be36c47cf25789b226287d20c58ede3aa8fd641287cd1f4c7d21f88fd640d8dad8d7cd728d6ce4e8d5e0462c5481b2878a3a4fd47ff20687fe28363532e98ba2283634f2b089853e2c91e3e2634b4fe8a2e61d63332b4887288789855e4e33239b97918d1cc768d0c546332633f35c82c70b18b158cecb8213784058cdc1c20df633339f8e665e3632f2b0a0fd8cacd022b4a0fd8c9c766266632384d9b8d86cccfe37aa1b2391631f36aa31b6e88b154eecd6a35b93b98c5cd6a35b97d18c4cdf61b19fe71349fe58c3c4ba2d44f573d5908181dcd7281d90758c2c10a41ac2e67cf473f1ba873d0b1d06a3fc42bb0b180160ae630789f88c18c0cbaa10d62ff31d8e4d8bec54631d8ccd1cfc7221cf4fcf37a8fcd7f6cc267f662f789188c18bcc75e2ae62ef2e28d511f3c7ce36b62eb33da06d8b9cb9e2db8b5184bc34a84b62e301c84052fbcbe22fb8b518b7cb7a7fc62db37a8e0d8b5cbf23774f7711a9e193c6cf763c662d3817a0560a9a2cf2df87953ebc346071837d1fbcbca28c8d6a2c0883e1e98c7222d8fae3ec87ee41e8a6a39062cb810a26e392819a1c383891f0c7c228362c70a29ccd401d00621c611f25fa0d38348da11fbcf8e27487ee0b2a11d8b0cd0a0a286d27324e9b3688e9a41162bf0b5a0c235c89d241d62bb2cf8d558adcce235562ab1968da9847c0b60cc57131ea88e15bec2e60cc55a35138fed521caea818899e33d8762876537b29c8871408d7124de902229194865be839a56882de84783318a9c0e20b8a03185ac1020c8611f03fa11d5c5c0761e4570f2e187995c1cac2285891a1d9a2155bcc1be00d527f2df8799452cbd68595023408927e8aa9711408d7125c3a16a5c1a2a65c58e7e24a8a164de914a408827687c94865bc82960a8839a568a2b30b7944e00d81ba88150234de832203f90218abc0fe0c862a75c4a2a649fa2ab0ec94858a9d37a294a2a656882de521a2965be62a70e694858a8d00a8a7c276) (ReplayFast.packedGroup 6 0xe9908994dc39a4226517945a5330e8839a428652f1c0874d94ac6a62ae51a337d8ab9464d1a223e891a46451a3468890246365273e88ffd948c7561d68102293882574dd18239a9189473ce562d49d3639e8e6e47391d282c9189947c39a44151cf74d8b5294391cd946ca42267651329489661d68d7e0b98a0d473ce6e39e91d239b87560068032473910e91982c20e683ae4509bc64345e6f42c83ae43b5e630f784a9752ca4a8b55d372d4a51245f5d237489d4a74d85927a25d4b16185827525d237489e6216a9e6d945d0c60e49101944cb52395874e1ba91c639791c9943ce7e39991c9942c75e1d6819a06b88f246c441718f8416106a0167d386bd941c6ee940c3de17e64ff06d884e23964fb2858b158a2c92633261f72658799387cbde8a24e133848a5e387571f28aa1f54a1c9fe27681060cc52830518c3212f49132c29282244972e2429721244c91224b971d4a0cb0a4a29286240928193dc39a49164f3395874d93ad5b6939d38e0e49499933c3ae56d64c30e892f97f5c0762df9fd592fc12640864b70e991e965dca962a0881e20588b1068c1a265d639f0038012078604f0c292f97f9d1da0ec92f16c7c39a0e8a39d04ec13a7f95af73478dd96a9cb7601c83fd6a7cbaa10a5a8b33685596a0cb7612580660ff58bf12498bd694cf163ae80c5691cb3a3175a330d9897a5255a1f0e994fd685c3ae4d55a0b0e4940967cc81e04559db3da8f4215459d30e89431671d12266ec39a43b598b65b94fe0e8930565bc3920e693cd658cbaa10c59570e69829654d61e50a83ae4ce5943586876658358cb6329a82671844268258cb63299ba1199a15632c44e10f99d162fcbaa62bc09a10c41271bb8125627c39a54153131c88739076cbb210a41270498b0a4c48c8e07699566a9989e6829a8211698be93b81461469a45076cb0e2c2994207681264c4989e32398ca6859a3211e98ae08e8cae68958cb2c38b0a0768c8e11384526bd98ca08e8cae6b9594304993126279941652c0a61095943652844e65858a715a8cf1627c43a62798a6655589f10e9942654996e2ea842e026996211e989d654c47e658594310e98a76a780a692d84254c4d3122a78a9a62986c1647ca9e2a6a04d638d9da6a2843e68758a704984ca4b553134c49a826299a1614384f26bda4ce69458a74c484fe6a05313049931211f847a4b5843a62998e2132991d638c62e63858a72a78a9a629531304992d62a78a9a6a2931217698a713286c54c4cb0a27f8b0e276832a662830a0d7931206b92f14b5c61e4b599526509a814b5c61e10e99c6674844e11e99ba4b598a5654c43a10f846611a9a164b598c9650c44211c843a1879a0a4b598bd638c42a1098baa02698e1642c09a109590317786c54b5c09a148cbaa10b412792a85221bb92d60499942640990a93c59032c28b0e640590b14383626a2590350681ae51956db17686c5049c6ee2a792d60498a9a27f89da92f99020cc85da93b81461b148af1bb874d049d2d61bb8522056857e2c284e60499a9e22b8c8e5b69aee3c48f6e6429fca6c7590b2c299095b6d9ba14099f122bc57e93999c5049c6ee14892d615f8b0a65096da323812667c9aa66c7804a6bb81f23c58ece22b56db6508c762c28b0e56581ae5b659432c28c8e65d990b31e99094b5c6ee148815a15f83de1399952930994265d9956328996e14092d612499494b5d9560568b0a627821231e8c7609092d5650d9426bb8f163b3804a93aa01e143a4f30d89b1d93ad942939daee3c48f6e7f29a89650d9c667c850e65064c36a7814693b84995ace4c256587125ac64c31c7871655e5f5b436a0ce4835a6f1849455680c70e1ce59c33708d51654e4e6670592f7d584a1644ca265f7590b31d96d9640c9fe276a4c163ec42e0098b5163cc39a55f45231bb852162dc3b258745232c299121488c8e64b589b02383bd148c522644989a15f98fa01083ca6428f163ae84d201084e602d8b0a2c3990204c81e2076808a02981e6031830263c84ea62d9a6d63cda3262de4e6128a4bd626d912148990a2c28b0e62684e6640813263c81e262d80a613a98ad640cb0a6409f5a647995213a9949647c4f213f9a01640da6e13c997563ccb0a2c38132647589b6448522134992e6268b0a2c39f5a64084fe63c814693a64ef2c28b0e93ac092078591364484d2148a4ea644591f08c991d93acb0a2c384f6140850e680995202981320785913148990a139850214399026a798f1148cb0a2c3991293a9a4692a9aa6148995604c81e2029851a68264eb1349911670e4ce12758fb64298fa67064e72e78b0a3e464e30c480c5670d9c2671a4aa13d99f1937d82a936c39a54264d73108b51934d1ea494839248758fb64284d263e64cf2c29f5592dca9e2a6a4b590ecd4290e64b715786c5647c092074590b0f7a4be64789fe276832a93384ca642591f0f789fe276a4b6647a4c30caa4bf934a4be930946d934cb0e9359419647c5e6))) (q (q (ReplayFast.packedGroup 6 0x99dcbce369485330d8851997cbca858479f1d6879d5d2c6721999749899cdf29974ec33b08eb136dcfda3e38db689987e9270c9c23e6667320f88fe219666f2da8bf599accfa385480f250880d999cbca2478ccd998c8fe06ba5ad891c8fe06b8376891a5ad997ce3e3489f25996cbc22f297e22508a3e1eaa65704188318aecb2a8ae66532cd8b4e355664f10d87b62ec88f1992d8da10c65f72caa5f5991cb422d38d8a96866438d48bf598fc49a30184a998ecb4210b4c032d0875a2d2875e3006637198974d83fca1e83f662f04ca62d98cc7125f4662f02481cd8a1c0828a15ef32f29ef129fc9d229f478f2df878d98ac07a100662715386c5988c81e23b661f04184a5986c3de181660f3618d827c948772f2a60d10ac42610a80ae63647b31eca01921bc86e2968875985e0423ff66132f29efd77ede0a1659df9983c5463fa660b3a1874d879c8068796607287a0e1980c3de941a5ff1a684e5308cb7e3088c5597ecb8210065f72ce8c5597cc9e2279864597bcb468f065eb024810d7abde1a7ab8ca27aa49db2768ab996dcce696d4b472cc8b4631565e72878a3261165e320f88fa31fa44639365df23ea3dd976df3683865d706f82515bcc1b65bc65d312d86c1973cb8a10065cb066824186ccd6a86c486b3e1886989ae26a12a65c728a8ac63409f397ddc9e27dd626b89a8111970ccfa7ce627720ba27620a65bf37a82c596ec7aa93f62ab35ba2a97cec91a1d99f3a2c565b72e28d5587ae05e28fa1e91dfca3e1df63637c68b328d865b3404832596bcc7a8e0537b297937996accfe384581b35b8d6a5ed576b5da8cfe33e975d5dad76a3409819969c3de12665a31d68966283659f2b1a095966c1760608035872ca460a6a1c9965c566963659327589f20c9658f0b68271962c9d627c8329869c9e2869650b040a50a952658720c88262dc9fc1832ca1e8326583249892223f92d195fd0fe00d657b43a8035034c2aa8ab40cf03380020344da736989ba36d657735aa57331c8e4e82ea38195bc2e68a5656b4478035959d13e00d65630b880e60c9622f250a22d8c9cad28c9644b39ba4493e2ca1a3e2626f397a26d827ca2682748df2a288dd87cca2a87c619f289a19d91cc90e91c5fdf1639fdd417cd72417655f0ba837d8d2c7d68d264fb397904d858ca3a85861f72b0a4f92e1cb8687d64a32e7812d84bc09692843d31cba12d0eec3ba0f45fa717c9fa5846ca3e84660b737d86f282d4fff35a8e45334e09624a8ffe4078cd1105c55e0fb83ea105601b258a01922dc9021e988b5956caba237c14a237505b35a905a6e365570d28b0e37d8af22ae654f0b78332513a0cd46fc83e921515f250a521455d1be4558cfa457650b2d08b362fe51bf3408cfe46f642b8368332902c0fe2ff5c5341c9bea38350db41c9bea6e3500b4028b362d281963168c562d0a51694e818a7be9c520e6833e466a40a90a80fe4368bfe942642b7be919a294a1ce09582420cc916a23d893e06682ca46c87a647293b731c871a4ed640b2d080262f08bd29029145714c1962d28b36315a51694e9efa4028b42009910243c8a267148bc22f490da902c0fe129a1ce10d5efb251a521714d102065910a39e8aca2cd8b4a316a53a315818a40287561d79c5222c88f624f8b1643e8ffe4078cc231c910d714d10294ea5162d08b360098a82226a512948825643c80fe24a90da2ff84327a79e421139dbd402cb362d281963168c562d38b42945a53a062900a2ba889a354a5222fda40a714910a44190f243f910224a8cfa7be500b94ea5161d5875e22c88f6251a40a84d9c52442910643c90fe4408e7a915971e3fe82768a69009714cb362d08bf62d28b4e0e691c246691ce28c9c5184dc7562d38b36291899e81582aa3555c534718ae64708b4e2cd8d5246d8cfa714835a0d891bb261a136384500b43c90fe4028a1a28c91b90c6c31a2834c0332188f1065e5422d08b36945a53a065810203f8c02436a40a90aa50994fc6ea1ce650b4728b4a2d08c861508c76793642b950a53a9458196040a53e39580fe436839a44190f2443a42a19b866243990ea1bf931190acd6a24a8a2a8289036411a0424008b162979bd1065e50a90aa51694ea54200b8b422cd80260db8bf6948894225181960788241942e42a945a54e94ea2ae95087560068b4a00c802e2d08b36009836e2fd8a4e8c2a52225089463208436078849a0f782c22bba05633da50a0e6910643a90e643da55335b865a8c6cac68c6650b470916a45691ca942865a31d9c81388c7561d789662bb8e22815642b945a54e94ea2ae00680322d08026129a42a79882c229183320b9843590ad14e0e690e1902e40a0e6a42a441654f950a54d436d1460e690d9953cb42009842e9458b362fea54a954839a451a40a95365532d0802610b8b362fe90da441a42a953c5427849bba1169d85952c7561d68a4e20b65478ea9f3d950ce8294fc6ea1d3653b94e839a0e5909d94ed102) (ReplayFast.packedGroup 6 0x5d894fe0408a4e35a880e6048a1e0a2a32a196a67e0cc480f52197f653f8ae20cf982a35a998a5f88a4e0408fd65d88412363836e2588aee872808696a97aa0b5871a37d8e9220390363e5a5c226da0e2898980225087327b8626331ca26284a60e3040917e23d88fe6008b0a838a5e30b8a0d9970c65a2bba1668aa8db25b08cf6996a056600876299c43370cd837596ad98a96a94879b8a2da521839a2b18a2a2488b163fca042542905e53263ab2b1a5e1606c806091571789f8b153f5cfd660697f6662841282998121d994fe28c87c63638e9224797168aba6be09d87928c98fca3e886f27af9ef30d8886d5c5cbca3638e921f188ee7bc87925c582a2715835a736581b3f5a2da6628412606839a28c8ac62468b163fe8f8e03f80b682994fa1d9a3aa1fc581b662841282983220e698198eacbd6516581b09d94f25c194f93f5d98a104a0a63f5833e970810229396fa606a70a5fd981260a97aa2b88a1e1c682d620390363ef901685996c28aba6be8368276961899a600876223f8c728ea8bc2330480f3bba0420dd8e4e0668c6a31c880e600670b0e68fd5859cbce85966f70b682960c965c39c28fd766284128298b069bd895e28794f253f94ee2b489220408a4e8f796fa3fc8ff63fe94ca8109f363f682d635b8fd61e8a5c2859945a542a6be1c68e4e9618c7253d65c329381022878bc2970882e8ab876209d89999bde0a653e66ef0a0898599dc706986661704187817cac9460419b761dd8d2220a8be27ca65db81789aa28f9f85965c92a24897d57f0cb7e7f062a38a8936619b939d8a8c67219d96a18a0c8f6093619b96682412e1c07e2e149e3278a28185fc99e880a05d847cd6a85f60e300da01604d8aba0528245627d036297a61541ac296965503b090825625081e1021ca4e0a980853a6e4263334e13348a29134ac19a6e54783251a699104c4126279825104cb061e08d2a2578cfa287998a41aa11e40e97aa0b58d6e104893e25198025f887a62f28e99104ca1e33e8ad610497e22f28e11104ca1e33e8ad60408a4e104503b662a11e34a8cfa41a996e5f88bca287a0e240e8da235a9829847c39a41a60e37cd9bea60a8dea82b44131048bc2368832240e8276976548765b998941ac7826628d2a2878ad653f906a53b892a825971e8a88ff941aca1e33e8ad62c189460408a4e41a94ca0b58d6e1048bc2836a11e281a199384cda240e9f366faa0e20d78e1134ad98a34a9812416c39a53e4d2b1e08d8e34a94862b9905a9c28a3299d839a5d897aa33f86d21968d6e19066773638e969bb80d223b839a9bda42e7aa505b5218ae6363878234a8a4683aa56e9c28a320e697625b08cfe1b4866e4169829521cd8e1e08d2a29194fe28a8aca9c38ffa3f68f8e99d94ca35b94ee2f2892a827948619682aa52b4d2b2518d2999dca4683aa56e52b945a33fa6759c3cb1682588f653b8d2b5c682a60aa8d299c2c39a5f862b78e9a01534aca462ba89625c68776040a2b60a6882627d879e04d884a34a670741c9f366faa0ad9c0c3de9b165c32f39459418c66e86147839bb878241893ce5fd981233e8c0a5f881020c882763f8982996ad7e265bc2e683650638b6a6ee1e090620e694fa65b8102248971e09d83218b6c39a53c596f2b28a2a53ea5c253b506365b93051e0e6ee1e0a2da4f394fe5d88a461b48cfe96a9056418a0423f6a6765b0a56e9c097a98b6c78228a839a2b294f252b8cfe2488b163fd9bea8b695099bfe1ca00d47839bf996e0e6a0ea5ea878240da0429c0e0c260a49af23f98011e0e6fe65b82aa0e697f69bba0ea9bd80d25b097aa9658bce45f8a462b9833e2c1914a8598da65f889ae33d810295889a684e878200d982a37aa0c241c8f9a20f9802250a4fd9bfe6ee53f930653c8a2a2b280d283a892251694ca2c5a17b2f38d6e198a179845c2d61c4a1159becb7e2dea0559bdd3ce5ea80d219896c13a9c9061e981ae31e8ea59bcc90685566ef0e8839253f506f24f906d9bac39a52b66e72f5a4ad9b8c39a53b66df0b583759a7c66e9a766db24697dd981e20e3f0a6059b5d0029174d671e98d6534ac9461dd88b1158cd2a15866d302480359b3c0ea0c8514b28c91499b2cbca4c25533555951e1d99531965c34e965527f49f88b19b1c0fe0cca6c312a849a0b8a3019afc0f69aec2a20c866b722597159acc93e93f66af035a59a09366ab2cd80359a9cb5a0f652f74be83de4bd66a32d983d9863e18e06440871e09012863a3ce02166072b5a6059a7cbd6369669b06282559a5c13209562b76dd8b7a8ad631f28aa31d3a9ccce3a988c136dcbca28c8fda36d89c68284c0b2478c099a4e28620b667719ba6759a3d79a19896b5302cad21d98bca30247b30b887b199ee67a41297899a2cd8687062771d88bc289d4c0b28c8c09961c7aa250a5859a1e0ce0c866830429f4199fc2e65ea667b15f904a3409879847ca1e84761db2f08cf63684c0b25f8fca7cd8c0a40ea1d9)) (q (ReplayFast.packedGroup 6 0x70c843e70e5c0f7049c0e0d89c91704dc120d89cae10f9c99704dc1610f9c1195cd21652e83a65085c230d6835e708589b18498990f5c4420f5479f293879e00d80e6209654b397a289564d6e656493720eb9471564e782564a0aa5b165230b78332953a50b08e83420df64b70b881ba0df622b0408a4e2ba87765c6894602188260a6879e05ea22972dc8fe95c5aa71359aa5167dcb616d859e79a5cb772f858672d428f096828d898d33a92d93cd178c5e27c64d572db8dba3555543008802a075552f9c59821468c01246854d323fa261388c8fe95d4daf97d812d1bec1027cf82da0b894d2942a59a0908f9e0c88dae1e0903a004814205182c21be88ae13985da0fd9fc2388a5f638986c5534c1020c89f3e0b982da36b8a4e9c094d29b1515f36b8102293915e95b9f3e0c882da54b81829c082c154bd15e0408dae7cf82e20b68f9e0c88a4e95ba70240e80120b054d30f882c1457cdae0408782942a0da0b782da0b882e69668242095819a23d89424a194d29e18702457839a594966259c8a1693c8b163fc8faa8e08c725a3515f4579569534ce7e28a81021e08dae942a0da0b882da9669286095894223d82420b982de2c58ff23fe8faa3f694d20e6819a54ba16657d95f28e08c72582552f066958696b9589534ca2a534941a8599425534c19a54b94d6534a38231c94e954bca2a35ba1669df52872b08ac62b39525468c1469cc515f39b94e254b9542510871a35ca3a9388c1022fea54536bc1021e08a4e468a522952a50a45788f62f09286034a56e7cf8f9e0b2a7861d587022bb873a1d3a0561c38e2233d833a9788dae46991b28919135978d0d643da24643e4daf2b38196446911e44e865a35b8dad468c10287291a2978a5999e2cae22b99861900ca2a90065d7250a5d59e0e78251c51a3468a7871b9a609468c102095894209089622bb80867cf83223e789fe0b881e2916814a46867830e696e59dfe77e0e694799dfce6a1c6839a519a572518677b12a849e0268435626cf1e3b9989a2c785556e8ca2a2f2a0966e88da19ddca520cc832a024806291666ab9aa840198ac0662dd8401272c9ca18965b325b89620b04c9f96c9e523279e4996cccae3289efd840ca460a9a5b179cc5f298a5e6700481d5753ca4684044171c88415749dd4e7499e7216a9e65753e77675385867a36777160859274e48bf3eaa04222f677310385359dbca52375676b01183660585f1711b9f15740dd0274c845673a47c363687c19d9cd7218960bb1b9873940cc93a40c5ce37389eb216d9d6909ac26a0ac4e47258896a3584a6f0b7a20529acd6e198a11522fc8c222f89c688f41df0778e4641d907e2748efe29b8375077ca7a29a81de0dd48c7393a0ba231676352b97620e695c93a7c4ca3a7675f079a65a24c97e13decaee34ca06d30dcf7a0d0a54d12fcc3612f62ef8bb85fd9d6ce6e607478734e8a421e165af23fa5ad237cab2237634f285a34d936c34e93660d3285a0d18a4cd828a465e728aa5e5308c8823086327286a325958ca4e95867570d0a55d1f3ca361f353b70b593b58b4caee8b4643f39ba43d8cbca1e8cb62bf2c0a2bd9d4cbda373674f34c9b759d2c5de9d1cce63584a032778a019d0ce6e4af4f371b08f221934efb3cd8ef99cfcbda1eb8821505ce6e505673b2e28d619cdcbd2334673397e84e59cbcd7a377672b2f68ddd9c9c68219367232de8d6137fcdfa37f8e1e7d38d7a376671f38385b23865c7737a8e19702dc0a0849c759c6c96e25a85799c5ce6e60c671339b8e7a60d670f60c8e6260b670b1ed88e55e5ce6e39e97959bac65e3f9541339b9411624ce7a39b98913e2c92a3e261333a0a131818ca428186667285a6655d2d74a4e7865a4ea66e700da5bb250a5b9878c766878667f0f785f599cc84a05562f3259a2f18bbe2ee17d666733da34d996c92a24d92a1970cbca33065ab2b29b8d936c56e96362734aea0a64ab619f24fa0f321088e9834cac225f499f2c2a0f11e2c78a267608f151819e1c78c7614c51f321091f1822c84224e9711416cb527d3a08d14ac66e340a1f66e8a19d104c41214a901b31490213f5e0d22614f977cda2713e2c90e5f6452b3e5852a5fd480f5be9bb602d82763e2452b203852a3e58fd65d89812302cd0230247ef27c82e2822452b3e597f63e5880e1fb8412662905a2918aee53f97aa0cf891e1968db63bd901a35b8a322f28db240d8f4e0b587120dd862613f852a99947ef3e597f6104998a291880e95b8f961fb64af1508fe91fbc7c636388ee0b98a462bb896245f96c260a8e922f5891e1fb9b52600948637d8e3e4088d229839f268cac7b628354871bd9021416e0a65d84f978b694863e5880e9719059838cbd619b8db13e5e2da28a8ac6203891a2c594863e58ffa0e68fda5328d6e196a09d521cfd69ba4f978b68ac6662880e291a56e3f5a6ea9368d6a2468f9619ba4ad3e5ca2a2c58ffa3f6a6e636c480f3f5998a52197f65f8982a) (ReplayFast.packedGroup 6 0x45bc6e21ce50b735c919e1c58c7e88f83ae42d9efa82a916d42dd0b242d872624389467b751c3467801a00c802e00990ee442890e443a57a82a8d7237a8716a2790a1460d0f228b9efa42851074618e6246250cb890913a44191c20eb918282a90c9890e51e47051a70758a6d385c3ae43449c3471a50e2bfa24227090724699bea7ce8e1633e91b5959d1c646aa7024746137399a8b97cecaea84d5c832859f3971ec196471508b42183ae4225c6771e9c821849c65746e53a44d908e0ec90d56d2dd266d29d1a7475b4b74985b274751b31d5801a00c802e0099132919a565467e7824408ae62b691b1465c756465a46646751472948b422cd82e6944a56e83691462ff919a2f49b499e0caca9e068af0068b4e2cd8d62a2b970a8124c5f2d28b363a0a52e31767832b38ac245d51b31d591c691991b545dc756006803200b802695fa46644250fb37d90f944bcd429e050bf42f917543ecb0e0d2a2f142fd0fa46c839a0eb912e82a90bd9e0ca469e0662b125a629968cd7e2c382f696868c72a98a9a283418706180f209568c3309a499a2fcc7a6035957655962960dd8369c39889a2ece7e5bb68b72bba055318c6ea1b98c6160dd83639d9829862df3e293a1899d2cb8a9d25e670b0800e79961b3396a1b1839c2aa83968b3342a34da2bc0320b068ab1199d8d8c0c49a8c084a97d8c4367d85c1b0d8835e7065c27709836275168a70b7a8258c1e45e1e9a30512fd4a64e5902212f87168f344bf5d18df66f8834a81f87261baa3ae52089f21b0819a07081b235c84be5249cb6955948da28c40a987689f28b82c5a26e09652268972438c7272468931c3a3ad91ec7168ea63cf6f89481477d1de0e5a3cd8f2c7a62418c728f2a4795cfc44278454a33239e554e5d73e52893959e0c2aa26955bf9df856e9e054a3a1e95be528973d8cbcd0235b865a8cb688f0aaa801a22c19a83d68870b7810a1ae49c337a8d6a23f883e8908c7289689c241c63cf0e792f93f8c2823f85fbf8f39fa1477d2120e491dd1f0dfbe1f068830ec91f58e2c96e8e2686b20789555d1d0225d186eaa1a687fa1c95b5a1ee0aa408687782a95b5a1cc3964a2686f1b8874da1ace56a19c74e40845e333985e15d1d7465cf8e5e5d068630b883315d1ce7a39b97459bac2d29ba685f1c98749a0dcaee258a46634ca07a3749b821d58b7201f89fa35e8d7609a8c1e2d464f31baa4f1939e836939685b0e992118f8c1028369c220c882da8f86857066a819a14c39a567684f3d48629933e836933684b00980320bfa5a1a11ca423776843766846e75d683f9e69b9da0edd7a71c851677368370e6a4c1528c39a5286833291a055626c25a6265a8b0969a89a0bc06a8b3682b17a9fa1a09c0fe1ae62d77db89a53c6ca4a35fa2d51dbcb661db8f1a0ee68231e9a219a07c3aa4e9681b03f8241886cc7e8865c93724a1f5a05cd7288f648739a8a2a240a8129218faa3ec8ff241e8b162978ffda04ca2a35a8a7229682c53eecd6a88f4f3b3ce8fb9a03cf528445a0769f9a7a1849a0588fe45e31f8ff23eaa04288f88b5a02c2822666807258a07a919807e3cfa2cd1acc34a2ae46af1ab86b19bbcada9bb6803350a0619ffc01e06467db2fca7d99fee0fa81767f72bb8ab99fcca5230d67ef35e8d767c967eb03d832d9f9ca5295367e38d48bfd942c2de513a50a83361a3292a1a19c0cac623ea7019f7c8426e587aa22c823220967db2928831234c8d23235e732e29e717bdc20e9385bf76fd9f0a1f89ef59f5cb6a31560ff340a0fd9f4c54219d9e099f3c10a7cf67cb14fa7719f1c54231e85359f0c2da0a5a049933d32e933941d3f1cbce3f167bf1bfa7af3a0874d5a2d68a9eb67bb0b7837d9edd68a57767af9eb95e17dcc14a075568b7dc968a34296717dcccfe340967505bdf7205b67b307e81ee6da67af33e95d59eac2e2027576b5da982e6058d0a5d967a76de820e6ff47ef0b687ed832cd6a832603f1cba03d1fdcba28d487f61e68a4223b60372ff8bfa35fa0359e8e1a63774f9f0428f9d9e7c3460df679b11c845a73b5d1b1719d19797c59a7495d1f797858e16e9d1d797dd2e1689e5d974e0169746797294a2d588ecc7e069a23a39067933eaa04284a89c6390678f39b8d6a6e8678335f86454abc6e24c452631c886e21d0522f3a0a16d47dd2ae48b91f682a92619dfd57287380620b067772ca8baa9c5cd623766117194a1158bdc7a68bd63739dd838948be37248b670331f883e911a489978c8462d4601335fa0114b6c0b210b526349892da0e6922d95dcc722439c9322f8ff170cce3e3748dd62e88df1708c2e20399f3d627ca2a35a8e6e2f29ba26278da1404d01285f4d3f34f9c172da8dd1687cdea3978e4162dc17e063803554be71260a8e5e6094f832dc8799014c97a0148f823444f4754b8e7e399982910ccf4610c80ae283525349498b6687921d62dc3960e692b1494d42a62d9251704c4ca6a05c0f7039c220d6835e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b650af35e8baa27350ab2ca8b3e35e8bdea118d61428cdfa8a443bb2d9a3960ee50872948e95364dd3e74c8d9274e4c93421929232491e1421d086a0794b9421e3e6324c3b60eb92151e2caea1e2444b324844a7428456754444b112843e7904c9376f9d8211b9cf1117c45e4218c9211f847a6e950871179b9a75d8482766445f117908611484566f250871179bae1189e11117c44e117845a6ee4fd33708eab3f48eaa740844e1179d0d3f4cfd2a10846611d9d853f4dcea739847e73d4eab10f844a5cf4e1747b91fa24993e933ecd7290f4b3729380fa0c94b33089820e70f4aff5a994520eb93612a0c35a7f149c3589961a33e962122ed98a65447cf2cca1ad0dcc726070a3ad074c2c200d82e23fb41a30748372068839a45f41a307483720cf87ce0688d8e42f88ba2a0839a47191ca4568ae637a86d22704a8306887ce29ccd8e22fc6e298248bb94581d10dcd1021f390ee44288ba42f81d20688d8e94ea5160dc86fa438437339d90f628aa5de3fca0423ea8e160dca20e44348bb074a5161f3910a4408aca0688e760748d8e42f801a00c802e0099f3a95f8cfa22f9efa43c89029178ff23fd8faa6fa81ae43c87a622e8a7238348bf94e81d11f3c1d206599ba45f44131049251074c8be45f88be2a090c644081d21f38c5e46d828200680320ad90be2d28b421c991ca6f89cd245a47cf22f91022a090c607481a242f8afe4718b3646d828233ea0de3f48eaa45f8a3a1d5875a6f8a07e45a89e60b28d6e199a1921f383162f0a2564664b3722f917e0688a820748d8e4284a83074a0aa45f88bf0748b3682a88bd26ac5da17789a922fc7268eb819a42181a236390a222fa85e0688d8e3a148bf22f90be1d78966955928631e8a81428e07e2798726317916e42850870688d8e1c9908642b916e42a50af1c99be20d2916e2d3803215e915637d86ea1af50ab3178a3e428508706890863638c5e28f909e428c75600680320aca652269508722f81a242f908642883ae43f50a36f88ac20eb90ea35b8666243a31d421c1a236387561d68b4242890aa81f89e60ec90862518826208810604b50ab42890c222f81a228a90be42ea5de3fd9f3681690aa427c6e2325c7261ce4b3707481a22c38d8e2cd8c9679b4e1743c91be43d4c970b78a466f8a645317caee43e4b3742f81a222f8c5e4628b4e3638b363548e8a2d28b4245e918633e8c9631f9f0d317c8be0688a2a42f875e259a55645c90ee45e918a9778d6a3fd9f3681691520f4a47a4584a830688a2a2a091925c54a8342f91928e088c21e9918d22fc1a23639d360688e6a39d8e561d191d1074d0d642f913624381a29438a2a2b38b163fca0423ea8d8e74683ae44890a6450a3ca449915e44541a322f91ca22f8a8244da51622f8a8244d91020cf8c5e37a90be2d28b4242b8e563208c72068916a0b5871a385907e3bf81ae0dd41a322f8a8244d90ca42f802e009914694481d2068909d42bc8be432875642b91b644b8c5e22f910245686d245f90be2d28b4e2d08b3632091ce31c9ed61b9914d42bc8be45f90ca3178e0225ca86ea2b4c5f22f917e2a09c7a44d4a8322f90be2d28b4245f834a82a87265a690c6472916a3258c7e1c59e961ce86561b8915922fca82317912a22f834a42f883e2d28b4e2d08b3646291ce82a87260e190d20668a2e920a27e8f648bf4328a82317912a42f90ce23e8ac631f8e4237a913e8eaa23e1c387168eb819a22f9c923fc91969778a4a28ba5a26e190ad44fc8fa2b189ba2718b1689fa12944ad0be44f9be245991ae31f871635c91aa44a8e4e41e907e3ec90022c589b628b88c242e9cdf0668a6d46ace5639891721d191a944fc90e42f512b2af8a5e2b290fa9594c5f2a090ca317912a0e690f544ad0ca2a08c5e66e8c5e44a839a443512b42f908a065839a4424c5f42f912a44891424228c5e44f51c31c88749390cac620fa4469e48e423fc89ba2c551a7292882d422cac620f8dea9124a8343291c22a0908a94d908d422ca8200b80264699089470c3a60ed83b24289183435a0aa43b4e1731c8d723904a834608e164709cde66ea5122a082e629481e61d5801a00c802e2cd87225bea56e804a77e7d68402815861e3708749737c39a38551c394c8e1738590ce467918242f90d64708a527bea1ce95b912602d911228989029178ffa3e38bd285551c30eb90a5460d0ce42f801a00c802e009919e4709cde243910e95e871a35ca24237a82c62899181890d10a06599b9737c39a470d19e4338e1642f801a00c802e00990d6450a56a35c91224708c72687907e40083ae82590a67be9125470d14243590be1d5801a2d280322d0913e46ca4663a08af284c8c8244682c231c828a73751072baa519433cb4e2cd8b4a42dcb424734e1742f875e2d289662d0a5563258e16441a0aa42d83ae4338e6243450b74428e624434e176f8875e259a5564708e16458a0aa0eb90ad385c75e259a5566f891c242d918a82a8e15) (ReplayFast.packedGroup 6 0x62c807200f9a6601099be000808e660830e27589f20cb89ea697882e1f893a216f889d01cc03e69998b201099be000808e660830e27589f20cb9a4211e89ee17a9a723768d9a4dc83de4e4403f62c804266f800202399820c389d627c832e690847a25a89662588b7601c990600f848e2ea936a2d480c617a9a7225e9a5e032e2863109f6d031c00201099be13683f9023c96225b89f2275807a17982bd00fd9fe023803e690821211e80020c380c63ab80ca0d69a4a16298990d6c96a25b89ee27ca72615e40cb690847a000804266f857e174989a692407301099be2dd98b200089ee27c89d601c84d66a984067f4848e17499820cb99fe1929a4a022c30e1849375000c04266f8f6246a998201099be0228f6225889f227580021779a72032835a697897a1379fba0ef832e4e243bf0229a4201099be47b848a65384fe67f435b5218089000d98200080cb0c29a4d000c35a10e80ca6609a4a0969a4e3d8857e0f199fe184867a3d68f5e3c78ee63b485560a38b1e00083bd0f1c35a032808a01099be27c89d6122848e62c832e2259a661f993090d6c04266f9fba02240cb3ae9981022c08a6909a4e0d680ca11390ba67f40cb02289620d6a46269780ca6418f62695804266f8aaa2a983c6660836651a897a6409a710f1c04266f9a56641808a0329a4e0d68f6227b89f21769a4a0d890ba67f864a69b435b69380ca01099be3d89a42699847e0d685f22e1435b6909a4e699847e0d680cb0229a566418f6201099be27b89d60f7848a1259a4e69980ca66083660f185de69c8dda366949d0f1d9fe69389ee27c9a4a192861252040cb69999fe693804266f89ee27c89d617c85da69c8dda692864a36686125c0408b3d8804266f89f2275808a0fa973e0cc8ed9022d90662c803e69082123d8804266f91ae693847a5cf85f21769a726928b8601099be0fd857e2d89a6a5c599fe2ea804266f8b6269a9a4211e93623638cda25a89662588b523038c422ffa2861f19a5e1d48b5e0f18eae3d680ca19f808a18299610f1c3c631b8b255cfd8b26909a4e11e9a566418f6201099be27c89d6660832e0d9830e4bd57171409a414d8da42928936269a850267f43070c192f54d8cbaa2fe51af690935e11e9a4d46acaaa2a996d93d8c04266f896225b89f227591aa3d8896225b80660b051ab695896e25a8aa62aa86c615e86c21c891aa6419a4e66085ae0d994ad46ac0428ce99bd3e0c9f22758331225c96227a89d620b8832225a2853d8c07a0afc3320af4edb258896e0ad4ebb0d79a5538ec06a7f04b671f1811d2d8cb9e3ae40430109a4d1f9c9621f9431346aa70e608404301099fe2d89a421198b662ea8e3a3c48f620c4994e1439a6a3aec96a2598b6a7fc43132ea8c067ec860a124867a0c498b138eda421198b6238e83c92d9da4269980422d999fd38ec962016804a6979fd66414b8769c89ee2759a663768d9a564435b6419982962835a92e4b673289f9a69a47e71f187e21f99a5e9ad9a612d8c57e16a85ba695889f0f39a7101bc06e96c43cf38e91ad010d36201085aa1619a561a09a49010c44225883ce3c58eba0108b662d88b5a6979a726999fd6918990662c804a023820e03280c61f1830e2e1998117bc89e25540430f38f163ae8042697805a17b99063e091ee62c808e3b682266904f8365384fe6904edb110a4e117bd3620f38f063b98042697805a3e08f123b685ee3db9fc95a6caa62aa86c517bda565a69a721a09a4a17b99820c2835a0a345ef01885ee96c569b69586827f79a490a4c30a0d6897a0a44f830f38042697805a3c58eba1108f8262c51732a889622a19699010cf163ae94866418962010917262c880a224a08545cc04a1108f830239ef5010d486641804a1109a623e0806a01f98b2660808e08580413e0da626418f163ae8f8245c9a655a6d27e1e4517332e9a413e0c9629188f8262c87c60239171521c9627f543cf11083ce11089622d99a5e7f59aee641536369684fa69051ef017896625b81329b451d3666830e63451bf665830e63349db661830e62e43d727589d9010c44601085b60c39a520f551af2de8e452cbcb2a2cb8c8546acd8e60d8e6a3969825468ca1a831519b09da325465ca4e0429f45464d19224989224b151934b0893660f48db2c289ea2368ab9461d1867479d25463c2e619251877979b4945ec6aa94a517308580c9459c26e0ad51634f3915f4ac83aa53f51572b28a2a8d590f1454c13246850cf39f9ba12ccc91e43343bb01683b908ac22a2cc418725181851dbc05a1db5147288a80944fce6aa04512b037a5d5449cac672051231329fd9169c5a66a2511708ca62d43dca229bb50f3396a235355ccde3554f7b2b3a789360ce823de4c0337e8d81237cc0206848532a888dd054c15221447872ba8785435c6ea52150d395ba6c5433ca1e8784fd72878fd5432ca468b450c728ca0e1388ce663884e13398a5a9360cd8238450bf333a42687d50bb2ea8492)) (q (ReplayFast.packedGroup 6 0x32c15a12b99d61398366962a04d012c08e0128166031804212b815a25a896603284e60fd8c1a2d48bb268488d2145995d059c5d267340cb023804a66480c601089626b699ce0d985de52588d2015995e8a19f8207c8946484404b012804204a857e2d899920329ae9058c04a0119979031c08e03185d2010812a15f8b62084804605981626cd41672d8812a25889ea275822232e99e66ba80723c58ece0598856217816e6cb425b11f99cd084c21266740c701080c66678b62084ccba668416f7f0878e01a8831031c08e010812a15f89ee2758b620319b0e6cd836605b85de6b88dda6cf847e366949e0f7947105bc046058d9e2032c16e9a940c70108b62031836603240c72d880c6032ccba6c440c704a804608881623b28f6e3b1900e05680c632e8b62306857e03299e601c83ca10f83be68a40cb15f8b823168e021b740c72d88c1a12b896a25984e60fd8b522ec8cba13a9a29023c25a66380420239aba011812a086a76a3b180c62d89ac5031d00e15f80c69a999c9031cc1a25a89662e08b522ec84ea683408f011812a12b808e672816e15f80726ad408f25889ee27585ea6ad9ace0239abe00f897a3769ac611f8d9a5b883de5cd408f01189628a19f8221587c602381663b18eb603198c211e830e03340c7258a4622029ac632e9ac1023c2220849ac220298c1015dafa25e9add010c04213d84ea68b4043031825a01583c6010808e17584f66d5404309680560f184ae25a896625882be0f685d26c48baa1238b760108b520329b090f6c25a01582be15f84f604a896a2599af267b9b4601c8baa3c19f7e12c8c0e85142bf01183c604a857e0f685d23289af20af99ed0f6cca26c643c713d9ac9015c3c62ea83da01599a50f6c36601186ce04a84ae15f8aaa2a986d63da8f663dc86c615784f613c900e7df8ece65c84b29da994a2c682120f698e612299ed0f1caaa1b384ae2a986c615784f613c84360299971096c4ae2aa8aa6153825a1b386c50efcbb210e846a1b698c50afc07205bc16e3c542932ec8435098c96a259a2dd097c456679425b098999204a8046097825a011812a15f855a2c884b205b8f2d098c12a15f82620a48ebe0af80462a042bf15f812a09882923c1807225a8966665997a17a82be3a88f2a12c8c0e13a8b8265f835b2ec8b510afd9aa336857e7f7855265f860a80384f264f42937df8ee612c84f22c884ea154855a182825a64fa00e65f426313d812a15f99a66c6825a09899ee01c8f067df8ee612c8b221564263011812a17a9b56169825f3d2816f3b38a8101cc04a11983c9015cca2668404f25a89622db8e32670403f2dd8aaa2a9803e010804e12383de0159fd25b6405769f896227b89f2275832e015998627685d225e9a0619293ad013c04200f80022dd804e0ff807a27589f20cb896269f99862769f69013cb622d7804e1d4812a15f8b760f0895a1369a866259aa230480561769a7a33684b23c98f423df902a319855a2e48b9a2e5825e0988bfa2ff8d8e1f18d0e344876a3828e0625d8071015da7e6a1896227c89d60cb9986276897a0d99315010c00200f896227c89d62d8805612383de01b804209d897a0cb830a4e24043123800201085e6669851a65f404300084f6010406f6bc851a684405700f80022d8805601b85da031c4f6669406f00f8b62000805601b969901cc85a29f406f17984da66498a211e935d015ccf625889f2275827625e832e01584da4e2830a01c405727589f209d832e25885fe015836613b946a4c5806e01cc4f66bc406f258847a474844e19798aa18b94d9015c9d627c832e2589ada63391be11e936900fc00204a857e12580562d8803e01b8072023c4f66c6407325e804e000812a258836601ca76a3b18ed613d82926bc407314f946901bc97a33d804e6a1836601b816e1dc406f2f0896227b89d621788626a5881e98895123758e56334954d014c4f600040432aa8aa65b699a500fcb62000803e66984f6661403f01591a9000c04266f800200f8052015c4da6a0405301099be000803e0159a7201480726979a66690896227b89d66938dda11f8d9a023806e179998225e91f65b880fe0c293f9023c0422e099bd01bc04266f800200f80667ea405725a896227b89d62e285ea015405301499060869a41015cd623578e32377405300f9a4247b994e0158206014405701099be00f806600084d6a0a9a7201c9a5e699896227b89d601b99826938dda25e85be3669781014c04266f803e0198002135a82a69c9a6601c9a5e2d5896215f85e61749a4e6609a4a366897a0158cda47d805208f87da6984073699804266f803e0198002690896227b89f22759f822e3880a698808e13591ee8b883fea0a994e174848a0419a72376820a01c408f258804266f9f8200f880a6988b8e69980660009a4227b89f2275990608884da87783fea0a85d2122810669c8dda01cda4e692864a67f8d9a184929d00fda4e01c804266f800200f84da877403f) (ReplayFast.packedGroup 6 0x2b990d9218cdea4368ffd217c6b68db86c11dac85e490876a563485f21783960e69279217d20e0e9946d216caea290a0551f9c1a688647d70b7a37287547c3196a1851dce59a972476b0e983b25064753293a1bd0cdc8e22398c6a066833639446f35509e651b7c00e0faa3011a3da1e1a1e122330467f8a78b3119ec7c2192462f161858e75a4617898a4d20ed839e58746130ae916617e4603956838d17cca5285d45eb177a5cd179d3665aa86665b145d72489319174cb2a69145a79b8960d156cd1633c45572908799154caea267453f2908a0d145dc4e0839bed135ca4a20944178d287d62858a2250143ff0ff93490fec4164d343ef0fe83ed11bc00e89244630e484170e6839647e43ff0e693f50fec3920e693a50fbd3320eb95d90f6c3aa49943cb0ec92690f1dd3e1629d290f0c3964a443bf0ec92490d6c28a09f93c90c3c01230b430b0e696210c1c2de92da1b50afc3a648642878aba81a0a682a605d81d109edffa29a42630e89439097c39e48c425b0a194f9084c3a2510416f0e89445059c3b249b41632dc8b6e815412b0e49681032c39a4d540c70ec9201022c4e65d140738338325015dfae815404f6ec8462788404b0aea2c5002c00a00fc6ee00f404727b89f2191400b015800a00080461a685f5011c57e0138056058804a0f28f123db80467f29b05011c57e0138056058804a0f28f123db804614299a67ff9b19012c05601199ee0128ca2679404b015804667b800a000804a2ea850266d405703183de2aa815a0158046002800227a89ee27c80722efa8c2122a5920df821a090808a49140c7013800a00084ca4d7408b09091dd015c00a00080722ea9c1213289ee27c80c603280565d185de9649a3a63a9afe66b9ad21928089032c0c6002800244880461bc9b2632a9b19031c00a000912201c8baa0118e3638b805668685026c64057002800201c8baa70484ca309804e25a8966258935e2fba5927e0805665fa49a04a4057258836652592f60c28055013c00a000843a013844e11480ca13280c5032c04e10f844e67340c77ed98c5013c0c6013997e10e800a00089621329f6e5d19a2268e91221bc8e2e6869a3268d40c701399b61199a11013c00a000804e2ea804b25a8966012404f01380c609699e5031c46611b9ae9023d482529871a507404f0028002013807325a89663098b822d4404f2ea804e11e84826ba404f2ea804e637847e631404f10e800a0008b2a01983fe259896e02684b600d404b309a145011c04a0119991012c046002800201392821bb9ada0138366012800a00092821bb8b6201181620318072032857e1b5808e3da40cb10f825d01cc57e01c99b680883c9031cbb2098860501cc43a92980c9013c04e1b3836601c80c60128b6218182622ec80cb66d846e68a40c70128162011857e657a01e3b1808f4039aee673407301184fe657404f01380461bb9ad9013c04600280020139ada684868e01c404f012804600280021029ada1a3974601086020139afd012c00a00080460129ada130868e4a0807265784fe684404b012800a00086ce1328165012c00a0008c3201280466ba999225a896625b89f227586866b6836602383f60fc8b522ec9a1211584fe657814600d8092631832e0c1408f1a18c3225a89664a0995e1a684fe17f9a122e28359012c96a2598b9e2dd8b51011c04a002800201184c200f407327b89f20324047012800a0008c3225a89660118bb22d483ee2e2a09a0764047012800a0008c3225a89660118b520fb83f62dd80724d74047012800a000857e0239a1a65f80c60d980463dc8ece80799461329281023cb9e01c804a0028002259808e4a0935e04a816e0d99022105948213e84fe184996a1a6995905bc4fe659412b13f993d023c00a132800101cc44e11f9a29012c00a0008c32023860601282622ec849e3aa85f6002800215f855e1a6812a01c99d665e99b66778366185945504acf123db80c613e9b067ff9999031da1a7ff997d023c6ee002800230c89ee27c80c61a3860202380cb7de868619140c7002800230c85f6181855e7de808f010804b25a89668b940431278eaa4d7403f1b89021002c0c6023804200284ea13c84ee00f88d2651403f925868265a400b012808e01089ee275800a665803e17799aa2d88dda668847e36680ca0f79591032c362527403f01084ae0568606139974600f99ad002c15a012804212b857e002860613980ca5d180723c48f6e7ff9b2600fcc1a2de8e2e316400b01280c6023804225a896625885de00283de0fd8c1a2d88b522ec803e0d9816e6d39a2a113946a25e812a6cb416f11fa58a92e403f27589ee37689626c8816e6c49b0a366847e905400b02385de01280c601084ae25889ee275800a6c8816e6c2897a00f8dda6c48d9a5cd416f258812b224a285002c12a12b83c200241671ce9021002c9620d9949643780460568aaa2a8896625b88d2086a58a055a76a48492fa3b1824209e80668018009))) (q (q (ReplayFast.packedGroup 6 0x3aa6b9483c3de43451d32f38cdd3b6c5427944ecf0ff8c123af88f63168a4e04087aa96ea3e22094d1347d83b24744c5b248891e6114c47003a7fd1b8c06613943ff0ff954e5568e6e0ff955a4c5954e1b88c465368d721c98c123af83b68eb91f6070a47a54e4c476f886e331683ff0ff86e23b393f530bceda31198790ffc6e250093f63048ebe0ff9be24a793ad0ffc3fe1b8c3ae1b8474735ca4791b8c6e230b8c123afa37661f87261d18e828eb9be20dc987606697c661a87163884c2f30b8d1130cc41a63546e33048c321b893f64ffa8823af83724fb908a50046e31b883ae61e46e31b882ba4a08c320eb87265df97c609f86d24839cc21c5987d4a7cd7291e93ee0ec837247d46e31b88c9630c52836f88c3149eca8a2ab8e3d304c8560988c12311987a480cc525d14c47397987d1f5c7261f546ff1bf8af234d8c4670c51a33748d763584d0f399987d304c8560988c123149731304c856098954e30491a25dfa0aa59b833e61e987e343839693e91f641d907e3d48efe5cc86e6062873a1c897c60b58d728458376a1596dd46bc72282e9731468e0aa59b833e4688af284c987e61d8d6a4ab8d0e8bf97c641d907e0b583963d48efe47d8a6a0dd96de06681ae03f986a24f8251468e0aa59b833e61e92ae5f182d61c4987e0e5a0c247d907e3bf83765cc819a06b818a61a893e0934c1321582624fd954e4689be21c997c648082ba5df827e48391ae304987e61e86d21c59cc146bc8560988f0646b520f1b99731480d09e46851ef1c59e95468c85609891a146bd87a553977e1b491ad477c9328be51d30e5966d46bd87655393f60ae8d5a99e977e09f9cc921dc93221d51a34fd8d1255351335bc9b9543fcb0e944a7f1437ca8e2ab88b13c5c1029024edb39b8ed93b3ce6e50042630988f163b38ebd436c2e656f4ecf53e8ece430c72282e94953b3d4fa82a943a3b394da55690c25548d6e39f8a2a3dc90763f6a16651a80fe436865a52d86e29828c5252550db39f8a2a8278db25448bc2251a189430e0aa50e871243f955a39b8c763dc907a41fa10a40083a647da5425558aca82595120408946836a18a2818bf2135946a8f8840e150817a87f853542ec6e6525502b1198ea9403c1ae3594f7339b905d3c5c2623c5839a3dc9be25864fff1c5a28e3dfcdea3ddd072386dbea3864f73586981e5e98ace9d6905e41f900282597de3e9a8812e2cb762e28dd93dac8f20684f173af82623c5839a82a872282e95b13d9c72294f4f6324e91953d7c7223d2c2e680495bd3c5e0aa3d88f163d2a0aa0e695fa82a8f5e82a8af259c8ace0ec91f628a8d7244c871631da35a23d892a24396365968a4e9f7a5ba8f84f6382a8f16950a0aa0e695fa3d7d67637a8d722b3871690f963656c83b247d8f5b25181029a64f4b82a8e6e3c5c39a59e42630988f166f88c593d0ce821cf4f2f24f88e53c5c2626f88c2d0e1c17a85742630988f163cb8f4255594fa2b28a2e31683b60d2872647d83860dc819a54e890e2c58ff289b95593d0c3ae3cbcebe3c593164f293ae5008d722b390c230b83b21c991f67d2837206193ee88f93dd098c26253e82623cac3ae4f24f1f31ca47d098c2623c1c6ea3254c131ba872637d8af23a08f0681b42633048c2e0984c1330493153c5cf163c794020eb95593c7ce6255583ae4ff4f173c593ca0eb94f93c5cee639587453c1cd165a54ee739b8b913b6ce7a6204ed3811a0953b3c3a647d4ebf54997f2616839a592a0aa3af4ecb04284a91d4c1021d44ebf0eb93e53aee6d641f4cef0549179299cdea35c82d61c6a00a41c90766fa8f523838e1a9c7a399236e25a299a25d1acc2a607440ab02a89ea2ae88da7dc435b2c3857a9c68cee1ac425b0d6825a4c14eb78a89765362c1a22c2a2f1337cd6e900462f3378d89168c5a279a9d2a16e9e7d168c62e74f85a27ac4eaf652990a0904ea3778850e71a4e3337d86c5382da9e3819dd2763851278d4e073819dba13b9d71381c4ea13e9de9119ce0611998be3829e1a10f9d9d382c442a2a4e0774f9d1611e844e6e498be73e44731199d3e745847a6e4446711c9bce1199bbd11cc4723dd48e31d6875e23881a12b4cad24684d130e4966d343c71e61f458b343858a72a4d0f77e858b34385ae1629dfd343dcae1609ca5334c39a4ca4cc313f9d6d31bc9629fd4c5b4c5943a0e8954d30ccc2e59b83924fd4c2f0eb8c130e69349303e4ce93a4b938fe839a2e44bfb0b682c10c6c31e96c83192e6c02200382c12e5c3925034b930e893252e1ca462c84b6f81c8dd50efc39a0ef486f247876621b4b5f39ba3d92d5ce821d24b3328a8b152c9c0666a09fa23744b232bba1de7efa8b5167cc1a7f843c716783c67254b1f0428b1b2fc84a9173c0128fd45bf73885ce16e85be72545cf72f85ce74f4a83294a08107fc22e07f9c0929fcb762fe49db2ea86da0b9a1ce7cf88ed25dce7a505496784d9591256d4763979479227cb3e7fd4897) (ReplayFast.packedGroup 6 0xa98762314883a417a2b25fd90724ac8ae2057892621a404b4f393a64e38e821c08d82012462f5b7976618ba0aa56d96865df87024c457c723b866e7a1577f59f870257695fe196967e35a905e41d8fda828963a1be977e49957831ca87021ce4f2b1988f295dfc546782462f5d996de408961e608982a35a976218b981259688d76f897a918bdbe20d28b0e37d8c6e2bb8a4625886f60b7982a3a48c7638f9ed6323862e2358a0d5d9d6de4d3938e4f3973f1c08c955b7d6de408a8764e357376fa8d0a5c5cae66e356df5b797165ccc6e64c457176f8961d5b8c15e4a356df5b796e282a96825a197033ff95fd5b8d40e4ec8ffe50256df60997aa60a8fff2b98ffd5a6ccfe218404b01283fd218cae6218565b1969659180cb0e180568b0f784a11c1ce9282d46130f7870618455b3210893e8e995b1349e3c60f1456b349856959ecd6a8bfa0be85946b303fa1ca1aca2ad4ebc1a207088dd49fe4429bf4bf7004927d1ffc7fe2fd456b15a93ad59dc7624514613184a67559ce6ae094566f1c39b8549fc84a49f565b2b6828a83f564b8c386c1390c8fa3904d8f363a7b518bcbae18b515739d915558dcdfa62954fb177a5b5451cada4514b5b2d69f152a5c3fe53e478b2918789214ca9621455fb2cfa7751fdcb2a1fd41df2c081dd575c7568f847ef27f87ed363cd8e5a255bf04da18d158cdfa15855b30e18249568c29a936555b2c28d868ca40730b7944e01c55570b795a13dac75a1d78f69544e0165444c030419051058ca422bb8d3235f8dda058a4661d5a07a3008c528358bda7c955272948d420aaa88e44b8322869952554ecd4254e478b0a9878954ed70a54e55531ea84d5550ca42350a7f902ac34a2c380a9069cc7e069553b35082aa44ba88e80ca436374552790d8dd902acd7e02a551325887862ba94db7d3a5e1211cd7a81c9f4e2114c5f317834a2588b0e37d94da3cfa46551ac9629be9f9d1dfcd322bb89622c3834a37d946a38f86f6307877d536cb0e2bb834a258a07a919807e34c8a42156a2ce307a6fa81c8b5252dcbda376549752580353fbe5123fb54970a6a58d521c8e6068546b2c3834a37da80550ec9469cf541728380b21264047157a05218fa5f201184ba63698f9500c8e281c52db1bb92d94ffd7d210396ed02ae0f602a8a0d4fec1c229b467b69f842a75d43430b78b0e294a54e19e83428cd53f743f86494f7c2a24f753ef0b880d60cc53e7593a32658e455b37d8d7615a85594f7c7060fc86054ebc70694053a312489d94b6c3de941a13e17d50ff28398da4b6467b0b78a5235f90fe55ca77e3e9896e09b86791adc54e12b86b54e4c40e771538b6f888b92eee0160b9855e41a864a00d86da12d8bbaa3186c54dce322261536b2f487f14d9cc4e935500f241900d4d8df368c9534b036849938dce363a552f771ca06a77341a7069a7c9470ca224d351b72aa837d46bca920df50db070a19d003c00e0f880ee8c0506f070906d430cbd233348b731e88b542ecbea2d4504b2488cc93ebcfae07280353d7c1c283d4c2f0ff8c2e6054f2b103a1128594d1387684a930bc3fe6078e66604826228aa3da3fca0420e6961a3dc9be25e94c130ff8f2a29ac3fe60448af1bba67d1a3c43e75043ff0ff868e22ba0aa50e48af22b86ea9eb868e553955a39b8c123af89222b1955228a8b163fca04229a905e5364a6b1a390c122bc68e5558c123af88ae5568e5e30b91f6249904a29a94d930bc68e55588ae5568dea39783fe2948c123af8ade553908a54e8f5e536871a2998d7252da43e4a08c2e5444a6b830907a407a34522be60a42e868f22b83fe82a868e29a967a30486ea3af8d1257e90da9eb9671436ca2a2d78ecf3fc8d3f8108f71344cf661a34d0f2938c2f040a58529ccbce92b468f22ba88222b8c2e0ffa0aa3048ebe2b8868e29c8a6a59d95d657e86d23ff9679316cc766874a733048ebe0ff88ae1a3872243691c129ac39a22b468f30ba0aa2b892ae0e6967657e892259e908a37a8c7635c8716596a43e1a396361d4cbc21d448af0ffa0aa3448a720ffa0aa59b8c5a5f1833e3048ebe22b977e61fa0aa59b871a0b5833e1baa24661a8a6a9eb987529acd7282a966e1c682d6343865a417907641f8fda3bfa0a20dd98460668102250825122bc3fe61f8c1229a85d32948e8292388ae85b85d234f8f162784a6b0ff928246d906a82a966e1c682d63048ebe891986a5bc8d7261d8d0e417907641f8fda3d48efe29a83765b780fe0948ece25098469798bca2068da213f8cf65cc862a153a505316c72294f8a7361e8a720ff91ae82a8c123af8ae230b966e61f97c6299977d29cd87a30b83fe29c91ae2948c123afa0aa59b987e5f1833e830871e0b5907a41f839631d901e3bf91f60dd9732066920e5b7854233288f68528c5946bca72412cf5e0ff4c639a5825129cd1ae3048a72356987a61d97c65df904a1b4865a3189e8d29cca7261d51c33a191c14a7d0022d75283)) (q (ReplayFast.packedGroup 5 0x417907641f8f523bfa76613f83750a1c3765a9819a0a144fb5cc988a5e386e60cf97d28c582d619687120e592e61be985282890363bb8f4e0dd84fa1894beb0e592e5276c8da075833e50384625cc94064e993b2196871a0b58d6a4178c3241d907e4db8fda3bfa0a20dd93e206681ae8ec89424fc48db07590224f38bea36d8a52236836e1bd8f5e35f82e6494a77e55ca56e836896e09b96c25f8864a4fd8bd22769b153d7cdb65d88a5260a836e5ea925230c96c2a09a2ae3cdc2da0b083e24344db7236982a81e82a634ca46645f97620588c525ea8c4a30fa2ce81ca0265b08c3335c905e3d5a1152fac1d61049821236d8263a3982a5d88412608886a5ea8a8233d9716415a042413486b2b98a65104c36e104472b25895bd13ec4fe78243ab1968db50a4d5d6209427f0a2a325075c1d61ca84fa09f95da5bd978e5e087025d3829221a83027a4a83619997850a4d74e3a09786199870242e427f075872a13e88da56d87024c4870257f86567a496861c08e8259f95fe195827e0c083aa72e926611b8a3a57f8d729f4905e31d958e41d9e8a3f682929978db258e8bc298748db6f881d61ca84fa5cf97425bf86561ba87263cd96fd21ac30223644fb5d890221ca81d6587886a2fa8c3219597aa13e8f5e60044fb19597aa60a866a5b083020ae827e31f86f61cb84f930ccbea0c082ba09f86f672e4beb30c866a19c86565b098225ea8a4281ea46634c8d7e80a8bea314a0d530ccaee0c08df60d286f67a48e922908d328ef8c521b1a432461486b45781d51cac86a1ca8c3257651ef7d3964930ccc961b996f51cac1d621a8c324e5968262391ee1caa0b947bd7ce19586e642ec7263cdc7167a04c33075886a3cd8c3256d4fff41d8f523f94c335a197325c044fb7309cae73184ee13e9ca230c9c993cdcf3623583aa4a29be25bf86561c983723238c7647b4f372359741236c3fe0ae828273348d71b98c9521ad826587982a3ff88d515cc90615c462f099a3b915cca3635c8c721e988d9075d6de18b804a075a87614cce8294b41d718b96de0128a52408961e45f82de14c97aa058834235f8b0e60a917e37d834a1bda0f61cb9be61b0864e3cd857212d84ba0298c760759b1a55690fe6ea90b914cc2de60a917e0d286f61c5886a31d905e41ea10a881819a14c84ae38c853a5b0a8a61aea04a1bc806209b8fad14ec5429dc453314e853210385465b0a8a64ac486b0d28df62c3917e81ea46631b829a) (ReplayFast.packedGroup 4 0x5bba8268ab90d20b685ce01e81d113ed7d20b591ca1b9833e2fa873a1c382865bba82603f86b20b682e205da19a09581b623d98728918c7a619a2f688a98510a1c6520a1419723681d606597424e3973a5bd84fa1c8a87265b972228c867e95b8a461ce83fe1ba8fce4e5467f28c935e4188bd64e586ea5f1935d13ed73a35a914e5bd96fe1c6865a596969a0ff93962918b221ba83964a29e0a150935e03f86b2007a3010f0c67e8c9419723681d606583fe5cc8ada0cf83c213e94065e197ca622828a0b5871a35c8c328bf959241c907e3ba8efe3d744fb0f086e62b6833e8c58a1e13e86fa1ce870e36d978e5d382d659ea2fe5a9907241fa2ae3ba8efe09d8f5f0da8376056a85536de3162b6828a5968d023f58bca5ee43c30f089db0e592dd0f0e3160f0965a1dcc3964a644fb4e9965a4ec42871509e09065c8da07589da5cc84fa0cf83969e181961c787725e1974e4a482d61be905e5dc907e28c8efe59e82851dcc71e0658db65f292de0b5905e30c907e5648efe1ac80fe0dd801e00a877136dc19635a871e2918db64a6a2fe1be90765ee8fda28c8bca4318da25ab8cf61ac8c52a2d80128b34db71c786e61968db6782414b0528c6d36dc2d6))))) (q (q (ReplayFast.packedGroup 3 0x5c58cf64e88dd913ed056810a4f90a1c196236804a5bd974207596fe950886a4e5404b236973223686e6065804a5e3974e1d38e82417978a41c8ae637a8e19012c8da06581d60a1804a13e86e61d38e82294867e0ff8db62f597ce93e8d0a2254db78ab8f368a54bd74178c3241c97365ba467f1b9874e3a0867e5f38ae637a8f7693e467f13e86e61d38e821c78a520cf82d619fa2ae03fa2960a682e2417907e3bf837606686b3237a19919fcc3221a96e913ec6e60e5929a1d38e8221a92e1012c1d623681960a1804a4ec886a50242871b9940e47297d229484fa2fa8286) (ReplayFast.packedGroup 1 0x2798d228ee41d724f88428ad899d065d3323f39355012c1d60e481d6236819601297424e382860b98d7e1c8864e294a1ce3d28d824e584fa)) (ReplayFast.packedGroup 0 0xa1cdf61c9a39281f9696)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14524141822477),(3,12530208809605),(14,14317711826952),(15,96949),(16,31183686820),(17,586198847269529960184107158),(18,12386710878237),(19,4185964470067024423),(20,28364561969),(21,4403268670215770277),(27,16383598948395),(28,3897946793204327569),(33,15146926027397),(34,12942121703553),(35,12530071666204),(39,4439367835568378503),(42,1182892211136540293541008),(49,4544986361220053528),(50,4545198017208400408),(51,9293627408785417),(52,14661586334353),(54,6837401410671753),(70,8775843361131652),(71,13766483845257),(72,8670227179323015),(73,58550957),(74,8877336111888921),(75,33347194024),(77,8811378329066123),(78,87693),(82,4566454200273804939),(84,27702433451),(88,17419503759021),(89,4545197467452587037),(91,8877336112150553),(97,27567399557),(101,312396850733144256266542529048),(104,105667),(105,5444822202293441041),(116,1792582160349298758788),(117,2309813579856415892100),(118,32125833383),(119,605636406856062699580430),(127,7328126363509257),(132,8736598086924313),(138,27953996297),(150,14594338744853),(151,9908497692697),(152,28479629388),(154,12390349482628),(156,12252775786643),(158,25923497513503),(159,11968538019654173),(161,2337483800555738447512),(163,4973807084423358980),(164,1996002440536423470216),(174,28501422229),(175,6413464358108700),(177,605636479971047367548990),(179,12528158519831),(188,13357121608836),(190,13356179985540),(193,3500398229374706308),(194,8738939655471645),(195,24199113355),(196,33887977601),(198,2272955696431133692548),(200,40183944),(205,257992979207228885844251915286),(208,4493057671925936785),(214,3970287446398942866),(220,27833745041),(221,10066995192540174),(223,21381065870),(224,49888915),(225,7226147490568838),(226,25543126158),(227,13078081645710),(234,1018956456831687855641488949),(238,5232362016805),(239,6344064006121501),(240,6136446497611618889),(241,9019453372170293),(242,4473139872877788189),(243,32938752692),(244,34005150367),(245,17209454072986),(246,5569039287466521),(251,12390752086045),(254,5569595503032856),(255,55673428),(260,25803420191),(261,33341648985),(266,7825802244214951),(268,2273100658525699920039),(274,8177090298945577),(279,31182098473),(280,20438859293),(281,9023235363504169),(283,24199113351),(284,17614233468969),(300,40024692234),(303,11841128691740),(309,8775229331048584),(325,4619014006835814417),(328,31316856454),(330,1182774781673063344681),(332,34022458029),(334,10633247849206286),(335,4494255868762229910),(340,8810758510844570),(341,8776605868591748),(342,34022483637),(344,32670838453),(346,17418690058921),(348,2310319818867502617),(354,12943191206448),(359,122601),(360,9023990740877365),(361,13769706619464),(367,9023988857634869),(371,28501420683),(372,4566417776273863313),(373,10456252299288),(376,32931145365),(377,4474338759325807144),(378,16860340898436),(379,28104007821),(380,9024618767149721),(384,1182799977204654135915670),(388,2337916110108944052356),(389,25811300496),(390,10911423485731878),(391,31197055017),(395,2254473559150470180501),(399,25549431974),(400,605618015213880818563128),(414,4006808822984237094),(417,26336768348240),(419,1921853866328222618151),(427,7826077127370411),(428,6096948913836166),(429,25550677547),(430,33460399240),(438,30914203273),(439,12531282546821),(440,6626573275959941),(444,7473267293364367),(446,8739562842305169),(447,2365749660037344232117),(449,17419369545909),(458,2309849961116707397773),(463,34426159799),(465,4512340040784439),(468,14251949630057),(474,22590070824),(475,5782117830693),(476,6413464223890973),(479,17626208512671),(480,14114515919496),(481,33480354509),(482,28642194053),(483,28507738309),(484,14595962014340),(485,15695473642116),(486,15696547383940),(487,1922089187255280800900),(492,8670639898833543),(496,2292234984097606173),(498,3609218464697575452),(499,33349817000),(500,6904026559680655416),(501,17137238621849),(505,1182883747329690074129),(507,4511353541383494276),(509,2153214836031031946372),(511,1173420042735694469767830),(515,3897559346201270857),(518,4476741068553264),(522,15970888681608),(525,11426238307852),(529,1178151542236582077891738),(532,32131618447),(534,17143954774724),(535,3429362909902877842),(536,1182883855705268844573),(539,22826295005708),(541,8743633058833),(546,8811376985584781),(551,124655),(555,12462161482388),(557,22965345096777),(558,50412696),(559,33887978165),(560,11759150178274318),(561,605636407630738981682190),(564,62759567),(565,50682527),(567,99982),(568,62496963),(569,14321487285390),(570,16383207117966),(571,33347178664),(572,16383071587470),(580,15351332020305),(598,17339890552860),(601,33330102824),(605,17337743098392),(607,11970670340647492),(608,2310249450929689117),(609,11970670340647444),(610,8738251657244184),(611,11970670339852308),(614,11969020535539732),(615,8811239547181722),(616,17418832654996),(617,16796599290004),(618,7755225462302373),(619,14182007218765),(620,9023580025191998),(624,4548368743007840798),(626,5588620181264952870),(627,17625670865049),(628,7588219999861902358),(630,8735636013989405),(632,64828040),(640,34425131207),(661,13238136269205017),(665,2310320026766043679),(666,55623764),(667,41759374),(668,8743634893865),(671,17073763340453),(672,17625670315673),(677,55617564),(692,23380213668425),(703,12392094263336),(709,12393708111573072),(710,17138171857032),(711,17138171857049),(712,8916518181099685),(713,9024334608812681),(715,122597),(716,12393711334111312),(717,13833189533829),(721,66184908),(725,34022458046),(726,20080192932365),(727,24206326935629),(728,62771923),(729,11565311005257),(731,4620463726096658626),(737,8916307591383705),(738,17144227410085),(740,21246311521),(741,10462297079325),(742,28501420679),(750,156188888829271911566422246231172),(762,9912541265437),(763,8530729728574633),(765,3970641080187164811),(766,7471476963617412),(768,8775229330510481),(769,31320526479),(770,4511926112784949),(771,45169816),(772,28494047261),(775,16178931147930),(776,66164421),(779,33341614109),(780,4512334396805663),(781,7613180284842641),(785,27418237575),(790,51304528502),(791,17419503757983),(792,27955369608),(793,7155734524663464994),(795,8918855859934362),(802,16455422288527),(803,122574),(804,24199110708),(805,50690207),(807,17623379148911),(816,3392699678536782863),(820,3031988538773092888),(823,1182775028789914136631),(827,4006951489757085355),(828,17212950832818),(830,2292127782255492151),(835,3826349694823768708),(836,1777872573920964205931608),(839,8777776389260469),(841,1211254585571309647888437),(842,27836912143),(847,55465263671),(853,17350524261044),(854,17350658468020),(857,22963063394830),(864,34022468289),(866,33612203674),(867,4548368741397228062),(868,4620286970179121188),(873,13238136269230136),(875,17350655318184),(884,34425137384),(888,32936921749),(892,17419776673986),(895,4530391732740785321),(897,9020278815916081),(898,4619897058296942720),(900,13378805574976060),(901,14039212139032),(903,8777570231616681),(904,4476740935384078),(908,17411307295898),(909,34559066301),(910,28507736713),(912,2310319823034555981),(913,17350251357876),(914,13449243308645438),(915,13449243307596862),(916,13449173917031486),(934,12428894231633968),(935,24204102276),(936,4294053208595128874),(937,4510757075312671),(938,31182112809),(939,12529537196684),(941,4474338621886853684),(942,13484423646322249),(943,28507678796),(944,137993),(946,15969940752537),(947,47412199991),(948,26336764934217),(949,203541),(950,17623358165033),(951,6414433838246534),(952,215833),(953,21246313057),(954,213789),(955,211743),(958,10105482266037262),(959,219935),(960,221983),(961,66421407),(962,201509),(963,31585291913),(965,8213794818171529),(966,17625659043497),(967,11760320691082254),(968,62740135),(970,6784329807262412329),(971,7297279679079054),(972,211759),(973,1021989763861918823295633),(974,171823),(975,8811376985606810),(976,34022458039),(977,65110145),(979,211767),(980,215863),(981,196407),(982,14114515923601),(984,8177026823705241),(985,66421431),(986,62490254),(987,204605),(988,51304514103),(990,33876392477),(991,13484427681511484),(992,55390856),(993,213837),(994,14183106134609),(995,215881),(996,62770382),(997,1009266086808154205163923988),(998,7516303143849202714),(999,27022147225),(1000,217933),(1001,27019522705),(1002,211791),(1003,3735817206215810692),(1004,217935),(1005,195425),(1006,2310319752568938057),(1008,196437),(1009,6633810580958368273),(1011,2310320026237037085),(1012,9059527703480361),(1013,1182775522678407211540),(1014,215929),(1015,14661582138504),(1016,4477021452515865),(1017,10915890251715094),(1018,4476744291613744),(1019,2300626340513438048906),(1023,13484349414199830),(1024,220001),(1025,11793097599259660),(1026,51216927),(1027,44849467935),(1028,3970782161138690185),(1030,66427584),(1031,217969),(1032,98476),(1034,9019728522706985),(1035,17074569463976),(1036,8177645568496324),(1038,3626463214346768518),(1039,17143959761079),(1040,16040145817797),(1042,12956659811129904),(1044,8775229330510472),(1046,2162420405603339437210),(1047,51304791607),(1048,2292234984097075741),(1049,8599498025885717),(1050,47526547),(1051,14252498304657),(1057,17694785372313),(1058,8744176229965),(1063,50686623),(1064,64087735),(1066,4620569624287471785),(1067,17625666899609),(1069,16661580187265),(1071,2309720450010488880),(1072,6633809821015760937),(1073,6777925770106137129),(1074,8918442332754073),(1075,4265433515735113),(1077,129725),(1078,16383072353937),(1079,17276559788172),(1084,26267918594670),(1085,23380213643801),(1086,34014856863),(1087,4439367835573112470),(1089,17139791923348),(1093,21243959945),(1096,66148005),(1097,4511584128113225),(1098,27835835015),(1099,17139789556377),(1100,3736207126432391812),(1103,4476743352096318),(1105,23376048437785),(1106,13238136257932841),(1108,6627054722293387),(1109,4477021459104336),(1112,25809723488),(1113,14592593963652),(1115,50691253),(1116,7438223057164420),(1117,17137354713116),(1118,7826077127376555),(1120,26212580380),(1121,16792832002101),(1123,16929599868057),(1124,14045654590024),(1125,8177095811617433),(1126,23384642853449),(1127,65373789),(1128,2365731647772771330228),(1129,8776878598490248),(1130,7436846110427797),(1131,29703875726),(1132,8774330187032606),(1133,28361698446),(1134,1182847508252284188692),(1135,3807662936205324825),(1136,5569589058775582),(1139,16661580728449),(1140,1182774782154095226409),(1143,12956662094664209),(1147,2236207379970002082458),(1148,3700104586686115856),(1149,28491950096),(1152,66427521),(1155,7612285860524689),(1163,17419508744885),(1172,50412688),(1176,34410426037),(1182,17626207196860),(1183,1968078430697255669894),(1184,24333591173),(1185,28507685469),(1191,29497726644301),(1195,50687669),(1205,58542121),(1206,3139213373390248259669),(1213,8386822673037360),(1220,50690231),(1234,3500750899205710474),(1236,33327493240),(1239,45174824),(1240,28667450528276),(1241,16661037286573),(1242,5911824443227787784),(1244,605636533943530016765972),(1246,22831396067852),(1250,50425496),(1252,4620071323626401321),(1253,66148476),(1259,51199633),(1261,1172812184944463590414),(1262,12527377640984),(1271,8918438029636229),(1273,3139628477571560389652),(1275,29031211655),(1278,27824829073),(1279,12529526423591),(1280,8777914366150864),(1284,8736186984088088),(1285,1163753641888546312228999),(1294,4493727689787934865),(1299,21380014731),(1306,4547454502325033114),(1313,14320815146638),(1317,1968079310582509538436),(1320,17619868507184),(1325,8777846451187913),(1332,2310319543990651966),(1334,1144938179531868030207130),(1342,17350658451109),(1348,1178105461404713112636548),(1353,33476143769),(1355,66158721),(1356,4547101556921633308),(1358,17625662188185),(1360,4493340454054859910),(1364,8775230137141384),(1365,14663328543377),(1366,8142461599575702),(1372,33468265108),(1384,28636426899),(1388,3736206638953340040),(1397,13839095898762),(1406,2328784009775044192423),(1421,33081648821),(1430,2310108438557649437),(1435,41759295),(1436,3753832567200621198),(1437,23391085279769),(1438,2310319751353101865),(1442,8175235813952648),(1447,17069318951017),(1452,12529534795304),(1462,4510226750408832149),(1464,3465107606749592077),(1468,7296516234747524),(1470,29039080072),(1473,4510276845343252),(1474,34425137303),(1475,16864778488452),(1476,16383207118025),(1478,28642218644),(1479,4406374609231892),(1481,6767926818665001),(1484,50687661),(1487,34007767711),(1489,88193),(1490,6767930584920633),(1498,8883532701198453),(1508,17066623287860),(1509,17341501194804),(1542,4204440468734941320),(1550,14183645102673),(1572,17350628012129),(1575,4476745906688574),(1579,15829951401609),(1581,7226151114709638),(1583,31320526473),(1586,29974153257),(1589,62770347),(1590,8142874722520726),(1592,7859056560601129),(1596,6766965544996893),(1602,24471752329),(1604,7472856573456980),(1607,15349994057397),(1611,4313618197298628744),(1616,3826102573794101790),(1618,24471752335),(1621,25811287069),(1627,27025814161),(1629,8213310707406985),(1649,26222869601),(1652,7188482622502937),(1654,21799389128755),(1658,31170260521),(1660,4204719950711295108),(1664,50690111),(1666,8876923795029533),(1669,4545198017208400925),(1671,26267918593134),(1703,31320527015),(1725,2301059428327085933749),(1735,20438893087),(1757,32805067465),(1760,17625670871253),(1761,49888921),(1763,6849983777411741756),(1765,27836912270),(1770,8918790232984770),(1773,29039080084),(1777,33461973652),(1780,26268053337119),(1782,196477),(1784,93855),(1786,213885),(1789,2365478844541708590153),(1794,3752000702277491721),(1795,3392558815444488733),(1797,34425137381),(1798,8172963624942109),(1800,52769415),(1801,4185966404964468765),(1803,27030023335),(1812,13484427412301916),(1817,4293701090009443854),(1821,13378874565244988),(1828,1182883326286264049166),(1837,2310319543990647822),(1845,4619015657713868853),(1847,41759247),(1862,51199120),(1864,8386823752571957),(1869,17068653085281),(1874,17625670849193),(1875,16797136153241),(1944,15967257449096),(1948,32927468181),(1963,17624190746680),(1980,11686719444253213),(1988,14038809516682),(1990,16654588274325),(1991,4474338760936452153),(1992,49888918),(1993,17418568697005),(1994,4565151208675299985),(1995,17075374771400),(1996,7614485953326216),(1997,213845),(1999,27017948296),(2000,13833189533832),(2002,13357121610372),(2003,33749059778),(2004,4151347050875278490),(2005,32132126375),(2007,4511425704485265035),(2008,4475677004299309190),(2009,17073763356869),(2011,26486067365),(2013,29175148198),(2016,28506688165),(2017,27432946341),(2018,9059252440496820),(2019,8883537139820723),(2020,1144975072032787807147140),(2021,4494256970687417510),(2022,122535),(2023,4547665746532604058),(2024,16860476164740),(2025,32928516757),(2027,26488164517),(2028,30914203279),(2031,4421283068725254309),(2032,28507736708),(2035,17414668774036),(2037,55675533),(2041,5569595503295512),(2042,14315832778760),(2043,44911242),(2048,16862759955090),(2050,13449243308617247),(2051,32125832847),(2052,17136699140758),(2053,26078940292),(2054,8670639898856598),(2057,17144231334569),(2059,13214566068241),(2060,17131724417160),(2061,1102436881185352412123286),(2062,62772391),(2063,33468279455),(2064,211839),(2065,196449),(2066,33460399252),(2068,13081981577898),(2069,16797136956100),(2071,16797136956052),(2072,17143954774676),(2073,14252096437905),(2076,17144362944706),(2077,6903987312525075478),(2078,34022468244),(2081,14595962014345),(2082,31998188233),(2083,20770338651665),(2084,14252499091089),(2085,24206461155401),(2088,13238136269738552),(2089,34013014681),(2090,50675353),(2091,3511010781704006969885),(2092,34426159797),(2093,34426170037),(2094,50691245),(2096,13449243309403679),(2098,6777926182828798005),(2099,6836301899043977),(2100,23380216818244),(2102,27017948305),(2105,28635902614),(2106,28636441241),(2107,3843903184819522692),(2108,16383207119502),(2109,48053902),(2110,7507627165947014),(2112,15146913442949),(2113,17205148857387),(2114,217903),(2115,196399),(2118,34017225417),(2119,1182883750150548782136),(2121,25549433510),(2122,11759150178277958),(2123,12528190827145),(2124,17419505599157),(2126,26749511816),(2128,8811378329098891),(2131,2365677497923269665942),(2132,193393),(2134,9023159384956969),(2136,13238136266059289),(2137,13238136261865001),(2138,27017947281),(2139,17626208522421),(2140,17625667186871),(2142,12428895703821865),(2143,3970782161138690180),(2144,11414963773481),(2146,15970888659592),(2149,2273154701721233337481),(2150,3500890259753341062),(2152,8777841881485974),(2153,64828052),(2154,5588619561984085017),(2156,2292234984099442741),(2158,11687544483519044),(2159,8177645567419016),(2160,4439684908055106198),(2161,22294851113),(2162,28628559496),(2163,33468265096),(2164,17625667169945),(2165,25543128217),(2167,26488166565),(2169,16039743163012),(2170,4403268462851484308),(2171,23932512403),(2172,2310106995455191572),(2173,24206461151824),(2174,16383207119558),(2176,16863704746628),(2177,41757838),(2178,13449243309435966),(2179,26267918594622),(2180,13352958760068),(2181,1182342260393806694420),(2183,174925),(2184,17138985554577),(2185,17694918548169),(2186,14664815948433),(2187,14252096430734),(2188,7047339814490758),(2190,1182883749941166773265),(2191,2310319546410507849),(2193,2784865124365334),(2195,7047339143139972),(2196,8776947720344196),(2201,1211263484088794374305965),(2202,4186388964260782212),(2204,3465143418608461840),(2205,3898301521932112453),(2206,29032788616),(2208,19498866769),(2209,28507736741),(2210,12956659805872145),(2211,13449243309407287),(2213,14866129955985),(2214,40183817),(2216,6767791535354425),(2217,17133872687239),(2218,6777925769841634869),(2219,22722979985),(2220,6836715155694212),(2222,17350658477748),(2223,1182883853432964804127),(2224,4402138085548386845),(2226,999324969088585530919657551),(2227,27432946308),(2229,4403127721062910612),(2230,14044568524831),(2234,17626196968053),(2235,2328765853329610073236),(2239,26268053335102),(2240,12529670623366),(2241,1182576623770496963086),(2242,27025822361),(2243,8530454177733291),(2244,8914589331298954),(2245,24459406944),(2246,4265433515727416),(2247,1182775522677467684920),(2249,23376050819604),(2251,2310106995448637972),(2252,1071499419523528271884),(2254,47270541),(2255,605636479231831417322551),(2256,25305976184849),(2259,23380216818196),(2260,8213862748890262),(2262,605636407631978352910398),(2263,605636263059049303538743),(2264,7190143057090709),(2265,24459406876),(2266,34410420895),(2270,9912950505488),(2271,10462706319384),(2273,11759152459979278),(2274,8811378326978195),(2275,5569593087376413),(2278,1465024077460194977409558),(2279,27690344069),(2280,6344057686079513),(2281,14321487258247),(2285,4006810749037784198),(2286,4403268670215762066),(2287,4403268670215775896),(2288,17350658483380),(2291,23127157788),(2292,4473986776815134750),(2293,7296517979840132),(2294,24206461153357),(2295,12393708110520397),(2298,14592727393421),(2299,8737565265936925),(2300,2254473557982238286980),(2303,6344057551862289),(2304,1182775521852833964088),(2305,34017226965),(2307,6625946055496231),(2308,28494080647),(2310,7048439730082438),(2311,17073763371081),(2312,17416687291012),(2313,189281),(2314,4205462955361643665),(2315,13766475698784),(2316,53565093),(2317,31326309001),(2318,17139786148505),(2319,2292129226040578622),(2320,14657823253125),(2321,3534861210083680886346),(2322,4476812074720842),(2323,4403020722129113112),(2324,12393711870980176),(2325,12393711870976073),(2326,6836439740124292),(2327,12393708111568457),(2328,31328406153),(2329,34022468292),(2330,13766483585673),(2331,33885636812),(2332,27432886863),(2333,16860746704530),(2337,2292092596138572814),(2338,13449243308629566),(2339,8918790362464949),(2340,14389802781321),(2341,32132910735),(2343,7507834272310436),(2344,33348768424),(2345,32122162831),(2346,122591),(2348,25813924904),(2349,10947106513543),(2351,58556597),(2352,11840176537116),(2353,5921852614791196),(2354,11566118359068),(2355,23126945889),(2359,50396191),(2361,45166623),(2363,29968110729),(2364,66421377),(2365,6062589029399056),(2366,51304528415),(2367,14321486209675),(2369,16791892482729),(2370,7366886725853833),(2372,17140997254809),(2376,7614212821824145),(2377,181069),(2379,34426159789),(2383,66421438),(2384,66450113),(2385,15969947824776),(2386,6633775671463403537),(2387,7613177330476177),(2388,4265293521382965),(2390,2310156276534588028047),(2391,21381064334),(2392,27017947271),(2395,14868013200017),(2396,12390749988892),(2397,12428896511499790),(2400,27686642253),(2402,55390868),(2404,28360124552),(2405,14045667181137),(2406,6837676288580230),(2407,24206461147721),(2409,12461489343624),(2411,44849469966),(2412,28367202948),(2414,27835835019),(2415,605636534014242895994942),(2416,12956661290934345),(2417,2310106995454415413),(2419,16860475116164),(2420,2309344500497748135044),(2422,8600133716494996),(2426,5921439236297348),(2427,17350658463924),(2429,66178764),(2430,24203315844),(2431,6733158401001612),(2432,4402246394983043724),(2433,4477021452532756),(2434,33887978172),(2435,17419230342829),(2436,4619863103614787657),(2437,14114515931793),(2438,8597930390147732),(2441,17205146760243),(2442,31320001161),(2444,12523881397791),(2445,3284962043658266665),(2446,26216582790),(2447,12529670626952),(2448,2291601657314299973782),(2450,2051487103507484191878),(2451,7297070828166278),(2453,4186954599251923601),(2454,13769702949457),(2456,44849469983),(2457,23397530905108),(2458,3507191623460580272700),(2459,33347194056),(2460,7224499296082059),(2464,13835337804948),(2465,6836302167745162),(2466,4169151857939541654),(2467,3609647630862553145),(2468,2143720895761041934984),(2470,14321211220616),(2471,6777925769837701673),(2472,20075361880580),(2474,3248514064563375236),(2476,14252498297483),(2478,24333586565),(2479,24337789573),(2480,6415191363628680),(2482,7047336046114840),(2483,20574184069),(2486,3826102565608661581),(2487,10066998415078414),(2489,3736065901464980612),(2490,21320097878553),(2492,11547632702624264),(2493,14867740567176),(2497,6904026835099888157),(2498,15902170780814),(2500,33873265249),(2501,1192337413392952388069556),(2502,28367743155),(2504,17350255028404),(2506,9024343482675401),(2507,17625667194584),(2508,3393052018089203844),(2509,4510277783805993),(2510,8883330574543013),(2512,13213500752400),(2513,8883328695494835),(2514,17350247147173),(2515,17419503770313),(2516,4620463864878575817),(2517,41756302),(2519,26893918737),(2520,25817070644),(2521,5588936221332884502),(2523,17625670871193),(2526,15973836477092),(2527,8775501788295826),(2529,33887978157),(2531,4476745906698313),(2533,9024343474786969),(2534,3392558803611570697),(2535,21380013195),(2536,9024341599662740),(2537,5005819829559822),(2538,4439367835569164935),(2539,34022458044),(2540,9638992945679),(2542,21381067406),(2543,34022458037),(2544,33467740819),(2545,10631117541755918),(2546,5444222898793619982),(2547,27022144150),(2549,33884328652),(2550,8775229331034760),(2552,2153160793249573589142),(2553,8774261609407633),(2554,7611458537465989),(2555,17419512677549),(2560,17139791915668),(2563,14818745019035174),(2565,2310318102626996791),(2566,11634164964492),(2568,1182883747329690860558),(2569,17133872688273),(2571,27432946313),(2572,16797136160921),(2574,6626366581143600),(2575,1736990112672211292710),(2578,4439367833563511960),(2579,7588217796401056790),(2580,6415396702022685),(2582,11839102795292),(2584,29031207047),(2585,67205292),(2586,16039743135881),(2587,67207861),(2588,11839102533149),(2590,45170329),(2591,11840994197533),(2593,17138171854489),(2594,48053775),(2595,17139791915673),(2596,41753663),(2597,4512340042358286),(2598,6348116986710767644),(2600,15969940742695),(2601,17133874262673),(2604,11971289486223892),(2605,17418833472196),(2607,27699248239)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29154,get4 s29154 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29154 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4486da3c385222d0811d044c04e04e809a124978212284460448bb605c8f1a10d411304e804e124844600681123da9886122808a1008c26114a0727524113111874e08c401b02684925e08dd21228c1a2ec8bd66ea8f1a006811104ec446013874e23782321a3813a07b445328089562548c3a21fa03a23c411f621845281c811d111c74e116985a54b8f462c98ea23098f6a0139886111a07212189ce642a0f622e44476218f6a2ea8bfe292844630f97452c9df9a013445b40b804e237868e116813b04e8ea1116c04e237868e1d38ea23098f461168baa17c468f3068bb22cb85272278b51116c4521248241114dbaa374405f1ae88b9013c68e207874e54b868e01384a612798363748d3601780ee3a7823a116405f60d804e0178c1a1678c862eb8452129849e37789ce0198a4a8934453017859e013849e114805e167804e60d84a61278c1a3218bae752a16e2c98c52255881d111dbaa2db411b48a961d027c11a027404f1d38446017952e6168526167804d149d85a1678525207c81e32f8cb27884aaf37c8cf27c9481f7878cb67b047f760e90d11a3c59e01744534488459013cb8285b804d111c05e92889661498b8239c804e82c8f45100c452111868d013c5260138066100475f2908d1a373475b1d6875e52144531149c051a3dc7207d9e1d017c05e17c445370e820a71242339d092b1064c4521a38231017c05e06484ca5d14483205806a2ff917291a87f5064c74e064444708881f272141931118b6a0178c263d1952e5d18c522ef81922fc8bde04c894a08e8481064cbbe111952e5d18c5201784d23d18b6a61698e204c881e252823a2ff8d7a2e988f22a28aa22ab8e3e372a14e91a9c0e0644bbf111952e5d18c52a1a8131111c74e1114b4f2d391cd111c44612698591a3c21a11445f332a8c99146d2ee39b9845120cf6a37c9baa81c8e3e3758a8a5fc405f1d3805d10fc06661e411b0ed9161017d52e60d805e2e0811a10f80663748d363459fa230f90b62ef443f046804e1299859013c04e1209d79046d836017845a5d18c5204684962fc843e17c894a070851a61f873117cc05e60d974604684962fc843e137825510fcc522558131046d74630f805e11698362e085f210f80661a3a62a08e811a34d88e22db45f35d18c3e314845a60d805e2e0843e019a62a97aa86a50085f110fc43e616557f85ba339326de263269e214bad8166a14cab32a8cb67b3448301384826e742330899b7107ee37e501405f017808a07e82321164ca74ba957d017c74e01741333298131017c05e480d20254b4ca73298cbe78941337878caa7b1405f07e808a116813201752ef4bb8e7a61141fb1d381f9621cb7a705541339f94114bace6e39f92e9611d2e639792e155fe37a4b741fb616808a11181fa1a3c09211641fb149844655f868e32f81fa75e468f787868e76957372dd92f76119a9d3a8cea24bd4bb72ea8bb642b9d4a05c44875cd9e2278284866ec58832e6a2a5611cbaa14880b2611587f87388b961ec11a377578387490ae10d577f1dd9f6513cc3ae47a44531149bb1027e02e4584097025809d116c4f2a0e4457019a5cd114c20e70e41fb07e9d0510fc43e116404f01384561149bd5116dd7a5df9b9d10fc43e6ec845a782443f114978107ec44210f9e0907bc1ee70181fa6dc58777eb8d4a8a1425b096939d61ad2b64af8e6a4ac585b5b08e6e5b3584702ba035047d0ae3778a4a047497725d940a397940d39cce72624988a397988539cce6639f8e7262351bf46f9ad9464c9324644447111a83e764444761184469e69d2d611db8a1109bc1610cb0e185452714998427a184427515843903852514fe2a219a93d107bc1ee0839b7d147c96214f451b146851e76b8512778451b7779eb61469da1149ddaa73b8476764451f149851e75b419353f8e6e542405f017819160fcd1a6e0405f017849960dc74e3d1502f1d3952d330cb7640b438f884838d13cc4f271a84ea71844f313c8cc12f5c49e2eca77905ccbd612a416b0be8649001c16a0018171605c00a64657f327788f15f1cb0a23391792efdbaa81c8dde2778bbd120c4821149da95e0c44e6f0577f11e9d915d9db226c2897a66557375cd9bd611e9e855cdc48211f9bc13a8cea213d84f272247971f187955c5dbaa428570313a9de55b7ccae1679ed55a6dc8e13f9db15a5de2a7b28cba7b4564b13c9de5201c8067e155bf3289ed1564e4268f6557f017823e67c52c324d892224a92c14fdd7aa10396c14e8c5425b052d75fd98121d997e148ad82a1c697a9457c5464874f5f31d8f5d434e472610891e61550bb24792cd415c19e06b9229413e6ca4c74f775108bca50b4f5f31e95493d2cade71d43fb31d93250f6c3da0fe4e1b650961136dd57e19895e9307d6f259c4bd7017a2692e2c99230743db0e483d9279c3925a144072e28405236d2d643f48979b0a29508cc232126486b0e592e119fd2e282a83965a044fb291a1de7efa831) (ReplayFast.packedGroup 6 0x41a8dea42482de1c582c6812a20624382a23eb92a930dca524eb8c3547cc766150840e75f51e73e992b5478d1e247d512f0aa8d4244ba88e7e18605478d28e143929546dd75a14397a1022c9360224fef36fa1953a6d6aa5e68542385e09624a8bd23a643430b7944e2c38fee9448341324e0aa0314c5f1278dc24614c270d89c59304cb0e65291b610a4b5779c9fae01ea3f1217c35e0d89c1d0dccd7a87040c70dc84f20eb80c50bac34a0baa2121c1c4b621740c7031837239b8c11154c96215440c70dc8c260ec9be22d5898a0d280c637d83721c18b0e2b391e247f91e628a850e0ff8c6e1c58c768d68e1624391f12d5c7262d580c731783720314c5f0ec8c5e6f886d20dc91e64818ace3df4c5f0dc870632449b328a87c1124ccfe12443730eb8371234c94255443730dc93164f687064e78ace31d89b24bd93aa417907241e907e0d29bea3ec9002234a0962848a2a4ef93d231793d62bba74e34c93c28ee93c69574c5f1b49b8e1428cf691349b34e283733c1837125dc92a2f2a4010dccc5e1c9a36a6f883720eb8c8e25d93764e6871626c4c5f0eb88d63958ace6f887260dc937632393964e68c764e18d721c5908a243a23e7b79382251937d1c1c3ae1c148f339b97f91c1c70642793151c1c3ae42788f231783d21c192f5317d09e4f593da42788f24f48a2a2b3938a4ea8716883907e40088d123cd09e31788f213c4c5f80f909e31792f542cc5424078ebd23cd09e4f58ace500a03e4ea93da35090b235c8dea1c5a43e4efa44e42288f1500d09e80f92f54f1c19a070a3864f148f34f1912a23c48d382588d14dcd3ae424531739b93d94bdcace4ea93da4f28f7235c8c761c58a164bd4f7f3df8f714bdd07e8d6900224a88d14bbd09e408523b0fa860547accf609d8605473c48e5cd453f10e853d464c03e87a518f39ba895111c66611151730799191027c1e6027512300f80491cdc73678250fb00fa619434ca4a50e50bf00fa49d42dc3fe586475f35d875d2e1e0a62e150ab35d983d412c03e814502f00f991d1c2c03e7e245ff00f85fd181c03e18145fb00f85f917dc03e17d46ef00f87090f3c03e0f340471bb8045074c1d20ac40ab0bd80a940ad0fa8ac484727b88451bfce821bf4fef0b98fed0c6c0620c64f6b35e95f93d2c03e8bb41a71c581a53c8d0aa8ae4f1b58d8e1e3764f0f1c596792c6c3de0418b193afce7a4124ea384385393a7ca2a59e401b395801939cc8ee67a4e5b2858a2e4c54dcf39b9629234e3da2344b6f0598b6d32fc39657f4cb71dc95fd32ac2e6804411f9ae8035029cdea3989b866f8870e04784860ec907254080a62a54c9b5f9890260146df4c983a251240ef03b86dd047c11e4ad4c8b40a98ae11c4c3b30e839a0e9923d30ed44a0ec9271309cc260eb83b648f4c274c98c130ec9205301d5fe2efc3924ec48d34f088d24ef4bb70e69359175c5d64c34b6f51183a648e4b4f28599112c9e6da0984adf2588a4243f4a03066853923ce06696e8a8a55048d30ec8b1647a890e82493c5218c90e31e90bd207c542197a1811ffcd42290903d05bdfe60ed83ae48240cb05b80ca4c8416f0eb816d1dec3ae0e88b1624a942d13cc09e13c921d1b6c39a589468f2578ad63e6463b6f8925118de85a50741670e681650f2c39a0f245f30ec924d148c3b6526450f35b9659142ce5e3d2425b25c828209644a335f918d124ce5a2184487883a28e5eb41ef2b581ed116e0262fc8de295142275d29f1d086c3025c9865e5eb4207081a7b29e9420708982060869b65114cc76a2f420f083821a0899b6d083dbae0839c35029dbea029444735ba1a9100c77a13542331c6865a86c41ef2b78ebd064cad64dc417308282226d9413b0859bfd04cd726179411f4ae91f637aa20e6f680a5044cc122a540a72b5a669022c9224a9405f017801a78a808a0449db29299ed656f801a022805e0449db20298521044c08a0069e2a0449ed232e8ca27b288d27b541130069e2a02281125b79ec9044c01a04c408b0069e2a723811e0229ed232881127b5408b0178b6a047801a6c99b2a4bd405f022805e0069695022c01a0179eca5b79e29017c08a0069e2a04ea4967b595be006808a04ea4967b59e2a1d39b2a6c98b6a2ea8c061429eba18e86361cb805e1ff413b022801a78a9db204e84a25c081467fb413b0069db2022813378a81321409ed504ccc1a2e78c89047c01a5a69e29022c01a7239e2a022850e7b5408b0069c8e0229db200681133c8964a78a408b0069e2a13f9c8d013c4ca7db401b013801a044874e02985226528f468749389006d8361d3952e013808a124811e00685f1047c04e0228492044823a207408b044813a98f8f1a013841a12a811e1d39886167817202285ee04c413b1d3952e013848e047874e55f819208c411f044813a98f804e10684aa1d39886167811e05cd52e30991ce2d3971504ec04e1239f9a17c411f022823604c411340b9836013813a0268446)) (q (ReplayFast.packedGroup 6 0x24a87c200d86fe040a5ba278a48e59946ff59086fe58b48cf29496064478389071ca524fba7c201c81c623395c2450803e483a59a5658426103899f1509c2a0d89d79238e0962c59646243a5ba59a48cf35c8dea4fb928228580722b38c761c5905e8d6a43e41e88f6243a10a1f088ce483803659c819a06d853a56248cf569a6e656b41c728580725828dea31d88ce0718e49233c0722b3907e400a3da825959e57c8f5a57b48c723192ae0ff8a1601c8ace0eb935a4d5933635ca13231d87162bca35a2489341231d2ae0ff8a1601c83ae2e4933637a8d720eb80722b38c761c5905e8d6a43e41e890e248933e842808a4d0a2226e58a024ca485379c84560c846f34cc850e4cd460301c9a15174cbce1989ea9100cbce3b6438b1bf85d108dd5ce14395ed071c70e45b416b23da43e24395ce5748102047c7aa96e8291005ca524fba56e9df8d7e55c802a005803209b816a3da842d031c0720eb91d902ae08a4348c85029cd06383408b01c83ae0e69345021c2a248e40730ec80863248e923d1807260c918a03192be3eb8a6e5559be26038c8e114981e5ed890e7c0850e08e82365db9c5a00f836201740870ec80c629480720b78c924af8fae6f8a8a630497b65b3840e32384521509d8901cc0c6324807204780860ec8e561df986a74d9555021c3b207140730ec807225880c61bc8a4e0d282de3248b0e2b380a637d8aee31b8086214885602a8e9223192b60228c7628a8d6a100870e0e286027c088ce25348c72bb8086040a1ca40a40ab2bb8df64dc89620b7a07a0a6902a02a92961d189ca4aa48534dc901a55592a501cc3b201c46f30ec86f11f0cb422d28c8623846f30d28c920318b0e1bc93fa4dc92a29968c7604780721f08df64a5855231ba0f62b7895621488c33a49f011bcc0720298aee37d80c629189623248f8a1bca46681e807e0a6902a4a880aa23046f3291896206882de2c38e92555a4064a889524ada64298441c739b8073031807207188c64fe86f1231cc924ad9be247846f30318fa632480c62b38a6e6e19be2066870e2c48c9a46da4865d4850e5e641c70478c920318ace0d28df61bc93fa4dc91f628588c60719be24a58d721c5840302281cb31da359071c7aa2bc893a6e5899e07281c625b803603e8401231c0c64fe8c924a89be2230c7c24a546f304780722318c924aa91f631f86f24a988fa1d19c92a2292951bccc924aa8c7e47d928e0a280c62b38af21bc929635c88c11bccdf6294a0f602a86f232399a5231c0c6324a8a60d08a6e6e1819a1c38b1246397a25ae83d331d8ea241740730478c9203182de2c983d241a80724fe93724ad92961f092a223182a2272e3d688148c728a83d24fe92961c582de9a0967a49d4073031811e2c98e023248ace01c8fa64ada2724aa8d6a230407306880c641a83d20d28c922b38c9a01c8d6a0a883064aaa23e4a84073031906a0f48c922b38c9a35a8072272a23e06888c5272d7da5f587465e640732b38c920f48c9a35a8df60318af201ca23e068906a231c2de4aa944e9a1407335a81a241a834a4a897da5e68a6e01c871631fa2ae06683d6393a68e5ad883a41d840e2318f522724c9b5eb9806a0597e52c9c11e3808c9203182de2b38c36424a27280f906a285929635c87c24a888c24aa8c761c5a35a0229b968f582a281248c3285918e31c890e066a8928d647c32b3a096121cff2810905d047c3b2029cc9203180a6047918a55592bd047c0a632488c23a28312031937204795564ad92ba28a8b264aa84864a387c26f89295121cc920318a4625882de2c3803e0aaa68249d84864a5842a1039db20d79c9d121ca4625882de83d872e55684852c9cc924ad8c7e2439155047cc924dc80c602988c255592b604792b9121dfb2849411f9968c7645540a732488c20c480c60b7937202998324af981e0d2944e6f8a4b65ed850e5db906a833811d029cc920318b260298c920318b121218fa64ae448732480c612190727cd9bea3264b133249be22c44c9b37a8c9242280c52c9cc920318b26029d3fa4ae8c9203193fa4ad91f632480c60299b860d7870e9814b273248ace2c9982e5fa8fba6024b2732480c637a848641f8c9a40097de2c9a455121db866f8870e1214c9b41c907e7cd9bea400a1f682b8c99422e0ae4794faf4fe92bd3a6c91a9154adf29482de2c3a0f635f872e56881ca071864e00d8ade0a9a7e92c4d7a609887465ff48c30ec8c929c48fae2b3937223092ba4af928e1b49be23df9295230c34a3eb8c923a3a7120318a520b7a8a60d08a6e6e193fa92d8c12066870e3238e9a23096ce1149391230cc8e03182de5138c923a3a71231d8d723939dc641e8fb242289b62858b127c088c2942927e5ff508b35c8c9231d80c60b7944e9c48ace8d68f8a040927e10396be5a88fce5b24e9b324a7120318ace5ec97b65e88452422918e3a6979e88a82613ebc3b20318c9230d8e8e54ea7122b391f64ae92be285a03e4a58d72) (ReplayFast.packedGroup 6 0x39fc3a22489431385d2fe4c092f230c9325341d40e3c393b1259c3fe2598d06022825e5b94dab23988ea1ed98d5369e3a24bf40f303c824209589428e74d8f4c285420fe8e15353cf0e57f4d1331490c9342c07e8b34d07514946e51c9462971945d340c72605b41fb50481f932acc3a5594ca78548db1256d47a506947651494562568a65326ce664174c634cc86d24d54c13482921a1c6923d1c1c35200a87051b8c6e29cc4b4b1c7924d2c9e0aa23386d25a9974e2388e568da48c72318af12c4d3024c787163a74af300680492b7cb965a1475b0b5871a81da0c1118c46251292f22629445118c75a2e48462280c3a24c049cb4bc898b50988e39ba87163d5a28d118c2d63ffa0c10bec04a11882fa01248cf50286d24e948c762386d25e348631d694451ffc7725a947f730c94dd1dcc6d2012475b0e8932100bd2921b492e1007d6e60229471004c02e0078012974475323da69a1fd425f5a996ae143946d05bc25e05b446357686d25a043db1b483ed097db1e118825e4c642fb0be83ed0afc2be1dc94dd0afc39a0af427b28a827a859416f05b83da50f46f34ec839a4c0463f18f956a39b955d18fce7e3999565180ccf662745638c5934e57f96860b4871641790763f68f528e68a5510dc3920cf94064ec940e4fa93ba8bf82d60e5a24641d91fa4fc8fda36a8da68288a122f093e2041a1bd0bec6d268242af1b480190a4c2aa2918d4244b82929a08a0a8094293181829217f423f445823e1d6a59902cc4e612e8c5502bcdbe2ea843602b80b21474293176a2d5011c55e18f8046009a639011d04a12e84b6157856201185f617e82ae0a78d4e7e4404741284b640b83f20fd82fa01142371c8855e18f902e2588d421ff91ce17e41d70759359065e7ee9db416b81c8f19022c3b202240c731d8e49022c19605a808a0ff839a01c924a49a80c6143924e5cc9245065c39a0ff808a01c816a492828a49c8a162b388ce3f3926e1ba8e823d0924e35c8742285870e8bf8c7641ca35a7cd8922261a2ea496416b05aa4f205a80720e68e7a39b969105ac39a05a808a0ff80722b3819618086f20a28292340850e87c960a243892a35a95f608d87523f5429301c8ace5808a165a38d7231d87168d688f6243892a598963e96e87aa0408a4e0a446f30ff808a05a81961808a1601c8ace44695de8f486f21ba95e6218957603fa2ae1738b9a1cea3021c38c7601ea35a00d892a0b6a0da08d486301c898a57146f301ca3d257783fe1808ace36390ce08d86fa566460301c83ae1bc9351065c72294f819665b973205a808a0ff8a1601c8ace36386020a289867cd8ff61e78fce570479f8259641180c072566419705a8f6606544d701c83ed065c08a0ae83fe01c8d5a0eb93324d5a2c21b9932d05ae54202283fe28580722b38602065816a57996920a286d234291b905aca5201c8ace05a95e2581828a35c8a1631d8716417a35a41c88f6243892a7cd9666590899a04087aa1d884d505aca1601c8ace3f38dea5718d7231d871605aa359180c08a0ff8016065ca1601c83ae0658b91031d26a39a9271022c1c60228ca60e6808a031807249c40c702281c60ff839a03141cf0a886020c840c728580722b3926a35a80c64ab924e3c39242073879d0fac3ea03d8d1202141cf4238c761c5a35a23d890e248892a497925a4958b0a2bca08a6e5a7ce70891962278b2e073814227c8be2536479f01c88c649b408b071808a1e780720e68e7e5a3479f02281c60e6886200f83fe01c879e8ab827698288e259186fa57048e35c1965631495c11e7c86241a92824ab83fe28580722b389ca5828d6e450959685986622f39046900897640088f659188e2575879d272c0725a3486301ca38d022ce6e0e68089180c0660188605022c1c64ab83fe01c8ace022906a1808a164a0886235c898a4a08a1627280fe45b870e2808c768d688f6243892a0948c625bc80367089631280c0262d081a21f089427d849cb5ac911231da35a243892224a958a5619132560498b2858f0d218cd7244e8c761c5a35a243892224a9662594913258f46034a08a16580911e35a8c76180957a03f916e1c3a35a23d890e09496f257d46034478bce150886238595f657b96f2121db96343408b0ff81c612192ae1808a1602241d74179335022c0720eb935226280720eb93364298df62b38c761c5967a8d6932a243892224a80ee02293424cfa5ba44a8af200d896e07544870718e0222f41c701c81c6121839a233ce6e49c448707183fe0e68a1601c9272233926e3a0a1324988af2493925a121a3d9233c07249c8a1603186fe231c0724938d7237a8ace31d8716417a35a90f907a2438922495a10a497925a6e5a08a066a00e491853a490810a96946ff1c88ca9071c39a071438b2948389071c0720718e7a1bf8a5239b89c91bfc0723b941c70ff8a1601c8ace4ab88c629481c623386fe272d1420e296911bfcd7229493ee9f0928231d87168d688f62438922))) (q (q (ReplayFast.packedGroup 6 0x4f96850cecd6a28aa402297a11d0afc2be30e819e04f833a0e3813e00b8a2a24d87020ec83ca1ce941a1c3887650b83b68c292f10f2cc7635a83ca4ab94210f2cbce3f1866e329433b30e819e04f838e04f816e0ce854635a8a2a24d87163c38706206913e3fa8a5e2b38ac650ba23a2f0941a50c8f6250d438f0f294410cec3b2509419f04f819e49982bf5cf802d067c02e1c0819e1d3427b94b802d067d732067813e00b8702325926a48287d628a8d6a31d808a2b3a35a24a8922495a226496419f04f92e649c8c9248f413f00b853200b87024c4802e0db9d1a09e816e0e589da0af83a60b5858e559819e21d905e0f4951641f876a9f3810a7088efe27f82da0c8a3020dd8df601e83de0ce803695c838e31b865a04f820d09ec02e0db870209e873a37d870e746876a05b89da0af82d631487424b992324b3905e0cf907241d907e8919f363e38f523bf92d20dd8b0a160856a82983de0ff83c230f92c62fb8ec9160d2324b992921608af219683fe0d8a7662bb8a46102872a20d47430db8c3a0e68a2a3dc888a489427b27682be09e86621d092e526cc63243f48d712d8155222d29e41f486b1518c763af47e731d8ac61cdc9228d6470724d81c91afc19a0f446b711f9bf117bcfba5e186525f2402f00b8d0282e402f00ba0aa2db886a55845776829561146c49e3daa77912ccb3e2f78d7a9c543bf530808a5e2438f042a7ce2fe83210cdcbde9cb42eb4688ddd0abdf4e80580361af857647b4167038a861029e0167d484b6525402f5cc86e6325816e029802e0f782ae0ef81665498b1e0ff82ea146839612c42eb1ad82ea32f858e8a3907a407839658e8c76151893233242eb2b986e61ad8dea2c0895e0f7929a49987d64b18d720cf82d693e8a1a1ce90728af9f363e687a21e992da20e92d21a6833617b84e500bc2ae05986e60ef8af200b88c602986e62bc86d2456974e1518c161c58c762c3834a82a872678c87066a38b2e22791ee2f78bb22f584a60f882ea0e3837289342af1b983be05980a602289620ab81260f79526350a506181873a1a6869e1a884e62228c4697da3029de8bf288c42af1b981661cd82ae5e547d71c58b491cdc16601c8ae60e683b230e924e3e28f7d0efc8be0ef46b72fa96850efd7321b981661d3873a39587260ef873601243bf1b9873a1c981660ef839a0ec8c3a0f289b24934627576850e57f45834a6929214392dd14dd732537439f181826e17e41675cc88d602986b632a8dea059943e509920a2b2893635c8f721c5854631da43e8d6907a455816e50b89b640794420428bf21f9a54a8628bb650d416732a9d1a1ad80a61c7a78605983a65378c760b5a28e067839e151907a41f931a842901e3bfa08e14da54a0dd84ae102952a29886e629994ba41a83de96984e603898b5059ccaa1c78dea1ad923248687d62b282d635ca28e475a43e41c90764889bea3d4810a2c78bf20f784a6485840a189862a160816519ec54219e4373292837132dcd7a292a729319cb2e0fd9e1676284427444c171b4a3fd233c8ce2bc4bc71d293b12edc93a50c46b73a786b639b956d2c9cbb650347d748283a248c474b1988743103905e1c58f0ea03907519fc07233445f31d28739163c71698c96850f4c7160f4453b3a78e89029c6e60298d021ce40a7029a0aa1da41ab96b8f3a9f141671638e11029d732029853a19f8c9205940a71b9a78614e85f202981aa549851a0e5a0aa12cce5e3c641ab39788c5029c5f29e1853a1f5952602983fd069c74e75e87420d884de70a40a71f5952682a8cb6150873a1c380a65a192668a38c76103907a842901e06985368a2965e066964e6e5963a2f491dd029c5422b98b060cf82d63418dea35ca28e41c907641e907e0e59bea1a38f52842901e3bf909642680a60dd8c7610381aa14b862a30584b23c98cc63838bc63368c651f5c8c62bc8b261cdc6d28ff802d17ce78614e808a5498c921cd82be17c4737324873a1d3839a0ec924a3e28652150873514ee78614e956244287d62db453b14ea785304cfee9f847433f485f91adce7a3a7453b1b9a0aa1ad870e32a853a3988e9d14ecdea14e8c1250f8fe6509453b37a8542482921a48c8d728308aca31da43e41e9222842901e14e8ebe06690566e592251ade0aa1d08e5632a8dea1ad8c1250f94261c58fe72b289360318d720b1907626f8a163d48fe60ff86525499421304c71e0678c7693e907a842a7ca0af46b7150920a4868c120b5840e35ca0c231d907641e8f52842862a1ad852d1d2c74a1b38e56448486b21a96813f5c6ce4484fbb19ba6353e2d26e1b49249015c85201549db3e2839a2764faf5098f0e5124f8b48d83a65574f571508ea53d0d68202294453c6d6860229449341c08a2fa41fb4db940607e8d053b9cc3e7c9a0729d44e8b3a2946d3b6ca2e28e955d3a8c40e53a4213084931d3a7d56239795653a2d56655894de23893192a4cab22a484de22c47f752e943e1fd9565) (ReplayFast.packedGroup 6 0xb68be62d5a3ea02c41ef00b874e395a60a00a82760ff80aa28585ce257873a1c88a524fb870e0628f5a0bf88f6095824e03f86e293b81e212e81ee1e8823e8af872908fc92a53341ef1f0831a87e8b2e81c40ab2858ac2531a8b27cd8ff68f6a09654d8f5a548402b982802a290802e1ce870e1d38e561c880aa07b823e0bea80235089a6181a05e7e183de2a282c613fc12a2798c060e488e10b1d34e0b1940d08fd5664c6956250f94de14e85760b3907641f8f523bf823e52e8d4243e423f55886561d6a766153858a13f83762988a6507bc02a02a873a1c8a60a29089621c3874e39581ee08f85820498d4218183de19ac42a032839a17f83ae4d081d619f907a31d90b117fcb26582881e5654583032839a2e483ae2b38c623df933508fd71a0328ace0e6823e0f8cdea0eb933e33e933508fc3ae2c940ab00ba60a29095268aba6ce0c8832a4fb80aa04082da08fa2ce2698d3a21480b107bc73a1c8a60a00a8a421c3874e39581ee2188aca0f883da0498d4217f860615383de93283ca0b289be26e8a2e882930241d840ea1343db2188aca1b78dea0f694324bc94262488a2e8cf43db2b283d90f8ce565c682732b28b9237a827228b877a81180c509cd30233e930907bc02e1ce8722982802a290874e549a2ae9b383220ca93ee02a810264282da404823e2afa7328b3895a12d89a69aa8fd100ac3fe00b873a1c3a60a1d38e561c8802a2bd81ee09c8582071853a19a8a220f88b9637a83924fa89824f8466b6828f410f8c53a0ff8a222c1833e2e58dea15d90721a3883a0e482c71bc819a88b897d071ce5600b81e60718e5a4a180ca0f882c5160c02e1ce874e0f788ae20d8606159869e1a881763708d8a0369e610b1e4ca0b187690f8c1262928b1a0f2e4ca0b282c72728dea28083a235c85d60b142cb53a93263a8865e19e427307b802e982802a2bd874e1ce87220ff870e3958a529f0a16a4a0a2ae812832296293ee1e482ca281990a08f82720ed83ca0f8984e5ba986247c97cd0f8cb021c38dea15d907a40783e258e958e2f4854231d8cc50f8c33e0f8457737a80c50f8c1261c3907241f868e3bf883a0dd917a06684e623783f68059f9d0f2d85261993fe5bb87661509d7d0edd51651b94de47c952909cc0b60ff81e60719286285876a09ca1f63fe8f8e0bf947654795324da42ff0ffa1f63fca04293e872909cc8f660e87c293fa0cd07bc02e982802a2bd874e1ce87221c38e560f8827214682fe0ed857607b85810edc08a4a183da03242731c883ca39583b609c808a118451b29281062fc84a61469c2e9a444633958e16118866a19794a90f8c02e1ce8a528aba6ce0c8832a4fb82da08fa73212d86aa1a98d8a833402b00b873a1c8870e982874e395818a00a83e21fb88361af83cb0f28f411afc89a1af8a211bcd36e0f486f1288cf1a4d395fe238c8e256346bf14e83924db86f227686be50349db00b818a093893e2e583d225fc1ae4fc489b0ff8ad600b81e6071a4ca36383a21cac3fe2b58f1a37a872920dc3de97f88ad1fbc3e200a802e062873a1c8870e982874e39581e6294a7c24a0a2ae812832286993ee0b280b61d0819a08e87c2833a0165bc84b62fd84e62a386c615385de3768bc21fb8f4220681c60cf984e61b988e5f387a624193b5206d47655b83d253947ef0ff8ad61fb8f1a37a872a57f87ff0f4958d1fbc3fe1fb87fe0cf83763bd8f023e390822068dea8a38e4a31f97c1206d85261c8a1a9bc47ff54f95163d5946d1fbc3fe2b581c61da87d646394d51f5cdea35ca0c241d907e3d48efe18a83761038a7691294651dad52251e85429cd474306288de833a01612da6710f8c02a1ce87221c3a60a1d38e5602a83e20bfc3fe3d08f1a2b58dea0bf872b02287075098cfa50b43e398280aa1ce87221d38e560f283fe2b583e2160c0f252e956629994dd0f8c3fe2b5808a0f6c3a24bf932629993010f2c0ca15d43b7932808a1ff42ff03c943d09cc53a03cc3da01240ab00b818a1ce8a528aba6ce0c8832a9cc82da12d86aa1a9a0ce362889a1f0402b00b818a1ce87220ff870e982874e3958a4a03ca6161e089463ab80de04087c2093a01606680aa00a96f2822856609c8c6a17f82ca33d8dc240c87620bf83b63d08f1a2b58dea39290727cda0d2470897d0bfcef20bf9f36834956245194090edc37629e833e14e8b928348fc239242ff2b58ef23c09f36420a0d225f89ba288a20a503402b31381260788c8e00a884a0bf8c4281c838e2a189ea7e590590e3e0722928c120dc9af502ac9461f0818a037a0169cc915212e86aa00da4ee078896e3cf80a90afc10640e427b45c92c242e92c5083cbde129419f395a52d04fcaee899402f00b8e5609e4057291805500bc02e1c0a7ae00b870232582be04f967e5cc816e0e382be067813e00b95fe44d8d6a37d858e21da2fe58e90767088fda3d48f2a563a7ce04282da0c8a3020f883de57682c21968aee1fb820d0e3c2be)) (q (ReplayFast.packedGroup 6 0x498669031c03200b873a1c880aa04980a600aa60a1d38e5606280c603280ee0f784e61a685fa3718dc23509e62127a77a0ada12e25b98d9032c4fe4ec934e50386f24db819a27640c700b818a00c873a1c880aa029870e982808a3509b76980802e3ab80ca2b3839a0f885fd00cc73a1c880aa029870e982874e031803203c853900cc02e1d380c600c873a1c880aa04980a600aa60a03b83de0ad8a4204acd4202be5061a6a5f6139a77a05d8dbe02ba84a4d240f339588622b28126071a4ca29082ca0f289ba28ba20a4c3907a0fe90b1031c03200b873a1c880aa029802a982874e39580c64408e8a03b82b63108c4e2908d4205a40c700b818a00c873a1c880aa04980a600a870e982874e39588620318a423509b769808aca93282ca36383a226240c700b82b603b802e0ad818622640331ce872202a80a600a870e982874e008896e09985660a780b214e803207140b304983de9418dc6370a3b6127403300ba60a1d380aa00a829e1ce872202980ca15982660d3896e00c81261c38e5622687820dc8c4e7d484ba0e340ab029802a0ae896211b802e1ce872202a82b2060807a01884e68c0825609084ba1a6994a8e7893e5f1a7d6264845e4618afd02ac0a61d38e5602a80b223380f204a40b302a873a1c880a61d38e5616040ab00a826e0d3803200b873a1c880a611b830e09d870e982874e39580aa559931a5588e8a52e94de15d82ce19590763b88f529d9840a31783e602ca2225458a360c580b608384a67d39f523708dbe33ca30d02cd56631d943e32381e254f81ae71940ab00a80a611b802e1ce87220c3870e1d38e5621884620f6a4ca06282be09c40a79828a5200b93ee00a873a1c3874e395872202a82aa0a682a607780b223180c63de80a644d915a45a8a6647140c7231896229493ee0628aea1e18f5a07b82fa23d893e08e819a06881e20cca016212915227f8aba3798dfe33d80c6613a82261b40c72b99c5215d40b30a9829a0aa897200b873a1c8a60a29493ee1c3874e39582c602981a21f088de25080b20e680c646c42c72b3818a3d682fa06680b203181ee24f839a599a5761e741ef1f0825600d80fe12d86e1031cdea0e68ace031907e400a09657395ee1b48f7d02ccace0e6819a45096465bc892a82580b259a41df00a80aa0a9829a0aa802e1ce87229828a524fb870e1d38e5607b8f5a0779516559956244087f60be857651b819a5bc907a03f953e1d48fb235941ef0aa8972395802e029919e45d910e46090e629990e9029c2a60a682aa00da59a12d84e69cc83e697d8b467c680a5077c02a02a82a60a682aa00b873a1c8a60a29493ee1c3874e3958f5a0be819a07b82c6511910a539951e5bc8d720b58a2655187a607742c700b8f5a1ce870e2b28dea1c18aca00b8f5a1d38e560b194ce3b4a4f90b1c19a00b8f5a062873a1c3874e395a28e0b5907a41f8fb24008efe0dd8a760b180fe09588f624fa4563c7950d0b1d152402803507bc19a443956e54896f22b2a09624a954a02ccff23ea8d6502ac02e1ce87229828a524fb870e1d38e5602a808a02ca7c24a0920e10981ee0b197ce5ba8c76417840e1509d8a31983be91b42c700ba60a1d38a524fb873a1c880aa02280b29f0920e07b92820ff802a09d870e395857641c9f360ef8af60b193e615d907e3bf907237a8b022b6895e0cf8f9a20e83f606683565ef89825ee43f72378036966a01623543bf41f8efe41e8fb207b8f5a0be819a0d595fe45a97ba5bc900e5f043571ff82ff0cfa6dd0bec18a1d0824107bc42647296ee4ffa59a26740b302a808a0ff802e1ce87229828a5200a870e1d38e5623180b20ef8f425f38c325ba8f36a0940b32318b02012895e1dc857637a8356576974e41c907e1a382d63bf883a0dd819a06b977a88b977228689828af97761e88f2d02ac02e1ce87229828a524fb874e39580aa9f09282483842602c956650f910231d94de51b8036966a01610383d215084b606681ae762824e05588ca54f40b39828a5200b873a02a920e4a0a7c20ff87224fb802a1c3874e3958ac228580b207b910a539881a9668c7635c819a8a0a35907bc02e1d38e56982802a29493ee1ce80aa9f0928248383fe2b080b21c8870e07b8af60b182fe23d983a1f08c1d0b1c1268368d0e27c81a233ba59a80584e60fd9f9d07bc02e1d38e56982802a29493ee1ce80aa9f0928248383fe2b080b21c8870e0628f5a1ca82fe23d823e1f096720b58036805819a06d84b62fd87d62a3a62502cd10e00da59a80584b613983f61769f521da8f5a97d40ab0ff873a1c8874e39580aa559956250f94ba5378ad629940ab0ff895e00b873a1c8870e982874e3958afa2b08a1602a83be3d0956e5398d723dc82d630c8c7641d94768d689d203f88f624a87a29f6951d02ac3fe2858ac2257802e1ce872200a82761c3a60a1d38e5602a81ee2bd80b21ca82fe08fa28e8af90727cd899aa2c87c902cc5ce2948102575851a836a546) (ReplayFast.packedGroup 6 0x7959a57080ca1b48ff23fd8ffa8109bea3e38c5a1428e1226e89c656a8cf62169b7637687625698bc224a87e9032c01e0eca096491996e56940c70078c0d00bc01e507802e2b2801e529a4fa0e9907e484900265ba89900bc01e507801e930402b1b48491009c72617c401f00a853200a819e5cc802a1c08c96007935200780ee03c802a2bb8d4a31491920a780c61c08c9637d80ca00b873a2b7802615a83de941869a1a784e636281769669f26036841e126402704a8a3a0e4802504acbc64db40f3032801e00a84161c08c960318ade03c802a00ba52e03b800e38b861103cc0260e481f9009cd4e563401f00a80ee031802e82986fa00988ee03c801e5f2988a61285421038bd231d9e4e0769d8503cc0ee009802a1c0802e1ce870e82983fe1be80c68c5812a03c4027009802d04ae2fe41c90767cd8f8e314812a5b583c25b4412b1d28a725ee891e5ef40f300b86fa03b80c647297d20618e725bb40ef00a819e5cc80ee00a8702325935203280c600a87022bc8c9603b80f2576934e19c856103cc0ca031802a03b87023258af20fb80c600a870232580ca00b8bbe8c582d6196858e0e4940e326874a41d936e3f68f5282886224f8859a985843503bc02a00b86fa03280c603c83fe03b97865f2984a622828a41790727cda326314985d03bc0ca03c83fe00a870232580c603b862503cc02e00a86fa03ca52d03bc0ca0ff80c600a802e1c0873a1c386fa03ba2ae03f800e09d8b9a0b0a3020d3826e38c84c6314a81a066812a5d397be30297b904ac50e0bf97725dd93623bc40ef23b825e90b85ee1509e11032c0ca00a80c644080ee3a08d82314922e1569f261cf83fe2f690422f78baa0ed40ef0318536031802a5598702325943e1c6812a4c6955e1998eda35a863e00b874a326946e41d8fda3d48db282880ed04ac0c65579102032802e1be973206188ee53799ea51b40cb00a819e00a85325cc80c600a94ba55780ca4c686725598d6a1c08c9650f802e537871a1fd8c9a51b90763f68f52828a16203bc4465458bc2a2840cb031802e1be94ba557951628c8bca031956635a9732537865a1f48c99031c02a1c08c9604a808a36080ca4d4973204a808a00a8c520318d8205a80ee28a870232580ca0e683ae075888a4d0416b395a0b65e4412b00a870232580ca04a816a1cf8e82084416b03b8e6e04a802a1c08c96032816a360821105ac02a0ff8ac20328e5a031870232580ee369812a05a942635c8c521c58c761cd943105ac3a29ef931d04ad73200a80ee1c08c960328c5204a8ac6674930d04ace6a28a8d6a04a94264bc871631d8c5239fa35904ace6a0e8871e314816903bc02a1c08c962e480cb00a802e94b8e821be80ca00b802a94b8e821be87021ce870e395973203180ee04a94be54694e28298a2624a8d7231d83fe2b0a35904ac0ee00b802a94b8e821be87021ce870e03181820ff8ac204a41838298d1218094b104ac0ee00b802a94b8e821be87021ce870e3959732031812a06080270f780fe06180268c0418700b802a15a83de03f84aa1268baa7c9418328a8d6a23b8c768d6823e24a99ea517412b28a8d6a52c8c7624aa35903bc02e00aa52e3a086fa39580c6531956a548a0a624a83fe87d8ff63fe9f363e38c520f09535031c02a94b8e56031808a00a8d8203b812a2b3807200b93520eb839a5cc8d6a28a90a64cd81d6196907e1d28976400932a4cfa3da7ca9341051c35212d8e3104ac0ee03180722e440ef00b802a94b8e821be80c6032c0f202240c700a85325cc80c600a80ca4c783a23c19441032c02a1c08c9604a80ee031802a1c08146680818219c83a23dd80ca50b41834c0904e4c2865a032414704a80ee031814628a8d6a00a870200b873a985870e05a83a21f9943105aca2a35a930e17583fa2b1a359051c12a03b80c69318a2a2c483a23eb412b0678029049e3ba8ef82ee19140ef00a870232580c62e440cb24a8339031c02e00aa52e3958e821be973203180ca00b973200aa52e3a086fa15f87028ab80fe00380ee3448a460a685e24fb9f622d0a01686681d20518e3103bc02e8ab82765cc800e03fa52e3a08e5615f87020ff8b9a0b08a162b0a3020d3826e38c84c609588f62c5a1f203b40cb00b973200aa52e3a086fa3958c5203c928603240f338b8d11032c57e0ff8966032892a825852a03bcff234f94e1032d4ce1d29519031d4ea55a95228d9865a25d8ac6314953500ac6e600a40b32baa83100acc9600a40af6f1829a9f940ab15090c1029cd1a42840331dd8946300402b02a8126029802a00b873a1d3a60a1c880c600c80ee0f780ae290829e04a40af90482b64598ede25b80b100cc0ae00c802e1ce872202a80a61c3a60a1d38e5613f93b24d3940a50386f24db8d728a382d60668c76103854241d907a3d4901e18a8cca15388f6069990a09440af00b874e03180321ce872202a8126029802a9828e560228a420a78d4203283de02b40cb0228962)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8875606897460e5835e4a2838a4a0939615d907241f9f363bf899a0bf8a1a06681ae5c884865cb4027005808e4088026303408b00597460238fd615f81d9005c1c607c808e408808a0058072075959a56781de03641f30239022068808a01c81ed078c08e4089746078808a3f581f2076c1da06890223a0a86507cc1a20239022078808a45392ee56d8c0e0e5a7c2294928a4fb928200d81f21bf96fd07cc08e40881e20229742068914e0e5928a0e2939637a9282061895e5d1871a830907e3bf82fe06681ae5cb84865c88a1a260a2be5ca87a29ac41e3068902291981e207682924278c0d078c1a2023807207881ef0a48c0d078c08e408801601c839a0368c0e566959e077c1de4d7865202390220688a424fb8072005935e567842687141df023807240881a230380da29093ee005a2aea0980fe0a98a0a101a301076d396078808d074cbd23a941a3023974606881d207681de4e541db07481a25bd973a076808e5d181ee5bf850e06183922bb938e13e8a4607c81668c080fea1c41f3074973a5d1974207b96fe1d2935d07bc08e40881d21c885f1076c1da07495b60749be25bf41db076808e06881d24e581e35d181df1dc96f5076c1d2068808e40897465ce96f656d850e0618fd62bba0aa0a141d3068808e408974601c808a0058ace07481d6567959a35b865a0768aee57086ea0778cf625d95a628f9b762c8a05e8d89185077c65a35b80722b3902202283ae4cb80da9e3a31a569a22a56a41db02390220058072567865a35b8a2a2b397464e586d233f8641075c39a02341d3074808d068c08e068973a074c0728fb41a34bb81a230341c7023807230341a302b808e06896fe01ca851068c08e40881a24e5a0a60229742071935e5d18749071c08e40881a24e5a0a60229742408808a82a95b641a871a0b5833e408808a45381862878ada35b9746326907241d907e7cd8fda3bf83960fa83764a2819a06ba2ae03f972e09d95b2121899a5ca87665c841a338088be40840af4ab9021023c08e507a3ce529871602b408f93980ae408966e023801652640af408949a07481a2076948a02b939612f8e8250781de93040af408949a00594825298d7202b92fa28b81d502bd49a2b281c606194a6408801652081d206890e25d180ae549941e299947d071c1d2076948a2929022526801652094a635c81a25d18ac228581c650783a24be8102836832228182760778e824e5a0c2069907223d8f95077d02207481a204089e20c8a0da52680165d1a79632d970a4d79fa632241db408949a00594825298d720749746289892a069939636081862b081c9074d49a52790225d1801628a9482077941e0b594a6074935e1988bce859a11e0ce903629e890e248892a3bb8376524948e34a9489074d49e408801652081da4be8d6e28a81a25d1a2ae03f82760749396078947e8cb81862918b8622541e306880fe8ab94a643897464a080d20a581862b08c768d688f624382525bc9491074d02252781de50794a6005948228a8e0208c8e8607441df5279022005948235b8a2a07141db40880165208d6e28a81d70e8941e071c1c6068974652981a612f41d3a1b947d071c1a2243892224a9492523a09252241a72b2a5bd068d21214892fa52683a6a1e941d067c3060de9f49061c3fe40841833a3952e73f417785a925105ac93e49441533279e567c28cba7c0404301082e6291a0a62bb896205498da1068baa015861e1bd935d054c0420b980ef361864e1a08649010c2e6291896203b8b86054816a8d4804105ac2e62588a46054955a632935e010849a2e78be203f89122549b3a6a685026894153361841a236935d04ac12a07c820a711412b71f822270040ef0078a4625882e68298aee31480ee015a432106817634c8e2e04aa352129813703f863904ac01e3d19ab269d84ea68f40ef314801e36180ee0b98a462bb896204aa83205aa2cd04ac12a3148d862d080ee0b98a462bb896234c8e2e38a815204da68a283a17e1ef829a9669f11054c4d20078f466ac9a7692a84f66d6412b31480ee2bb84e605d8e2a04aa4aa2bb80ee31484e605d8e2a04a8e2e34c801e29189620b9955a0c08972054894e2528f4607981021f199fa64e9ab263b846a033876e3ac9b323c2a1e62d69b5105dcc520078d860b98a462bb8962268a832342816b9a28a9a38f94b63a4415303b8aee34c8e2e38a8f4604a814f6ac9b5a32b9b4104aca4625882e655681523618b429a28a0e2aea17e1ef814e83b40f301c804903bcaee0b9a10100bd50a1c79429005cf66007939639e92ae6f8801e380802e022941e03b801603ca4cd005c08a007801693040f365b80f103bdbe200b808a0078635031cdea390402f6f880c600b8e020078a4603b996e95ba0ea23b935e5a78e8603c9eaa0e695ba19b959903bc01e03b863503ccaca51f949e529948a33fa78d03bc01e036c3b293d40cb7ba9dca1449df500bdbe2031802e0e6823600b8a4235f8aca) (ReplayFast.packedGroup 6 0x98035048c4b600540cb1f18bfd028c02627f89f2028a0167d7803502cc0ca02c8a4204940b304880b200786ee136803e0c48e36349412702c801e1bb84da049868254b8e8e0f14127032896202c801e1bb84da54b8e8e0f186921a581264418f3e6c099fa16d99b1049c01e3a3952e0488b7a02c86ee136a5f6049813605a817613683c61a4a1d505ac95609e9cd504dc3c600f8135049d52e3a383c600f812604dc8ba0719be291d41270f1803e9e88f160cb82da0b9a475048c0b200786ee136952e3a385bd03bc4f245840cb02c801e1bb84da00f952e3a385be0f18b7a9d140b300786ee136803e04880b20ae80ca4218a520c7831235684aa11c85a21a09b8692c40cb02c812200786ee13684ce00f80ee54b8e8e03298860ba40cb00f8d5a168868233a9f1a18c976a03240ef00786ee136812202c812600f82ba54b8e8e3778d5a16886921a581362cf9f1a0b980ee2ec98da7ab8a862a8821104dc01e54b86ee1368e8e02c803e0488dde35685a209b82c201884aa1a081fa04984ce04d896a42884323814137136803e3778d5a168826e0b0806212a82ba2e69f1a0b9842e193412700f89fa54b8e8e3778d5a04940b30078e8e00980b2290812200786ee13684ce00f8dd21d7988637789fa35fa0727c68c1a08d952e06440b3048801e1bb84da133803e0c48e3602ca5f62d1a5ee1689f1a04d8b2e91b41370c485a215b868205a9eae0c48126168856e07e896200f81da0b9818204d84a9060c68206085ba26c80c9076c2b214f806212a81d78a896c505ac03e7dd8a4611b82b201884aa10b41270839b0102cc0260078e360c481221bb84da00f8aea05a93668f085a21a086921a59f1a15b8d86075841a1088bb204980b230882127ab41276dd8aea0ac8126906807e0f5887e7ab8c9e8a89bf65f941d700f80ee7dd82e68ef416b00786ee13884da0c48e363108dfa05a8b3e2ba812232081d607c8ce6265822222c8ab27ab8c9e076858679e41f32cf801e1bb8c4213884da0c48e363138dfa05a8c822ba812200f90a2168869207c8c2208f9ead07cc02637e8b3e41682126c041d72cf801e1bb8c4213884da0c48e3637e816a3208aea133803e21f889207590a216880b209b835a22e41d737e896233982222ae8193097868a08c416b2ba803e21085521a4834e0d28252800816a22c412300981222e78c1a2da852504be65a9d792b1048c1f20758ce60078b3e2da86ee13684ce00f86ce54b8e8e097829204b872e03c915e04890aa37282ba0b7a429048cd5625a8b3e1f39f2e356810628f81228c0412f00f801e1bb84e213681f22d181d6355952e3a3812e33d88562cf82760a181927cba616494419300f86ce42a8bf20a7804a5589566553951628681910a7c29e2a58b4e5428192541429f098839a2d396263f396290a1c01e54b86ce0a1412f2cf8b6a10e84722ff812e65d880242a831a0ae429354b8e8e08c825f7459e1a1619e0508cce8e54b82327a684ee77642333a3952e060858679e84f677541d707c8b462cf801e1bb84da00f90a208c8e8e0948cea075a66e6dd8b9a0ae810a8c041833a3952e06084f675942332cf8b6a0078bfe04b8a4a35d8e8e37541f300786ee136803e07c9f1a08c8252009801e1bb803e4d984da133870a3c8952e119825e382428751698f2448425f00f86ce1cc80f25164233009803e07c9f1a2da801e1bb84da133a5f67d382321b28a9e0d282528f0a72236e8dca09c82a6097a0161ec8bfd09cc01e22e425f0098a9e2aa82a680582e29ea9415094d52e3a385a108fe8328158a42089423300f81f27c6801e1bb84da1a2823108dc03e0f38b8a9c84233007803e54b8e8e168a3c29c88dca264946a088db0267e85866b542130838aba6d785ba67d420f67e85ba6d841fb7459e1a16e9e5907cc01e3a386ee6f881f207e88ba97d8a820b98dae9f3a66d07ee5f60079be22da803e97b8dca49488ba3c596f907cc0266f893662ea80ee0b988b907bca5237641e36a4906666141df7749dee32b9df1076d9f67459d622ae8cba21f9d59075db829db82b9071c3821a0a1ed068d3a613592fd061e582061890e24592cd061e5824b28936615415b7558e2e75640db314801502bd76201ca761023c54e38c408b5648ebd009c01e45f90ee01c99c5007c01e005d74602381a2005808a012802607b801602381a200995b602b80da5bf8392873938d036c0ae061808e005902206881e25d18fd6022a7ae4e5802656d833e5d08dea2b98762a1f871a8028c0e41c907e29483222788eea7cd9bea3bf82760da899a6e382fe0568a1a33d819a5c8981a37640af005808e06881e25d18fd6022804a00995b61d5a46201a83924e38a5202b93ee03f81029f0935e7db97225c3879a82183862f4903e2ca9e8670998ae1109da902bc016023a87e009d02282a8025022c016408808a5bd909e005808a5bd81a207b80165d0808a5bd80ae5bf808e408802682a95b61c681862b681e2)) (q (ReplayFast.packedGroup 6 0x1778dda0c4400301e80520138002258a28625a82862249fae007800a38089ea27c89d620c8b622ea8bda01b81e27d08f4a157813101ec01e0028e0201489628a18b8e25a89d6224831e0da828635881c612c976a6aa9b4e32e9b3d002c0b201489628a180da00289622aaa74a044400b27a89d60028052258a2862248832007833a06e831e01e810a0b0861506ec962014a286036801e275800a7f589ee37681ba7eb85da0c4400b00281ba01489628a1896a1579fae0da81c5002c1ba9c685da002896201489f29189f4201489620dfa28501ec9ea2758946995400b27b89d637681ba9c68962014a28600780da0c7982e00297b219896c9002c05206ea71a1769a7e258800a7f59915014c0520ce8001014c07a01481e31768aa62aa803e841405301e8052177803e06ecaaa044caa60ce86c5014c35601e81ba27a89d6044882e09681e26438b6290c805264a41e30cb800a66183660ff411301e83c60ff81e2044800a64c43ff2588a950f1c07a0cb801e00f8aaa2a9896211781120c7833a5af86c615783c6643836666143c7002991611f844e64998be63f432f00f92e9044c1e20028111096c07a0cb811209680790cbd932096c00a078411363d897a648407b8ce83c601989ea275a62a20881120cb825a01ea58a03b425b2aa8aa225b80de08e815600d40ef00780ed044c01e0f18112115810a04180ed044e33a01e801e0f1806606e896297e810a04181125d983fe52b975609696e263d445f66a99320d99b210f1c01e02c89d627a882e2dd896a258845e01ea33a96489620f183fe52b939e5d782820d898f5117ce463578bda04d43ff0ff99aa16b9af90ffc5b217299910f1c9625d991be0ff42c32aa8aa625a896e1b086c61cb857906ec2c201e82c200789f227581ba0c98b36042a5f90b0c2c20ce80b2036801e27c91aa0c4a04a06e43130c48e966ab800a64d42c325b82c2708837f00781bb2aa8aa62a889f22a180ee22e8946513837e06e83c50ffc3fe4f2407b01ea5b1110cd921109d6a3679d5d110cd9a3659d61105c41649443832ce8b2a11041db0e082be076444329082c9043c096043443701c976102bc01e02b94ad10cc8fa86e42b78c9a21e21b427b40590263ea900222d8a5a825408b39e8089086e5fa0c142033998749016c05a9a84147435814507dc30e0ad41eb27e827904cc132179821a4f4417315f877104ac12a70d9c6e07d9e0d04ec13a7fa81720809b7904ec1ea04e41d70758eb507fc072516417305c81fe7fa430b5409822101830905cc1fe05c442f15785f5109cd7e07b4423196841f5ea807253244174ac807248741d715f853e0754407608807254043fb2dc84810bec31a1ae422f2c382f9082de3e1f69e49031d50a54194f253f80c653d420308281f66da41eb08081e904edc0a08b81390fdc01e49443d724797e1098c26260440b30f590d602c43f324889264ac43bf01c83bd0fbc01e0fb89ae5fd43ef248890e5fb43eb587890e58543e757a942a14396210f8c29a00d43df0408a52250811d0f5c03e0f583db00797610f5c01e00f83da0f5807252b43db0db803e9d843d7007803e57241eb07f9c0a07a9c3d069d30652b8656532417b06983d624f81c2210906e8e98a061ed8daa321817a30a91ae0f143d732381a70078346069807260a83d6036952e3f59ed60628c250f5cc6a31c90da60041a70698c6a4368f5d069c01e54283da0d1801e036952e53f81a60f58c8e53d890e0f79f02289894653b43d724f81c20f5a0f10f7caca37a890e2c5a2ca3fc41a728182de0bd906e4c194ca53d8a2e1c58d7224381a50f6c01e03683cb0f295050f5cc8e227906e1ed82850d1c01e0d143cf2a5807260443470368e8d05ec17a0d1a6710f2c07260943c72c3a38a00d826e02088b10f0d6128b697f50efc39a58443b760980721b642c735d8d7a04d40170b18015051c146005400f003801504fc13e00542af0ab80150e3ca9200542c30b08015004c01200541970658015011c04600542b70ad80150e2d68a00543871ac8015058c16200542930a480150a1c286005437b4f780150dcd20e005423308c8015088c222005436b31080150d6cc3e005435713780150d3c3f2005418f06380150cec4ca005432f130801505fc17e005431f0f780150c5cc4e005430f31280150c1c4e600542c737b8e2a0b142fb0bda68904dc13600542f320e88710bbd676414418b06280150bac01a7a442c731282c50b3e79e00d42cb0978dd9067cbaa29f4027009819d04fc02604f42c70098ee50abc0260ab42c300998b50afc0268f5419700981950adc0262ab42b300995110a7c02655542930098bb90a1c0264d9427b009884509bc0260e1425f009a071094c0265bc423f009a21108dc0269484233009a60d088c02696642130098e1d083c02695341fb009a45907cc02680541db00982f1071c0262fb41930098df1060c0263474177009a0f905ac0267d341370099f25049c0262d44037) (ReplayFast.packedGroup 6 0x1e8e9a3fe8fda45295ea83aa76233fa69d01bc01e3a34023007806e008942901bc01e040a1ce395806e5ea961e30d81220f281720e5406f0078102873807257a81223a3400f0078a5295b8042008815600394fe0ae806e532400f007815603f86ba0b68a524fba56e0108e56008839a5ea811a35c819660083860038251065dcb60668385055c01e93741230078022065995601081561c58121055c01e0a0892223f83de600412335c80420658ae210e860a3958022048883e31c8e4e9118285048c01e065802204896160e69801048c01e35c80420658ae23958022048a7620f783fe055961e28981c9055ce5630c4123294a7c234d81ce4fb825200d884e00d81f208881220554197007860a008804253f950a0ae806f35c8ece0078922395a3de96789b60ff94d20f794f5008c01e010a8a60d0841e0718c360e58652008404f007950a01c9829008c01e0d0a8a60b78b0e29482360838fa681280220a0804e765404300783be5fd401b00780420069be24fe9b8629b982a600870e066806ea2981c601381a901bc01e29b819a4fe98023888309006c01e010806e5878196006830a01d8411006c01e01b801a0108df60d8835e0cb98120ad83fd065c01e5878076104830a0658d1611842870078c7a0a1432f2bb8d32026404300780ae00683620d7806e2b880720e68df60cb810201d89220ed961a2bba11a026813e33d8d32010830a95495e90edc01e87d84ba87c8ff61d8830a3e188d2585883e21c432f01d801e0ff8a26215a59e5c18ffa5868fda0c390ca33d8d3212b832e0c2401b007806e21580ae006845e01c839a58a842e0ff83b612f830a130e466342a07912fc01a9678ffa3f68d6a43181c603f805d10bc10201743b710b90b50c4c1020ff406f02b80f21b4806d03cc01e0ed406f007807601b805e03c839a040962a58983fe289831112eca1688544b720a83fd12cc10a0ff44af00780423a4813d12ac9028c144a3007807632388c1126c842124d7120ff448f3aa81c5121c01e1074267007841e19982650f8c01e0f894f50f2c01e0f24483007826511fcb8231542ff00782fd0ffc01e11f83fe169447f00797e110bc7c621587661e3842d0ffc01e0ff41c700781c5027c01e027447379d8596736446f00794f201c97f511ac01e96544670078411118ccb604d43bf0ef94f10bac01e54b40b302c82e9005c0b2005403f02c803d04fc0b204f42af02c82ad004c0b2004445f02c8af1017c0b2017421b02c8219115c0b2461443702c9d2110bc0b27af441702c9e1d103c0b21b144071018bca0ffd7e201c94ed0f8c07260043d7210a7090c1c0b20c143c754086764c1439710d94ad0e4c816918a436a0088ed0dfd9da1b5436f1f18951006c0b200643677428592780407700780750cdcf3e7f0432f8aa95e90c2c01e0c2431b08fa2050c4c50a3ed8b5d0bfc54251642c358d81250aed50a532871a50a42a73488d4604942932ba89a90a1d7aa58793f64e881ae1c48efa0bf428324883d509bc26e09342674c180724f3404f01393f601c808d096c2a60f8422b0078f45078c1e27eb403b08a8039091d61e2489611084d50219c930507fd50219694c9078cbf27e0419f123819d071d6c2516804e63c41130078e95023c40e532407b2709612583961a449961d01bc06e012407701d8e6e01b9509008c02225b8266992407753f806f044952e3d1807a34d976234c98120a28ada34b8d1601d961e60a8e5602c80da0d68136097834a31d806e0b7814661693a2023872e42b864d023c14634b825e34d976234c981233d97aa1c593f6194808e3ef898e4b58bda273408f3cc8f4e14b861a12b808d051ca520cd406f044982a02c807a54b80765878f4634d8c760d280da01b801a0d6976234c98123458cf64f382ba43d8fbe3f28f4e8108fa26f897aa35c82d2195a6ea1c58e52188985a0d8937a153821232c81468c49c1901ed52e3d18e56065811201d961e54b8f46395877e60481c602c8079005c01638f41c754b8f4639581c6292835a0c3825e37541c704493ce0a0920201b82b65f841bb02c9279044c07601c8dcd01dc39a01d952e3d18e566048d322bb8df6026d0d638f407754b8f4625c8392480806e0e693ce0268cf634d97620a2811260080765f892d6247a3263f28fa24359ef200640772c297620a287aa01d82e635f9572868831a3e040772b6897248a97aa01d83963bc84167cd8102263876223441130e6952e3d1809a34d97620a28cf660a920201b8ada20f88fe435801a0d8811226da33101dc36e0bf92520668075044c83e31c88fe401a12901dc1022508d0e2348076091409b0e683924f38f4654b8e56065407b0d8801901bc8f25fd40671a18e4d014cd6a2b08e6a8c7404f07f96c100fca5235f82e680c855e10b84a212280660268291002c01e10540030148aaa2a9807a7eb803e01396da014807a7eb803e2aa804e2a986c627b8962014807a00088167f59fae007800a38089d6))) (q (q (ReplayFast.packedGroup 6 0x210893e36a40337cd8f860138072015a8a6041835e01a846e00c89460bb83cd01ae2220d881062fc80762b888fe534883e1e891a61d88865015c00aa21809d008c0da03c401b007801a08d802201d8282417907e40083ae08383b20028ace82583fe0408a4e215a22a251826287d811e0fa401b0738076007833e0b587120068156417907e3bf84660e682720fd83760c2819a06b83622109b9624fa3a623988ea0ff83d69938a062cba8262ff83ca10b8bd276d401b05580764178c7641e8fb2407839a0f082720fda6620d8800f01d84660c28a520f783fe11a80aa07183720038019007c1aa121839a09140177e1801e00598762f8a2863488135005c01e00580827eba2527e18b8e8a18be2065813d005e2860208b8e908a5da0079f86176801602c82c62f681f5005c0167e1801e2e381922f68195005c31e8a19f8628f81c600788060208b8e908801606e819e33080765c483ee7929ea61139dc1007c0568a19f8628f80822e3a422007806a043813e04e809a2a681420c7830a071822a2f39eaa0909e51050e2867e18a3e02d9fae129821a636413b7e18b8e8a1810e04f8a3e01a8056007987635284a61068bb2089822a7ab410f38b8e26043412b04e824a002410f8a180822e3a4227e18a3e02c806b34c82c6376405700783228a1a0a60208b8e90880567e18a3e059806902cc196026406b8a1825a7e1801e7cf89fe0d58df60818142052401f01a801e02c8b8e8a19f86908a0a6042805502cc01e90d806a0438cf68808102042880a0718e2e01d83b602c8159043c01e90d835a0c38e3aa0b8a46040810a20281c6061830a01d83b6065844202cdea611d9efd007ce3aa0b801e0f987fa202a43602c823280682f609c40b328f830e0d681860c29fce03b810603781c604c81762f3a5ba0fb9e9d007e82e01a830e9088e3a0d6801e0438e2e3788d320a9807604a822602c412b01d8a3e258822e05b810607580b302c9d3e72f85c202b410f28fa3be115845e06883ae0f6401f90d806a2e380b68a19f86924a42228f87fa0d681b2043812a0078186089823280682f605b418734c82c904ac12a2c281866b9412b28f812a806821a38b80760ed9ea5086c62e976412b0d6825e002835604a822a0ed9e9e7a99e0e3898e2e328a5da7a8826a956410f00283560f9831e043a5ea11f812906cc33a0d59f868a1806a2e3a42292481060379876086a5da05d824e06c8271133c08207c8335132defe1f89eed11ac3fe11a891e0ef44c701d846512fc15608d44bb07983f50b0ca4e0ff41230489bdd060c18209782c1077c1de79284f67c0448f127848d11ec39a008424311e86b5081c242081800911fc25e11f823204c42cf0b7a7560b344630ea890e0d043f31ea83fd0edc3f20ef89360ed42bb024806a0ab40f303c82b9007c01e61043c700783c5101c01e10143970078395023c01e02342630078261084c01e08441ff00781fd0f0c01e0f0445f00794ad031c01e03141330078131108c01e10841d700781d50f3c01e0f343f300783f10fac01e0fa41a700781a504bc01e04b402f007802d089c01e08944530078451116c01e4e8442f00793f5107c01e4b5441300789c10f9c01e92f43cb00796c10efc01e5fd43b700792a50eac01e53d438700796150d8c01e600435f00793cd0d0c01e53f432f00794c90b6c01e4c142bb00795050adc01e542428700794290a0c01e587424700795e908dc01e58a422300795c9083c01e4ce41cf0078731072c01e60a41ab00797a9048deda1f79ee1046c34a09c40d3292855502dc9620009f8101eceba9224023007804222e9252587942a008a76200680b6395806e071807a0ff80d25868a4695b95ea2bb8a460068e560ffa59e3fe891a04683aa0c2411b8ab8d0a91940d30a2970501ec01e49488ba00880b607180fe50a8042006806e395a762293a30a57a824603483e601e9619034c0fe8ab89e2116407b0078e5650a961e2b3830a28a865a35ba3da8c68cde3fd8cf62f08f86a2da1be1d884325854023007807a03481c600888ba2939252040a6f650a807601782460d7811a58682aa9588222217411b00788ba4948102587a1f606a8ff60c29f361aea6665c240d3007807a494811a22e407b007961e49488ba01083fe048807a071a2ae034827642d80765c1412301d801e22e9526010961e0ff891a048925101ec01e50a961e22e830a072a0a603c8e7601e41cb00783fe010961e246925222e807604841ab007810229396fa57a8a1685ea1f5046ca4e0dc4023007942a5878ace008811a0c2412300790b687d8ffa3e38a160ff8e1a5c182768ab81c62f4a29a1fc40b7007942a587925222e80420068e5601b81aa091812200895ea0ffa1ce55c8bd2289a59e02d82763fe97063e3961a1fc876291941ab007942a01088ba49481960064023007925200888b9065c01e3a4411b00788ba4948102293843a5878e565be95ea36d8246474407b007830a58788ba01083fe) (ReplayFast.packedGroup 6 0x258df60c78b8e01d806e04080ba0718062030410337d806e22480960c7806a01d81c6030c54a03040df24d89160d840c30d581a214540bb37d806e01d831e02e81c60c2854a85640bb2ad8a8e07a8ddd025c0960c78b8e02080fe05a8df602e8ba203e8d4202fc06e6e040bb0c78df60ba81c62f480de05a806e0c781c6215857e6fc9e7602f80ba030813a71580063b18ed60749cda79c82aa7aa838207f40df37d8a8e17785da1579d4e818813201b80fa7aa40970c78b8e02080fe071816a37d83e602d82ea037814a040a88e29180fa0c2811202585d236181bd037c89237d831e04e83e603781c62f482ea01b817224a9efd081c4c606c40030008461080c0020df41ff00083c5023c00202341f70008211079c00207f41d700082fd031c00203141a700081a500bc00200b41d3000828d070c0021b54007000800506fc0020cb41bb0008a9506dc0020b641b3000828506bdc5e6fe82167c141a371082166ef41772428175067c00224d8341065c2c229180fd014c0020d08a9601482b5012c0020ea403f00f8049064cde20c8404b0128035062c06607b41870b880d61ae40eb9f080360a880ea0c8414304e814105ec0a6057417724b836105cc0020d0416f04fa1cd059c8aa0c140df0fe839101cc3f202680dd00ac07200a415b2108159058de0e16a8415057c13a00240e712c86b900ac02a039415b0fc88e5040c1e60404157079836d052c1e62d9400b0958009050c24e00240a70298009026c09a00240870218009015c056002413f0c4800904ec18a002413724f800904bc23a002411f06f8009045c1c200240d7035800903ac0ea002410f06d8009042c36610541072b18431040c7c604540ff1f1879903ec7c623b40ef20c83fd039c8220ff40df20983fd02cc93a0ff40ab1dd83fd029c9460ff409b25083fd021c1060ff40732f683fd01ac8160ff406320483fd015c0de0ff404b03983fd00fc0fa0ff403328f83fd00ac7ae0ff402329283fd006c4ca6fb400f0c3816212b400300c827200c802a0008386006800e35f8b0a00f82e614787ba290896255680a60a083f611ea4420ac400f0008032003822200880f200f8282006830a28a83ae08d820e41883f6291a56e071403f008800200c800e08890b60a08a1601d80f23f38235008c0da000803211e8281003c03209c800200c800e42d823600889de294830a00c80020a0802a0e180760fd847a24fa1fa31a80da03c8dea9c190f1008c01a00c80020a0802a0e183f611e96fa6ed93ee24f80620a5825209b400f83a8019000c39a072839a00680720b980320088002003a43a29a8a1a0ffa0da0fd400f000801a01c802235f839a0b9806a2c280760f6804a1b480f20588a6a28683fe1ea82fa55c400300680720088d7e0e682e601a807600c803e0f6804a1b480f20588c760008fca40783f6036800e0ef40030f68a6a0a28ada01d804a1b480f2261899a02185c6036841e8688002673403f0e68072008801a90e8a6a2b6805603c806e93e8a8241c8cf67cd898609d803d015c0320fd8022006807234d84262f0837a0e6a43a29a8a5201a80da34380560ef408701d83da16c804901cc03209c406b00a839a0d8405720383fd00ac02a00c83f500ac02a01c847a00a80720e6890e2b38c7a01d801a09c82e603680f201583fe917827a3fd80aa7cd81c695ba2aea098a4609d8c2e104a34d015c2e60408a4e88aa1ce0c98c2e0c282765c7402b015830a00a8019015c01a6f88055019cbf20ff40570a0807600682720b98a5295ba0da11681c607483fd00cdbe2006402b1319be20a0402701384bd008c4c60c2401f03f8009006c01e00c830a0068076013905e31d907a407802200983fe11aa5c1009c01a008846e2b88076007804e417907a40790763d48fda41c9f363e180320c28202071871631d80260b78a4e042802a3e98fde9a0800a0ed83ce09d85463338a1e89d899900ac46e2b8804e0c280722c380760e5842200aa0ca0d280f229a8df60a78c6e00283b605782f1009c30a35b807201d835e09982d21118a5685886221028bc200983961668049009c0ee0418389008c076007801a013905e41d8fda00c830a08081c601c80263e7835e2958cf66dd83ce3f88021009c076007801a013905e41d8fda00c830a08081c61c58d6e01c83fe1018a3282888763688266108800a33d82de0f6817a021839e009a20500cc01a01c8076007804e41790763d480320f2a6ea0f49cde120403301d801e006804e41790763d490727cd871631d8d7200c805601a846a11b83fe013807202680660f3a32647a8ad1019cd7201d912e350835e17e82d2153862a102849e2f08065026c46e0ff807201d839601286d203c827e1308a6901ac46e0ff80727e1806a919831e0f3827e0e5406b01d80f205c831e0f64057006801e0138d721c58076417907241e901e00c8c76015800a04ba341015c3fe013807201d817aa29835e03680f237a857206283e20c181c2)) (q (ReplayFast.packedGroup 6 0x6c01e0d281722488ac600181b601da7ba0069be2066907e12190020f4a0962cc81c600d8309008c01600780f237a807600181b605c803200e803e008a59e3fca0426f48e4a06c811600a402304f802100fc01e31d854621a808a40589ba8109a1d00ac71683d81bd001c006007807605c892228ba3de3fca042006c1723dc8019008c022026802a01c403b05c830a2488016455802500acb7e308802a12440370b780e5000c002011403300080c500ac00291b401f0008041006dbe206f400700c8171000c0da01b8076006800200d8076007800600a9c5632e9c4100ac21e000401f007817e063802a08f9f21007c0da01d801a000806e00780de00dc546792401f00a800215180da01d801a000885601b9e4a24c8936072835622a872e0569d1678f81aa06683d20ee4007000819e006801e00180762da803a00d810900ec54600040070d5800500dc57e036801a1059e0e79285b27918dc27e3401f0018356000801e151801a1059d0a00e9e39007c00602b83e60368076006800222988862dc81661519a961059e0e0139e49001c0da00680022da807600780ae0f980060c180361519a961059e0e792803e78e88a2220804f1ab917a78085fa42f9e2e1838dc23548cd6080403f006841600ec05a3c48f6e070400702b801a000833a001838e0d3831e437840e07185ea17682921529cb278e9e4625e81b9007c01a000857e00780360ce80060e3a62a437803a103403700680021519d09007c01a0008546058401b0c5801e00681c6000809e12e81560b084b289e401f007801a071800202784ba0b780da03c88f600d878a03da6be1ae80ae0c281e633f805100dc0da00084ba00780b203c807623d81da1c384ba05c801601381be2b28a268d7401f0009be212e401b036807610e801a02c81d601b801d006c43a000809e12e82de2c380da01d81d62f4806e6ab9e5203e8a52006402b12e8001007c452528401b8d480c9000c0da03c800201d81360298c8e114806e795804a05c8aca00984aa37a850601e400b06180e9000c00a04e80da0ba80020d1801e2df814e006802a05488a2220a0f200fa1fa04382720018a0627a87b60c1917a0aea41e0ab807e80c401f0028006017400b03682ea000836a002834600d8c8e1678c860f5805604581d600b8272007812100dc34600280da0ba802a00b8035002c13a00283060c5836a03682ea00083461a6805e054801a87e87b6907818202b801610d405f7e6859e123402b0d180da0ba8002006811683c401b114805e7c0400b04e831603682ea000833a0d1801a167800a12581d60329e562e9a1fa114401b001807601581d605c892a77b801a13a848a770400301d802a12684520d180027c0402b00a815a0fc811609c82c204f859e03b402b018802a02184b6001992e059402b018807607581c601980060368f9200a830a044a159019c13a01883067d5800211240632e78f91017c90624a8361015c20a794402b008802900fc7ba04788e500ddee678d8cae7b840330e881b1005cc760094007005806e01d80320019fae0208b8e00d803e12588920159ea67aa8cba786405702b81a607d80d285c403f001809e00d813a224800900dc006027801603c80822e387621e5803601d817201089220cea46e077403701d88f602681b605c80420128a2e914a526041400700d889200f8036215803202b8b8e02080167eb83560da800603f805609780bd015c07603c830a0448cfe7c1892a05c400701d80f20c0843a12c80560c2811233f81ae6fe9c5e0338ec20014057097818900fcb8e020819600c80167eb80b60d5803e35680fe07898829ce84b203b8ce204a89f684e81fa0cd403f00d836a2e380320059fae00f8d1a049806e051403f265803602a807600c80ae005830a53ea2ba044977e2f2803e11c805d00dc0327eb8b8e020879612c819689e80327eb8b8e020879600d804712c8066278819207b4017036801500fc0327eb801e12e8b8e02080327eb84b21e580fe038849600781960b782ce0ca89960a682be05d836a22484520b284a100cc0320118037081830900cc03e0b780368a182aa2e380821e580320ca404700da286549803f00da2862e380821e5803202d831e071827206d83e600f8486197808e10a81d675d403f1cb804500dc05641a80b60f9806200d83523cf40372e3808206580360b8833200fa0e603f4057027805601883e60208b8e02d8142029888e21e806a03f8aba0d281f209c80822e381960b89f31015c0560188092057906a2e3808206580a622380fe0289f31024c0620f980b6024888e21e811a2ae4093015815d01ac08202d888e21e812e8508091015c0620f9808202d80562baa14201a887a04b80932ae831a07c80d609c406b020806a07c8092050406b0f980b60188f3d015c0620f980822e380b603f80561334063025806202e806a05e40bb37d806201b807602580a62e3816a0c781522eb817a015843e01d81c61008309018c892) (ReplayFast.packedGroup 2 0x26007801a00b81b200a81722488ac6005800606d80760088df600381be0738d721d184c6004a35a012830a0028a1228980ae04f8c3201c8002071400f007801a00b802a05c89222b1801600181b601d802200381ba285a1f68d68ff635a9f360c29572466816d00ac1720e981b2))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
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
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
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
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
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
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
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
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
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
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  intro h16 h22 h23 h32 h56 h78 h81 h88 h92 h93 h112 h118 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u87 := (R u23 (m.sepC 22 (by decide)) 23)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29154 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z933 u81 81),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1873,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z1873,Z1873⟩,⟨Z2678,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z185,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z185,Z185⟩,⟨(R u23 Z1155 23),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2054,(zp false [5,18] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2962,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z360,(zp true [7,11,61] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R Z1357 u92 92),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3158,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z565,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1560,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z1560,Z1560⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3467,(zp false [39,54,63] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 8 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z991,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨bk109.1.1.2.1.1,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u118 Z2770 118),(R (zp false [5,23,63] [] 0 0 (by decide)) u88 88),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2082,(zp false [6,17] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2988,(zp false [17,29,39] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [7,14,19] [] 0 0 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1408 u92 92),(zp true [14,35,61] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3232,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z3232,Z3232⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,14,37] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112) u127 127),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.1.2.1.2.1,(zp false [39,63] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 62 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1008,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z1008,Z1008⟩,⟨(R u118 Z1975 118),(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R (R Z2834 u120 120) u127 127),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z285,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),Z285,Z285⟩,⟨Z1308,(zp true [14,19,35] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2177,(zp false [9,20] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z472,(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),Z472,Z472⟩,⟨(R u93 Z1493 93),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3303,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3303,Z3303⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1772,(zp true [25,41,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [3,6,39] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,41] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1126,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z2021,(zp false [3,24] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 (R Z2861 u54 54) 56),(zp false [9,29,30] [] 0 0 (by decide)),(R u56 (R Z2861 u54 54) 56),(R u56 (R Z2861 u54 54) 56)⟩⟩,⟨⟨Z335,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z335,Z335⟩,⟨Z1324,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u127 127),Z1324,Z1324⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3089,(zp false [18,39,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,35,37] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1516 93),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3373,(zp false [29,39,51] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1833,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨Z2628,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z960,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z960,Z960⟩,⟨Z1878,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1878,Z1878⟩,⟨bk49.2.2.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [14,19] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R u23 Z1159 23),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2058,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2058,Z2058⟩,⟨Z2970,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2970,Z2970⟩⟩,⟨⟨Z365,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),Z365,Z365⟩,⟨Z1362,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),Z1362,Z1362⟩,⟨Z2242,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2242,Z2242⟩,⟨(R Z3180 u54 54),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u23 Z1589 23),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u112 112),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u16 Z2453 16),(zp false [29,51] [40] 1 0 (by decide)),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z995,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1939,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1939,Z1939⟩,⟨(R u118 Z2780 118),(zp false [5,51,57] [] 0 0 (by decide)),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1276 u29 29),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [6,20] [46] 0 1 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2993,(zp false [17,39,51] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1415,(zp true [14,37,59] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.2.1.1.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3237,(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [11,14,59] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [51,63] [46] 0 1 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1025,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u22 22) u78 78),Z1025,Z1025⟩,⟨(R u118 Z1981 118),(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(zp false [9,17,29] [] 0 0 (by decide)),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [35,38] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1312,(zp true [14,19,59] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2200,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2200,Z2200⟩,⟨Z3063,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨Z485,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z485,Z485⟩,⟨(R u93 Z1498 93),(R (zp true [14,61,62] [] 0 0 (by decide)) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.1.2.2.1.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1779,(R (zp true [25,59,62] [] 0 0 (by decide)) u127 127),Z1779,Z1779⟩,⟨Z2575,(zp false [3,17,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z167,Z167⟩,⟨(R u118 Z1131 118),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2032,(zp false [3,30] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 (R Z2866 u54 54) 56),(zp false [9,30,54] [] 0 0 (by decide)),(R u56 (R Z2866 u54 54) 56),(R u56 (R Z2866 u54 54) 56)⟩⟩,⟨⟨Z348,(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),Z348,Z348⟩,⟨Z1338,(zp true [14,25,38] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨(R u43 Z2225 43),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3100 u92 92),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1538,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1538,Z1538⟩,⟨bk45.2.1.2.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3413,(zp false [29,51,63] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1841,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1841,Z1841⟩,⟨(R u56 Z2647 56),(zp false [3,29,39] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zb 41 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 9 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z982,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1884,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z1884,Z1884⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [5,17,29] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z193,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),Z193,Z193⟩,⟨(R u23 Z1164 23),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u56 Z2063 56),(zp false [5,33] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2978,(zp false [17,24,54] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z369,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z369,Z369⟩,⟨Z1383,(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(zp false [18,33] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3185,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1599 93),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.1.2.2.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 61 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z999,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1961,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1961,Z1961⟩,⟨(R (R u118 Z2784 118) u120 120),(zp false [6,18,29] [] 0 0 (by decide)),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨(R Z268 u22 22),(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1284,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1284,Z1284⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2997,(zp false [17,51,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,14,41] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1422,(zp true [14,38,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3267,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z685 16),(zp true [11,19,25] [] 0 0 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1731,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u118 Z1986 118),(zp false [3,9] [40] 1 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u56 Z2847 56),(zp false [9,20,29] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z309,(zp true [37,38] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1316,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z1316,Z1316⟩,⟨Z2204,(zp false [9,51] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z3073,(zp false [18,29,30] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z499,(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),Z499,Z499⟩,⟨(R u93 Z1505 93),(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3324,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,25,35] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1784,(R (zp true [26,31,38] [] 0 0 (by decide)) u32 32),Z1784,Z1784⟩,⟨bk113.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78),Z175,Z175⟩,⟨(R u118 Z1141 118),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2043,(zp false [3,51] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z352 u87 87),(zp true [7,11,25] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,(zp true [14,25,61] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3104 u92 92),(zp false [20,29,54] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1546 93),(zp true [19,41,59] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk45.2.1.2.1.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3434,(zp false [30,39,63] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z921,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z921,Z921⟩,⟨Z1853,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),Z1853,Z1853⟩,⟨Z2664,(zp false [3,33,39] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z986 u81 81),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1888,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u127 127),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u23 Z1172 23),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u56 Z2068 56),(zp false [5,57] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2984,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2984,Z2984⟩⟩,⟨⟨Z380,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z380,Z380⟩,⟨Z1401,(zp true [14,35,38] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk43.2.1.1.2.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3197,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk113.1.1.1.2.2.2,(zp false [33,63] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 62 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1003,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨(R Z1967 u54 54),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2795 56),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z273 u22 22),(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u93 Z1293 93),(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,(zp false [6,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z455,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z455,Z455⟩,⟨Z1429,(zp true [14,41,59] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u56 Z3275 56),(zp false [24,29,57] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,19,59] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1756,(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1067 u22 22) u29 29),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1991,(zp false [3,20] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2857 56),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z328,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z328,Z328⟩,⟨Z1320,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1320,Z1320⟩,⟨bk43.1.2.2.2.2.2,(zp false [9,63] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3077,(zp false [18,29,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1510 93),(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk109.1.2.1.1.2,(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3352,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z792 16),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z180,Z180⟩,⟨(R u23 Z1151 23),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2048,(zp false [5,6] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2942,(zp false [17,18,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z356,(zp true [7,11,38] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1353,(zp true [14,26,37] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.2.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,54,63] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1552 93),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3462,(zp false [33,51,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z926,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z926,Z926⟩,⟨Z1863,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1863,Z1863⟩,⟨Z2674,(zp false [3,51,63] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 10 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z934 u81 81),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1875,(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),Z1875,Z1875⟩,⟨(R Z2679 u120 120),(zp false [5,6,29] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z186,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z186,Z186⟩,⟨(R u23 Z1156 23),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u56 Z2055 56),(zp false [5,20] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2963,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1359 u92 92),(zp true [14,26,61] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3165,(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),Z3165,Z3165⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1563,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u22 22) u32 32),Z1563,Z1563⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,30] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3488,(zp false [39,57,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 59 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z992,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨bk109.1.1.2.2.1,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u118 Z2777 118),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2088,(zp false [6,18] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2989,(zp false [17,29,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1409 u92 92),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3234,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z3234,Z3234⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,14,38] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u127 127),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.2.1.1.1,(zp false [51,54] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [7,11] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z1009,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u32 32) u78 78),Z1009,Z1009⟩,⟨Z1976,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1976,Z1976⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(zp false [6,29,39] [] 0 0 (by decide)),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z286,(R (zp true [31,61] [32] 0 1 (by decide)) u32 32),Z286,Z286⟩,⟨Z1309,(zp true [14,19,37] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2178,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z475,(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),Z475,Z475⟩,⟨(R u93 Z1494 93),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R (R (R Z3311 u112 112) u120 120) u127 127),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R (R (R Z3311 u112 112) u120 120) u127 127),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1774,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z162,Z162⟩,⟨Z1127,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),Z1127,Z1127⟩,⟨Z2022,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z2022,Z2022⟩,⟨(R u56 (R Z2862 u54 54) 56),(zp false [9,29,54] [] 0 0 (by decide)),(R u56 (R Z2862 u54 54) 56),(R u56 (R Z2862 u54 54) 56)⟩⟩,⟨⟨Z341,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z341,Z341⟩,⟨Z1325,(zp true [14,25,26] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3090,(zp false [18,54,63] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1517 93),(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.2.2.1.1.1,(zp false [24,51] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3375,(zp false [29,39,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1837,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨(R u56 Z2635 56),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2635 56),(R u56 Z2635 56)⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 55 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z970,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z970,Z970⟩,⟨Z1879,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1879,Z1879⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z190,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),Z190,Z190⟩,⟨(R u23 Z1160 23),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2059 56),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2973,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z366,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z366,Z366⟩,⟨Z1365,(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),Z1365,Z1365⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3181,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z3181,Z3181⟩⟩,⟨⟨Z589,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨(R u23 Z1590 23),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u32 32),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨Z2456,(zp false [29,51] [46] 0 1 (by decide)),Z2456,Z2456⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 61 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z996,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1943,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨(R (R u118 Z2781 118) u120 120),(zp false [5,51,63] [] 0 0 (by decide)),(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨Z244,(zp true [25,41] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1278,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨(R (R Z2101 u112 112) u120 120),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2994,(zp false [17,39,57] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [7,14,35] [] 0 0 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1416,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1416,Z1416⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3264,(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z674 16),(zp true [11,14,61] [] 0 0 (by decide)),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1031,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1031,Z1031⟩,⟨Z1982,(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),Z1982,Z1982⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [9,17,63] [] 0 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),(zp true [35,41] [32] 0 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1313,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1313,Z1313⟩,⟨Z2201,(zp false [9,29] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z3065,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨Z488,(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),Z488,Z488⟩,⟨(R u93 Z1499 93),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk109.2.1.1.2.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R (R Z3316 u112 112) u120 120),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1780,(R (zp true [25,61,62] [] 0 0 (by decide)) u127 127),Z1780,Z1780⟩,⟨bk49.2.1.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z172,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z172,Z172⟩,⟨Z1138,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z2034,(zp false [3,39] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2893,(zp false [9,39,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1340,(zp true [14,25,41] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3101 u92 92),(zp false [20,24,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.2.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3415,(zp false [29,54,63] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z907,(R (zp true [11,31,61] [] 0 0 (by decide)) u32 32),Z907,Z907⟩,⟨Z1847,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z1847,Z1847⟩,⟨Z2648,(zp false [3,29,51] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z983 u81 81) u87 87),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1885,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),Z1885,Z1885⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [5,17,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u23 Z1166 23),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2065 56),(zp false [5,51] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2979,(zp false [17,24,57] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1385,(R (zp true [14,31,61] [] 0 0 (by decide)) u32 32),Z1385,Z1385⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,39] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u118 Z3186 118),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1601 93),(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),(zp false [29,63] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 61 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1000,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨(R Z1964 u54 54),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R (R u118 Z2786 118) u120 120),(zp false [6,18,54] [] 0 0 (by decide)),(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(zp true [26,37] [32] 0 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1286 93),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2998,(zp false [17,54,63] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1423,(zp true [14,38,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.1.2.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u56 Z3269 56),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z688,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),Z688,Z688⟩,⟨Z1742,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u22 22) u78 78) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1987,(zp false [3,17] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨(R u56 Z2848 56),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u23 Z310 23),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1317,(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),Z1317,Z1317⟩,⟨Z2205,(zp false [9,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z3074,(zp false [18,29,39] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z500,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),Z500,Z500⟩,⟨(R u93 Z1506 93),(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3337,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z176,Z176⟩,⟨(R Z1142 u88 88),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2044,(zp false [3,54] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z353,(zp true [7,11,26] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1350,(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127),Z1350,Z1350⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,51] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3105,(zp false [20,29,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u112 112) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1547 93),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk45.2.2.1.2.1,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3439,(zp false [30,54,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z922,(zp true [11,37,41] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1856,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1856,Z1856⟩,⟨Z2668,(zp false [3,39,54] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 44 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 59 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z988 u81 81) u87 87),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1889,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u127 127),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u23 Z1173 23),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2069 56),(zp false [5,63] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2985,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2985,Z2985⟩⟩,⟨⟨Z383,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z383,Z383⟩,⟨Z1403,(zp true [14,35,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u118 Z3199 118),(R (zp false [23,30,63] [] 0 0 (by decide)) u88 88),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1655,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Z1655,Z1655⟩,⟨bk113.1.1.1.1.2.2,(zp false [39,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 62 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1004,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨(R Z1969 u54 54),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z276,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),Z276,Z276⟩,⟨(R u93 Z1299 93),(zp true [14,19,25] [] 0 0 (by decide)),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2169,(zp false [6,54] [46] 0 1 (by decide)),Z2169,Z2169⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z459,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),Z459,Z459⟩,⟨Z1433,(zp true [14,41,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.1,(zp false [20,63] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3276,(zp false [24,51,63] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨Z750,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z750,Z750⟩,⟨Z1768,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,35] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u93 Z1076 93),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2017,(zp false [3,20] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2858 56),(zp false [9,24,63] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z330,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z330,Z330⟩,⟨Z1321,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1321,Z1321⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,18] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3078,(zp false [18,30,51] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1513 93),(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk109.2.1.2.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3353,(zp false [29,30,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z795 16),(zp true [11,26,59] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨Z181,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z181,Z181⟩,⟨(R u23 Z1152 23),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,(zp false [5,9] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2946,(zp false [17,18,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z357,(zp true [7,11,41] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R Z1354 u92 92),(zp true [14,26,38] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [20,57,63] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1554 93),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3463,(zp false [33,54,63] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z927,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z927,Z927⟩,⟨Z1866,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z1866,Z1866⟩,⟨(R Z2675 u120 120),(zp false [3,54,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 48 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z936,Z936⟩,⟨Z1876,(R (zp true [31,38,61] [] 0 0 (by decide)) u32 32),Z1876,Z1876⟩,⟨(R Z2680 u120 120),(zp false [5,6,39] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z187,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨(R u23 Z1157 23),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2056,(zp false [5,20] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2965,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z363,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z363,Z363⟩,⟨Z1360,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3177,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1571 u78 78),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u22 22) u32 32),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,33] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3489,(zp false [51,54,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 59 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z993,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z993,Z993⟩,⟨bk109.1.1.2.1.2,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u118 Z2778 118),(zp false [5,29,39] [] 0 0 (by decide)),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u32 32),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u56 Z1220 56),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [6,18] [46] 0 1 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2991,(zp false [17,29,54] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R Z402 u88 88),(zp true [7,14,25] [] 0 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3235,(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [11,14,41] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.2.2.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z88,Z88⟩,⟨Z1018,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z1018,Z1018⟩,⟨(R u118 Z1979 118),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u127 127),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [6,29,54] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z289,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u127 127),Z289,Z289⟩,⟨Z1310,(zp true [14,19,38] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2179,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2179,Z2179⟩,⟨(R Z3047 u127 127),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z478,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z478,Z478⟩,⟨(R u93 Z1495 93),(zp true [14,59,61] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R Z3313 u112 112) u127 127),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R (R Z3313 u112 112) u127 127),(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1775,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [11,59] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R u118 Z1128 118),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2025,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2025,Z2025⟩,⟨(R u56 (R Z2864 u54 54) 56),(zp false [9,29,57] [] 0 0 (by decide)),(R u56 (R Z2864 u54 54) 56),(R u56 (R Z2864 u54 54) 56)⟩⟩,⟨⟨Z344,(R (R (zp true [47,62] [32] 0 1 (by decide)) u112 112) u127 127),Z344,Z344⟩,⟨Z1326,(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),Z1326,Z1326⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3092,(zp false [18,57,63] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z512,(zp true [7,37,38] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u93 Z1518 93),(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3376,(zp false [29,39,63] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1838,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1838,Z1838⟩,⟨(R u56 Z2645 56),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 55 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z971,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1880,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1880,Z1880⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [5,9,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z191,(zp true [14,25] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R u23 Z1161 23),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2060,(zp false [5,29] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2975,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1381,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1381,Z1381⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3182 u54 54),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z593,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z593,Z593⟩,⟨Z1591,(R (R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u32 32) u127 127),Z1591,Z1591⟩,⟨bk49.1.1.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 61 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z997,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z997,Z997⟩,⟨Z1950,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1950,Z1950⟩,⟨(R (R u118 Z2782 118) u120 120),(zp false [5,54,63] [] 0 0 (by decide)),(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨Z247,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z247,Z247⟩,⟨(R Z1279 u29 29),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2102,(zp false [6,24] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2995,(zp false [17,39,63] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1417,(zp true [14,38,41] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk45.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3265,(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [54,63] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u118 Z1983 118),(zp false [3,5] [46] 0 1 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u56 Z2845 56),(zp false [9,18,29] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z300,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z300,Z300⟩,⟨Z1314,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1314,Z1314⟩,⟨Z2202,(zp false [9,30] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z3067,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z489,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z489,Z489⟩,⟨(R u93 Z1503 93),(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3321,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [11,21,62] [] 0 0 (by decide)) u22 22) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1781,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1781,Z1781⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z173,Z173⟩,⟨(R u118 Z1139 118),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2035,(zp false [3,39] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨bk49.2.2.2.1.1,(zp false [9,51,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z350 u87 87),(zp true [7,11,14] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1341,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1341,Z1341⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3102 u92 92),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3417,(zp false [30,33,63] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R Z908 u22 22),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u127 127),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1849,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1849,Z1849⟩,⟨Z2662,(zp false [3,30,39] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 42 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 57 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z984 u81 81) u87 87),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1886,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112) u127 127),Z1886,Z1886⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u23 Z1167 23),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2066 56),(zp false [5,54] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2982,(zp false [17,24,63] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1386,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u127 127),Z1386,Z1386⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u118 Z3189 118),(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [11,14,19] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1604,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),Z1604,Z1604⟩,⟨bk113.1.1.1.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1001,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1965,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨Z2787,(zp false [6,20,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z271 u22 22),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u93 Z1287 93),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,57,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1427,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1427,Z1427⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3270,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3270,Z3270⟩⟩,⟨⟨Z696,(zp true [11,19,41] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1754,(R (zp true [25,31,61] [] 0 0 (by decide)) u32 32),Z1754,Z1754⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u118 Z1988 118),(zp false [3,18] [40] 1 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u56 Z2849 56),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u23 Z314 23),(zp true [37,61] [32] 0 1 (by decide)),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1318,(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),Z1318,Z1318⟩,⟨Z2206,(zp false [9,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3075,(zp false [18,29,51] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z501,(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),Z501,Z501⟩,⟨(R u93 Z1507 93),(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3339,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z788 16),(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z178,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z178,Z178⟩,⟨(R u23 Z1149 23),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2046,(zp false [3,63] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z354,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),Z354,Z354⟩,⟨Z1351,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1351,Z1351⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,30,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1549 93),(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3452,(zp false [30,57,63] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z923,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z923,Z923⟩,⟨Z1858,(R (zp true [31,35,61] [] 0 0 (by decide)) u32 32),Z1858,Z1858⟩,⟨Z2669,(zp false [3,39,57] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 44 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 59 1 (by decide)),Z35,Z35⟩,⟨Z989,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1890,(zp true [35,37,38] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u118 Z2768 118),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u23 Z1174 23),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2076,(zp false [5,63] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2986,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z386,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z386,Z386⟩,⟨Z1404,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1404,Z1404⟩,⟨bk43.2.2.1.1.1,(zp false [18,63] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u118 Z3202 118),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z618,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z618,Z618⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1006,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z1006,Z1006⟩,⟨Z1970,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1970,Z1970⟩,⟨(R u56 (R u23 Z2797 23) 56),(zp false [6,24,54] [] 0 0 (by decide)),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z277,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),Z277,Z277⟩,⟨(R Z1304 u81 81),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2175,(zp false [9,17] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z463,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z463,Z463⟩,⟨(R Z1434 u32 32),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u56 Z3278 56),(zp false [24,54,63] [] 0 0 (by decide)),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z764,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z764,Z764⟩,⟨Z1770,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z157,(zp true [11,37] [32] 0 1 (by decide)),Z157,Z157⟩,⟨(R u93 Z1077 93),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2018,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z2018,Z2018⟩,⟨(R u56 Z2859 56),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z331,(zp true [41,59] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1322,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1322,Z1322⟩,⟨bk43.2.1.1.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3080,(zp false [18,30,63] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1514 93),(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2328 109),(zp false [24,29] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(zp false [29,30,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z182,Z182⟩,⟨(R u23 Z1153 23),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2051,(zp false [5,17] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2958,(zp false [17,18,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1355 u92 92),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,63] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1556,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u22 22) u32 32),Z1556,Z1556⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3464,(zp false [39,51,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R Z931 u81 81),(zp true [11,41,59] [] 0 0 (by decide)),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1867,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u127 127),Z1867,Z1867⟩,⟨(R Z2676 u120 120),(zp false [3,57,63] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩,(zb 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u23 Z941 23),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1877,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u127 127),Z1877,Z1877⟩,⟨Z2681,(zp false [5,9,17] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z188,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),Z188,Z188⟩,⟨(R u23 Z1158 23),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u56 Z2057 56),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2968,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1361,(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),Z1361,Z1361⟩,⟨(R u107 Z2241 107),(zp false [18,24] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3179 u54 54),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z579,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨Z1572,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u22 22) u32 32),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,39] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3491,(zp false [54,57,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z994,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z994,Z994⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u118 Z2779 118),(zp false [5,39,63] [] 0 0 (by decide)),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1254,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1254,Z1254⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [6,20] [40] 1 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2992,(zp false [17,29,57] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [7,14,26] [] 0 0 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1411 u92 92),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3236,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3236,Z3236⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.1.1.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,14] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1019,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1019,Z1019⟩,⟨Z1980,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u127 127),Z1980,Z1980⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(zp false [6,29,63] [] 0 0 (by decide)),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z292,(zp true [35,37] [32] 0 1 (by decide)),Z292,Z292⟩,⟨Z1311,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1311,Z1311⟩,⟨Z2180,(zp false [9,24] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z3052,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z480,(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),Z480,Z480⟩,⟨(R u93 Z1497 93),(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.2.1.1.1.1,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z776,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z776,Z776⟩,⟨Z1778,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u112 112) u127 127),Z1778,Z1778⟩,⟨bk113.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [11,61] [32] 0 1 (by decide)),Z166,Z166⟩,⟨(R u118 Z1130 118),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2026,(zp false [3,29] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2865 56),(zp false [9,29,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1327,(zp true [14,25,35] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3099,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3099,Z3099⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1519,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u127 127),Z1519,Z1519⟩,⟨bk45.2.1.2.2.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3378,(zp false [29,51,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R Z905 u22 22),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1840,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1840,Z1840⟩,⟨(R u56 Z2646 56),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(zb 41 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 55 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z972,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z972,Z972⟩,⟨Z1882,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u127 127),Z1882,Z1882⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [5,9,63] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z192,(zp true [14,26] [32] 0 1 (by decide)),Z192,Z192⟩,⟨(R u23 Z1163 23),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2061 56),(zp false [5,29] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2976,(zp false [17,24,29] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1382,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1382,Z1382⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,29] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3184 u54 54),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z606,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z606,Z606⟩,⟨(R u23 Z1592 23),(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨bk49.1.1.2.1.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 7 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z998,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1956,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [5,57,63] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z262,(zp true [25,61] [32] 0 1 (by decide)),Z262,Z262⟩,⟨(R u93 Z1281 93),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2996,(zp false [17,51,57] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [7,14,38] [] 0 0 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1421,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1421,Z1421⟩,⟨bk45.2.1.1.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u56 Z3266 56),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [57,63] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u118 Z1985 118),(zp false [3,6] [46] 0 1 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u56 Z2846 56),(zp false [9,18,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u23 Z308 23),(zp true [35,61] [32] 0 1 (by decide)),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1315,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1315,Z1315⟩,⟨Z2203,(zp false [9,39] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z3070,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩,⟨⟨Z495,(zp true [7,26,59] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R u93 Z1504 93),(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3322,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1782,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (zp true [13,21] [32] 0 0 (by decide)) u22 22) u78 78),Z174,Z174⟩,⟨(R u118 Z1140 118),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2038,(zp false [3,51] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1342,(zp true [14,25,59] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,30] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3103 u92 92),(zp false [20,29,30] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1545 u22 22) u32 32),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3432,(zp false [30,39,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z920,(zp true [11,35,41] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1850,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1850,Z1850⟩,⟨Z2663,(zp false [3,30,63] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 57 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z985 u81 81) u87 87),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1887,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u23 Z1170 23),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2067,(zp false [5,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨Z2983,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z372,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z372,Z372⟩,⟨Z1397,(zp true [14,35,37] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,54] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u118 Z3195 118),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1610 93),(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 6 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1002,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1002,Z1002⟩,⟨(R Z1966 u54 54),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R Z272 u22 22),(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u93 Z1292 93),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,61] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1428,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1428,Z1428⟩,⟨bk45.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u56 Z3272 56),(zp false [24,29,54] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z724,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z724,Z724⟩,⟨Z1755,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u127 127),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1042,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),Z1042,Z1042⟩,⟨(R u118 Z1989 118),(zp false [3,18] [46] 0 1 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u56 Z2850 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u23 Z320 23),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1319,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1319,Z1319⟩,⟨bk43.1.2.2.2.2.1,(zp false [9,63] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3076,(zp false [18,29,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z505,(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),Z505,Z505⟩,⟨(R u93 Z1509 93),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3351,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z790 16),(zp true [11,26,41] [] 0 0 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z179,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),Z179,Z179⟩,⟨(R u23 Z1150 23),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2047,(zp false [3,63] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,11,37] [] 0 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1352,(zp true [14,26,35] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,39,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,61,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1550 93),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3460,(zp false [33,39,63] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z924,(zp true [11,38,41] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1862,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),Z1862,Z1862⟩,⟨Z2670,(zp false [3,39,63] [] 0 0 (by decide)),Z2670,Z2670⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 59 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z990,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z990,Z990⟩,⟨bk45.1.1.2.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u118 Z2769 118),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,61] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u23 Z1207 23),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2079,(zp false [6,9] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2987,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z392,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z392,Z392⟩,⟨(R Z1407 u92 92),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,63] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3207,(R (zp false [23,33,63] [] 0 0 (by decide)) u88 88),Z3207,Z3207⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,14,35] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk113.1.1.2.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1007,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1007,Z1007⟩,⟨(R u118 Z1972 118),(R (R (zp true [41,47,62] [] 0 0 (by decide)) u112 112) u127 127),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u23 Z2807 23),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z283,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),Z283,Z283⟩,⟨Z1307,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1307,Z1307⟩,⟨Z2176,(zp false [9,18] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z471,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z471,Z471⟩,⟨(R Z1435 u32 32),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2312 45),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3281 56),(zp false [24,57,63] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1771,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [3,6,29] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [11,38] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R (R Z1091 u81 81) u87 87),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2020,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2020,Z2020⟩,⟨(R u56 Z2860 56),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z333,(zp true [41,61] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1323,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1323,Z1323⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3083,(zp false [18,39,51] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z509,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u127 127),Z509,Z509⟩,⟨(R u93 Z1515 93),(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2329,(zp false [24,33] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3372,(zp false [29,33,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2626,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),Z2626,Z2626⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z184,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z184,Z184⟩,⟨(R u23 Z1154 23),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u112 112),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u56 Z2052 56),(zp false [5,18] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2959,(zp false [17,20,63] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z359,(zp true [7,11,59] [] 0 0 (by decide)),Z359,Z359⟩,⟨(R Z1356 u92 92),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨Z1558,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),Z1558,Z1558⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3465,(zp false [39,51,63] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R Z932 u81 81),(zp true [11,41,61] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1869,(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),Z1869,Z1869⟩,⟨(R Z2677 u120 120),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zb 47 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
