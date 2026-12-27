import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s35818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 846774598292095024) (lf 57349)) (node (lf 22542605918217) (lf 900812289282998300) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 13690830900) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 8559919828922833928200) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1122437) (lf 3408225) (lf 134153170223166) (lf 1122437)) (node (lf 8707709976289488486540) (lf 1144026463994478620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948559) (lf 139651667968076) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007368016167084) (lf 6051198665889813790732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14027202703) (lf 131954482479132) (lf 14027202703) (lf 14027202703)) (node (lf 1387172460461588500) (lf 9371783745845017919518) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901717) (lf 9298167925027583557696) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 7674584206371291693076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627475) (lf 17046683715) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 7527172394363048755240) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1062965520469164052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 6494001601647080685604) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3178801) (lf 8560172052492199690288) (lf 1597587)) (node (lf 128104447402121) (lf 105557411659804) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 1135012667535654964) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 6125057697579801018376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3178861) (lf 129757942218856) (lf 13624254603)) (node (lf 16040583339) (lf 1135039055815114780) (lf 16040583339) (lf 16040583339)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 7010510422517748121612) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936845490254872712) (lf 864783498371137576) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 7010609527555859234970) (lf 9298077834343338311710) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 9298276015816687157320) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 104463537258516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014166282395) (lf 1144021520621748288) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670170696942895236) (lf 9150593959243499175976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 14161313828) (lf 1876131) (lf 1876131)) (node (lf 1139548160517701820) (lf 97867541135396) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 9002866889763781591090) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 16107044892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 1144052852273938484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 93467615510536) (lf 7449960491) (lf 7449960491))) (node (node (lf 11610988683) (lf 3408249) (lf 11610988683) (lf 11610988683)) (node (lf 167133284139057) (lf 11544018974) (lf 167133284139057) (lf 167133284139057)) (node (lf 8117540287063797563540) (lf 9150539925943575281722) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1071960074803331084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645083369476) (lf 131954482479156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356244511) (lf 11544100904) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 9150593980134220103758) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 11141382182) (lf 2039929) (lf 2039929))) (node (node (lf 15101075617) (lf 1008919579315667022) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 14228488276) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 116011631607876) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 134151425392676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1071984267280367720) (lf 13355835527)) (node (lf 103915460059277) (lf 1116998268757737500) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 131954281152576) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 7674701293364533772296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 12953460905) (lf 1144001175226843166) (lf 12953460905) (lf 12953460905)) (node (lf 1777863) (lf 8855355995265201438784) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587536) (lf 7674584203072756809742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237129) (lf 14228414548) (lf 1237129) (lf 1237129)) (node (lf 175926223028272) (lf 136350717116456) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980386013) (lf 9372081032898448162936) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 134153036365940) (lf 8389615723) (lf 8389615723))) (node (node (lf 125905692565637) (lf 756691601501437980) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262138234951729288) (lf 1144024268058640456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 1062963868517163088) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 134151559610406) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 855787295105073200) (lf 1106053)) (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 16107044916) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751456828358694338600) (lf 6124958618387998687240) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1384585) (lf 3514795) (lf 129755526299716) (lf 1384585)) (node (lf 11879669903) (lf 1117005965339246620) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353741) (lf 136353267253326) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 792721504743063564) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879587981) (lf 107212987334686) (lf 11879587981) (lf 11879587981)) (node (lf 16644571304) (lf 7822284265248361283614) (lf 16644571304) (lf 16644571304)) (node (lf 15101272277) (lf 9372062987713613070400) (lf 15101272277) (lf 15101272277)) (node (lf 66528306044981) (lf 846773496901402644) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10478164980977407000588) (lf 1008913531397734458) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 116011228725310) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050675347548) (lf 91270471270436) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 8781587024572645507120) (lf 1409359877)) (node (lf 11342749833) (lf 123151745187868) (lf 11342749833) (lf 11342749833)) (node (lf 8707854109071898132676) (lf 1117004865827602484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 7231862342004387381256) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3342701) (lf 134156257230956) (lf 11476885643)) (node (lf 16040386703) (lf 1144052852273938460) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 139654620758136) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194319) (lf 846773496364531724) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 1409187) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 9298086841542593069086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 9150512914241415659596) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980628) (lf 129752305074196) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140627843104910) (lf 1008916280780783688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6912860231) (lf 9372062974519473537064) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 14161362986) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529118) (lf 12617809956) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 127555295051826) (lf 11074183301)) (node (lf 15772000427) (lf 864793387331960860) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967695) (lf 113262180548666) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 7674638242969750470664) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3506553) (lf 13758472325) (lf 13758472325)) (node (lf 12953460909) (lf 1116987276192055326) (lf 12953460909) (lf 12953460909)) (node (lf 729159) (lf 9298167921729048674362) (lf 729159) (lf 729159)) (node (lf 13577312605488510992464) (lf 114358605185036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 12483584058) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 1008898681950601256) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 9150593983432754987092) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264484952) (lf 103365905481776) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 128107132035271) (lf 16912842876) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 127558315638888) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 93469628776486) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3375445) (lf 15973449838) (lf 1122313)) (node (lf 97318390243469) (lf 927851479636181020) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 112163608428616) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 114358336749576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1695887) (lf 1597475) (lf 1695887) (lf 1695887)) (node (lf 11289920812058490978322) (lf 112160789856286) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023635) (lf 7822347334334842257472) (lf 2023635) (lf 2023635)) (node (lf 1085498367650955440) (lf 846773496498749454) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1777813) (lf 15033172035) (lf 1777813) (lf 1777813)) (node (lf 175926223028272) (lf 7379535391378320605224) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135030266232471756) (lf 1004399483054063624) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8523833403) (lf 13154648132) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026913085091496068) (lf 864777994168942620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 1080980470345105492) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 15571083368) (lf 16577798375) (lf 16577798375)) (node (lf 3326223) (lf 96768432144426) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 12617908272) (lf 1597573)) (node (lf 57727649128457) (lf 1144006672784883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 1116994970222805044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3228003) (lf 8781695128555888640080) (lf 1138699)) (node (lf 16040468647) (lf 1117009263874179100) (lf 16040468647) (lf 16040468647)) (node (lf 15101206729) (lf 131955623329876) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897103) (lf 7231862344203410636812) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027071625) (lf 900827138461597726) (lf 14027071625) (lf 14027071625)) (node (lf 11585104751532957843482) (lf 9298023791147809767454) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272265) (lf 7822347338732888768584) (lf 15101272265) (lf 15101272265)) (node (lf 112434528969722038816768052) (lf 7010564470111323176980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1279072873654419468) (lf 918841539252813888) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 112713432342661) (lf 7822347321140702724136) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1310803) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 7010555471708161441828) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 127555160834096) (lf 2483134469)) (node (lf 15637815465) (lf 139646432870428) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 1117009263874179124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 6272640657369000624136) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42333143932939) (lf 3375473) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071953479747289230) (lf 7084306415907579953182) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726246480931749908) (lf 7822284280641524072506) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762366017742) (lf 8560081960708442816524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 139649520787582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 9371900839435329765406) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810587) (lf 9150666036628746534988) (lf 1810587) (lf 1810587)) (node (lf 8121147495) (lf 792723705108496420) (lf 8121147495) (lf 8121147495))) (node (node (lf 12953329823) (lf 1144024269602144328) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 112161729380404) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 14966718512) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 104464611000356) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1044939579771912254) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 1135009369000722460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 136351925076026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 8707664918298619166728) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686377) (lf 900806791724957726) (lf 16174686377) (lf 16174686377)) (node (lf 974931) (lf 7527172407557188288576) (lf 974931) (lf 974931)) (node (lf 132507192107241) (lf 130851279847436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302679) (lf 12885450816) (lf 1302679) (lf 1302679)) (node (lf 17114341567) (lf 102265856147496) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 9298239993616737894484) (lf 6241820749) (lf 6241820749)) (node (lf 16712130793) (lf 103366039699506) (lf 16712130793) (lf 16712130793))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 954865387127341114) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 1827004) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 855787294433984550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 107764890763326) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 1135017065582231580) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 136352864600136) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091597) (lf 129751499767816) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722761) (lf 1597468) (lf 9597722761) (lf 9597722761)) (node (lf 133053390676130) (lf 131951999451166) (lf 133053390676130) (lf 133053390676130)) (node (lf 1826967) (lf 9298086860234290741312) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 8781532962685419290638) (lf 16846332147) (lf 16846332147))) (node (node (lf 972865490509791368) (lf 16107044931) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559217) (lf 9150422822457658785832) (lf 12953559217) (lf 12953559217)) (node (lf 778271) (lf 1044957718224109576) (lf 778271) (lf 778271)) (node (lf 16980598971) (lf 1062977066146562152) (lf 16980598971) (lf 16980598971))) (node (node (lf 10847144904496058220550) (lf 954849988058529820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 1117015864433901664) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 16376291444) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8560172049193664806954) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 8781505959779352690736) (lf 1597575)) (node (lf 11879653543) (lf 112161729380380) (lf 11879653543) (lf 11879653543)) (node (lf 130305886871693) (lf 954868679756480564) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 103364831543304) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 3211625) (lf 130855843250256) (lf 2885804043)) (node (lf 12819194023) (lf 1117015860944044060) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 131956428636256) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 8781388846397831544844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936836692953890952) (lf 1080971123556745246) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 105016045559963) (lf 9150485867354883948574) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 8855392028460266979400) (lf 1777865) (lf 1777865)) (node (lf 139104933028069) (lf 12617678868) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399822) (lf 1080969474624847936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 8855392010868080934952) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 950356289404665892) (lf 1892581) (lf 1892581)) (node (lf 139104127525053) (lf 8781442902787499622436) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 134152230699056) (lf 4630814725)) (node (lf 1400875) (lf 13690830876) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 1117024657037197364) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052578913616040) (lf 91268592222216) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1207006482449645572) (lf 3506545) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 62126769446953) (lf 8855193846986918133790) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 9298077849736501100602) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946225) (lf 97865930522636) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 29139004465157) (lf 107214866432052) (lf 29139004465157) (lf 29139004465157)) (node (lf 1135012671898730668) (lf 9298239963929923944478) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1728715) (lf 9150539936938691559502) (lf 1728715) (lf 1728715)) (node (lf 16712130791) (lf 1044925284241702948) (lf 16712130791) (lf 16712130791))) (node (node (lf 123708011454623) (lf 1080976073842098252) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 139649520484404) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 14966734898) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678942) (lf 8781587017975575740452) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 13154877508) (lf 11208302727)) (node (lf 130304007577771) (lf 927847081589604380) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 112163071557696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 936852085713534984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 3506557) (lf 10671480971) (lf 10671480971)) (node (lf 11879686313) (lf 1008893184392462366) (lf 11879686313) (lf 11879686313)) (node (lf 581655) (lf 9150485886046581620800) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 1071944681774759950) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805764245) (lf 13422362691) (lf 10805764245) (lf 10805764245)) (node (lf 140200551866527) (lf 113260972589096) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 9150666047623862812768) (lf 6241755165) (lf 6241755165)) (node (lf 1121531563521933528) (lf 114361827065936) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 1117024662070427760) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906121) (lf 1144016571477246010) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 14966833214) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 8707718977986822127654) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520455) (lf 3490139) (lf 9003056047545201262654) (lf 11342520455)) (node (lf 130304812884109) (lf 1008918473160097820) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573321) (lf 123158993305676) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590573) (lf 6124958620587021942796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805698697) (lf 116559171977244) (lf 10805698697) (lf 10805698697)) (node (lf 29140480991253) (lf 7084387480700872769566) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 9298113881832055013440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 10738630676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 16912769148) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 7600923341861002149928) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 1098994316951322636) (lf 1826975) (lf 1826975)) (node (lf 16846315707) (lf 1099008062188847212) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503515783) (lf 1134993975837704220) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 1144050656337707128) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 6124949611188743929864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 127554758180906) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 7010564485504485965872) (lf 90117)) (node (lf 57727112241189) (lf 918826688060915740) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 13825065012) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 8781280757807751200776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11342520453) (lf 3440993) (lf 8560226106682844512324) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 954876376337989660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 116562057658446) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 7231790286609372577804) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805682313) (lf 136352529055772) (lf 10805682313) (lf 10805682313)) (node (lf 1581225) (lf 7379562407478526738462) (lf 1581225) (lf 1581225)) (node (lf 6510288969) (lf 9371954901322555981888) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 90169885884436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 7822320299542938452008) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 14966489108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065756268) (lf 846768000416923684) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 107763951239216) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 109955995041820) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1144019866924613684) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 6493992579054663139336) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 3195245) (lf 130857453863016) (lf 10403045515)) (node (lf 16040419471) (lf 1144046255204073500) (lf 16040419471) (lf 16040419471)) (node (lf 1990867) (lf 138554572243056) (lf 1990867) (lf 1990867)) (node (lf 16175194343) (lf 8560036924712169029644) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 954855490918711336) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 9371864810638310735902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007691) (lf 7822347340931912024140) (lf 1007691) (lf 1007691)) (node (lf 1135043461982863588) (lf 107762072190996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 105014032031887) (lf 918844288233209928) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172895966150788) (lf 9150666016837537234984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 14966620196) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 855787294299766820) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 104465550524466) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 16643981340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 105565599039546) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 846773496096096264) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 3424633) (lf 13758472331) (lf 13758472331)) (node (lf 1369155863667154984) (lf 837764099294576670) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9003002018649834406036) (lf 9298113878533520130106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 12617613324) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408787) (lf 136352529055796) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 11274715176) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 9150666037728258162766) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 103365502828586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 15033794656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 122608701374532) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 6494019617145101828134) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 1099005865044639848) (lf 11208417415)) (node (lf 130304812884139) (lf 1135012667535654940) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 136352327729216) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 8560145008904202862600) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 16174686377) (lf 102265185058846) (lf 16174686377) (lf 16174686377)) (node (lf 2023641) (lf 9150503900445091135552) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587504) (lf 8781388847497343172622) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1319061) (lf 14228676692) (lf 1319061) (lf 1319061)) (node (lf 175926223028272) (lf 138549740404776) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 950349690455752712) (lf 14832804045) (lf 14832804045)) (node (lf 8389615675) (lf 1540256) (lf 8389615675) (lf 8389615675))) (node (node (lf 774711505958748292) (lf 86864908501020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8560262142083443769480) (lf 1008918478260535372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 13959323728) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 7010555475006696325162) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 882808892869345328) (lf 1138821)) (node (lf 26940786647049) (lf 1080956277062172700) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 16643981364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 846754804398145544) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1646729) (lf 3539297) (lf 130855037943876) (lf 1646729)) (node (lf 16040468651) (lf 1135020364117164060) (lf 16040468651) (lf 16040468651)) (node (lf 15101206733) (lf 138552290541646) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 882793497290637324) (lf 1957999) (lf 1957999))) (node (node (lf 14027071629) (lf 10940039198) (lf 14027071629) (lf 14027071629)) (node (lf 1531963) (lf 8265006123018195828766) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 7600977402648716738632) (lf 14564368585) (lf 14564368585)) (node (lf 66528305913909) (lf 7674638249566820237332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072873654468628) (lf 900825489529700416) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115943859833552900) (lf 8265060171711282511912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764448) (lf 122608298491966) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436585663037532) (lf 7674611236765148987428) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 114361021104176) (lf 2483101701)) (node (lf 15637749925) (lf 131948911951900) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 1117005965339246644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 8560027915313891016712) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 3162479) (lf 134156391448686) (lf 13624500363)) (node (lf 16040583311) (lf 756691602306826270) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632900) (lf 139654889193596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 7010555458514021908492) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 1597612) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 8855392005370522796062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 9150539935839179931724) (lf 1810643) (lf 1810643)) (node (lf 1135043461982748884) (lf 130851816718356) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8191210140627843072142) (lf 1080973874818842696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 1409076) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 14966669354) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902398014) (lf 7674701308757696561188) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 129754318340146) (lf 13221666949)) (node (lf 102815948431499) (lf 918836583665713180) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813078204559) (lf 116560715481146) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 8560081958509419560968) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 1450157) (lf 1144008873956327454) (lf 1450157) (lf 1450157)) (node (lf 974937) (lf 9150666026733141884986) (lf 974937) (lf 974937)) (node (lf 13577312605488510795824) (lf 127552744914956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2080563219) (lf 13087752250) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 1080956277062271016) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 9298167936022699835476) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988130267224) (lf 936845490254381104) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1351843) (lf 1144030862041055267) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 17047060606) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 1540179) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8560081975002093977638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292462395396) (lf 3391829) (lf 16376103028) (lf 1188972292462395396)) (node (lf 130304007577765) (lf 1008916274136809500) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 116561655005256) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 9003056017858387312648) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 107212987154460) (lf 10671480971) (lf 10671480971)) (node (lf 92487031319405306755432466) (lf 113260301500446) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728663) (lf 8265069192104676802624) (lf 1728663) (lf 1728663)) (node (lf 1085497268139327664) (lf 936852086116188174) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1319049) (lf 15033983072) (lf 1319049) (lf 1319049)) (node (lf 21475369008) (lf 7527109343968265453608) (lf 21475369008) (lf 21475369008)) (node (lf 794719) (lf 116011094310920) (lf 794719) (lf 794719)) (node (lf 17114833147) (lf 1044949473497514064) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026915284114751620) (lf 900806791724777500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 1117009267364134996) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 1099008065611399276) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 97867943788586) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 7231979457584931782704) (lf 1138823)) (node (lf 97318121824421) (lf 11543150620) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114897932) (lf 1144016568389681204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 81372987424776) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3309923) (lf 127557308317776) (lf 1006739467)) (node (lf 12819243151) (lf 1135023662652096540) (lf 12819243151) (lf 12819243151)) (node (lf 16174948553) (lf 136353669906516) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574799) (lf 7674584201973245181964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027202697) (lf 918841536971112478) (lf 14027202697) (lf 14027202697)) (node (lf 11585104749883086422042) (lf 9371810767442782191646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711950553) (lf 8265069196502723313736) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 97866467393556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302559) (lf 927847087293972544) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 8855364989270316662824) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 1728672) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 7674638258362913259556) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 8781713125362212110384) (lf 4630618117)) (node (lf 128104984289417) (lf 12482723868) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898083468) (lf 1144030862041055284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855486620552901755048) (lf 6494001586253917896712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42333143932933) (lf 3441009) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176731369614) (lf 7527028273677414498334) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704738771141) (lf 9150449853951027707962) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 8707655913298387664908) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 139651064365182) (lf 1220629) (lf 1220629)) (node (lf 139101174472877) (lf 8855446048566051340318) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827019) (lf 9298276018015710412876) (lf 1827019) (lf 1827019)) (node (lf 8523800679) (lf 103365100175396) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813471) (lf 927853686511222860) (lf 15100813471) (lf 15100813471)) (node (lf 13893165191) (lf 116559775957044) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 950367285460631602) (lf 1990819) (lf 1990819)) (node (lf 140204578889919) (lf 7674728330355460833316) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 12752224318) (lf 2617319431)) (node (lf 97318390292645) (lf 1144016568389681180) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 138550948364346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 97865662087176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794823) (lf 3416479) (lf 43432789794823) (lf 43432789794823)) (node (lf 1581233) (lf 918821190502875166) (lf 1581233) (lf 1581233)) (node (lf 679959) (lf 7600959383852160712768) (lf 679959) (lf 679959)) (node (lf 132507192107217) (lf 134149814779916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (node (lf 140200686117023) (lf 105564391079976) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 9298276022413756923988) (lf 8389369941) (lf 8389369941)) (node (lf 16712114409) (lf 855781796473192498) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1008908582655885370) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1098994320306765886) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1044938478783889446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989886728839174) (lf 3539285) (lf 8560226103384309628990) (lf 1188989886728839174)) (node (lf 103915460010125) (lf 1144024264971190300) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 138551887888456) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091565) (lf 130851011411976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805698701) (lf 109964249595932) (lf 10805698701) (lf 10805698701)) (node (lf 133052920774802) (lf 136350046027806) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023623) (lf 9371873836529263165504) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 8781695092272004923406) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (node (lf 12953460897) (lf 9297996775047603634216) (lf 12953460897) (lf 12953460897)) (node (lf 1843423) (lf 14966390792) (lf 1843423) (lf 1843423)) (node (lf 17114816755) (lf 1071984265401319528) (lf 17114816755) (lf 17114816755))) (node (node (lf 10847144904496058220550) (lf 1008893184392282140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 1144037462198173792) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 16376389748) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 107763548586026) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 9002866888664269963312) (lf 1204363)) (node (lf 128104984289447) (lf 123156845821980) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323589) (lf 1008911876090232884) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 855771899257929736) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3228009) (lf 134154378182736) (lf 9597722763)) (node (lf 11476983951) (lf 1135030259721961500) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 136354475212896) (lf 942163) (lf 942163)) (node (lf 132507192090831) (lf 90169349013516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936845489046913160) (lf 1144003926154002462) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103916399648939) (lf 9371846796239801221150) (lf 103916399648939) (lf 103916399648939)) (node (lf 2040025) (lf 9150539933640156676168) (lf 2040025) (lf 2040025)) (node (lf 139104933028053) (lf 7674701299961603538964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777367054) (lf 1080971125838446656) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 9150539916047970631720) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1004399484933111844) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 96768029491236) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 1098981675117740082) (lf 9463472261)) (node (lf 1342104577679573002) (lf 13825064988) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 61028197523471) (lf 1135039055815114804) (lf 61028197523471) (lf 61028197523471)) (node (lf 1925227) (lf 6494019600652427411464) (lf 1925227) (lf 1925227))) (node (node (lf 1207006483456303114) (lf 3277173) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 167130062790696) (lf 9150341752166807830558) (lf 167130062790696) (lf 167130062790696)) (node (lf 134705007206549) (lf 7822347331036307374138) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 882808890453426188) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509573) (lf 105564055535668) (lf 46731190509573) (lf 46731190509573)) (node (lf 138551150198956) (lf 9298275992726942973982) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056403) (lf 9298113889528636407886) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 1071946882005975076) (lf 17114783987) (lf 17114783987))) (node (node (lf 1581217) (lf 1117004870861127756) (lf 1581217) (lf 1581217)) (node (lf 57729796874309) (lf 12483657786) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 116011228954686) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 114360215797796) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 1044949475376562256) (lf 13355786375)) (node (lf 103915460059301) (lf 954868679756480540) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 113262583201856) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 1044938476770623496) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171595) (lf 3539325) (lf 1171595) (lf 1171595)) (node (lf 12953460909) (lf 1080950779504132126) (lf 12953460909) (lf 12953460909)) (node (lf 974871) (lf 9371846814931498893376) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 10738581518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659209) (lf 13423370312) (lf 10134659209) (lf 10134659209)) (node (lf 17114325151) (lf 116559507521576) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 9298276029010826690656) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 127555966599272) (lf 2056315) (lf 2056315))) (node (node (lf 10773348927598900822020) (lf 1135039060579942512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769540) (lf 954873083708735560) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 1098994320709419076) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 104464745218086) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490004103) (lf 3539291) (lf 127556100358206) (lf 13490004103)) (node (lf 6936768500368374268044) (lf 1080976068271767580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 131955086458956) (lf 132505178595529) (lf 132505178595529)) (node (lf 130307497500845) (lf 6493893502061884063756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026924169) (lf 116561319460892) (lf 14026924169) (lf 14026924169)) (node (lf 64324987412517) (lf 7822257243650597011486) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 9371900858127027437632) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 846766899831537684) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 16913031292) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 14966439950) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 15839002732) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035920284480454790) (lf 1144001175226662940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162635) (lf 12482723892) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 6493884492663606050824) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 129753781469226) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 7674647272159237783600) (lf 90119)) (node (lf 26940786663433) (lf 927833887449874460) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 14227767348) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 76974940848136) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13490004101) (lf 3473761) (lf 114362363281476) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 1008919572671741980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 123159127523406) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368015970476) (lf 81373255860236) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879424137) (lf 138551552344092) (lf 11879424137) (lf 11879424137)) (node (lf 2040001) (lf 7527136360068471586846) (lf 2040001) (lf 2040001)) (node (lf 8120967257) (lf 9150666030031676768320) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867093) (lf 846767999343181844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 837756402512576650) (lf 900827140340645946) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 8855337967672552390696) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 12617777235) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065756252) (lf 7674593222366639472676) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8560226095687728234544) (lf 1089541)) (node (lf 97318121808009) (lf 112155286732828) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886822541) (lf 1117002666804314164) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 846766899026231304) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3244397) (lf 134155988795496) (lf 11476787339)) (node (lf 12819161231) (lf 1135043453861691420) (lf 12819161231) (lf 12819161231)) (node (lf 1728659) (lf 139654083887216) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 8707610877302113878028) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422724115) (lf 954870334661230632) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 8265069173412979130398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 8265069198701746569292) (lf 1007643) (lf 1007643)) (node (lf 1135043461982863572) (lf 114359142055956) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8191075032088930599054) (lf 927851487487967304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1004399485067329574) (lf 1990887) (lf 1990887)) (node (lf 1139544861982818492) (lf 1044938478649671716) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 107764085456946) (lf 11074117765)) (node (lf 12550774955) (lf 16912449564) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967755) (lf 109963645616186) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 7010555456314998652936) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369155863667154984) (lf 954857689606422558) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9002984002601856041108) (lf 9371900854828492554298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 104463000387596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408773) (lf 138551552344116) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 900812289283096616) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 9298276019115222040654) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 882798996190953514) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 16107536496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 114361826435152) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 7010528451209908797478) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 15570796648) (lf 13356032135)) (node (lf 130303739125901) (lf 1144019866924613660) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 138551351017536) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 104462731952136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302671) (lf 3473791) (lf 1302671) (lf 1302671)) (node (lf 16174817457) (lf 105563719991326) (lf 16174817457) (lf 16174817457)) (node (lf 1777815) (lf 9298077853035035983936) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 846767998940528654) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220745) (lf 15033172003) (lf 1220745) (lf 1220745)) (node (lf 21475369022) (lf 139649252048936) (lf 21475369022) (lf 21475369022)) (node (lf 16980353237) (lf 1004392885984198664) (lf 16980353237) (lf 16980353237)) (node (lf 8523833459) (lf 1098982773421408318) (lf 8523833459) (lf 8523833459))) (node (node (lf 1026915284316102818) (lf 10603446300) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262142083443753096) (lf 1080976072298594380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 14966980688) (lf 7449927719) (lf 7449927719)) (node (lf 3162383) (lf 7231916403891613597738) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 936852088397889584) (lf 1204357)) (node (lf 57727649128485) (lf 1116985074618007580) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 16912449588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205353373736) (lf 8781289765007005958152) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13490266249) (lf 3162467) (lf 134153572876356) (lf 13490266249)) (node (lf 12819243175) (lf 1008922871206674460) (lf 12819243175) (lf 12819243175)) (node (lf 16174948557) (lf 139651802185806) (lf 16174948557) (lf 16174948557)) (node (lf 62129856929871) (lf 10738565132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027202701) (lf 10603749406) (lf 14027202701) (lf 14027202701)) (node (lf 34638576115755) (lf 8855301933377975222302) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 8265060189303468556360) (lf 16711885013) (lf 16711885013)) (node (lf 68727329300565) (lf 96766955749396) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1279072873654468620) (lf 900827140743299136) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747322053) (lf 8855355982071061905448) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714698912) (lf 114359947386960) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245805) (lf 93469494558756) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 8707908134668730171440) (lf 4630585349)) (node (lf 128104447385737) (lf 136347495333916) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 1008922871206674484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835670185) (lf 8781388844198808289288) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780697633505422) (lf 92369580261406) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762089264516544363790356) (lf 7379562422871689527354) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 7231916387398939181068) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 116561320181844) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187757) (lf 9150539910550412492830) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810635) (lf 8855446073854818779212) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 1117002671837872200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 102266124582964) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 950357389721616432) (lf 1925315) (lf 1925315)) (node (lf 14093884496544365527102) (lf 8560145024297365651492) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 130853829984306) (lf 13221798021)) (node (lf 12550758539) (lf 927843783054671900) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 123157785346106) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 8781442887394336833544) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 10603626526) (lf 16174686381) (lf 16174686381)) (node (lf 729111) (lf 9298276008120105762874) (lf 729111) (lf 729111)) (node (lf 13577312605488242360368) (lf 8781713105571002810380) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080563207) (lf 12885426211) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117051) (lf 1116985074618105896) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389402717) (lf 9371954912317672259668) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554793) (lf 1044931881311469616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368227) (lf 1144030862041055299) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 900822191598796858) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1728700) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8707655927592038826022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3424597) (lf 7674728344649111994430) (lf 1188989884648439812)) (node (lf 103915728511117) (lf 1080973869248479260) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 123158724870216) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 127552476479496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 13087637532) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 116558836432926) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827015) (lf 8855365002464456196160) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 1044938477173276686) (lf 7852679219) (lf 7852679219))) (node (node (lf 1777825) (lf 16107044899) (lf 1777825) (lf 1777825)) (node (lf 12953575613) (lf 8264979106917989695528) (lf 12953575613) (lf 12953575613)) (node (lf 778319) (lf 122608164077576) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 1062963872007028816) (lf 16980599027) (lf 16980599027))) (node (node (lf 1324080283297005574) (lf 918821190502694940) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15772262603) (lf 1144030865128407124) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 15839518828) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 12617859114) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 8560145030894435418160) (lf 1204359)) (node (lf 11342766245) (lf 1409052) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323595) (lf 900825483422728244) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915977) (lf 738678308946083848) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885787659) (lf 3342691) (lf 8781713142954398154832) (lf 2885787659)) (node (lf 16040583345) (lf 1144030862041055260) (lf 16040583345) (lf 16040583345)) (node (lf 16175079633) (lf 138552693194836) (lf 16175079633) (lf 16175079633)) (node (lf 13503584177088541573222) (lf 8560027917512914272268) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14027202721) (lf 927831144039825438) (lf 14027202721) (lf 14027202721)) (node (lf 105016045559987) (lf 7600959365160463040542) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843417) (lf 8855365006862502707272) (lf 1843417) (lf 1843417)) (node (lf 136905641320661) (lf 1044938477575929876) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960965571011592206) (lf 954868685058244672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 9150512894450206359592) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1826976) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 8560081973902582349860) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 129754184122416) (lf 2483200005)) (node (lf 15637749897) (lf 12885426204) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 1135030259721961524) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 846767998537875464) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1206980094170578948) (lf 3457393) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176731336846) (lf 7822176178857304195102) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134704738771093) (lf 7822320309438543102010) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 8781442889593360089100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 1335348) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565801365676) (lf 9298167906335885885470) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056415) (lf 8265096221399022469198) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 855774099891798052) (lf 16712130803) (lf 16712130803))) (node (node (lf 12953329823) (lf 954875284275494988) (lf 12953329823) (lf 12953329823)) (node (lf 15503777927) (lf 123156845822004) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 1062965522482430002) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578824383) (lf 8781532974780047196196) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 936856487249707076) (lf 2617368583)) (node (lf 103915728511147) (lf 900825483422728220) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297806) (lf 139650460008506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 855787292420718600) (lf 1941613) (lf 1941613))) (node (node (lf 1215988393071165446) (lf 3441021) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16174817457) (lf 927828389891833886) (lf 16174817457) (lf 16174817457)) (node (lf 778263) (lf 8265042170506912530496) (lf 778263) (lf 778263)) (node (lf 132507192107185) (lf 738678309348737038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 13422362659) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 109962437656616) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 9372062998708729348180) (lf 6241820701) (lf 6241820701)) (node (lf 16712114393) (lf 11946688562) (lf 16712114393) (lf 16712114393))) (node (node (lf 10773132748219717271556) (lf 1135030264486920288) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107668971721) (lf 1080966176693944378) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1099000917376532542) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 12617826342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188989886728839172) (lf 3359067) (lf 9002947961154144174142) (lf 1188989886728839172)) (node (lf 130304812884133) (lf 927853678659469340) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595533) (lf 139651399532616) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057627309) (lf 134149546344456) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879440525) (lf 112161125400604) (lf 11879440525) (lf 11879440525)) (node (lf 1089973376418857106) (lf 138549069316126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 8265096213702441074752) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 103364831641620) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080612379) (lf 16644333688) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305052832) (lf 7379562412976084877352) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1827023) (lf 950340894631034892) (lf 1827023) (lf 1827023)) (node (lf 17114816747) (lf 1099005863165591656) (lf 17114816747) (lf 17114816747))) (node (node (lf 11342766215) (lf 1080950779503951900) (lf 11342766215) (lf 11342766215)) (node (lf 15772246155) (lf 1117024660526923888) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 5239505895649074839560) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 114360618450986) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3309867) (lf 104465416306736) (lf 1597579)) (node (lf 11342766217) (lf 131952938975260) (lf 11342766217) (lf 11342766217)) (node (lf 114912724033677) (lf 1080969471201902644) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 1044923083607834632) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3309929) (lf 8781713156148537688168) (lf 10403029131)) (node (lf 16040419495) (lf 1144037459110920220) (lf 16040419495) (lf 16040419495)) (node (lf 679955) (lf 138553498501216) (lf 679955) (lf 679955)) (node (lf 16175194347) (lf 6494001588452941152268) (lf 16175194347) (lf 16175194347))) (node (node (lf 936845490254889100) (lf 1144021518340046878) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 103916399648923) (lf 8265060166213724373022) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 9371900862525073948744) (lf 761931) (lf 761931)) (node (lf 136905641205973) (lf 8560145015501272629268) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88521357615255) (lf 1116998271643877440) (lf 88521357615255) (lf 88521357615255)) (node (lf 7822338331541218279556) (lf 9371900844932887904296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 1044951123033391140) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703804) (lf 846774597486788644) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 12617924658) (lf 10000343173)) (node (lf 1342130966965346338) (lf 14227767324) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100949364644900102929465414) (lf 1135043453861691444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 7010528434717234380808) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 3252619) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155863667154984) (lf 9297915704756752678942) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134704470204565) (lf 8265096210403906191418) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 936852085981970444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 116561319460916) (lf 46732801187861) (lf 46732801187861)) (node (lf 138551351550124) (lf 9372062969021915398174) (lf 138551351550124) (lf 138551351550124)) (node (lf 1728667) (lf 9371900865823608832078) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 11007164452) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843361) (lf 1135019269370642508) (lf 1843361) (lf 1843361)) (node (lf 44535120437257) (lf 12886310976) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 122608298721342) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 127554355527716) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3539277) (lf 1098992670905106512) (lf 10134610055)) (node (lf 95119232770189) (lf 1008911876090232860) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 116561118134336) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 12617580552) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 132504104607917) (lf 1116979577059967006) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777875) (lf 7600977398250670227520) (lf 1777875) (lf 1777875)) (node (lf 132507057856689) (lf 6125057700878335901710) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237141) (lf 13691805772) (lf 1237141) (lf 1237141)) (node (lf 1144019871287689374) (lf 123156577386536) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305045) (lf 9372081019704308629600) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 129754989854828) (lf 8523849851) (lf 8523849851))) (node (node (lf 95119098552453) (lf 1135043458626453624) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 1008916279237279816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 13154017348) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 127554489745446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11342520455) (lf 3318163) (lf 129755123646526) (lf 11342520455)) (node (lf 8707709976289488486564) (lf 1117004865827602460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 136353133035596) (lf 14027448521) (lf 14027448521)) (node (lf 139104127393965) (lf 846754804666581004) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11879587983) (lf 123156241842204) (lf 11879587983) (lf 11879587983)) (node (lf 64324987412501) (lf 8264979101420431556638) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288981) (lf 8855446067257749012544) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867123) (lf 7010501419716539875348) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671579275) (lf 17046683683) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 950356288330924052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372081034555501134010) (lf 15973220462) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1384489) (lf 11274616860) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 12885426228) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 7010393326728413020168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 130853293113386) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 97868346441776) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 954855485616750620) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 15033172020) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 6051171642093026263048) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13490004101) (lf 3490145) (lf 127556503011396) (lf 13490004101)) (node (lf 11879669927) (lf 1080977167783411740) (lf 11879669927) (lf 11879669927)) (node (lf 14027432137) (lf 131955220676686) (lf 14027432137) (lf 14027432137)) (node (lf 9298226494919463764140) (lf 738678309214519308) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026907785) (lf 139651063988252) (lf 14026907785) (lf 14026907785)) (node (lf 2039977) (lf 7600923336363444011038) (lf 2039977) (lf 2039977)) (node (lf 8120901705) (lf 9298276011418640646208) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867061) (lf 93468420816916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279038238836817932) (lf 918841538850160698) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 9298059825442386935848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 14161510560) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065690716) (lf 8560036937906308562980) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 872488965) (lf 3309873) (lf 8707800048277673082928) (lf 872488965)) (node (lf 128104984289445) (lf 116553870114844) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306960629901) (lf 927853678659469364) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803273) (lf 7010501413119470108680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 3309933) (lf 130857722298476) (lf 13624270987)) (node (lf 16040583335) (lf 1144050653250650140) (lf 16040583335) (lf 16040583335)) (node (lf 1744981) (lf 138555109113976) (lf 1744981) (lf 1744981)) (node (lf 17114734831) (lf 91268860657676) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 1080956277062393896) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 9150512888952648220702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 8855365009061525962828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1117027414004498644) (lf 127553281785876) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8191210140627843104918) (lf 954873085252239432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 9298275998224501112872) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 1044957720237375526) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 1098981674178215972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 114361155321906) (lf 13221601413)) (node (lf 11611234443) (lf 17046683676) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967751) (lf 112162668904506) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 7231916385199915925512) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 3473785) (lf 11610988677) (lf 11610988677)) (node (lf 11879686313) (lf 1080958479173025822) (lf 11879686313) (lf 11879686313)) (node (lf 9003002017000365523092) (lf 9150593969139103825978) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 107761535320076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558232961156) (lf 139651063988276) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705567) (lf 954855485616848936) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583256) (lf 11409817642) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 16644407416) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 127557510332520) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8560054953404329705510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 15839232108) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 918844280247222300) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 139650862661696) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 8560172030501967134728) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892837519) (lf 3506559) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 9371864829330008408128) (lf 1728711) (lf 1728711)) (node (lf 1085498367919390896) (lf 7231871352502177021966) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563844233) (lf 15033720928) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028272) (lf 7084387486198430908456) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 1004393985495842824) (lf 16980353229) (lf 16980353229)) (node (lf 8523833451) (lf 12751994942) (lf 8523833451) (lf 8523833451))) (node (node (lf 8412490009117514285188) (lf 837756396002066460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1080977171810222158) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 15570985064) (lf 16040927463) (lf 16040927463)) (node (lf 3293455) (lf 8560081977201117233194) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1044938479454978096) (lf 1335429)) (node (lf 57727112224777) (lf 1134999473395925020) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 17046683700) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 846758102933078024) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490266249) (lf 3195235) (lf 8707908152260916215888) (lf 13490266249)) (node (lf 11879637135) (lf 1080980466318344220) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353737) (lf 123159530176596) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574823) (lf 6125057699778824273932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879587977) (lf 13087522846) (lf 11879587977) (lf 11879587977)) (node (lf 11585104751532957909018) (lf 9150449838557864919070) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777877) (lf 8855355999663247949896) (lf 1777877) (lf 1777877)) (node (lf 68727329169461) (lf 846774596413046804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 918839888039215168) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 9150503887250951602216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976446263456) (lf 134151156957267) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067245757) (lf 846773497975144484) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 8781695110963702595632) (lf 1409392645)) (node (lf 11879653513) (lf 138546787024924) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898132620) (lf 1080980466318344244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063176) (lf 90169080578056) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 1071961176731369638) (lf 6862945487022662680606) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762974726248130400632852) (lf 7527136375461634375738) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718415) (lf 7674638245168773726220) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 136352529481848) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 9298113863140357341214) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056413) (lf 9150593979034708475980) (lf 2056413) (lf 2056413)) (node (lf 8523817079) (lf 747687708834709540) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319071) (lf 1135017070347386952) (lf 1319071) (lf 1319071)) (node (lf 13490512007) (lf 109962706092084) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 1044957720908464176) (lf 1925283) (lf 1925283)) (node (lf 14093884494345342271550) (lf 9002866882067200196644) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 134152364916786) (lf 7231862348606289805445)) (node (lf 15772115115) (lf 1116994970222805020) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 131953878499386) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 96766150443016) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 1450153) (lf 837756396002246686) (lf 1450153) (lf 1450153)) (node (lf 680007) (lf 9372062984415078187066) (lf 680007) (lf 680007)) (node (lf 13577312604388730732592) (lf 129751768203276) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237139) (lf 12886237248) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 1134999473396023336) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 9150666041026793046100) (lf 6510321693) (lf 6510321693)) (node (lf 16712130805) (lf 11812470832) (lf 16712130805) (lf 16712130805))) (node (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 918836590108311610) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 1540191) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 96768163708966) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152082650513412) (lf 3473749) (lf 8560172060188781084734) (lf 9740205152082650513412)) (node (lf 130304812916909) (lf 1117002666804314140) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 9003074032256896827400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892837519) (lf 1335324) (lf 13892837519) (lf 13892837519)) (node (lf 102266595197074) (lf 123155906297886) (lf 102266595197074) (lf 102266595197074)) (node (lf 2023647) (lf 9150512907644345892928) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 12617629710) (lf 16577896691) (lf 16577896691))) (node (node (lf 1777801) (lf 16107462768) (lf 1777801) (lf 1777801)) (node (lf 12953575585) (lf 8855274917277769089064) (lf 12953575585) (lf 12953575585)) (node (lf 1040479) (lf 1044951121154342920) (lf 1040479) (lf 1040479)) (node (lf 16980599019) (lf 13959954512) (lf 16980599019) (lf 16980599019))) (node (node (lf 1324114368224616482) (lf 927828389891653660) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13758980235) (lf 1080987067414872160) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 15973736558) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 104465013653546) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 8707718983484380266544) (lf 1335431)) (node (lf 128104447402149) (lf 109962706092060) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 927847081589604404) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915945) (lf 792721504474628104) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033271307) (lf 3178857) (lf 129756331606096) (lf 5033271307)) (node (lf 16040468623) (lf 1080987063388209180) (lf 16040468623) (lf 16040468623)) (node (lf 8855446076609906966728) (lf 139652204838996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 8707601870102859120652) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 792721504878035080) (lf 954870333990141982) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 105016045559979) (lf 8265042151815214858270) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 8265096218100487585864) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576213) (lf 1098981673104474132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 8265096200508301541416) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664395965) (lf 8707655926492527198244) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 130853695766576) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 13422362652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 1144037459110920244) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579047833768) (lf 8560036922513145774088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887797112474035109892) (lf 3482023) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1450033) (lf 8264898036627138740254) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 9150503897146556252218) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946257) (lf 96766418878476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801122323) (lf 1597492) (lf 46732801122323) (lf 46732801122323)) (node (lf 138551351550138) (lf 9150666011339979096094) (lf 138551351550138) (lf 138551351550138)) (node (lf 1826971) (lf 8855392031758801862734) (lf 1826971) (lf 1826971)) (node (lf 17114800375) (lf 882795697656070180) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813471) (lf 1008918479804039244) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 136350985551924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 14161428530) (lf 1876069) (lf 1876069)) (node (lf 140204310388927) (lf 107763145932836) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 1044942878306795588) (lf 9597689991)) (node (lf 97318390292621) (lf 918839882200645660) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125265038) (lf 109964048269376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722662989) (lf 882808890184990728) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1216014781350232070) (lf 3473789) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1974449) (lf 954849988058710046) (lf 1974449) (lf 1974449)) (node (lf 974919) (lf 8855337980866691924032) (lf 974919) (lf 974919)) (node (lf 132507192074449) (lf 103364831592462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 13423108168) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 112161460944936) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 9372081013107238862932) (lf 8389369933) (lf 8389369933)) (node (lf 16712016089) (lf 104466222415934) (lf 16712016089) (lf 16712016089))) (node (node (lf 10773348921001831055364) (lf 1144037463741677664) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035209) (lf 1116994973712973882) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 14161526846) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 7231979452087373643814) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 3391835) (lf 114361960628286) (lf 1122439)) (node (lf 130303739076749) (lf 954875276826345500) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 116561923440716) (lf 14027448525) (lf 14027448525)) (node (lf 139104127590605) (lf 6051171644292049518604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026924173) (lf 112163272884252) (lf 14026924173) (lf 14026924173)) (node (lf 1089973376418857106) (lf 139648580960286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023575) (lf 9150539929242110165056) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 855771900063236116) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 7527136365566029725736) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 950357387305697292) (lf 2089183) (lf 2089183)) (node (lf 17114816699) (lf 15570567272) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503532199) (lf 1116979577059786780) (lf 15503532199) (lf 15503532199)) (node (lf 8634004080183119200394) (lf 1144046258291196016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 9003056036550084984874) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3326251) (lf 7674728336952530599984) (lf 1335443)) (node (lf 15637749927) (lf 426012) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 1116998268757737524) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 10738532360) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3342697) (lf 9003074085033454960744) (lf 11476770955)) (node (lf 12819193999) (lf 1117024657037197340) (lf 12819193999) (lf 12819193999)) (node (lf 1745107) (lf 139653010145376) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 846767998806310924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936845490254889096) (lf 11275624488) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 138001394393267) (lf 9150503881753393463326) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 8855446071655795523656) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 9002866873271107174420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88521357615247) (lf 1144019869408149568) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412634141899923931268) (lf 8855446054063609479208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1044957720103157796) (lf 1876163) (lf 1876163)) (node (lf 1139548161054572732) (lf 7010564478907416199204) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 8560145031993947045938) (lf 11074084997)) (node (lf 1342130965958639626) (lf 15033171996) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100948774286038799349235726) (lf 1144050653250650164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742763) (lf 8560054936911655288840) (lf 7315742763) (lf 7315742763))) (node (node (lf 1207006483456303108) (lf 3375481) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 167133284016168) (lf 94568603615262) (lf 167133284016168) (lf 167133284016168)) (node (lf 9003002018649834406084) (lf 8855392020763685584954) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 1044938477039058956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981046450943836164) (lf 123158389325876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 8855446074954330406990) (lf 2056395) (lf 2056395)) (node (lf 1144050661371822310) (lf 103365234393126) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 15101075617) (lf 1144026468625399884) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 13423181896) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 107764756668484) (lf 7047258149) (lf 7047258149)) (node (lf 1148553160883421374) (lf 130852890460196) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 13960183888) (lf 11208351879)) (node (lf 130303739125925) (lf 1080969471201902620) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 123158187999296) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944845590604) (lf 7231979435594699227144) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 16174686381) (lf 1134993975837884446) (lf 16174686381) (lf 16174686381)) (node (lf 1827033) (lf 8265060184905422045248) (lf 1827033) (lf 1827033)) (node (lf 132506789224625) (lf 7231862345302922264590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1319063) (lf 13826023502) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 131952670539816) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 9298276037806919712880) (lf 15101305037) (lf 15101305037)) (node (lf 8389615731) (lf 130854501482606) (lf 8389615731) (lf 8389615731))) (node (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 1117002670294368328) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 14966882372) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 129753513033766) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490004103) (lf 3375457) (lf 130854635290686) (lf 13490004103)) (node (lf 8707655931444491223180) (lf 1135019264605519900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206735) (lf 138552156323916) (lf 15101206735) (lf 15101206735)) (node (lf 9298240007368016167116) (lf 8781289767206029213708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14027071631) (lf 123158389325852) (lf 14027071631) (lf 14027071631)) (node (lf 64324987297813) (lf 9150422816960100646942) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 9150593972437638709312) (lf 5973385289) (lf 5973385289)) (node (lf 66528306159669) (lf 7231862348601457147924) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12550660251) (lf 17046986878) (lf 12550660251) (lf 12550660251)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 950367283447365652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 16375873652) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663461) (lf 864783491727163420) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 13422362676) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 7231754255613330292744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 134151828045866) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p35818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2104400521b8abe122c2c452198a861e7a90bc7390e6a16d290ac8d311a21e1a909c837107a237c44487fb110e065c2908580a30b46140cb5183a3062372908c579241f0d548be520d8aee0d4c0d385430f75475e8eb87faa4171dd43b985b4a413128c3b986f88f97127c3e5520781ce114a902c49f0ac6130a901c49f098548061c684bea3ff11dc1f5842aa3fb02bc0c651fb831a47e60578116a3ef127c25f51f59112221a8f9c6430da245a28f8c12b05dd47be0bb818aa3db0cfc1b351eb8ac21e7a8c9c61b232547a63fd91e791be20dc1b351338bce173489951e5899a16028f1c1631e31478638a871d23bf1aac35685b4a3bb1a9c3dc5199893246628edc7630f09476634c869f0b69468e2b791a2a3af237c43f51a38b0221fc46f87fb11ba468a8dfc56f237d46962ad91a4a38b15cc8e251d582fa03640d251d3814247461b291cf910e222441e51cd90fe472e46f88dca39321fc05051c7849e16d28d2c345234946ce0c591b30fed4716286855d0b15470e3d588dd11be20dc1b251c1868a15c48dfc54d230246a446884cb11a622042c051bd8ae6466a8ddc8d311a146e686b84aea36f15c41a08179032d46d646a886d095d46ce44491b191b21e12435c86b109f234c42751af8f0a4334050486d918a21b28d6c5552357126427e84af21ae02828d4c56f0eba46043d591a791a2234c47051a58ade1d748c088d111a61ff447091a3832e136c3d551a186ae1eea8cfc7770e6e46762bb834d0f75466e289918aa33312bc43688c50fe6062a8cbc5e70f7146563c28581219b433446851938e6e15dc30785b50eea1a643dc51918e261c642da518fa19e062a8c6c8d30fe1462e2b0858aa3131d1c8c3c887111223228c2c3650ff6460e46f8836a3031d743c2517f8ff6237c3f7517d82a242d2877c57321dd075e01c81d6a2f7158c1c684c0901b01bc40688cb0fa145e62fb85f509f145de8a886f3004216d2898c1cd0bee44c28bac043019945ce12485b4a2e3091419e516f8bb612f4395516d843e0c228b5c5cd0c6145a62e68682911b09e444651678c92027c132825091530aec4548804a2cb1e542ea8686a2bb07448ae51638bb61c8a8b0c64122b5457e02e84f8a2bb04ac17a515b813208fa8acc55d0985455e1bc84090715223602180cd111a0cf28aac545013a105c06651538866200a8a8c1d10de60bca425c87d1095453e8788802883310642138544a29b0eb41f1514b8c7e197a32dc6b50cb545261d78022a28f025405e514586f212a41c4514386822b328a0c80511520af2857c1d1215d44fe04980b4a27b1acc33f513b8d6618c289cc50b09f144de02584bd028d44d686e8632a2671b44319513180ca07ea86cc04b21b1226e45e889aa25f060c0c08022a25b0d2419047dd919a1f72895c5670f3d44a640d87c703e1449e40688cb224b208415d51238bc21af43025121917a2292446c7990f2202721d1c37b084a0e8a2e3c3790b8e12a41c547a58a7e10ba32dc63d0bc2196c2cb88a1119622323cec79d0a5e1e9288fc37b074522ee2f38632915b179c3184849909222b445d511d8cb60af488dc8a9114544660e5804504e6078a3e1c63f038e1f0a40bc8171196210a88bc2c10fba22a646688228f870254204865d11421f0c40b823e8f9b1f3445450f191962032120c095081243c41205115839601342ef81e8902317041bc803308120e2c387865e8f8f1f1c4085113a22218fc40f88958b2e1f3444a444f86fa018422785f1076d444631f823ca21f19143238544a21b0af4885c80d11962082884c6f30e45441e04a823aa20b203c40cc8cd1031440e21987daa2030dec02685df073d1fb61bd804d0bbe0e823e5c50d098907be0e281ee828305043e587ec8867232c40b442d886614b421650ff914e1f8643e87e0a1fb1f7c87dc8bd108d0bd637982f4a1f3072c02685df03cd201e45e8806a1ef171401a81daa1eb19440558250a1e71f6c42180bd027a0e2a448c7c71122165a878c65d102e232c45050ef8aba14242c4468984f21a16342859b0d1107c60e3805503e143b646f87faa1d7175c3cd50e98de61c9a873cfa505fe3c521f2c05307c92e665d28ba30e0a2e62872c0ab0a89438e397874906d2230c462883a918f231c429c8b710a543862b985110922162231ccad115ba17f456d46378c72166431b4e2b840e07fc71550df8ae6144c2c550c58aea431286ec3d1078e13e23bdc3290ef31dec3bc85b4a17342e40d690db82fa008a1f2c5e303e50f7e1f284e107bd43661bd84bd0bb60e8a325c64d0c96151286bc8810c1b234c435460b8c1a164430550d58312434e43688c50fe543462a781890afe433e3f890cd91a62202433cc990cb23272206c3e908191ece2bb84f90f6615123e7c7cf10cd135626d84d50f55432e2ba83ab07d611c422950c9848a0b1c15950c78ee209141988326a18b0eac22b50c38eee1ef2860c5730906157c2c350bf8ee21e8a85ec30506062aea3ffc7ab0ffe2224473432382ee0c3a190c3230a860c8285dc5e10c821a5a85cc15502f606b233bc5cf0c5d199e33386770b6942de33486790b6942d60bf81a6a16713cc271808f07c142c60b88089061102862b584fd0a92160204ec09d01421512857c12b05e542b60e181d69bff42b4018802b1bfd42b674880271c51) (ReplayFast.packedGroup 6 0xae41b58839107a234c44487f1110e47bc050813322e92f3e2bd8bcd17e2153c2b58bd505720dac41e8889110e02842c18bd108da1c6c2b29201179d2f362b585052462221c444883d11922f34978836b05722fda5e6cbd517b217fc39787489263153c5de856b091e4a6c5a08bcd25e22fdc4988be0979b153c2b58bd5179a24c615c927b0af9123e247851b1261214646288509263123c96c8930a2eb487c5f64931a5362ef449892e9178524c65dd917512622f2a8bac343179524c63b492ea891f2ef494d8b41091e137c27189310ed647721b0d2b906c124c628c893097e7222c8f787f990821fe2498c4fb0a2a143c5ee856b0a9e2b0c96f8bf9126624c45f08bed2462180c44088871106234c44488c50fe220f4464885123de4bd43a4874b0952135c1e1845b25992f769738bdc95874b745e6448f977a4a6c8ba8ac317e6123c5e14bf3978e15ac3b5857725112f4e0a881af011605c2561cac3091f15842474ac397e22fcc5e9856b0a0a48c443f888711be222446e883d11924bd45ec8ac3068a48f415b849325e54bd696f836506822b2a979cbd915860d1439787af0e921a2c2fd86e897e32fc45eb8bf925e31da41a192eba5be132c8e14bf3a5d62f4e5e9925117e54bae2b59231110e222441e836b056e06bc045849301ca047a8bad2eb0aee45d4977c1bd23154a963b592a4a5db1dac970517596824a6c5de917517854bae5a0929b177a45d49758bdf17c22f34928c56f24a14b9e9738bd2a5d72d0494d8bbd25d64ba497352518ed24942975cbd325d315cc2b084950b0d4b9e5f88bf30c06141c3978769068622fe3a488bf25cb237c2b788dd0f554b8e2b9918aa2eb15ac8ba85770ed64b8c5ef9289a462221c444883d25120d92971c56b0a064b843968bc72462180c96d52e18aee47728bad17517be2f845e6850525bd45d62b5850325ba4b7c5fc8933126248c44438889107a0d941a08acb22ea4b3296fc54f0ad60d0c8e88580905322f441452dd8a0615ac5eb8bd92462180c39792dba30e1d2296cc76b25af15dc39b91dca5ab44c427c52d38a9e1da4968c177068e468e8d192cf899a132c3ff5175891a06bc0a8857905ae03940d2817b02fa49240b89175022d4b360d781510af20b5c072811f034a01dc040817b21b54b2e0d781510af2039c24081a50a821aa422a52c982a215e429880e503494b1e2828769068e468a903c579075611f490352c5815e1042961c5790a620d6c0d344ad893212b2960c5790ac214540d9858aa57f15e419f92bd81ca06aa94dd29b0612466e2b981bd233547a62b891e8a577136c3a452b9a31a20e295bc383210d22ce46188c511654ace0de90e0a553143490f529b97864aa494d92b317794ad61c183c2a5674acc3b88bcb06ae4a02959c54f02ea15c41a291e506c94ac609e818aa33304f48cc52a9a5522f0a3e4c00710fa1f22955c77125554aa69548bc6a4cf1aac35692668987127c2b284c2a55f0d141b252ad8116124c08f52a9977a4a6c2b89231110e2224464877116824aa495685770a0a2f1415c85ff247a1d2419f872d0f754ab65e28bcb05720d1491e52a9a5362ef45a08571246221fc46f88871112232446e85050ee24aa45e592ab86ae4a5a944c33f25114aa62b8872f068a1ebc3a4868b0bf6180c16b86e909262efa953c88111a61fc40c652a5867e4a5a951c5190116048408f809b019a011c02183dd254313d40b84871911221c294fc6371eed4a762b98515037a162a42fc8df10bd483e2b981b3241d4a6e9468ac0a5331d649049192a52f15dc94452958a4a147c0c5529385fa062a90fc49f243d4a4624c8501027a1c2c2aa84aea403127c900517b893e45ea947c56b23a248c2946c355251715e40d7917ca5131a9c3de48b5916e22d280dc5670ce21e6a801c7390c1e1d627c8d01b1f220bec801528789f21d6431383b6a50b159c3cd5283a4620ae493d523d8ad648f225fc393097d4a062bb87370f75487e38d921ea4ff159c3d0527da46249ee4438889107a0daa93cc83f06d111ee23d90c4a47b48f491851858ae2461293bd18124eb1d1c92ed25d11a11ffe2b787fea4e7492c3a351c38ade470a938c6fb0f3d49be3ae926d8e0e4652935c3eb0a8949a60a18022a4cf1c7c932c7170b69498e28280a10e164622930c13d0aaa1c2c8cc525f8d263d7a92ec8d3118146ce38391b2a4b71fdc44488d8a4b31d8c92bc7070f091ffe3ff8196a4ab18dc7ad52358aee48d2929c4990e0a12ba928c72f0686470a8f4d1e9032d460e8c18366a49f04cc0c5524d8a1e48128fcc0cf23f1463e2b5918f246148be2b9922ea49718344605249810201dc01152478e161d1a922c72f235146562b585050a9a4652418c8d31061490e24c838309554906355923ea37312642a480a10e1646e291fc73b0e7a16d291ed1cf06d1130e28784c2a4771bec3a3448f8ae6123c2888586907f210441f523991ca219645b8864a46f19c4246842ea46b1dac3dd52338e0e1d1a918c5050a9e1602917c4950b1942d62bc8359216948b6283922b8bfa1d222bec50308de15f2914c5ed0c65489e24084568913157c2448586a44b186c2da92238cc21dbc3cd52218ba607921a5c579069642d290fc5650985487607490caa3cb20dc41e88df11121fec44391e5032d456624f91589003)) (q (ReplayFast.packedGroup 6 0x1abc22a486b90d612aa99cc769266f1cbc3d54ac38df62b0a226c64b089a0fda99ac3ab08a54cce3b7879ea6630fbc215532f874e10fa996c4d70e854cae289858ea653144c2c3532781d21152992c0e9023d4c8e86b84aaa6431e442a2531f8a9e16040ba931d90fe43b40ca531ba2fe065298bc08d262d4c668e68580a62f145c316921ea62b12b430688810b014c4e1c184ad08164c4642c886ea61f152438592f6a61b12b430688810afd2f662a8838317b212b23e7c43d0d921f3c45c51f9887e47e4208484f8786213c205530b82aa008a984c72f260f1d743d55305a52a1e12981c35b25054c0643e8604a5ff176c1cf52fda49612aa395c3eb08a11c96395859d0e494bee8a090aca5f316fc85652f78afe435c25752f582aa04c2979c76b0f79165e3e48596a5df17441cf52eb8ab6476a96fd2df0e8548c64479231258e0e0437d84c6a5d3209c15d52e7a30e0ba296fc4d707854b1e2fe874aa463214444785fd0786135c3a452278ed61ee2912d1dd0f71484e1f4843ca3cb102c2918786a35f012c1cf51ab87d6114a8ccc693087945de0999204a2b700f402084c0a2af016c27c5113872e47da888c1330989441e2ae858690ab102c21e885f10a943de3079224a1e70de487950d1838e444a120c5c3048142e62aa91989c5715348d74bcf8ad6484a46fc56b23c9234e2bc90b8919b15ac86848cb8a322f3a462c179258d230e2a491aa917b07448bb48b78aea489a0ebc5cb03ad22be2b59230915707148ad48a38b86455a44fc2051c550f9610483e49113071c8834841838e44422c2c1c321ed06662b8819883db07140f642e98ad616120e4c1c905d10bae0e482ea847f071c11f423b838e08ea11ec1c70479090e0e38242870f0de41c3438986f20e221c5c3790715076e0e181da887f15b421f44af893212ba255c499095512c624c84b08b0715ac2c147ab8ade1eaa0cac5710329066e2b8819a8f5b15bc3d647a98ade1ea23d8c56f0f61110e2b68442887b15b421e44418ada11020ecc1c303b107560e181d490672104419482d908220b243bc88910ed1fde44487f6800f22f400347d5917a1f5243cc8cd10f1211646688448fd723343f54805919a2012449c8cd1145216645b8858911f231446147c591a61f1242bc8d310ad21d646f8874905f237c4174835906a22ba43ec835113d213641a884c8fcf21f43f347d790fa1f5a43dc8cb11551f9646587e48b2f224c2cb4879911e165a293c87b0a4d21de43c852690eb21d429347c590ee149a003c7c5000d4b762f181f3838a07ca2bec56b0af9065e2b881968aff15ac2bf52bd8de604b417952018a16158c900529b82a2069a3d7c56f0f5d12fe2b284bea32f15dc8cb521b8ae6486a5e9c51917a54a263b59296a3e307448f8517d8af245f28c5c5772315171e01b85c6a2c3071c8b050e98bba43a217ac1d105e9430e2bb90c283d7072c0f541e9839607a21cdc37b07350e861bd83a08df3128c37c4131894a04c20f2c1cb03c9079e0e581e683c7072c0f141fb839a07ea2c6c5730b19162e2b9858a8b1315cc2c445878ae6161a263c49f098d130624f84c0898b127c26243f786fe0fda1cec37b07390e7e1bd839e88a715d4229458f8ae6163a1dbc37d076d09460e7825088ab15d422a44518aea114222bc57508ad11662ba84588f8315dc3e047b98aee1ee23dec5770f790bde0e882f685e7074417942ef83a20bba178c1d105e106ae2bc81aa834b15e40d241a78af2069a0d4c57903511eee2bb87ba8f7f15dc3df51218a224482941c76b2501482639d9208a2cf073c8b350f5839e43d2860c511218149f60a78170835b15e40d6527b875a13e2910c46d0cb2425a90fc3ab08fa0f8a8f3c5170c4e1d6227dc54d0eba1cbc27d44bf893e1c7c25f51978e7a465a8eec71f0e2e47628eac661247d46d62f48634a34315d41d584f8a2eb15e48ea4bdf8e1e2f7a890c5730abe120c2c44847a242211a85ac55b23dd2f5e3878bd690b7222442d4bdf8932156c5ef4bf790e22362244c5730911213e427885697eb05d40c54bf18ba618ca5f4c73717b92f863ae855b0f092f7e3c2813d23692f762bb877723412f6643583c281b3036406f802297af156c8cc4bd582a242d22c0c56b0b012f3e249808b02e213d41f144fb8a0a13ea5e6c76323292b1e2b981b322f92376397875d0ab6234638384fa8fe31cbc3ae855b0a021c1427dc7471182234c4688784891f23742478bbd25361fc427d851b0a2a2f0c2bb8b410ad6153c56382b924f61602563cbf517aa2b1c5e74887839648823f8c8dd0ed61fc494085770e6e1ee414a8bbd16824a6c19a888705724042443c48f17891fc65de929b091e23743f88bc30ff7158494e47f19682153c2b58577179a2b1c5e78bf506d620dc41c883d11be234c44487fb0fe2221c8f7857d0b0204cc5ef84cd17a646dc5644bcf8ad649f2563c56b05722fd49188887111220f41b2833f06822b1c0a881af25792f362b58bd725062f52561c133240523765de929b16822374561851b0a2a14645ee4ac391ba2f0c2b992ee9263180c3a448dd891e2ef494d8b411262146c2878519158623745e68bf891bb15ac3b4834325be132c27e87ab17d2237415c91e68edf1dbc3b685b49263153c5de857b091e4a6c5a08931179a2fc45e792f117ee) (q (ReplayFast.packedGroup 6 0x2854282882d065e0ccc2a785811102463430692910d5605dc5dd46ab8666062c099892b12521aac5e0482d86662eaa180d291027a21cc4168300a9e70bec796430d861a3d1aa12d4250e9148d61978333246a2eea7c0c2091f0148d6a798333246a138c971876b0f7a2f0c2828a1502ee153c494892b17561cec3968303168253d45e291d929c249845e054f58a0a17fc96d8580a9e70ccc9418bc6a9e308940f154ef8036051aa76c01f004248faa75c5d903c953a60218146a9cf003c008923e8323512c8564187830e14840c854e58bd21cfaa71c5050b0153862b2866d0e3e1e6aa6fc54b0afd53761a994aca9b7152c236857ea9b307340e58236a9af17eca4f54d58092013426054d387260f82a68c6a509021ba2a67c38d289148963d092250f3d4b9e22d82e8a457141423792e724555336219823ca86b50d444054cb8a9a15faa64c6af2185531e284855d0b15531647288652331530e2ea8722a9831c8c2ed84c0a97f14bc2988326a97b091413e46ab8aca48d43b584e30f7a480c355871f247d52ee24994b98c560f8aa5bc3f3004545ee285917aa96b191c1fb54b38a160f8aa58c043008e1302a57c07901c2045aa56d49102ad48963b591d52449436e2e68236835307d4156415781b252440d581a902ae436aa55d23f0f7d52a606d80e10045020e0418079004507ae02281eaa94f482c920c7bb24821ef2a52c59d05e146763bb919ca947023408f546b90fa202a0dac1b528d552863b4942ea93f139427a83e0a93b121c1ef549b885214fc80d54998766038c2294ad595a6117c56a54978b7e42b48a781f2a92b16ac3935449811a51221b7c36f1ec5524e7a88ef505f23ccaa48c17b02aa069aa47c70f118552369e98386a917124c09052f582f64bd2a44c74724ba1e2aa43d1890b0152161228280a907159c33e87a0a903181c037947f8fae2272a3ec17b0a8951ee22f947987d211029a5c501269551de2809260a8eb0914190547383020bca985c1572615466623583e9074e4662a2ec55f28b951c6653870f181551be1a48374a8db1cbc523546b869e51a607281aaa6c74d8c2c584e309ca48329b1c5310a5e0d4c9b183530f75519e1a781aaa8cb1a9c37154638a225186248858ea83f0cb4a0f545f8ce61e72a2ec48b0b19516e32c87630f0d49ce93984aaa8b316ac341545786a21efaa2ac707179949d62a69274a8a721dc46c545186a20dd2a27c7750f81513684d904705f63eeaa25c8070fbd5126315849307bd511e3978caaa4eb1c1c93a54458e0e1c1461654438ce60a12a20c5a50e4d50fe339827ca87b012c88f543b8a3e16021eac3d5079213e2a1cc5eb0bd213e2a1bd24b095d50d642b8410a7ff173c9ff5433838e075aa18d06b207a0bec7d45421a8423d82a17d40b0afd07ae2ec827703d54db6280870b0aa24db2a16c383095950ae5fb9180a8531cbc64b54278e8e50968c3857e8f1323543c45423813208eaa10cf5105f63ccaa0fc349283b0914193541b848a09eaa0cc501282f1c142a9936ca82b302c3828c0ca8270efc7b45275a4ea496240cc819104550460bb855b0319503e28288cc97eb153c5fa53f98a9e4fe4457540d82ee06328d3c75d068e4bac8d387aaa8174b9443f50d7a1ae4a42a04c5670ce210a2a03c7050e8d501628b862707b5500e2aa93f901414c4e27f9312a803029401153ff8b9a1e729fec0ef08b14fee3ae8bdea7f322048c68bf488eb11d422a53f786fe15129fac6a70f7d4fce1a693f18d4e430a9f7c5490afd4fb63528450a7d71c3c8ed53e98bce482a9f3d20b0f714f960bc83470ed2468a9f1c72f0e8d4f8630c86250b694f7e2ea93dd8c8616d29edc3510f754f6687e8386a7af46ec2a98784a7ab196450c53d3909a202a9e8d20323ee1e6c0a293cf8bae0e7a5ecc13d17b1218e2fe85070e5e0fa41d38693087a4f1c43153cd90be10fa9e5c175032d4f261db84f8a68f1d8c43a48e390c6238c9a353c7911e1d229e2c70f027a3c5a9e1d0ed10be4df69be8194a783173c33b93bf8b4a1c8a9dec5db07354eee2808bd6a3bb1dac2b2850f240647743dc84f723aa05c411a822f0dc54ee65fa93b7a19e16029dac8c9276747d42c053b18de21c8a9d7c6710cda0e7a9d6c88f0e8d4eae3bb87c0a7530eac22853a78cce1dbc3cd53a580fa054c0b85305a31a46ec98253a38ac6481426086fb07024b7a9d0c88f10a24b7a9cfc8d923ea160a8eac66d23a94e761f48874a7371cd437c539989c613dc0b853978ce212343755395808e0e729c9c541085d4e461d39212a61b152427e846907064c329c7c0d903594e3635488b6a71707d40335389a3ae15fa9c3c76b270b1cdc3dc53838c4616d29c0c5df223d4dfe4328884a6fb136421f537b88be484a9bcc33f0d161f029bbc6ad0d5646429bac6430d054dce38790a8a6e30e0437d91f6a6df46340c4536da4e612ba9b5c047073d4da65fb8780a6cf10f491c87a8a6cb1a9c3e0536389ee069a9b0c53f08614d7e285871d072647da9aec0af08614d6e42c87f4a6a31cbc9a853598eee1eea9abc76f0a894d563ae87a8a6a7136c3a353518d261ea29a7c5fb07c14d361f685b4a6974a443859272a693199c1f68428a68f10f49a2c5230f514d0e29287aaa6830934193533f872a0f72883c509220d4cf62d28720a677) (ReplayFast.packedGroup 6 0x423aafec90b121e008aafdc15300fe05c2939c5070aa20e0c3859272abf31cbc1a291a8abef03a499ac47d266957d639787690d264d9a494c76b0f7649042718928abe71cec17947cf8cb217f423583e9074e1f3aaf8c343148d57be07486af08ad231e90194f90df60e043a588c70785528e24994a2abdb11fc2c484e109ca114c2a081a4a85b1544a1655eb8d620abaaf4c34315ed52be16794aeaa7b081ca9e545b8aae516a987c505261d4b1e28192c69c571c3c71555b18c9256c20fcc1cd03f134566858d149a1b119c68652f78a924bdaaecc20b2a9146960ba91a4ab5715dcaec55a98bb656a2a80c5e72a0111ce2af8472a9fb0544a7e550f813e543aa78c03f29e1075e0e181d6914700cc451434b82a20d2aa7cc5092b554d8e28a94f8837306e49b153298ac24ca225fc50b097d579e3b48343266d579628095dca80704f4a0155e38eba0d148d154b788ae11541d994b68d9f15f42378885116a1b3aaf0c1bf298d0d2e0d8834aa273127c89c55df88c60e9c21e444d8a8a029c22652778e5e49da42ac3e910a957765eb852517bd576e0bf81a4aa5b0fa4a9655d989420df428d873709f1575e3b488e4abab0d4435555d38242574608b95cd81d2125a49ed5cd127a1c144a255cf8b4e167c31a8e370c61573638587071391572e0448632ab930fa447255c78a1215748fb451186f60df42d3859f0a2212441ed83dd011a18c2ae2c7052149570e1bd85b10b3e143c39191f6a6d32fdc3c150918efa1512847c70526d13e5684790250d7242420f3c22503cd3e1e2a187a0935326a44e84e3789264fb244fce231f2a227c7c3820b1c6d57061bd837d0a320f82adfc3472b7b1eacaddc4db032d50262469408ab731dc43d049b388b65014a0489a59366117c23489a4936726cc23189a2a8130dec1bf9408a7db0dec1be808b0a320f727e5c48106fe0df49f64f959c46392c7ca82011f9550161bd837d280956de2a492a727dd56d6113959eab67143426055b184b21a0aad7c9bf13620e0c4e743f381ba0fcc22955adaa5619fc32287b8a6d3154c9b484aeab57157426055a9897a0e829c1c61727051e0e3c1851f0f15462e28a918aab4f05d48d151d78b06475c0cc55a597962b041a38bba8747011c2eb83a2ab471a8c34e85b4ab4307440e78328aa77194c2da4d6980aa54ea1f2c1c507c935966b28d68a9ff0114a7f559f8ba601140f35153a2a6553a175c6ed05d556766d38b40ab3708345a055998faa206aac4c2212b11565e037941d8fae20226cfc6330b461a0a6b8c7e501ad14de29b8535283935966b28d710416367a6b2c20d1ac9565615685f30d6136be2f981fa9b37440c8b041f98b4e07e40114d699b3635a41078daeab2717b40fd405780b2015c15855919b2a563e6d1816b041635caac6cae518ce0d1c621558b900610cc8b047c38b861f0aac4c5ed1b4b01640fd4d978c7e08fa6b2c2111ac9359e6b38da51ad208046cd4d679ace07fc1028d649acf359c1058d96ab0f18f432e50bb886e42eaac2c8190581369eac295871b2e08346d35587840e07fc6cf55859b3636bc1018da4ab070fe424b55818772125aabec5792afa55fe1a2834315c555f62bb857918aa0d0457b557ba89602d2abcc7e1016955de3ae91a283df0af441287c703dd4b462ad876325a155860299560aaeb208c15f5573813208faab8c05303e555be320823eaadb1af42f08606aad712f4a1e556980aa5582ab3c05503e55336a668802aacb43c40f655638bce15d42bb86430da21ac2ab0c5e503e5557e320953eaabb1acca95555b8cd616d2aacc05525b9555e0ba854f03114fbe27e93ee96ef2df45bc845f16ed555603795538faa2092aa8c87d102954fe04c953f0575553e01881d4aa9b14542c5554b80660e1c87e80b6aa9300ac8565547812a5502aa2c0312159550e1e79100aa83190415f953f903208faa9ec0550bc654ee15f910b03e554e62c885950cb954de0379535909a1f62a99c095047d54c628a952f837a486aa96c3a708c610fa693c5a50e2a19da68acd151a1e118c6934d0b88da342a686c46108ca3432685c46708de342a68ac45f08d23452a95c6430cfd54a628685650e3647da9abc56726ad549e1e985d100820e82a92c5cd0baa1d62a91c50308c615faa90c5032995547e28182e88cb716e432d551d89020b7c372551b899213642bf91d7032d546628385fd27412396233869310ca1ea426584d70afe4dfc21e486591ca239c43291f5087a13242bf55178a1e02040a28170a3a3153c8e88580aa2b140c237942eaa2701042e883d3073d544632485d904be1a0aa87c25d008a0332a86c9010bfa23caa85c25f29d5542645a8884aa0f15942b3911eaa0b0ee43174f8194da17fc5004e33941617f45004e239c46083410382111c41388e711820f040638ca711cf811c45540e4a4894b247d5406368916a9353274c2fe89a8a9ff17640f34e83806a00e40188e8293832704a7f89ab08da268aa7fc46f08d226e24e0c9d1135211944e052f789fa4bdaa7ec1b1034d53ee6058b430bfe302291ac16306e91aae16986ab246911ce2398586a9f306fc97154f78bba0792180c70b06014e269ff8630a46b06ec1ba50eba7120652494c5650e3e43ac8fb46aba46a0ccc35581bf178520b60bb90b88d570ccc9418bc70666)))) (q (q (ReplayFast.packedGroup 6 0x14142c0919510fe220444185251efe43b48dd888f0f061d1c26d81952d06291ab7fc2451e8d5bf624986eaad07033c2828581111620fc1b582b7110246341fc818d015e101c2048f6f1ed212cc25b85db2d06045ab55d6f12d565924b6f94c72d615be67a78e1f04163cf2463c5070aba14243a588c6ac935bc438385572c921414b7bc5811106223cb68d6d10e8d59263bb96f10e0e155c1af87412d560cfcb7b8a3f02ea2f7427184f70e5a5be435396fb0fde1fcc8c690ed111e20e43a3836b099a0adc5e1964903295bee0c5813321615be64b3896b10ce49047bf85d51ef55bdea6396deadeb091413f56ab8e0e5aac1b296f390761334b5f56f1ade20d7c3a08a45251e4fe41a28133195658345ee56f1adbe531c64e48c7918e1fcc92756ed8bfa141c447874b09ae48b2b5cc139099a5ae2384c13302e11bfe15c836a827315640ba872f068a5b2cb5c836523861bfc384814b029a20dc41c883b0ece472c8c6888f0f5e062c0c687490bc204e4b7656ef892a163a429c46b10a55ba63a094152dd15bb60588596adc7140438596e2adbf5b7c60296ed0e821c943838f7eaddb5b7c64a56eb8cb22a5ab6fd6df0e0a5ba63a096e58e4a3dfab6fc7412dbe5b92b73d38107c15b966068501148a5b8e0ba90b8adc31d6c3dd56df8e165052b6ec34106c95b6e1a08bfa970717f45c156d98bfe17f45ba56d787065b52429c551070617f442956d58a02154425556c5907e0d92a22c1532d0130d6b62944518695b4e2eb839a90a7141c42956bd819e5af2b68c72d17b95b3e16f948aad9b0eac23e9600ad970d1439792e506ca13349d6883aad930d74b63d0431e420be47d856c5a88a1c2c6a556c382f20d04b6184cd23095b0e1a0817906ca4614b5f883aa5bf1f1c3ef52c5913e2d02437c27d04f619549624853895621bc306885311824b7ab60c5ff0e89194632883f6a6130d1498456bf911e4d4a427c3a7109d5af615b81169aa30d5c9f84c3b8a1245623c0cd510f0230ea8a4c37d22915aee8dd8782ad271c1cb4956a78ede5a9ab5cc72f25c94dc63ee87d28e97223c428874b26e20f0ab5bc2c717795ad626787c4ad67173431756b1868a327a406c3e500a62032b57c3411899459e07081f5059e52bc8b382b0ac631dacb1892ecad5b1c7c90156ab8aae438ab54c47d2189559600080532aca1f42b53c7a10f3e1c5c85b56a5811a0f8a459c74511661b22b51c3e910be21d42679212ad4316cc391569f808a59329dfc599277d5a762cf85b10e4535463c0870b1aa15a6e8bc81faacdb1664b3656998b4e16c439f9618a12316c42d6837f21215a5e2cf85a70c5d5a56a1c862ead271c1461943fd8ae205e43b183fca917022ca454db99b46360c17c8db8a70301349c053898e5e1da41a388bea32f465c9c45691809207a2b47c3d70c6d4c9623e9324ad1b04ac17b568b8aea1ac2b44d43922d55a1e2248496ad0b1bd439f566ba5de59acae35683879e456c1cf5681875e44e2a2cc59d28b1104e0e581cf04f5103e207851d082559fe6268347193d59f607081f505612e0e2ff8b82a5df0f34977567b82560c92b3cc50124a559de8478c8eaceb17640f456738c9219fab38c5cf277e18c2b37c5cd0c5e59b62d1867eacd7173c6938722acd3166c2d58722accf595ca61566584ee1a12b31c72f16c95986023911eacbf3df47a786bd1eed59761388684acb7137c2a256598de6513ab2bc59d0b5619fa9a3c571268d345e28085071a2d595622f94de87f70fec43a40e381c6047ab29c0e92189521e3839486aca303a408e424b84960c9ab27d11507bd59362ee81e8ac971dac3d05649819e591e12282b2ac8b12043549326ac8709141575641869a430ab1fc5050a961c2c991563da19a476ab1dc7050e0e3012b1cc6650b6958de1a893f4ac6b0d1c99c563385aa0dd2b18d1d50f4158be22f8cecac5b1cbc652562b92de25cc011562987560fca1fed1bb0c1a155c280870509560ff4435532388d20e0c991857ea89f177439150e5aa56513c33f4c2f8aee1ddc87283268f031c143838c2e87fb0ff43c054958b365252b07c5fb07c501e603c960eac4f456c0b85625a4ba1d12b11c5fd278d55fe1a08c54960355fcaf48b00a1c70d948c288390a4a46ec92b4369868a0da426690e2ac43477c3e052e5868a461429291c286d31cbc1a2836923d220dc29292e4ac3f1c1cb0ec6590f05586e87691cb0332149499b4cf98bfa3182610c72f18cd306661087070e0a3062610cc210e1633e2b0cc37d094213e27c0c5a10b5218bca6c4e339f02180c71956178a9615f2b0ac577093e15943b5809cac2703040638022a4fb143c0a1927cac2311742348a84a5fb140497e4f1da07e3c7417e9078ac1f038416781f5023e019c1d98496ac1b138c27b90b0ac1713742758170ac13053c098560782a6019a9c5c0e1075e4e2ab02c3830c06421ab01ce6520f6083c7d855cf8e5e49ca87ad0f505661aa434e83f6a543138495055c18116573cae055e9868257a2b00c3e307ba57fe2e8911ea48f14640b8808f061123e6280924690d712642a887c48caf23e447d802280eb23c4477802280e721ac1e1400180e6000403a438588d6195c1c2840a8e8b1d14265874aa4731cbc34987af247251e297ed2fd0e954d1e0bc9346a9af0e04a6b508f8a02) (ReplayFast.packedGroup 6 0x4e328fec133015e555a8acc52f0f75213e1cb884f18c93dd6057970a909f1d044278705094e5b9267cc76327ad213e1cb8c5d109e0e5c3a08f7507de315c1cb874122b23dfc9e08cf91eed45663838bfc87df121c1f74f75909e54c41cb8c5f072e213c3a0848d07de5c5c62b85070ab605d4a5c88810612463404482e323fa04827b8d51700450fbe8bd814507dd343e33a82df05090fbe9008d0f07de173cb5043ef8a1e158c24f917b071a022c9d8814307ba13b48a4809d07de5bfa60ec6fb2e4a481260ac881231a2fd2427c39718b25c441cb8c15109e1c1460e8f7110a6318260ec7050a2a155c248808b18c2196460e92a12c1e3dd260ec5010e0a30727bad2a125ce0f727b8c39718ad3076099936924a5213e427839718b9305eb6088c12376587a60ad2fd2e21213e1cb8c59072e5c443a090ef08b6124424a847f109e315c63086590bfa305c0a2966b1829305e2849159278230567ba96671ee1213e2ab86fb0e0e571c1c08c15183a305c32c85070bfa0fa4427572b85665ca602f81faae3749f40115711872e1d04b88971b2e52337c60d86590e0e3decb338f7eae530e5c28294b9110246ec62c961f17f95c9e2eb85d523ed5c6eb88971aae4b04cc5fa5711ae2e0e5c62f83970a0a52e443f8881110643b48c6888f2e4602245fe855b02ea1c1c0c69353015e5c440ca57238e820c22b90c2cb17795c7e32c8c58ae3b0b2c08b571b872e3182b52c4f309c618acb5251ab88ee46aab8cc49307c55c5e1cb8a34ae2b033c08e57138bfa180c5bf5711819e045c16f8bbcae1f5c3c23784631a6d5c3e68c84671a215c36a7d8744968f180c5a3570581125c12b85d6cf17795c2692c86032c495c1e46c91f5186d5c161718120ae0752a408b57018e0a2f32b7fc487071a10aa8afc06122bd5bde46c91f50af95bce3828852ade3124c1ee56ef891a0482b70ca9314e20e0c53f56cba8764cdab5ec0db022d5aee24590eeacf30d048e856518aa61c148ed5649891a10b2a4ed64906c905060928140a80f5aec44053ad8a02501a503ca8f0572281a9c8c14923094c262ab8c76a5fb1454b7752e787024bf28ecc659178905060a0882aa2a717fc7ad4a29872a456ca5894d5009d239e22e93908cc7477c9d543979452303451483970cc64c2447391f5180e30de28294b88cc728a43314a318aa659e21cbc397145228c41cb94c70e821c94b498f7e946330dc2a69153146133260c6819506d602bcb5e4a29aca24b9c1a28a2923b20d147b392510e5e332454d817506ca3d8cb6591c310720c5428f918d25263d52973c397145232aa92ec6030e89343e1c6808b293928a6383839706be59445148f632d860cdc19e8d0f0a0a52e48ca88811106222c3b091bb111e20fc3c1874506d616e4361865d114210cc11e96fe9a1f5ac48714b8d819610b25c0c74524ba1e0a242c4851a1e180c5c644858bfe17f45c04397890a0e5c6064cc3819604821cbc485072e330cb6d8bfb02f2301c2a688df2db9462609993f899871d04a6387252c763dfa1cbc39706ae3d9a395c49121dd0e5e3bb848514520cfc39586fb180258ec49b89350ac62f7427191f7072e4902395c72b090a5bc46034cb991061cb49d64a5184524462395c4850cc728a4a988c00890b5944242866323b23272331c4850cc61cac37d83412ca233245148cb90e16330c52893f902664932395c663090a5b0c6294663890a5944514872b0df61c2c8c48663193947669478a448cc71ddc63f897912f632545ee856309c61cb439d873d23ee48ac1cb8ca323b216d433183ed049e194a8c4c70b0df631fc64a920118e51cae2429651145246242838c9d18fe2f74279872d24561d1c65188c90d4e47d4a8f845b08c61cac645518997ba1cec39684f309c6121451491890e821414931874718fe31cc64a88c92e0247d49735189890a594464e4485aca21c1c87196c3067e12148c496e1189946263968c4d0a0a4624a5c56e1adc246529f8c3371ec14ec629f852f24020e349d885d5085142ce3ad9194890b28a4b2887072d86438c19f96f306be1d042428f7f26b20c24392873b0e460e5c2e790b31eee17f4b7b4485aca21c1c871833f090a141c5ee872d0e8e23248fa94b927e23262a5cc54d0b01121651496510e0e5b0cb79835f2dee2f7428c874109ee13cc396873b248e04cca0c84852e023244184816529715c06900838d0e46173c1ed448588b6121464c94278a9a509ab7bd6f118d95bce6238c792de314142a696f6a84f1414a135651aa625942b6fc83b111e1d12b28d651145231fab55c78306d61b0c3a250e38e0e0d9441d888f26a6438c2909184a6a713349a956518e0e1d04a6396e4ac935bcc8c25647888e13e29e3c4db278d300e1af8c02aa5b0d0462951638982458c9014a2986be28a4601c3371ec528a660196492de2155cb6f94c71452454e0ba8c072bc6303a514ca290a0a160443f91cb261228c2601cc032c92287a601d6492de2155cb6f8175298e301c282858110fe220442f918d2376063405780b122a6300cb678baa98072eac5ff82df2a5a300c2409650aa5b54b41f495df019e1a2c1ab9646a2a7155c1858f6318122eac32c87871ef61d84131826f04ea3d1c7a78f3d04860ae48a951e58aae4792b41d25b03195926b2496f10aae1c1cafc96df2d56)) (q (ReplayFast.packedGroup 6 0x4cc09c81750b0221fc44090ed10be4634aab80af177a0b64090811708fa033c0ca84d918b60fa4af75565909e1594287854b0a0a1dac03c92030df628d40ba858110fe220c876885f111e4d243a354afa61e2882a3ac57f230e5b029d7c46d2c5d4e9603c884f0e825c4462b53798bf61b229a0d12f2682008a9a4c72d09b6135c0cb8c59067e1f0434586af26f6316a973c07918ad4a960998188a457027406651fb80f2317a7c0c567090e0234900838d0e2e0f7c30c934927c1386e90184c70a164402463c23125cd1d2e39693788e1311bc2368cd08d9b20c4188466388c633b21e2c5d7223d04e603c8a34814f3cf40ff8f4080f3198c09c85fd0e9605d4b918507109e01e438485612a6214542c4845b08fe029c1a28958814f05d46078c81191a5b8c2ac83a7118e325a03cc74b0cc604e42fe86b32e4602240ba85070772213c2bb876b23160f144ac896b12ce5cb4b57849f0aca143c93e82cf2e6201e41cc8133028a029ca5780e1015e047c0c3845b2dda1fca1ccc50f274a13041cc802282731d2cb9186630a0e213c36687092a6248bc63d8ca5181225b44b881388e1302240ba8e1b230a0d940a484db107a47d4457972d193e143c3848a529c3705d41a296b1181e153c45793f92dc621fc440888b0266325c876918d107e143cab24a53a38647ec1b24a4d8092051a366d723059e5c8c3a5884f23160224331850707721d043668c991f0230244b9967927f25b8c627813319221594287927d00f25af49d284c1073258aa366c84f23164a943a581750cc6141c427874112b246141b285fb029220e441e9397231a47d4457972d18f2143c2ac96fa878b48ac39685fd02ea141c2a788af08de48ac43f88811106221452984db09ae43b48c68851116a0cfc0ca83c50f82033c034868b149a1b323a5c84f0cc6386c3a58a41275e51d42b095310a2a162422d847f148e28e44318a3aa8eb1d2c51f53c786ae4ed6198947480f30b3c044927d0a1e15948c595d32962029c0a98078a75f462c51f52c7ac26045a3a5ce1b0cc6141c4278a1f148217f4915846f2576135c441888f0e964b1c3858a3c8e97141c2b2850f0e954b6e02595a8a46311bc283856524614aee23782e89c37213c9178a3f109e386c955967a9c37386c427922f147d386eb9180890cc6141c0c992bb2afe0d7470d8a4712aa0f04a8f887f2396579c51952bbae46022433183b9109e1d043b58e1f25da1cb4b0692bb1ed2012cad493af20361e6c2b2839ca577141c1de83bf25b6547a885c2a30dc9332688581ec98d320d440a4bff89824bfc901487990f255d254ac3a72a3e21fc42f937a94a721fc44190ed111e4aec0cb495986ca46149e3883a92ab1cbc45f87490a3e4ed245fc72f117d23c61a0834514a5198e42786630ac254c48c590e111e231d4634895912aa5ae45ff48f18cc6213c2b090e1146d198e4278a950ee2198c478972319925cb44b3896b0116213c24f856524fa28a46ca82cf2c42008cb98c0db013a045ab97ce1f1e7a08047a0572d991e5856b718c06814f159424f85770ee244bc01185452c2a029c08b562181165882664ca3f11e3198c3a088f12cf6153c457887f1102222c876918d107e3322b3dd67b148e255e4ab8364acf70d1452349578a0a255a478c6632cf623c2664d18902ea14640458cc9216159ee457888b107e22048c6887f21da153c8c481750a32022cab2c17119930524664538d8596091415648f1909e2a54331938d2e5e0d5c478956500860124a0d8a14aacb2a54331874106120d5c0fe85190116583495093ab2aca0b3c10f82a907c2011c08b48f1909e1dc44788147025259ea478c519109e1dc43a090b12bf6053c478972cae5f0cc450a572d91de01d48979340ad7b5854b5e538d8cc62a5442792ab0aca28a43a0938d061128a628c814514514e36282808b06ae0b3c99288ef11e2290451d846705d2220c447938d02ba28549c5912f218d506e165941a8cc7198c63656cba49e480a4abc837107a472c8fa96ca8cc7198c51b8c75068a4a3a331c663146e2ffcb718c6a8cc7198c099972c8cc7213c2878565152a1d04901960d09821c5c38f837b146e255c947833f0cc55cb69fc8a36ada31abc24b562182a64e2aaf7c1170242033c22d843e952b5b4454a8c4d011628fc1a081790a3246141b28149107220ec0b8918d111e04cc8f793530aaa156437d8c8f240231e28fdc839231a4a5254ad6d10a0a47ecaf796792c4215242a58a94ac434f945234a95ad86494437d8a9524022a02af7c19306ba31541a28f66a3f7022cb108179068257bcb6196dd251e1bec38588df147a152c8fd55ef8a0a57bc2a78a1eabdf0d040bc858111be21fc44090ed231a066450f80cf2bdd5886427876b0a321d045fd8a331292252c94796e327f20cfc6258133097e1594901960d0e2e5882b8bc54f2dfd5c4624992ed2d4a0c22abfc3452afd0da615c85ff06d15c2e16b86a70ce212343735509aa121b32b7fc8df06c95b466368505188a59e451b522f8ac248bab50c6fb187559ae1029560aacb3864ab28f3eac1f43b48db55ef8a9e29341b354a385c6528a9ebc5ff05721b329d8c3ab2bdd4e362b2850b24061becb68536983a2073c19051fba40228e2661c4871985293615b91fa9497293422f8a4aa5cf033c08f525381d2) (q (ReplayFast.packedGroup 6 0x78abb3d75f06e2414abb2c72f181d5d8e86790b4a30f14142fe857d230e1d0abb0c8d923ea4fba906c1b102a21cdc906575fa03a3f6c103820503fe41ec7328fb12ebb00fcbadc5d303d15d66252849f028d4c863cc9320aeaf5d5c81886bb20555d5e35f86bd2125519e0a881b128cd589e28781452c4d5d5637982f0aea705440da575182a245d40d2811f02f64922932c56529c249943cd574f80a25d36013806eae9716e42f183c10d82181aba4c5bd07ca0e1c422880eae8f5d1c14f827aae8f0124b3a829f050136de4cd8db68883217c8e58440ad43156c8c691bb216a476c09996a0a983143c2b194c124095d1605090cd25d53bfe35293869d231ca4ad987229d07096c0f14e81841a551201bce831dfe3a0401b8e909dff00bc0198efea3d71dac8f5451d859a568c371443d916222e442f91f50b060ba428e84c908794e762b6854b27395d0e2b297418ed61e6a9a2c49f09461ca2221c35f00f11106221844109ae4d12af6c0e72bda06dc296853108a613d40d2573f8b9a18d2b9ec7530b9e4efc31a573b801a002417985a503f543ce2e1840921e501861df838680bb0174030816909f15ce624a932aae6f13fc5ef5735899646a2b99c50524e95cc62a78580ae5b05e41a0819883370d140cd57258c42185490552cf82f21da496782e88337472c876819aad4b15342c1557fa47e4bb2889c71d0a1a444a9c5c08d27152c06abf8b00abdb06dcaf6529786a24a5a255c4fd095557ee24996a49a2f141468b542d89fe50b2af1c5192bf54a1e8019286a747141c9d153d18aca4f42879c03321e54e862a695e297b3141c9d0424189fe2f620e3c1c7048158de39b9636ac7b1534b1e94b8ae471bcc39457118a9a48daadfc179239643b43b495beae0b1c3c6605703868a1a4c3d756fb86ae4a0ab6ac345192d5b0635795ba833706640cd852509a95af630a83ad07b556ee1ab93aa8f5f43b48e587ad0f5e1494add543b8bba1ca25e7c345106e20f45e791cb23ea50ec26a56b98c021b3ab3dc2812cea09eab14c87f0b05588e2ea8728ac1b09141658280ab530dfc1bd8430aaeb1d743c3499b894a128c179424d849a02b2471d0cb052e266a331c8e30cc6335a471c46f11c555962a685491aa554662869204a4c730049318c76a76311f49d854cf8bde1cfaa51c47d2c514fde2a69258a76f12849fb44758d4a11d29d2c46f2a314df64039544a69317f436452e781d211dc1f58454a54f19f43d1526ba932008a925c76324771534a5c9237a19a1e1a8dcc505181246e464852318682438a917d63b192a1c2c60644ab8a9212aa8fec1f52c0d11d61f58474a3f715d493551dd90be43b4292852326f9225642288988dfb1bf444a499b87d611c49d4499986ae4902463c62b21f1042608581090dd5218e16b9464909f1e843cf866d0e4d0ec61d888b687332d8c2ff8ca282731c2c948924b0e8901e603c80892e4503762b3923680f3218c03c953118be037403c8bfd146a435c62e40dd80f228d403c8863118e141c09c927d109e5c8c1cc8133028a03741f9c54f182a15fa06ec45b08de198c52f899b13320fac47c9499015e008c06e8118873349f42b392a107320fcc2a78a3487e7141c2bf8883246231821ccc50f09820dec22d846f0cc626641f983988cc711bc3314139918e141c431848d2e465c14057813902ea153c9538580a1c30b3cb8146cd8d9a238247cc54f276e555a463c8632a6201e462f886325ce121c03c87410a0a28d418481750a9e160443f888121da4634b9285190116491c950814907c6231c0ca48e388ce334a465d4cf0611218e03c884f11f2232c283886319be158428a918b245e16246738ce108b611fc3978cdd074e1a4cb1188e290c7477428a88cb109e462c2b0858908b611fc03c90e110c6319a870d1dd109e01e49178c6090a71c2c42948cb80f2213c465856121c1218e4318c5aa3bb23e48fd50e1a1c2315a510c2cb297923e603c8c59144223e42bd88cb00f258fc62e50d7a1ae028247cc07918b215ec465850500f211a42a5857f1102220c8c6888f11f228d442780791842143c282923a91f314142a5857b119611a42bf8079109e220c447887f10be43b43b58a3502ea23e463085fd26921d2247cc84f00f215ec46585050a9611a42bf8a350aca23e40448881231a21fc42f82e31ede120462d8953129e0e9c1f491dd23fa57ba510c07917f923e6441888f1102463428788f90df6480c0998bf5146923e692e8b52919701e462f93a500f24b9c62c95650a0a01e42a588cb17fa1604440860d25223172465c54b0e82559446580791842141452f846d0afe220c44788f91441232e045849306120b8ca2494a30c565c1446583a3287a1b942ef82a9046d559603c8c5900f2308428c8505109e152c51a85811102220c8c6888f247748ec2b297252405535e09993b8a74b01e462f8079274a022c62b53a580f24e9462c54378a0a152438594372d8152be2a793b8a74b141403c854b274a5c8cab28c57295e1604440918d29ae04ccaab80af177a0b64090845b2b51535e2a5850529ae1602a57c07914be11b4aba8133295e296aad4cbfd261e3172abac5050a9611b42bf94d780f21d04a6b924691f323e452d54d79106223c440860d17fa317438596d529ae1d12ab2c0792e46152c2828c572aca) (ReplayFast.packedGroup 6 0x153c04585192d9a06ec0b881330f6623e40ba80af0242116c2c1887f21da32248ee819509a64e7463e47b38a322c7c59390bd165a0fa422f889f27de5dcc43f83a5279918760dd808b0a3205c427d859d0b36166416d8cc301c65b3409995c10fea174c30e85cd0b9e17440a380150036129409481fb07ee21643d983c91442289c5254b21955e2cda54cd35b15325d92557cb3d15fe2c7c59383e92bad2a669ad930f285123e647c84cd1669292e09080af07ee15ec2b485450efa292c6ad8d59153248842338d291a46435c6134a99a3723282510c32d1441292e3bb94dd123e290c50f930f1479247e48f854f22e6354c6958d39286a353a3d9c51902e204a425285fb07ba116c27c94e5144e5cbc3d94a2786661e723d9c4a509f21cb42bd856913fa1ecca48885d8a9e4d6c42e48598aee359c35888591b6237bc6f98ded0d722e6242cc5350a520ccc3d144fb8376022c28c817101c60b6c661943d03d213ec1d683e107ba17ec2f6845b144e292ca1c85771ace283442c85490a962e22525c4a5028d289e2f685fb0a9e051c25294390af215dc6b3885910bb2d345cd940321792166b31935a89f706ec0f4808b05b6330c28c817101c650f4b6681330af6051c00a801b094a04a442c832d06660db42b4949110ba124cb6792ad2c020f7c057827909e613b42fd86e727ea13ec22648cd8e1e20b242ec1bb01160b6c66180e30af615a40fd851902e250f409986311496227c1ef83e108b613cc27689fd0a9e2174057811704fe092415183f70f7e15143ad88cd0a0a0fccb318aae919b2e8c5c78b952b922ea242ec9fd0af62a6242cc1bb011614640b880e3028e00540fd812b0252129400d81e905b6330ca1e81332b821fd442c80af119a09f4513876f216e19cc318968907be0f8422d80f709e6069442e4a27837607a416d88cd04fa57043fa808b0a3205c40718147025204ac3bd8cc3287a006c2528859015e5b34099857b0ad21c941ba833f1496124c332960107be0fdc2da84ed0bf61514904875b1642289ca188a2c96431c945908505286222fc6199765282e3102590c725286230c46148c2b2ea6117c8b94a4b8c6219fc1f086470c8a13b42a248cd8376022c16d8cc30a3205c4071943d028e006c25281290256216400a81fb03d25b3413288cd09262ca495644fb8eb613ec5218a278a0a51b43a488c923ea2b546a08a4b28325ccc5134ad58a0a537c51c44fb8a9e49d428288f909f64d6c697944689f7141456a8b210e0e13ec5ef8b30a4eb324c27e917311f22b545ef8b20a2e7153c27e93ef11f2220457f8add167646ec9f54b298dce0aac1ba48cd815e06ec04582db198614640b880e3287a04ccae0857b0fea18c444f83df07c2116c07b84f3034a23344fe8a99aeda247e2a78a9902ea503a466c76f22e6217637c86fb13fa217497b8b9a90bb141447c8aac90b307a40dd808b05b6330c28c80e32d9a57043fa96cf050a59ec318864907c20fdc2da867f09e613b43b686f90f2615123fac0e30376022c16d8cc30a3216842d4800f003e0c0c88f84bf028e05c225fc08b0a3213d4a4f96f10c61038e3fa82db037612fc0718975126a21641968333129251544bc48598b66073c0e585a103a209f4339872328411fd60dd80e30e56259a25fc0e3039607342d485a101160b6c1818631113e247a071c0e3081b0c0cae04189a83a075a071c1bb011649f416d8cc324ea031c06096132292578c18180e3097e1594bb590d90666022cb0980c701824524a54960703f24cca071c08b03760b6c93e92752c260c0caf18133018e02bc3958cc310ba2ca498d88cd147e06ec16d808b198649d4057927d2c26578c099885d1652031c060914906064c6c46681bb0e56022c16d8cc318f205d404581bb05b6038caf18133015e1cac2ac81890fea21640458519190a0fa4206841107025bc443348cd8a0a50940ba88cca84b141451c854b29524ab452289fd143e29043839474a6b71414a12531b811606ec16d927d24ea031c22d94a9023d356e51d845f14713566645845f18fd350653f845f15152cd60ba931b2aad2ca642e808b03760b6c93e92752c26031c0a980af19862cd2590cb2908be2c82697c5050a9a15fc441888f0e8a1c1c56640e388fa038a59ac1bb0606022c0da93252952047c956845b092234bc599cb1d16662b6459a8c17156d34be54c854b0a9e153453f4a9995d22bd454c83e915d52a6628294df1102215c208865915e1217604581bb24fa49d4b0995e3018e054c09980af05b6330c0da93252952047c956845b09222a6458f8b3b13ee2c9c59b855707d21964208885d10b21fe446b818f0a4a1e1a54cc0af2ce2356c6a08a991a5e35640ba855b07d21964208935b031d59c6057977915122a7c53e967115495de605797778a9e555cbbad18d1102160abb6cba7171e2e545d18ba12ce3155ca1a52758376022c93e82db2d9e045cbb683032ce252a2557cab715562af493a8aaeaee744540f485d307c1305e3838c16ace3022c28c83952a2e05142629671293d43ae0ba85050a9e43aabb8c1452951509e383942687e714141f9576f8a0a4c7a8ebc17523ad5db604581bb05b6045c93e8565145252a2b44cd672d12227abb5c08b0a320f741f0849301ee18c42f69606a86b0fa422f8659286a160abb4d6750502))))) (q (q (q (ReplayFast.packedGroup 6 0x45240619330861b3d9c1868f548c3b08041058fce8a233be417c8f54897f3ea478c82f920790c0672e83bf20b1074e2e7874d0e4506d635e86c3214d038e0dd82db01c60cb4a3740e387fa06ec0719463180d038e0dd946307fa022c16d8cc318f206ec0da80e30fea0c0cae084bf02660b6c0458cc307fa02bc18081d2897f022c28c95e302e2053cb094301a8c60b6c1808333097d0c0672e901104160c0225fcc8f193630d42a8851083a714640dd830328c22e5c5c58ba114122d245b68551027a4a440bb90d4836b0c0c1fe82db0376022c090849116ba06ec04582db07fa04842488c07060606d41999753011606ec16d812108fa124422d8117019e5b3c1fe8cc303a65d1c3558aef2cfe326c6428c79193248e464f41d3836a0ccc16d81bb0116045c18185192bc6074c3d9829b222a09ea0e9c08b0a3206ec0b8814f2542578c16d8303022e1fd4ae081b5066604841fe80e3097e0f340e9827b009e50020e9c1210922074c180cc9b147e0c0464744bf87c2445444f41b5811606ec16d812108fa124408b96cf060657041fe87f501c6330c28c81b517a6578c95081712c164e642b484f1029e2d7430e91152ee60784a4f800b097e06142d185a50bce0fdc2a294570ef9187630e889f03f60a6cb36827e8c3b0f343c5804f280209fa0dac15d036a187404581bb05b6045c181974706e918761fe830305b606ec04581170242124409996cf1936330c59980e3186a0db42b4815d0e4a11f428c80e101b6239442c885d00923a0c0a39773055e1294276861d0899216689881fb0bea17cc42c485d96ba217444f48e58252061242ecc350ad21c941e4878b04fe092415183f710b213a427785450c3b1d6c30e48598f7e59fc6e98dd509f11e2eb36916a8c3b327463c88672ced144628084af10da235464e91db189913ee288896a87fb0c0c3fa80e30376022c16d8cc32b820ff40a48151029e054cb0996cf022e0484067845b08fa21643c584fb1486187459b8b1f164e2cb427e857f10fe217ca3c86932baa2cf230ec12108b6045c067861c8f1714140dd808b05b6330c07187f52b820ff40a9814f2c262164090847d08b6045c06796cf02a205243c5857f10fe220442f860d10ba23948759291159923960678a41147628e4a3c86932baa291a42ecaed2ede28f242cc5490a96153c53b478b8a0a0b6c090845b0afe217457a812108b614142bf8883111e21fc42f8af10f1617fc5758aed10b22ba23c5c5050afe22048dd8ab515561c143c5485d8a0a0b6c08b80cf2ede2904441888f148a21fc42f82db13fa28ec51c8a3d0bfe21661f48705265a57ba27dcca72aca033c0a8814909f60cb40ae872510b22cb44fb93c515b92166521861d82ea4c742c144fb819e05440a484fb10b2187457f485994861d8c2b5817710b22c7c5938b2d28b60fa424c945290b34c7c27e8c928c3b330452784fd263d13ee6a78ccb1a8634c459b849927de0fa49a3887e87fb038c0dd808b05b6330c28c817109f60024063804900965b3c08b812108b61ecc30e828504fe2884199836d011614640dd8171026606d4151885d07fa0fcc42c8acd155a50dc57643fd95aa28e444089e5148a28f41fe8a3290bb290c28c88e50f7e13cc39683e10bf65cbc42e48e5ae5e247a30ec519011606ec27d800902e2012c3d982db018e048423e845b022e5b3c024813301c6330c30e854f11ca17ec2e6916b0b4a59b48578727066609ec0da941b053e1aac54c8b21144e508461f4a27a5a650845fd491f96e242f447cd2d3175123960458519037605c427d804b07c213b427380090f66012416d889f1986038c09980c72d9e045c090845b08fa187432a800d001623e4196833306da098c2bd8569019e06d4157818511ca113247cc08b0a3206ec0b884fb00920b6c06388f9022d23963ad8aaf11c923e616d827b053e0dd23d9d13103f617b41f0461d93fa227cb4485cd22d614ac251853b2cda1c9c199879e89f706ec071808b05b6330c28c84fb0c3a1ecc47c83c52cea19bc1f084e722625a244fe48f98f6618740dd808b05b61464071817102665bf45208a43143e27f4a1b8a3c8f67022c0dd80e30a3205c427d859b0c3a051c0da82db19865b3400d83f70b3200540fd8129094a04cc2bd87b30aee23e4b7e8a4b113e593488a8a2707be15a422d85450eee247c0578117019e2acc55c88590bfe34bc57a4ab98a9e5dbc26d94f523712ace649947125ed2abe2a7856b02ea160c43f888121da065426984db0f8a2d8493183e916b1292e04581bb05b6330c07184fb0c3a1464b66859b02e2051c00d83f70fea57040da87b30aee23e409484a50b3a04cc2bd95d50ad215143bb8f7b1496116c55583f316c12aae55e8ab90cb22aca47cc5990a3205c40a3801503f604a4252854f026615ec32a8679078a59d433796890ad20f7c2a2845b0eb6239460a858291cb2af485e908f15691ece27d85990376022c28c817101c6051c00a81fb0a9e187416d8cc302661ecc28293b911ca227c88a83df08b6124c54c85ff10b12396b318ab515664db4555485996564c3c56d47b389f616640dd808b0a3205c40718147002a07ec094854f0c3a167485782db19865b3409987b3019e047c956811708b602bcbbb8b3d163e2c9c85e8b3707d2227c55788e52a1e09cc3ad83288f67) (ReplayFast.packedGroup 6 0xe565e280b11482153c63083051942538c441888f2c5a1414071839518dd25b6520817502ee2bc41a58c4e8fe70c841938397830245421cac30316bd02c6058839518c20d2c51081b9241a313c6518c9919425c1c1cb439594820e5464c854f016205446a08c4f02ee247c099818b231a22044578ca10e6e146c98187f31945247e5e98c6f0a0606bc0a88a41257e4742434c151035e45d448f92488fe725bca5c96a50142140c6488c6f093e4684643845f0fe50e5e520855b24b230221cacc15016329044b8896d15e20e5464c886918c22e346279531037a31ec8c58ca30ec60e5c650932b298e518c23f8c9118de321c24c80b0971b2bc44348c61072a32640de918b072e2fa46504869872a32645208af102ea4d8c0df8ca32bc255345958c910abe31ec604813d10d2313c8cf93bb194121a624c8a410ab6518c23f8c6f190e21a4a1644ad8d5e1ef21cacaf124720e54520817512de0d443558ca3060a32842828c3710fe220442f91bb18122f5c383945524da32443c18c4f0a464eac34586af190e577c63780c301c648821cad23914822bc42a7817512de31841ca8133095a0cfc7ce93ab0d5e321c0c5918d110202842c195231922117c63787f3818631ea256c1331482153c0ba93f9031632843f7918d21da22049e58199099a033ca5c857f1946116c9339283052a058c0b2811e872b318491c8af1072a328c8c48a410a9e05d493386af190e4ab465092a91812324427e813d1a861fcc8c6886d110212b49f7838108b6117c5e28c7b0cfa2e32956d28f1481499e3b58a41270a1f0465083570a0a59e46275263a6ee4e1a8c4c76b148225bc4b9833f25061f0465088af1102183460492911922143c2b2926724050e56630923915e20e548c4833f26b23e728c4d1d318c10e56630923915e232448c48c910a1e29042a7817512de25cc956833f1f3a498c9d5868b0d5e47846439205098a31ec22f96a5152a2204637918d01160e540c6927d295202bcb8e8bc4a55b290493ac54f02ea5bfa931c50f093e25bc4b9833f1f3a4eac34586af190e47849028c7b08be5a942bb887f10be4dec1d28d30a313318491c8a4115e205d465088af10fe43b48c491b7032e313c19f9358a313143c26d9188a4732bc491c8c9109c61cb439b8ca12313141452088af1106223c3a386fb2312480c2b28ca30e0e30228c4d18914812d7e4988b5ea4731cdc6508a4121ae3022326c64d07ed48868ec8c7aa42b0b4c1ba486987d24d1c43451b98ba21d628ccc5990bce1ca43ac519789e60f728c3c51707c545ce2ee9690a2b31cdc8ac90de80c316f40304a998bca190454c44f5a1e210cc0f88595115513b627684e109ea139ca1c8233079618ca8adc2310c65455e0f995510c093bce7798ef1077e38326ffc02d1bfd45163398122a253173433f50eb8ac60e3421450d586b603bc3e0853f0a86116427a81ac9877531c0b18c3aa19b266c85786f70a8942f606c829f2921423e1a08c50a0773044666d705199940660188fa78c7e025405e8b2da20608fa56fcb2d15bd2b5e0e881cf06552b46568838315ad3c3e25182f69df7102c35a83c29a571c3c6954b3b965a2b7256fcf0f15bd2cbe49e8efa965b2cbc59d870f16592cbe383870b165d3e761a08c4e909b405480c86b5202d1f6642687d900d93c3e3828ad699ef054c8ab4c199832341c67b870f183d3bee4e389430e1e27726afc1f506111e063c08d5f18721c3c6a7464b8c9611141fb4e83868a05d43ae91c31be7136c8c24ded8bd250e486e83a10a1a18da518c70525d62fdc5184dd582fa06926e9c76b232d362e11388869b130d34355424b804644bc1254d5b8926189cb27889e9ab301dc04581612791354e0ba8bd71a861334b0787ee9a8715549584d41835e2f5269cc21f2b2534c60b6815f09f134be13394f09a531714aa24d2382a206ccaed4cc390be472c90984d70f5130fe3979186986b11b42c14c33869e58ca618d0cd29bd0c8e3b1832286e30db41b8901c979f05fc5e74c2789964eca60ac1b302a24b0caa64bcf86aa431a5d4d1930ee64e12430c23904fd20ce14982ab0dd1200628293192bcd1f2641b8bcf11be472c26593428a4f4b3cadf887e82471dc419887a081630d041f4855902ea15c443a85270f8a1fbc400883310c206348f7972d236e0c44473802f0162048c06991610f9220725d0d15b17fd2e6e22f94df273a21fa5ccc2bd104a1f1cab44b8ba25222aa5c4c7370f7d2db625084a30a7214eca9d4b498ba20e8259ec63f2ae52cd620183bd070d2cce2198840965714542c748498c6e173c95e86f30c6250e428587268e2312a48a288490e212ca62728ab8964f362c6c484f89643168c3194aff8ba2598256dc0950c7e090a56ac67508592ae689881fb00c613e22c2c2ff0b092ace1e98a26955f2abc77d8fa705fa3e72557caaf1e1e0bec78b4aaf85fe0be481d4aab8d72561a376c6b72b0d072637681c883b3172417f803503b10626016818900dd1f9e04c916101ae1f9c40e4815902a207c54cc1f3000a08fa53bc1b728c5292e352923f27cd28a617281bb07fa4a8a513c5d10c6928861a986aa923f03ec42ec17b0349216632c855b0eba466490a88608feb06fcaa6477d88fe57b23a6c153035e037c0d240c3811614642b1838d22f6121c51483dd0286)) (q (ReplayFast.packedGroup 6 0x12340658ad4a9cb158cae154e38a1e159426054df82a2529628a9698a93f15dc2b0876b258248e2991c4fd264551d64e294dd134d4fb643f9654a7230dec4d39529135d46a614a87baa123150c3cd414982921ff6182895289a70d3ca7e414989a605248cd897a89a705243fe940b12be05e41a0830b0022008400e8019030a01d42ad84d3272256aa269c7630efe15cc0bc830b0ada128484889830abe134c1f4895ca3471d8c2ad9411216a1e1c0178095017226ce8818d96829305244b547fd82921ff44b5932d01611ff60a4895f12d650140d991bd0022008400e8019130625ec03a855b26ce54c44ae4149a3520044010801d003257f44af91a923460dec3fe89830e6e56ac0a491b721da21fc05089b329be160ca9492ed294926ce2a794748ffb0d044af91a92346149c9f28467136615243fe51a38ec615349f6940b068205e48d18982a8170044010801d003257f29f6d5ab02920044010801d003257f41a08179230946a6a0291a8a73b117c9ce887f2d4946a64af940b0ec615e428d81512c3246a49f6887ea353146c2bc81512c321d8c05091a90fde4fb68e5949ea353146ca37854d2a4615e40a896190e5a0dec8f785830266116c9f6834323521bec2628962a7db4fb44d8540ba81625eaa6fc95f2a4626bc2c1845b27d9502e28d857902a25864396837b2a52260c4b187690686502c050540582a256aa4d9c95f08c6116c4d99405135d1ff61bd89c52a52276a269c3430ffa134c3e254dd89265012a09d4131eed529623389c48f5b1da434987aca93f1cb44c183430f5551d61bd80110042007400c86572a522412a37c0110042007400c8074a8cf143c26054618aba570a8c7c13302ee153c8c75459845a5d72a2bc4ff17ad514e29d853509f1511e294852b28713e1e2988f86a87b5354bad543784ce53daa12c565244647dc1bd85b4a83b15948fb5419865e0cb434254178cde58e2a07c5610b0d1fa631e87e8a7d301240f153e78a261d629e9d05908123b0a9e6c25303cd4f16114964ca77718fca9953b98a9a5d849f55337a3ea5a928e6c769266e4734a7153b38d263df29d5d4a503d14e860d28541240d4dde0de8bc90a2a4b8a9b6c3e307be0e448a44241874e09027b9c5fd1ee547263ff91c8a29f453cab0536788c219643ae95750d26330c4675347a8a6516a9a1c15101ca0692998d5f52d6a23828c1d1830f59453e8a79548977f518c5df532d836e5ce298ec55f0fe94c6e23f858e80e713fc1c1845d074e01ca98cc1bf06a245628bfc17517ea45fc0cb530389fa20b2977c6f3215d4b3e37593df0dd1471e8e382b2a2571db4895945880c300b403052c38d32194a95fc487085d4ac639b8b8927d21eea956c1bd2e71496e197925a9453124c514529982d249ce0ae84f8a4cf143c2bc815128ce589cb4c80d8a4b70b54a375239803a00840c293b6a453169431a52258aca1dac91246818b9a1b44340522180a20efc037947f0c15483618a82f0a3d3190c36a8682a37f10749775155808e45528d8c5d126d5321eba58c87112d46262f182090c0e55440f847e98d6e179421b80d70d2e20d43f447d980a200b42e183bd0fb22cd28bec87b0d2d45a628791f6a2af43c4ab850d18bc601548ab4f9d843648a2175c12505d53dc68a795609abf1b748b44d238bc6455a0f3c03f03cd329602093ce994713cc3ac4ca18eb2326639a82f29923088ca754c87a1e20f9263dc1bd00f131be3f080b88fff0d143d744d389a613443ff47fd91c21ff43b484d5236d313e2e5838918774f4c0eb4c098e6e4a625efc33f23a52e360ba91e906ce136c41b88392396463494a87aa9657159c33e812295e3153c8f74a418e6e4d62434c17f0a8911e62b28544816329040588ca508f230244348ca30eba2cac64c8e2b24da32446508b5f15e206bc5c64bc5a1a23fd25c6c50f06be3d8c19b917d067e0c548df8f550df60bf417d8ef91e7a294c0a2872d060e5d6c3ac4b5f82ea4e82595cb2b1922531c4348ca308f202c46528a4103663a0c5784b2b816232944348ca30eba11e4520855b18122f7c38784cb234a46a4578833f06862b1c6274971a4b62f8248fc71b187521a65208479181202c46528869233632642a7891f035e2bc41a2817528063244954813317ea1fbc8c690ed1102065c2668580923f290423c8869233632640588ca50a9e247c578834512df1f241b2496da1da4f2a48fca4108f221a48cd8c99016232942a79211189e05dc1a18769123e04cc0c588778fde46348e588810f56132c2c04869981211e40588ca512de25cc650962d12da326428a85612a6206f443b92b318f61624221876918de2bc4627927302a245d44348d23192249f406f8f7092db11e40588ca514824a3c928833f068a313c9458af0917f05440d781a690ef302423c8ca1016258b4652835f12de25cc28a85612a6206f49598c7b0b12110c637845b08fe2bc42839273190e05448ba886919220fa41d383092a2e49f49b394ad2c561a2c19f80df117e357c16790e10bf60ac4a8782368b1f06f4595447996be328423c8c6f0a0e25c4630447998c20e5464c81bf224231ec0588ca526c6328c5af8ca10eba29042ad851512da15bcaf0858f192211e424c8705190e0fa443b91b096bf0c146304971872a32645209363194602c465288dd1811) (q (ReplayFast.packedGroup 6 0x252c48b895313060ff44bb94dd12b60d144af94dd134a0dec1bb83a70a06547c43f88811106472c0cd885710a210e44ae88e90a96244426d84d5260e1d944bd952912c60e0c205865b07852446a8f887f21da0044010801d00324f2c03a4903a9ba24bc48b8911060a240c4d189b1131a152c4a1858292072a54481898513212446a6e891091e753744d2895f0d1623cc488c913152a2442479d4dd11e6268c34589a50292240c4c2830513212616a8f89438ffe21fa479d4dd134a257c182868b152a53744a184a711e64e444c68b5f0d4e26c2479ca9511e5250e34594dd0d66250c4c2885f10fe59549f7850328e9261634594dd0d66239ca3a86a7239226c24a1c98d132e239c9bf93ee925f261c4c289198a06239c42f93ec922f1cdcadd4903930e2fa44df49018a960fa44328cc30f5221fc265857e91f70cc4a4248eb979e24aa3fec51707c10ff61fe8976881b05244a543fd8292252c0088021003a006403a8be912be16b42d3840d130625eca0486b106f6004401080b112f61a4ca948963028e0ff449b440d881a2fa44c18b5f0ff91036946940a87fb04f479543f38ac656ca19cc77706b205fc2d88021048a0bcc1954149928651bc1f988fb0292245c1f9892f12be0ce447d814907fa23ec2a7895f0a0a24bc233857f1102463420643fd8a9e1414233857f11020dec1fe891911d50ff64de89c9135226bc1fe890291d75c044da440d8a1e153c0bb818b026623aa1f9c339029210344d3895f06160ce41f988fb125e153c28284670afe21fc8e589410af6125c2b38901135626c2480c577120126ae19c83f3125e17f40a4969703763dda4d3c33912be23ec497846703763dba4a0c76926a124be1f980b091f725ac1f980b1067205244af892f11f524ce09986fb0a4d23ee9b1946111f627240bb855b26c627240df87f50abe36449a389b4925f0ce4497936312f524be25385b10292167c19c93630e4224b638281bf1efd24668dd918d0a9e05dc3b1941117361e1c2048ddc92032884a7b43f3a8de240419c895f2ea638dc0bb85050022008400e80192bfa256c49b846324c20fcc4b181330a1e23aa480c90112d5245e4bd94e52e02258a481cbc92e0224b21a9c35329f9240619c88ed837e4bf227dc9cf0e0a277a19cc3391c6e13ea475c37b098213142b286fb179a25ea27dc94306720044010801d003213ec03a850502ee23ac930893691d7153c0bb88af110246340c5813323760dec05889630a1645ec260895d0aca516c4bd44fb829213ec19c48c9835e054459746cf87d226da293c55b216a1fe446d91da8673052419c8919125e149c2b286cf1192274c4d6850306f6143c48184c10a9e04cc5f992ba9193052419c8919125e149c367856506f6143c8fb86fb11d623243a285fd12b523260088021003a006446491f5115e01d2475c91912d51b3e2b289d913a20dec2878901231e1302293c9190672149c4a186cf135627444e289b92c7e2502367c9190672149c4e0849712860524b4b895b06f617f4841895d0706258a32bd4db26fe239a293c33912860524b4b895f0b5a169c47589a7138a17f429386b113ba273a293c953123224bc19c89430ace23ac4e1970f138a149c2bc89a70bfa0c2c1bd801106fe008400e80190f4e1dac9db865702e622bc2a78881110a463445a818d0d9e4d72293c9c30616245c1a08527139e15dca7b48eb92b624644a98339125e250c68b895f138e33e42a484630afe21fc44288b511d624048e595e712be118c2b3830b06f60dfc2fe86cf0862032c47646cf8b5a007432a867d0d9e1b2412882b70d1653c449948eb92a624644a1895f19f2118c68b857f111620fcb6e88ea99f3246447f49c7925e24644e34b2f86b651a24eec6932145271e4b581770ace257c23195b7015e56a433e892a937706bca3449a988ce4fbc44188511102215c2a48503074e0fa41c18efb1529250e0a48976925f24640a4833912be24bc4dd89a913a627744e384672772250a4d4c5b10b3e24640a48339125e1c84b4b8b2f13522754ae289c2965f16c42cf891912be052419c892f13761c84b4b8cf9135e17f459790a499f3257c0a48339123224bc4dd84671a2e15342bf88812376476c4edc70512c526ee4d589d913a2276c4e2846327de1c1467c8880925f02c40a4895f1bc6274c4d689dd08ce54843b1854d110246eca2d8787137619544978563019656a26f1c1491ee653940bb81492d2e257c24b89c11bc6424c4d485fd135e268c3b1939c9ee70524b4b8f730ac623fca8689a5092e424a7b9c1492b8524660a483392d2e2464058830b0b62167ca4f94610e423dcc4bb53478ec615b41f493469ee7256c2fe8f732b8a258a7b9c30b293e25ea48cc14906723dcc4ec94df18f624627b9c1491ee625daa6fc57329bd3dce2d683390b4e1ac40a4969712be548ca9d8693037a31ec7b98910aa7731ec48e55238b5a0ce42d386b102925a5c4af837b2a4626c42fe9087036e5174a6395aeaa471a4c0db8f7c8673474419c54f78ed648e28e8c4950b1d1eae3bf93768673256c4a9814912be25ac281833928de05dc3d5898312ee474419f928912f61d8c9368936a3a3140c8e847abacaa21fc8e5876906861eac2688b9a8673257c4b5846306160dec4ae9409091a2b5419c905ea9e30d6c07282b295ab) (ReplayFast.packedGroup 6 0x50e455781cb10690a360fe87370a763d5c3da8f5f10523d241468f3f1dae3d6c3a98e3728423bee024975a9daf17ec10482030eb238644d18f32905307f42bb87a71df63cfc152829915723b5c7a185ed013220a47ad4efb840a081c0ff8e191eb651647994de39bc61dac77d8af50ed61ddca964efb8ed6329c6ce8de31df64a3c3b58c9d2dc61dac64a8f0f0a2a1dcc3b5852f1de93c3e297954c9df71dac57a4ef582c6458a72ac76b1bc62bd271bcf511dea0bf47b04dff8bb2436a6f1c1af1bbb1ddc3b58c029b3b1dac5224d919fa240240ff8207040a3e8c82894591ca9363e2528f0e9adf05dc9a34d638ed20d0c613c3652386309c41e4d2b8d7218f4204865c9a2f345c106820b1add345e6b182111b39343e103955899f3081c96f9558906b174c2da44a1894612849ef48298c8255bc35e85e1103e20d434a42eb90520baa661c803086608ea634d1030171313e42588a7113a54e43034895912a181a617c6b32cc92fae3eb92e8979f08acbad4a4d893e129452643c580820f1259ac113020e09fa597c6bf057d2ca62e686db0c6527762f389dc93730efc4dc4a958946127c2e787530e4d2886387870717d5277e5db87051765277625184a10b9a4f724edc05100dd2766021975893a71e544e949d789ba596a34bc5e52ad231a434b49d5a20245cc8fb49d38baa4d124b4c9690b2d27467f090a5041239d24e7c4ff248527264e48ec7210a101c844444b8aea139c22585449393272484b84051d9d272620184091d91271e3e6865e938b0ee49e749c38c825584882823e8fd3015404987e893835c4417449bf87364ef48dc49bd8e0a5b5a3e4c3450f9126ee27b8b2893331ddc4cc49b9805a5d224aac50512a924f601c893c83cb096c0f249b78ab655d2039c55100e526d63ba92c2936301f48fe49af8072313a4d6c5c3166926ae2e2914a934f152c99149478b96251a4d2c73727cd0bae17e82ea8d03190c340406980d237fa0e9c6ef03a5268e01f93c4934309a4ada465184ee53fa055c0ab0ca1265e2b1911293233f2c0a4498982924a1a2b6c56d2d45261e28793d09263141c4984985830630ba4b9c5512625071e31f81c692bf032c687495d8aa64faa4adc5032575255e04694ba928f00e41c5494582d608da4a1c1512a2e52b249fc22b2c9924f62e5948d03ad24be02383a3084a52cc9e7492b8b8a42b248bc31d025e0bd2489c2f905fa3f02488d4f31e0507960f281e30b36002c12849078e0e34aa482c5c52a91240e262856891e70ee41db48eb9efa3dbc35b8f7a91d3153c8eb486b8d5e4352388c1770a9e1c44576872186825bfa388d2f11192325a367c82f231a46ec188945b2345110e2799186881b324c1acd26d1809066e3f78d4282930d644bd819b28de1b3c0a4840d0886254c5af88af1106223c282898317ba1cb491989368d9f25ac0cd814918f6110e0a4946f06b2066c4af84430e2225ec0ba81bb0d9e1d04b4e8937115e22048c6837b21ae49b43ae92950e42273a367c7412d3a15b44ea89d7127e156c3ae95e50e0e270c8c08d8f29ca233c36788748e43143c8884711881a4674396819b28de1c444578883111e22048c6854f0a0a05240ba85b1004206ec3a382f31eaa4a4c49b4711888625aa365c3492429110e2d883590b3e066c3a0844328c21c82221c37b2b8e258c1ac897b125a066a1acc40d06b2110c4a9892b065e1dc43398f87283d110e1ac840d0efe110c2d6d3770ac24512221c19b0292110c4b5837b0b5a251c48390d727f2273c09994e28b5b0d144ab455f892618d2221c40d25560d6620684431b1205241ac80790335110e1ac81490336110c05885ad0b4e1ac41ac895f0abe4ecc4d0455f92be10341ac85ad0b4e1ac4197925f13050d660a4819b03760d6463d896a86b30d64206898312560d5c5ee80212be64ed21acc1bb0292066c282895f12e6119c174887f2e06254a19cd0ab0abe422a0a4d40b0af2066c3a081510292529419c896a8293502c0a4833906b22b1c4b54149a816054419c8579029216b42cf89890a2a5864a81819b02a215e428a96190e8216c42d3873e8c1312a474243398672502a27dc15113750ce620684fb067215e40cd874102a2143cb4c44fb8672066c47584fb0d96182448246cb8d9618244e446cb915e22048dd860d252224f45f089448c131d744ed919489f716c43a0859f0e4213ec0d78f7e8abf12a47954339867224aa26ac2f3097d0ff60e09462833725dc0cd814912be00442d68021003a169c00c894b255a58ac1fe89830d621a4c0de8f7c833305d40cc443d86b645620cdc19b12d510e62ab93668817157c0db90de87fb2fa44bb419b8292252c946819a8753117c2a584cb09ae15fc9bf921283370ff44ae8149129625dc1fe819b016210e439b895f08be502c1bd837d233e5becadd868b12f6196428d8a95087a0ea44c686c901164d3a1d4c65908be10f436483e90a96160c4408857081616f4a1a803310fe217c9bd83a9099251e406891bb231a1b2c54a856d0572182444c87dd108a02d41c4817510d62f5c94a87830ebe1c4221cc0b10b5a169c358898312be1a4c2bd895f08be0dec1be843d1efa422c84c81110216125c768851708124de41f0437781160f820cdc0110042007400c95fd12be05244bb83fd29ba26944798903060a)))) (q (q (ReplayFast.packedGroup 6 0xe1a7a8c5bf041e42b27a1c053040201ba79fc2091019270e04a820113851be638986f89e67159c217480d804e203277ac50d074138de28684f89c57174c1138632998f145c1ee4ac38402062240cc149294e1ac23dfcb3d10320afa0c3c54f2eea061a3bac7730eea48fc3df4a3182ee156cb4192ea905317fc41449af877e26ba4b6c1cd039e0aba430c7ef099a25b23fbc0af10c11ed601c92fa851b38ac3da8353010e1fdc518828d02ee1d6c9368bd7198e58dc4ba8ac31925331eb1b8976851b1ed47158353010e1fdc518963702ee302c5e68c37051a58ea518c52f010e1fd45188c069587143c16a8cc69463021c3fb96370a5e1fd47158353193628c4647852f0fea25ac287852f0fea259c5e182dd198d28c60bb94769053589497547f7810e0c143da8e2b06a6021c56188290a5e1fd43b9876b14621fdc2064a31991e04f45188c9a90531ed47158353010e2b0c058830502ee2f5c3ad926d12ea324c287882908de11b463880c318f930c62368c3128b52b0e043852f0fea301c04381bb1c6e02c404383050eee1dcc1788e2b0f6a0d4c0bb876b0eb60c347b1833b04aa302c1318f4f232a3decb1d86c5158538de1a880869587143c41447f78ab604cc85a87f911b61fda414c55b0b062b0c44047f7a4b2326a043cacf1dea1fdc28d87370ed61ddc19b8e2b0f6a0d4c0bb80870ee61dd429d852f0aee253c1788c5f12a62f5c62e88290b6a3ccca2983071a62057471b883529253cce39b85eb075a1d6462b86fb0a0658f241ad17310692f5e27e8bd69e57196467e4f17ae4e19fa3fbce2b0f6a0d4c0438bfd0ab61dcc3b5852f18c64964af288d90fee42d4099840d18b93bd60438bfc905314344144cc78eea14bc1a886a71c6a52aa57ec3ad1a6120a6414871d0eb10d4e0438afd060a021c1a98afd8eee310a1a9c3530eee2fea1a9c7b51c56156c3b9876b0eee150c3ad852f1dea0d4c3fa8cc715fa1c1c0ba878511b21fdc4389291197a493c2064ef58eee3bd46284e2b8eee38ac5194f0fa46e15fa715ca1f1c561ed47878a4328aa28fa787c3051e1d38ae7158f0e9e2b058c5574f0f810e28d277ac707216538d6b9388290dc51ed63b58a450a861ed41a98ef48f6b1dac3da808718ca1dac29787f519391ed63b587b515e920a62e885cf23ed1ed63da88291c6a3bd2782c2b7056538d61a88b890ed638d48c688812e6214146534e3597121dcc3b5852f02ea2fd46a18133081a32523dacef5060a1ed477a854329fa38d441487730ed614bc64e854f15ea329c0ba850524c23254a6b840c9deb021c3b58c649c6b021c3b58c651c5714bc3fa48298ed63032043c76b010e20a46064ddd828a050c9c74829919220a245fc1b32a9920a63bb8087061e22fc56788290ab605d4b7f8c06959f14bc94e48bf810e2b32146c28d110120a60438a1e861f450cb6d8ace82830494017814103910a362878ac2810f1dac3bb835f066e377404381630eee1dcc178828d0ed614bc1838835097d0a3628d87370ee61dd429d85770eb2057cad58828810f0a343b5877706be0cdc04384a70e1e38aa043c8bf1bba021c146876b0eee1dcc3ad852f061d38ae392906a861f058c1b2840d106e20e46608a91105e46348dd8177061e156c94992ea917f3774043828d0ed61dcc3ad852f21c61c1c1b288392376495c2a9855b02c605b48b188be9c1f49240b84d9d8be20eda546c447076d22fe4f88a9103664654546440d8a1e458a043c33f051a1dac3b985430eb614bc6ce88bf010e103494d89e515e61c1c8ca95e50a4e2bbc57681330a2a458a206c087051a22fc3ad81bd1c1e3c54715840d027a149a206c40d191d38ae383870f1925383e3b587730a5e143c77a40879e1e0a3419f8d9d0a861d6c297808721be3cca043cf0f051a22fc3ad81bd1e2a3c1445f875b051a1dac3bb835f066e1dcc178833f1e1e36740de8f1502ee3cac0a88543035a501471a96090e1e38ac09e945712ce3c5c63680d90e52173c5c48307010e0aa47074f15947e38ac51e4e0f9c1e3c163888c8e9c1f38ac09e8b5d1e0a383c1048f149c6b14bc71a8f0f051a0cfc6ce85430eb6058c799d29b1e572bb47158aee9e1f1dac3bb835f066e1dcc1788d9d1e560cfc2868f330a5e47dc1bd92031e1e177c0b194209e57367419f8f331e5650144874f3389f6242a795c71d1e1f0cfc3b991df17113b5e0a881b3034d39561dc89ae9bc70aa47ea48bf9b3a0cfc3bb8ae30a8622fa6cec777068228cc0ba894912960cfc14687730ed614bc6ce8c4528ae312c2878de3189a39548b1920323c22e2272ac1750ab61ddc3ad852f0266062c3fc88db24ae423c71ac16321bd2b0e2ad875b0a5e46348dd8ac30315378e2ad875b0a5e140ca5c8881231a46ec5fa8ac395861e126cec777068225244a5833f0ee61d6c2978d9d189a38ac9368c4b211e1cdc9af87bfa3be1efa6cec52f25650a363b587771b3a0a34a968e549b3b1dcc3bb82f0851b378c3b5828d060e2d8a146c1fd1bc6146c39b87770ed60d7c19b87730eea14ec2978577051a058c0af816b1a62586489888291b3a3f4c71a820f0eb220d47c14d9d83fa36746f187770ed60d7c19b852f1dae08241018e0f1c4a04f488a95b319293b5e0fe87370ee61dac2978e5b04021d647d28835a22a177474848298ea6) (ReplayFast.packedGroup 6 0xd244ea8bc0944f4cdc46c4a2185ae4e5a220c4670881277e440973093ab0cbc33e908b276a0b2412283eda1d209f206ec67101ba1bac80d83ed21a5250639b87c090d3032cb06414182ee0c8c2ad92eb216a50449498140909f2e1c5d34833850a09ecb9396728f6f53544ea964d1c351a864a083e9266119b628a81b302a205c2330cc3b128d169e0e781d12259131e2bc82f305de266c37b886887631a841d8444b808a5d6a1b8ca2113bd0db672e8fa9041e4192041d1d705c6020c08f425189021b9a0b7c531065102a626381bb05ca0db422580a90db605bc0908303233e0c14889866d0c6a19cca7583711682359c12894311755131e0dd82e5089602a436d816f02420c1418191130cda18d42d2867306e24882128c66d0ce61e4c3c6825122c505be054836d060a0c0c889844b0cda18d42f585a5236a0dc4040816502c205bca23945317fe213a054c44b0ce60c0c17294eb0152131c81c8fc12b364292263c44b0ce62eac0dd911306da0c0c182844b0ce653ac0548bc7168250c4385925b23e20bc487391450c062f6a054c44b0ce60db418182e5037653ac3368371060a0dd488987930f1a02a42d28727098e169c6b28b408b4f49f42d485a704a2048408b86d32ee24a849cc82a50bf1131e287816517410946287849f296248aa054c0a906da112c339830329d61b4c18181bb05ca0dd44198e6d023902a6225878d0f2619cc18182e5037653ac330866d06e21ba42408149098e073c12880ab0b6a004c05484a303f656742a244c785ca1ba41b6844b0ce60c0c0dd94eb098e5ca40fd80771cda045a263c2b101f64b12225c36d060a06ec17283750f3a112c37586e30902131c51385290a562eb43db8a1324291ede3db8baf8dde1cfa5d6c36d0f3a0b940dd837508961b8c181969f1cda0a84a1f4a2785ca06ec1b68375060a112c3758481098e1b8c3ce83030f42592c29d85350eda1cfc1558a13022e5a7c172844b0dc606ec1b683750dd612043d08305098e592c155853b0a6a1db439f8a13022e0a84181943f1cd9284e0b78d58898f1a8c371444b86da1e741b8830506060b94889936327fe46d431a85a70b52458c2f585650a1e4894a1e91590f425d54a29815d02a22ffc2608047288612fc5094371860a0c0c88982e5091a4e5c338914b24850db6225832f06660db418181650d564fa45a097532b4a39941b8820b1f61112e19784c70f321e44199830305ca53ac3389113168248a45d68a2706da266c17886f505de169400a801b029e04bc0fd889f1b4e05bc27c8d592642112c87a4bad866619c433091650f22261cb698bb117662ebc1829605176d289e199832f098e0c0ca75836d0d565d4c51344c786060ccc17281bb249e1b8c263829d1759131e172924f0dc6131c246830306660db492f80f71fba49866d782aca4bf0b940dd8333098e493c371836d0d561204181832f26c6497c08b82a916825d9cba995a4a4bf0584040816f01f6078c0d58a13144e266c17897550dea16948598d58a49f444c914c3330606221c197936306da0c1435597531426289c178859d2451289ead296c6898f0c0c197833322260b949b186eb22960c1431a8a270b9e131c1b686ab2ea6284c50a8bc71786435c5e052438ace18d451385cf2935444e17281bb2916444c0658493272e18ac8cf8baca2270c140dd82e501c6444a91ecf7f05fe3be2918c66d0ce254a490b804b23ce4f3a7eec009002603327e7c0530bc65202736c2e5168248f473690310406083c7e792311c9d39b6172820d041607fc73692311fb948f61728fbd1f3608441038e2f1f1248c6081810706ea0a9c3745221976a0bca90ac2ab022d007e1948541003e44ba8fec02d2441475e1bf801ea3930efc79f51b98bda5ca28d1ceb1055d467e2f695892e52047a228c37d06fe11440a4518f8456567a8b1c5a50c1e1c9a128d25b04a1328e2708ca2a2b30cbcadc49cf8aa2273a8a5c6e70bce1baa8a2c5650eda1c5c3cf401f86fa007c0a451438e4e1e72758c6a90292568a751c673297937e66fc8207040a38026fccdf904223a8a74ecdfb1d3a08247584bb982360a8c3734bb5803600340664479893e11e25d6cb411e9e3d040538207110e3dda053c0a71e9d284e5da8bb914262eb49698abe803f1204229400f801e007c0a3511389264a8a882c0150012051a86dd0d511c9103e2358383081d131e2b284c6a1ab002ca7750d38c1e4642859c5290a6a1e6a5a4c047169142ae2cc933ca11f1ab439e95ba970f2e942fe8b86a1171dc42b392a6a10b2d0c5b15083a9fa14c445f47bb8e6e0a343dd4fe18ac614348fb4b4396862ab25b0c54d28b611b49cf4b438efe064c7f08b4316c14146188840123453f867f089fd16ba2d449688b6520131cdc14693da9fc32d742a68b510e422d4a5a1c74116863f845ae4b4396862d8c5a889fd155a156c92c88d910e24a445ad855d0fea48c45a94fe196c22d0c5b185050e0e58f45a84fd38dce1bac34f8ab288570b94b7740c98a8214c4064847701ce10ac02081188e9722bc44288b50a9e0ae4a7a93d70e9648f2423c1b723790cae3bb832a8cbf170c7af88470cbd3f46a7394ed028d2fce2a78bf301410dde27984e306ed3f2e2b296ac8e4305e43904fa38ab64c127c1c13d1a86434ca164f738d6a561a7afc5c30066)) (q (ReplayFast.packedGroup 6 0x3bc27b81aa95b3489c334923e8d230d6c15940878d220d7c04347298b66129c2d0872906be2b642d984a70b421ca400781cf03960d7c375848f035e2cd40b84afb9f0e568256cc673091d2af61b68b408963052428d87370aee189c3a991931812128c4e582ee8957155425584b1027a2b6255ac16b1ec5273613e844b0501272e00a814f2791258e13e969f0501021e04392d692c32d645aa891916ad1a46348919b12c121860ba886092c31a44492cbe9124706f460148619a86218485c48d78d5e05248ef485ba4164e12348c69101611d2e2338aea8d97350c60346918aaa1a4436584fd0b02222c41f91ed0f751b2e3dd833f0d9605d460383611a851b3e626834106cf1d8c0bb8367106e1b3c41c47119f4620e2348cbe90e22474c19f92830d211c4615c830716b91b2e4648aee8d432d0c55e469191920c3c336834128063132346cc9d28063032336caef159a2bd432bc13d291d10f60db843c8b5b19f4942459781ce46aa2b7c5690899133e1a08175095b062c24ed18d093720e41b244118df658721c2c77f0b590d8e058834f99260e141a78363241e2bb21b1c0b318f50d3e1c280d3016631ec2088c4b2a6231dc2ac81bd02ee0d3c57681511192039427d9429034a0cfc29892b306c620dc41d91cb111e579c9168d1c869f54c463b81bd056e0ae455a8925124623243be80e52ea22e745c8845b069d10460598c7b15da0fb604482cf037a0544072866d034a045c0bd94e8872b037c0334385870a02cc61d834a870b034c5f680b3070a2ec464743858ab20fe41a5877706ae323c23688af0e9621fc440888512c2258c5ad885f10ae22d404482cf178209141ca90c7278e0cc429883850caa19a433c923f2b761a2c35793490d92320c63585fb07d2484c28c886f074a5b9a1cac8af1106223c2828bdd192a1cb45d9434f8ed215bc350434b98961c4464740d398ba02ce51e834b01520c147878c770166034c1a5855914524fcc6358469192a324ca148303284e2d1c9ad434b81660d2c57680d31e1e02cc1a781bb02ea31dc2ac82d3072a160c440918d031a0cbc182830305a60d240dd857b015e2f049da80e3048a59ec040973b0242045cb439642872b117c23683950d1234da1cac46d08d234621a7c0b31e1e06ec18286cb18ee0cb4a0c8725192a324cb1d91d91ef1034e06988ed191d034e069834e870b0fb485f434f860a3c3c63b838506060d3c18180b31e1e518c64a80b10c6e1c9463b865919262e0c28a834905a60e54a0c96570d0a091419094bf05e642bc2c4800d029e05c4083967a872b58ec84f4385837e323a1a7cd471a9635246168c17172d02ceba98c4b016623b41a78fc1191d0d3e05981bb25fa0d3c7368d4c869f30cc05940d1869e420a059d75318962bb406880b325a6034e9b18c8e81a302c46258aed016606ec7878c7701a2518c069932b08fe325463588591905034e63b8c932c6a23848dd945b192903469698c8e8167434c64a8395037e2bec7878c77016632fc66283050fea0d44660852f0f7a03443458cbb0f9e518c65a40d186a212b2059c1bf1e1e518c058931b18ee516c46b88b511b2216c467885f0cb21d8c2ac84cf1662272c4e68d3d1a3a0fa49a3846111ce4cbc208838509361274346869101a2034c0598596899f1fd41a8852f0b1e1ef422d83030d1615b43648d110c022e421cacc9503760b4c78783950d1231dc6258559099e195a344c08b2649195e6a383051a9e1e045e644cf899e0d443578b8928b623648fa8c8f1862585c2828d1a899f353468e96f728b50e5663b83951a6a34dc65d8b611a750e5664a8afb18ee195c0458395060a038c5e84395a1d20b4c0dd855906be0e541f4865928b64d1c46788d9099e217c42d91f8872b0e546a3465798ee43a416981bb15f6125c3448cbd197e32d42818659060a195c7a58f6d2cde1af47b5468998ee43a42ac87630d12351c68c85031b1a2e6a344c3e90cb2516c9a388cf099e37146f0885f0d125c5421f50e988be11846a350d3abaa325a845c7371fbb5494ad64afb82ea05dc57d4b498a5a14fc3cf44298dd610a45a4842e9e1f4c741fc8bed97da323a6d3c54d0ec63c3a5f6c2dd14790d6624682df019606bc09081650cea123416f8ad5035e2f4c5f642dd86b20b743884bed97da3f726aad2d319f52fb6090811d2a4e442a16ec35905ba0c14aea8c93115e48bc5f64c33851a4a5a5f6c88123764bac64a42dd86b20c1416e8e6d192e06c40a887690a9e324c8e688af01620cfc43f81ab239603bc9a88c8285bb0d641828e6d03620b747368d5517da30cc6d38d572d264652619c1b1066630ca16ec76905ba324c64a922f23290b762a78c93239a0cfc16e8bc09fbb1fb413f4fc1a5a62bb2637c08b2b9520ae637882a9cdb2bb49698c969b4f1da43b18d568e231c4462e42dd85ba0ccc1ba4359947a0d646254d67851a4e126acc48d25990d661ac8c3ba51a2bb25edc33121152eb621990f2970f032c33d827e86b331dc1ac8c5d175a2e1c5d08bdd0e5a324c64a8505115e220c4478bb3a46630125d8d6d5251e324a5d6cb8717d22e8664b8b5f19292e1e5958bc081bb123406e495f95aa44544af435998ee0c141ac8305192e324c4578883111e14146c4919d0e5a48bc3a349d58fda257a1acc9d5192a324c3ae835893ab) (q (ReplayFast.packedGroup 6 0x4a34370871b255254a4099837b009622342a7887702a206bc0a191751292250c011833f0e9a0d9495c89b6911b4aa4a94804b06f61c6c2b2928d093e15e41af8151060e06bc0a1911522ea0bbc60389672842492401183350e9a037c16585432ea2045c20e888d0f3521de1a1854f0ed221dc8f749c1835e3d8a4dbc53102e65b2a491c0ff0dc924761af928d069519b60d79342887b0d7c336891d265a211c3be81b7087a320490783371b0a32ac2ac8c55171202c248ec08711921b8464f8c97255212b609981af0a9e4d0c27d8173067e12b248dd37f0b0524260a19608905b11b42c18881231a215c8dd8908882310444164909ac3a1bec415c65910561e1a430c453029120b62368659138220ae8f2929507024442336c40b0cd91ec68bd893324011ca60e681cf055919b604386e111920fe433681af255204cc27d9343067e05cc64f854f09591b860d78bb28d43121cb5e468d810e0d7c1a5466d85ba35322c4c2dd191d123e56a912113a906661ae9052812f472c9834087833206f428a92e3010e123c1a28589010e025c3468ca68b13025c605448f833206f428a92e3091e248c0cc4571a592162224ec1492951123e0cc8097241e2bca1f6c3ed06110e16298921886c30d14579419986c2066404380970d422bca1b0c199010e15549468d63012e31420ccc0971935021e0438ca9012f025c95683850e52025c0438555091e12740cc93e50623500c5fd4199891e0d140ba855506be301c09e8d430fde43b441791cb06ba31349e581990ed2136c06783110f6208e43458f0506c112761c28087012e1ca4247849d0d420e1224ec49d091e0d1460388610df62e6a255c67311f512762478571068a2d643468c9c891f123c58091d315dd123e568866d15ea2bbc3b881fd094e0d7c05088810c1a123c3398b2b06622d5457d86fb0e321c4c8d684ab027a242424e86270a3919c60458493230d19b63bf866c888711a495a43858e52025c04392ad070a327c57b8c550ce2110c31384fd0a36022c249918709e61d6437d882d181d19c61c289b706be19c43138a208ce3129c5ce848d0ce2159c415879d0a7e0cd416f8428888705d45e64385967e110c1c28c9e88872cfc221817509fa303c85c86fb16aa2f2a221cb3f0ee22b8409e891d12361b84591930d16360b5c313808b0926110c5c64b3fa55a26de64f89b7167e195c5704bcd990231d47c18c0e936f32ac64f865716b121a633a88688e53025c39489b697833ac41bf93fd02911ca60a881af060e0d7c07282d723ae06942988543091e054428d86730f361c6438987530e521472370c67120361bec38c87130ea64bdc758845b0dc126de4db81b31767484460149b7810e4a345d989b7014222048c68c5302ee350c60649b789fa52e444091bb231a21fc41786570ad6155424c8c0f0eba26dc5fd81770686503482888749767327464f8c4d06861a34603460b8c1651fc0004bb18eba5cda272c4e509ee1d621b0c36123dd2e763a98a2097372d545e14b8d8c4e145c8f383e30dd21c4c2f892ce95a7159c9d34097812e02c2365c33123c509060bb8d42812f025c8cd8241010e1b2c5c680a1110246345698c5502ee350c6074ad38d422b4a5c6cbdf09f51b2e3658555189a327c56995bf180e1fbc09e91ee8d97054427d81af01ca0cfc0d2817306ca20e48c686ca8d430d148e94241812e4a3404386a115a60d148e98175180e09046a182b90fde2d745e197031656321463c93171f0631b2569caef0142222c41f86ff15a30c1c55646a195ee303ca018c9e899f159c8ff449d95a22b4a1b3d0c715810c8e5a3842d085e0e3c9a64241868a04f45c6413b85123fb209ac6010481025e0438323012e2e5c0de835f06ba2c0419b8f56812f0c8c04b8135172e314c57a92d3193904d604b8323172e02c409a834306ce0ae474183070d4104d65718b5f1899025e0438323012e35745cb8b3f2806310204bc087064631545cb80b1010e155457b8d530682133c09d8135093a503464f84fd014230c404b8880972f06bc6014b9195c61df40db8c4924364d9c6234b899ade32325c1c5d10c651a362aa870f2e6a4fea257d42b095d0c8e3468087064632aca988c7f016206f49078af502ea0d14606813d1a863e0c5c687ef18e60adcb81868919151a361918087241e1a3409e870f2bba3e8c26584ff107223845c1875d234a1ea40588ae70d261bfc575931715592e0e387953115ee05d46a180b119021fe446d961c8d1b0c8c3468e83241e2b32346c087181d0c8e04383231706500c3468c9f0e1e46925c1d28d0cd90c8e1918b59981e301c2b8cb5f0d190c8e9468acc810f15c48e88323010e2d642b884a706be54c40de918b0e4a0cdc7b0870f199a1e0469981771f0634842488f5908c24ec46a24b59864615c40de918b2a624744598808716b205d46a187f911b6329ca3880b12c3a31f25acc4a7010e15c40de918b0e4a2cec7bf4b558662517a2b8c3230ae2021c464940315e520c60a881af22ea0694298817b0f3e1e6c924826f022d20ae2b385ad066a1e7a2b8c087193511ee31596fc8647021c60541c98d4a11ea04bc76302ea15c42aa8499106246ec3e2832323b6025c41581c8968f19ecaad4b3183662f52435d72b2c8506ae2eb83de82af0d6c0d594910292055a0d5c35b10d6) (ReplayFast.packedGroup 6 0xac7a84b3f88123d7a37cc7350df12c8e1358c90935b00b44d64b1b8b7e3a0257dd6e3010d2bae947808694b702cc52d4ae1808e46fa34fc8af010d029e3a080a68d334e1c34c869f1dfe05248c841b18362499a56fc5991bd92b569b4934090931d4c424464b8a5a192a568c1fd2ebd2af6895879c94431d0456f49df839e42f24c2d3f9010d25be63d8af4909f17fc4274925a2920f8a45fd445225d1036379840c90ef0b34b214697886e1a5a426c6b920f91fe604387070ab6062c7d187f91072230446d96aa82ff1d143618782810f05fc04347a78e764b82346c35b0ee90cae2ae88be82ff1cac0bf43258eee0d5c1959171064905fe053817f193512b697a882c82ff05fc053884d06be029c346850f095a237a399c50318e11a360bf868c86c352c4a6a827e82ff029c39983610e661e9c043850f014e0d7c2bc815102fe06bc8ba88df2d321d34a8b814312ea008a423c3e914411cce0538ca91aa21cca416c151035e45d47074087814e021c649459f8b3e16c45e04733814e21dc416884706c30d84399854f12de2bca43bc0a706be20b404383630a1e1ccc9468ca918a221dc09988df82a206bc858482d814e20b44648733109b153c628872115e51dd63ba9240905b021c0538363105a1594287884d09820dec1ab88df125121360a1814506ae15943bb8577093e237c426824506624f1c4ea89852be645442ce85b122d22f6c0119445235d20b60588087014e0d8c2878733105a158c5ee89250e761032416c0a7194e20b463e492586ae430c35781331a821ccc053854f15e632245fa84672ee9237e0538974909b029c5e34847814e32a2399c0a71935064e16c92c6814f029c0c9872b8aba4a72367c84d036a41ea0c9c0a72336029c0c9808715da249464a8e83192d029e0c980a70d9e1ccc95481330e56277c38e88df157a25fc4234abd8e3a303a4efc71d159a242c423d5290e360c1c88a837b0a1a400c2b2922325520d7c918816324ca42cc29f85430ee243341ae8b011eca3cd417d8f528e67029c3678193010e323c2a78aed25b25b544b792d9192d1b3e0c980a7010e1b3c3958733255204cc42388df868a246a423c54f0e3a4aa409980b117ea463441c88810dfe160c4ad8b6508ce31d498b8c8c8e671c7495481330e662bdc43b8ae28e6702c49549529009604cc38d8ac117b60cc41228ae908da061c16580af060e5da4a0d472b8e3a4aa40998aef2d62327c0ba8df314a51c76a9492a90e36143424f85770e6e4e1cba18759060e057486e91328e070c548f846cf8d9e323c2a78aed02ea5b5405888df108d1b3e1af8be9069519c68c691bb183a1e1224dc6fb22ed029e3818abd0e561b3c4ef8703014e0c1c39c82d7122a0d7c3a88c9f16ca49d47b18f4f18063ddc19f833d0422081c4358e1f1e8201dc6d740a7957a24541838c9f05ae143424f8cab12fe260c5b280a70ce231d428194b9110246ec5e5849b0df61c5438e8732814f183c6ca8f4f15723d04053820528b2387a4efc70313be2af61a281752e2e3a0c64e49df8e06064c39586cf122a14345688ae10e721cd4183874f02c605ac3a884c513be445416b835f15aa175c08496f5067a2af2570c1930e561b3c3818ad1122a0b5c24f835f15c20cdc1ae8b011b7a0c1c698908522623642570c2d7060e243457087150ea62b542d186a30dd21b8c24680ff0d0e0914159833f24e92b5693a835f067e25fc56a4ae182c6143424f9203098a5464294852d1a62591424d860f0c4e0e7c00483b695ab0b5c7588ad510d616d43bc833d049e275256ac14909021142568c915193d2436286871d0c361d622c0c5030b011ea675891c68e07064c39586cf122a2bbc381819315ed1cce3c186550a3919c604586712262356a381c70315ea153c3ae8c268e072bdc183854f067e57a458082d715ea242c381873309361bec38a871d17c23ac446c91f50b02140c5738ac10ce244c4b2147338eba0b5c2a784f30e5a1ce43388ae70a06160443f91cb0f521a2c4358ac08e071d744868acd0a9e183c3138ae70a06160443f8881239646ecaba8be10b821c0c560824510d61a2c35486d70f522bac3998463178921ae122886a9443117499749158d4e359a415c6270ce11b3e39581930d9e20ac51080b10a9e24541838cab16c61f2437f49158a1a2d7c416830712fe32045b280c30dfe245463a4a2183261cac367882b02ea153c3dd833f2dfd20ae0588af50a9e14344168ae9060e2ab437f883d23ea160c4ad84671056487457349df86be0cdc1ae8b0120a520b62a7882c93ab0c84a398326922b473c4ad482b962a2ba448a80c28d9f064c3678aef193a3a0c64f46cf8162064c3958aef1056064c64e86cf060e4212415cc9d0e6e56ec357814902ea14342ad8967190a47841838b5d0dfe20e48c688572376062c099951918f2118441546cf85721b3a48ec8d72b75246e5fa917f231a13344ef488d8756331a423c3070dfe2d6a395c193010e0d7c1a58be9191e2e8457646e18366471224dc50d0eb110f690488d68817117c48d947a832710f43708513265a211c205920f111a06dc395877d032602c448e855b17220d0cb50849a911b021c21e86e108161df4423932d111924766298c8b18fe31cc1a194c50f59223663b8559016232549b38c828dc310f4043891d0a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c34f8881231a153c1278175031a02bc3fc81df059e048c6078357126a24dc5d58331278e431ca0d812f0306077401194a903ea4e32091c14b0d3e2614099888b107e220c44780870a0a029c5758afb06d60cfc1b182b70a1e15942618fcb09821bec38b837b26a61d1c98f872d019e1ca448e8bcb024607dc9c642cf83be052c127898502661a7c3fc8883111e021c28292ab05a2260c4bf8c0f15d62bec19f96d50a1e130c7e586fb0e2e4d4c758931f019e0ad40fb87a883bf052c34f87f91106223c44091bb10ae46340438505064a02c41b38c0f181a24dc49a8bdd1332138c39682cf175609140ef93ad170e30142088c0086cf052c34f824f064a02c40538881231a153c0ba818d015e261409987f9111620fc441888f2376021c5758afb06d60cfc1b182b70a1e05fc4bd897919562f243ba859d03be5bd4a6185d7098905fe383817e864b052c34f8881231a153c127898502661fe4441888f010e1414053835f05a20d9c607893517ba0d5c271872d0e8e1bec91789b7064a57cc1fa8baa86cf1fe416886b30296093c4c281330d3e22048c6854f03fa220c44780870a0a029c1af8aeb067e0d9c5ee86a709c61cb44b6874724661bec91789b7064a57cc1fa8bc886cf021c0a5869f111620fc1b588811106223c8dd850512fa2604655926d24661c1c3b0875f0e621e0c3a285b910f1093e0a5869f111620fc441888f110218348c680870a9e14142ac8365067e093c9f18acd0df64a4446e8aed15ea143c4db8366849f021c0a5869f111620fc2ac8365067e220430680a7049e0e4c57b8acd121e242c948892906c50e4e127855925562bda127c14b0d3e222c41f80870ab20dac15b8365067e1fe4441888f110246342a78505069e029c1af8af7051a2f74271872d0e761d243a385fb0df628844db832515ae0bcc8578021098a481412790c30eea1abc1c985df0c72345424b8f2505fe3eea127c0210e761cb4847828d0d4e0fd419e89d5049e16d42eb86e508b62afca138bc887eb1a9c010873b09ee138c8479643282e248a0a6c72d2465052e1fa8801010e0d140ba872f069e470c1b292e514a6527428f87670eca20dc41c84cd029605343ff961b231a25640c685bb0bc200bc049896512d10fd62798801172205d41a78087014e0d7c3fc8867180e25ac4b38c4d15f60d04647850f0aca0fd405896dd2d86461441c883b0df6136c8c6888f240648b40998c6d23de3e0459d43f58aca143c167876b25124bb4b8588b3244a5384afd91d503ea0a6419a957f136a0d841fa926917fd22ce16789910d4e4bb439d91d510c61b9c30f957f11660cd4912914291670b3c12482b101ee08ac13f4867869e2e5a3fcc0a717191f3e80382f91f3505060439651028113ce1a78b91174220045cd88c1193a029c1a78b9b06ae430c357868b17ba1cec27984e302ea021c0588c0712ce321415c87f915f61c1c46b8b5d0266323c04494c118f2118443387cf11662ecc6364b9b869e021cb578b9a91831a9c15b8087069e029c1af8357211e2f7427184f709e61cb464e855b180e1c1c5e0895718da141c9199489118219547d18bc3026621dc491c92321912f0615b886b17852ece2fd94d2924742c410f89229743021c1a780a71002301c64e8b9b15f61c1c1a08c8f06d63134287883910762f748dd8fa3111e13cc396873b0f0604cc3a29233298217ec2838c7918da219c5cec08b2e312e6e60390e319392e5e1ab8c0712d6259c57d8929191d20061a78aef0ab32e6c2ac928d172e1a7c043928d1106223c440918d0a9e2004282872f02a20d3c1af8bfb12962524575934b27c60cfc1a586fb0a1e15945ce48e1866219cc85f4559973619b40bd817301ca4a340d7815122ea021c397834f014e0d7c5e182cb12d6259c6038c4d24924d2caf381170696238405780cb0a1e463463c88df0ab24a925cdcb9b15d60cfc27d4b9d936e37749014b9b91922e461a78c9e971b0d7c1844b89aa2e5c6a5accbd30286452259dc55918f12ce62ad925888831a4c2204ae987aa18ba563d2ab01611fc620490668aab206c11f43ed8aaa156463b434f8ff60d3a091c33102464da485b434f869e0fb4043434f8fe22bd41a787f1241e2d6462947f1869e2b1c39587f115d92b1e1a7872b241e2b1a257c5010e0a12ba563c7f116b2312a1a7c08706be31ec1a78af5182a32ac1a7c087069e0fb61af8c7a869f0fb41a788c9159921ce336853125391e066a880b08e235b7c1b545718e4a0cdc83543ed87da1cac04380a70e0a2bdc0d996e487db1cac0538872869f021c1af8c7b010e1cac05385710e220d3c09c85fd07da06f42b0918b256631d21f6c0870ae21c44053872b069e4a4443688d507da54c457a961f15d10fb61af83ec8ae3021c39580a70e5e4d2c1b1849515da14540de85708e231fec053872b0f021c941af8ac703661c449f84781a3a21e02563c72b010e029c4398555252251dc436852511aa495c8e88b3890e747441b147118a2a1cac043815103662cc4563833f0e224a44b6288728e23021c053835f1aae42c438381330e220d924a1c1af1285240622f89008c9714e43254a2194422cea228c451296d2d8e2cf92cc88f70b8c23d4b5f8b723dca3f8c7f1010d26ee35d90ba89d713ac4dd4b5b84125d2a5acd251010d167e1be859e96ab) (ReplayFast.packedGroup 6 0x66454b86e10fe2417c36286c708c21afc3af906720ca2a14834808d00f602142e685e7294654ac456802326ea1de485b82ed0df11d7e72e86e1077206cc54b83f12022044c0cc830b0d8a1b1c35f906720ca41a42e6937504ca09dc7f68fa9041600ac3b387319dde03cc7b146e183662a5c0898a7914d611ac26dc7f120bd0fc60d983f105be286a1f8c113021a417c08280f5036629e46e68dd1152e11ac2308a6b150a4cd4296853f0a820fc426d82711abe45541ef44db8366419c3d08410822706cc0cc811309b6023404286e114360914b3d46e189b6043c7b141139d8606cc26d8a1b036629e4370905f02261cc40cc46e1880e10148338ca520b1136e0d98ec30332286c3af8e5c836747440d944af89b61f6a0d9c7a920221d8425781b32566518c248808d0aba0704081905f1d861b8453d8a570572280a0d9c76103663b0c0818f6283671d843d4901103321cc482f81b30fce29ec83386c70d7e41943d590688ec31d843fcc1bd28c506ae33f912903551f9e20386c514f51d8672e87611d861ea480887e70fe3042c7b147e7a20e417c9ca9059077a29b436386bf0d8a419483490670f5717342f396b30c864ca433f47618ec212ba3d4c58f0f3f04547b146e18dc2101483383c520b11cc612280af0e6209ec019954320b11d9e4ed959928451d8672e81990ebf009c398c30b048a3fb404a823b220602d209dc13b1ddd1b86203840920be0f3c82c46cb9dde0a3c7ea44af8f5612ba34fc751157106ce88381b320bd18e61518eee8b77440482c45b19dde13d47ea45a787ca397226dc433111106ce203840509b506660cc8a3f03663d8a2b8ca352be228ca2b0c30120c9156e82c87f11d85151e6868d1308d634920ccc19923a228fa27fc20703fe081483281df1f5113ce02887e686cf0a447ea434391e229241a38a64833306643fd8a3e8333066451f81bf1ec506661b3819913e64a740de94630aba13fa0ccc36713d227ec4f3834303310d9e1b38a3e87eb0fd468043678a2a0d9c94e81bd00f2518c2ae84f314f62a3c54f8a6d07061cdc4df905889e74a742ae81bd28c601e41b3854714fe13cc5524547a53a15742a3931b037a518c03c83671b9628e42798a4f151205e49a3455994c21c1452d452788722a221b3c36711e20662279c7370a2613cc4df906720b21964b7044af8d0a12bc83344ff93ea27b44fc89f113d61964b79906713ee13ce39b85131fb9136e83396d320b10d9e4f48a5714c6297c524836714c9134e2ab9574899b2c1432c8b108997086c7ea44af943a4f549bb436f86de2f22208ca9b2dd629e2206d1032add0fd67958cde870b1b0c2dc8d2286df2fbc32c8be286cf516cadf88ce86972f1cb1a8ac085a308147c44183810e2d4a0bfc12b29d1034612392610565025e068830502fe2f0c0688183016605fc04b96151935060e068817f012e0b44b3f818306660d9a0c1cc9b2cfe327c603818319390b46068809702fe0d2c3b8832d069209142d382d10b6227521b3c36f20a50d2e64f832d02ea326c6038349048a52fc190819b026632742ad875d2365066e287819a85a31dc42b2850f065a0d2a0cdc40d24050346068817f812e0b449b1877f26ee05fc043836717fa46f42b08175010e0e1448f8c4318ba56fc0cd4385810e1dc4198879f0e36317409e86ca86e7021c62b42d1812e0e141688305037e025caf080b306e62f245df84ff27f62eaa1b9c1bf0e4a02cc0ba8373181a51dc653437382ea0dcc60594150e5e469c7b0832d17f50b466078097070a0c1404b8385037e025c0ba95e101661c9409e82d128ee3d846b08bf9065a149c66743938bfa4e8a1c2c08702fe0d9c9568c65010e02c4a9881bd28c64c6c62c8c5710b2316a1b9c70f12e2350a1b3c08718f6318a1b2c3eb21d50d3e1b98f628657021c5fe424f810e316204bc097049e0cacba98aee869709141a493b5218e14dc4ea859d0dea1c5c5ed9203283a051445f91ae8657025c068824fa6c64b0412742cf810e310a0d8c08718c1025e04b8bc3012e2f240438bbd2bc21fd40df8531177e134c55f8acb17622b1204bc09701a20c140688aef09a614c40bd8967036202cc64f8c9d180e156c09e84af193503460438c5e812f0b3c04b830501a22b3457a8af315c62ce446c8871252257840594139873204e2168c70f0e16358204bc2cf049e06cc168817f061e1b8404b833f1dae14c486f4097810e2ff40438c43012e3172192c087129d0c3e0438c6485a3021c1958c190ae10b3e16782c906920cb40df8374859f483c127c08715c9025e9fd895d0996025c46741838e0e060a0efd4591cb9060e2ad924482ff021c633414b8ed64bb4a7084e30e7a1ceca12414183fe3ea2091cb610161029e1c290c6810f052c04385050246029c0a0817f2cf22fea0bfc14b0d3e222c41f8559069e0d7c5758afb2dba0cfc580834b1292252c494414182961a7c43f8123110246ec8c6882f0ab205fc5fd830f028230320bfc12302961a7c053888b107e220c44788812376021c282855915d60dac19f8b012a5a0a34919817f0e5a4d9405840a78246052c34f888b107e220430680870ab2029c1b2833f16020c3cabe828d2522060c94483630aca48e448589288307052c34f8881237615640438ae327ee2bd2091c14b0d3e222c41f824f255e)) (q (ReplayFast.packedGroup 6 0x247483486bd027516c612f80b5012a3fb226acec30332007c2bd86db2a22125c7f68095016a1f6c219956f20d244cc22481fd042e16c20ecc1d503d606620ead0111cba06646e68dd11f52082c0ec83b903aa3b0c370889b20b220241bd85d716365514aa790650b920f4483590d9097e07443798753257a1c9ca1c84b70b6a0bccbaa8181221d075672e81d907723ea480881d520ca082c01586cb16a9075626a90110332075400f47ab9406117c50241d587723ea4105802b1b9a374447888c1121641641bd86cb2a9207542e4906b21b212fc0e886f310921d4c30c90b72ccd1b2e40487d70d9513561dc90111f52082c01584d51d861b8482c83cd20ca16fc58d883b10121f7c43c44d5a0223ea4105802b01ee3bbc4ed87d3100a13545aa906489ab40447d4820b15c20f1e0eb905883b339748088fa904160f1c82f84d51d86046c0ec906507822c6c44d880883b33b0c8088fa90416007c0ec8a67113611b43d4c827057d07660cc85cd041600ac00f846908c611bc1de88f511ee280c05f8a1914ea29ec82c87df0fc2199433980e70c2618a48d78807104e292c53f89ed14fa3c640ec82c515021534afc44d5878e417c72e8761146d0f1e72e90111f5200ac0cc801f0af60f1c76184d520ca1efc58d44d5803e15ec0cc83c71d8639748088fa9041600ac2e686db0f7e55140eb81d50b92416483596d3279e46bc693800d09a90f1e72e87a901ee3bbc1e388ff20c90f1e02887a920b240447d4820b0db623f424b8265086a075c7f68803013235c20ccc19920be0f1c7619067080e28e207ec0fd1ec506663cf819887630f348804199878e3b0c833801f2022066482f84070fce1b9c37583b12a2641642e1885908c61aa453a43b1878e3b0c83390110332417c2038a19050a1f9c37585d30dce397408d8027055202fc7ea87df040a43ec50189ad03ba18ac1cf9058833306641d88e5c83671b5c0d9419988b60f1c761906720221fc40cc83b90f5641641e685bba0ca084439888b31ddd06661e38ec320ce06642dd47f19d86009c83390111f52082c69487bf90121f8489f8eef0e6303fc7b143c7a0ce1cc408680f5020a417c7778e5d078e543c13489a11fda41942dc86c1078246247ea821321f241641ef840314cd1cc655a901120ce397445f950f1fda1fc482f86c5119e419410887bf0e61233e45f8045119e07f4bad48cfa0ce404472e88bf2a1e3fb43f8905f0d8a1efc777893505523f5402988cf057e0ee441288210faa10cc03780031b2d24d6833901120be1b1400f86e714f6117c0748a86917f397480890671f5200ac105890510121f5c3f888bf07721b2a491c2a91ddd247eab78003215905863a8816109f1243e72e90590602243a48ec6d326e9243e01685bd13b651fcab648c18b9a417c478868326ea191c83493a90d7e2302485c20b0312014439848ff9f523974028901104164164180818891fb3ea480885cd0db62b84341937520b2192483485cb1fda562caec48f18772082c01586b30da218ac8348b4104ca3fb4aa082bf000a555246ec4031279233e880876120b200b4a9b89ac91832f9422f8be6917f417c3b086cb93b61cc2303c201050e3f521e3cfa91cba374422d88bf20b2011c30381fd06da08048d885d107a20f1c7ea96010bda13ac89c875105ae18c2303c5c51cba00ac482880910161f5c43e86cb0ba241941e086c116b6181c7ea85e1116d1b2e72e936b077201bc02880530d9522fe7d485c51cba0ef420189ad127a212c10088a71faa1bb445bc29120d1226e013889a9167009c89f937113b5227672e85d707723b0c02d8fa9004e02d43ef87db100e1f542198b5520ca2274777828f1e863f5244ec6dd2b623fb47d48ec32e9e4584100836720d1226e3f088798fae02d4438c00500dd219ea998fec83cf176413581e690b300cc20293d9017d20ee108889b0faa55b403789db20d220e60298de31ddd20061dc87ab20ce00cc1c0905f07be101405f87df0fb643ec21983870b2654cc7f695110c56542a3d5c03308122cfc87e80be8dc33b0c80880331f52082c0eb818910120014abc468784d60e046c583de89b70a8c8344451880a552a1f8cfed012a55ba1d8c1111ec506ce2f3822d17e10646761802720223ea410585cb032202fa0ccd05f004e007c2bd85c3081202fc3ef87db0fc643ec3f287cd00c234ac83290690dae125c21a84491dde014404980d682770844aa38fed004e0efc2de956d1f9e22747ea87d72e9e0a6c7774113852e3bba02dc095012604ea00fc1b314f2044c1f890110dc2007c02d808d141206643288fa9041a07fc83295891fa90666249905f20ce5bf4201951320b1016e370801f09260fc48088113036623f447f81991cba016c1d8862b28921ba41d185d7008e24bc32183ad075e16d43bc912f228a1a1c132961305da0ca21d8ca090ca2082c7d4405b9cba1b8400f849320be0fc48088113036629e4833847b2dfa100c50490590416011c1e883c72ee63ea200fc6e107e2044c0d988fd14f223fc0cc8a6b09b6041c078803b20be58441d8875f279e41641dd90650b9a1b443bc88b708a2016c5da8265282e0bb400f475fa0be419c37584030ebd1ea62eb936a89b7397408981b314d6136c3b0c3c1077a41943afd1b120b11b861f89011022606cc47e8a7911fe) (q (ReplayFast.packedGroup 6 0x89c0ef9069019a007c1fc80bd1fda190409b81c31faa080472e81051d86016c11241c383be173406686dd20d2007c1fc828f1f3a3bbc1dc91611036207487d87e1081a3b0c21290590072172c1c341379fda41a45a08233043639747ea89c32ac23b0c4078425100a0f1a05ec0cd03be3ea4834801f07f20a247778271050e3f5402a81051d86016c01880bd0fbe1f6c3f2800720b2106c82f843701ad001e87d880703860de42e58947000e076c09b81651e3109c67d48227019a0a2477790691cba00ac1388ec3227e1f7c3e38607168255a42654271819a077c1448eef00a2007c210842507e2417c82c8fd5077a2b0a113c1df20d2033400f83f904e209647618fed00b61904112cb2d0819077e8349067019a007c1fc81df20ca2d7c45088a5086643ec11384511cba08947f691612ade3bbc04a80f11d85089611293cd04a617742ef906b20b2171c9f48f1888a3089c834801f07f22d7c45387e1114a43ec45090f100c2416422883e51fa91146066801f07f2084c14390f91fda09a47618095004e02f2113d069003e0fe45af88a1086643c40668fa9044e3fb48b08eef051e3f541018a98881b00c48a34227803e0fe45af88a5100e3ea45aa8e5d114243c41f88fd5040634a4ab48ec301e23bba0efd067081a077c06689a11d86007c1fc80270b82089c1298886881b419c83480cd003e0fe47d4840d1cba114476180310b6217067d38fec8b7726cc05e45b19f52007c066906920ce103472e84511d8600c411983f9050e3f541448eef01261fa405e905f0fbe1b7cb4788070ea6059483585851e3111467d485c507f211447f680f11dde458440f87cd0dda1356083905e88a33ea42e2863d07f20a241438eef1faa1794086905f0d6e1bb421b917d114110367d485c520d2033401584511d8610347ea828f07e23bbc7f68d9b227d11462e29069019a007c26a8fed08a200ac2e283f9051e086c77791611036207c40390fb0f9a076c37689ab20be1dfc20e9059128e0e1c38783b92e7a41aa26ac5c507e211467ea840d8402453a1f8c28701990dee35f80b085b3025420680bc83b30a8c7f641b38bba3ac20ccc3d70365033655a80cc82771b146b482bf223654e2066c13b019a3974808801f07f2066482f81d91d86009c05f87df0fb61f1c3ea843305b20dec832821107825d34459883886f7007c066813b202239740cc81d91d86009c1fc80bf0fbe1f1c3ed843305b20dec7f695330b2a0fc47ea8053040a07ca1f8c6d10bce190c2ec81cb0552085c89990cb07130a9c40c437b8276007c06690111cba06640ec8ec3004e0fe405f87df0f8e1f6c21982d906db0a8c08d42d99d86397480890692cd63f541f881ed8536046a0ecce5d0332417c00f83f9084a09dc3289059077a07641ef8a1683b300b40fe82171faa014c03787d10fa643c442283870b2207ca0ccc01f07f2106c21090591d8600b405f87df0fb61f1c87d843300c241940ec8fd500a60814b35906903323fb4a99859503e507662108ec3083641641fc85ed042e2ca41dc83870b2654cca858fec8277033472e901120ce04ec7618027003e0fe405f87e30f9a1f6c3ef87c708664eec7f683f9032241a40ccc2a31dde014414e8fd5040a07b20c8caab2cd62d7c2e185c11faa419482c906b042e0134b26413ba0ce40440c8905f0d8a04ec50e86eb231e03320c8d067019a3974808801f07f2107482c85c30276463c83286c304220c0462780608277032c00f40cd9cba404400f83f91f5200ac10580cd02763b0c0c89059017e106c3ef87db0fc2417c40387c70866209caa485910b262cbc834886705460a7477795671fa904ee8088fa904160fe4210842520be41641de893c819b007c1fc901120ce3ea42e28e5d0056082c495880b0f9a2aac8348803086643c409d8eef00a22cf40668fec82773ea48088e5d041600ac495880321e20aa47ea80f580a607b2066c29d03da3f5200fcab50332397409d801f04d6027c76181d920be0e241dc868720b243e4113821320ca3cfc7ea409f8bb209ac8f490692a1e19444d0810d1fda03d40fe821320ca417c3208eef1faa1aec34b401f827639740cc8fa903b2417c00f8ec300b60334832809f0772227482c85cb08a1033672e801f1d8604ec02d81d51f51027e36e85cd1f3a56c47ea8fed138641a48f982d92265007e0ec905f1cba3ea4015813b033209c407a8eef00a20dec1dc801f20ca0db41ef806f008e175c3e880cd23d221ec04f906913763fb200fceef20be066400f86dd23e641a4862843714ea11b4543437b833204ec0ec905f1cba007c3b08a6708da29b436e82e306da28020ecc79f02750756015957b16a904ee72e901103aa0764761813b20be0dec83282110d8e0e241dc889b0f510dee09d905f202206641bd91f320d21afc72e81d503b23b0c1c48801143a231c82c437b9cba07540ec8ec30276417c1c48027033217640e5825f0b6220047f687db20b20254219837b270255bc83486d10bce54ac8a290b68713440482c8405077a299a09dce5d20220764761802703aa04ec1dc85bb0772116c76181990caa007c2fd86db079a544482c8fed012a02d43ef87db21f610cca99956f0b260e249f78885116a1b24058413b9cba40440ec8ec3004e06640ea85d92202416426a9065060216f441d87df0b62) (ReplayFast.packedGroup 6 0x6c40038087177a0a048088fed20ce00e4834820119fa032c1608ce1104a20843ea84332ade2cf400180051dde03dc078905f1cba11a403642019ba2373437186e70bda174c030855e83df04dc83241b1840206c400341c5800e021c5de823304f9016e377944e80ab016c7c78e43041e403a01cc055060600e202acfd520ce00e40fe805520ca178c0e290110d86001c04381ee819b001c04396b680d74044003808720ce3fb431f953e80ab001c043803903fa07148088055104a0aea02ac007010e07147ea80551d8600e40fe8bbd050a08b472e802700a61f540354055838a4044833803900aa1b1482f822b15c241648088007010e00e40fe8fa91152075a02acfd500aa08b472e80532022001c04381fd060101568338fd5202201547778007010e07f45de827d019a03c472e40cd800e021c06684da80ab001c04381fd00aa0c0666482c2838b001c04396b7007104ee27a912480730d9c7ea813b20ca00e455a9011040e419c3618007010e39741808b41019a41a40e282812a7a18e20e2c2071682014c83386c3124e16e42f181c5008a0974b268fed0f3a41ac31f8815174a1bf469143019cba419c2dc90110d860f6209dc3671faa00e480890670602397409d80b10d8a1ae482f819920d104ee1808e5d20ce404401c84ff16823ea414284d50d8a2e7c09d83b907a6237482c413b8d8a2e14078846902763bba180c039000e404427f9067010e0fc4201905f019a41a40f383b9079a41642038ec3060254d459f44078806417c04384ff168209747f6863f2a7e03dc777440389fe021c36280b7058a41a441281e70faa0ee400043f1a0ce404400384ff010e3ea44548904819b1ae405b4039a022419c35980390e82033483285e30b72081c302889721e22ad42d340cda022419c00380870c4e13fc5a083f11cba033436b905f08063b0c1408407027618e2201d05f2022419c0788eef02760fe43af43f18c4e13fc35980b720d21b5c82f82c5104a208c40387c721f6224c48289ad1f52416488083f92a7255c201ccab50d6600e48329011040e39740298007010e0b1441287c725b90f6600380871f5200ac97d4039a022419c003808707b200e472e80cd0bce1b5c559905f20b2100c09d8eef28b22d040788284819b40443598007010e1b9c8348b9901f63bba01ccb410d66014c05b9069058a209441088070faa10cc4828fa9019a0ee401c806f1d86000c12e8d971fd90f6627f9010878f00fcb264379ac1249221b3c2d304650c06029974c852b14bc3d242898e6e46a49c242718a5e4d82135c531272508ce00380872e41089e5bf80871415086e9c38295250508061668007010e2ef20f3c5d31175078e0f190570782395a0f1c3bb077a396a0efc4e3232d076e2f185bf0c0a51acaa241c3893e38da0d9c2a10ee906b60e581b282c311c431741058b4a466207ad30b035903362f385d30c6902fe2018660817702ec00180be817b10cc54c40b7a21a59aa030c5ed0eae1a7a02dc05b1c4a08447d2405b841a082c72d401f87720e7a003c0cd017a001c07a81e704d639746c59065003e08241b3401f819a02f400380f504d6362c83281e71cba007c1fc80611d86016c01382911faa014c082841b20be0f0405b937100dd041600f83f9019a02f400380f504d6079c72e8d8b20ca0a440ef8fd480c3079c72e83f9084a2684328905920ca084c0308fd51086178c8ab40f5817a033400386d51b9a37447d480f503fa041472e82911faa080c83285cd09da44cca8083d902c104167d4820106cd03d67d48007017a033400f83f901ea397410d8fed020a3b0c018840d0fbe201c85681d70b7e4164832823307a644ca07acfa9000e007c1fc81c31faa076c82f821b1fda078c761840d0fbe1f1c07a41e380a600ac1fc842520b2172c1de9537070d076e7d48007003e0fe420d842120b23b0c2e5821b1fda1034a2595488227197487f9146800f076c003906503863f5400f80cd017a419c0898ec3004e0fe40f18eef012602dc3ef87c707c9078e06682970179044e0898fa9008a09a411381fd03c5089e11381051cb9089e1488fd5044e321c82f422787f210740efc9b920b1044e1488fd504060a447ea85e305163fb431f8b8b0225001e83380bd019a007c36c85e703863f540038ec3044e38ac0ef80cd017a0a2c7f68095003e0fe401385ba844f007c06680bd03863f540038ec320ce0fe47d4821b20323fb210dc0cd051602f20efce5d03320f4c216403987721f54ba640078bce1b6483383f913423ea41458fed0c7e086c0fe82011cba0a5c7778055013222ac40d800703be4162003c039000d086e4d08fa905163fb42f386d9052e3bbc27a8803120a075c72e90590466077e1e98b82838702f414880cc817b033400f83f920d2077c05e81e71cba070c832821b1faa08241128ec300b6009cab0880f0fba02da112c5e11cba0fe4210842520be416418086bb0b7a2254030421b8386419406681df017a079c135801f07f2084c32890f91d864164180805b0b7a552a0e1c0cd03be02f41358d8a826f562472e40bd9f5202f483281c31fda077c09b81db956a397209bc01f07f22d5440487e110961034030813683873ea405e90650b7e077c83480cd003e0a2477783f11faa080cab4880f100a075caa28137a0b2109476140bd9f52)))) (q (q (ReplayFast.packedGroup 6 0x7f42768e5c816f087c016c09920be00b40fe901101ae397400380871faa02dc8348bbd03b2014c003808700720aec0f98825104216442ca880708665764a998fa904ee3b0a04cc731005b404406b8e5d000e021c01c802d20ca026482f86c7078233f466b811b07be10944978ce1075658ba04cc02d20ca404472e8eef00a207f406b8007010e00e40e290690d7a243c2f08cfd0586106c4128821100e10cc3f2887b07e23fb4320809904861a5496980d4838b071472e8eef053a17cc01c864300a207f409d85d9099610d41c486b0838b00b483290111cba3bbc02881fd000e021c7ea810d8bc607ca016ceef03fa404472e810d20d2064410b802d06f6417a016c039027619242e6802d08420994341402d9f5200ac8088051000e021c7618093057613544128823086a1f543ee802d2b0602e20c8d0111dde41a472e8051000e021c7ea85e503e5043672e8eef03fa04347ea8217053a04ee7d49011000e021c7f6953f0576164c100410d8bce00e432185cd20223974777805103fa04340e28137039e08942da868123e62af40c88677219606cc358413782764042086d0110bce00e432185cd1cba01440fe83fb0c5e04340e782250d0247cc2b38421083604dc2678148844b001c043803904ca097c0f982bb1d863ea42c8937d1049043680881fd0275035e1a784071cba001c0438039202204343598225057a082c1088fa920ca194436886db1d8641a482f80d71dde0a6c7f686412b0a54ca06bc6b3010e0144049843701ae1f9418042bd844a043420382c51dde0af415491b901fe1ba2162c225021a1acc8088e5d000e021c01c82c520d2114416188251042201c3ea87e506ce419448784db04be43e21b3c0510072173436d905f086e100c06b83b9077a024c82c8ec3084a4daa162c0510d66001c04380390da61b4482f82c520c908962038e5d043e114a086c407021a06ec15e410da022397408690650422101c003808700723bbc1b390690d7a243c1618825100e11441f882250836046a1f8c4e300710d9e80880510422001c04385f3053a0a9c7f6809907e24044003808700720d9c21a845c89db001c04382c3104a085440384da89c7544426dcb551f511356049845c8997404400380871fda026422ec0d70fca4492229d01120ca08440038087042a0fc67d488a916a904362038dd11b9a00e42f685cd021a07f40308630821b101c2f68e5d021a0fc42299729043e101a229d01120d2417c35f80390b9a17b47778437043e2e4c862863287e317b41f88eef043e5ca21f8c0390b9a17b48088007010e087c1f8863288a3404400380872abe3fb2086c039043e0432203c34f1faa397420390690bca114480844079faa0c0c72e9011080e41942f18450858b0f041629553080511461028053000e021c0f9d12703e5101e808820500a6001c043803922660ee45f5840380725d340378ec3005619447d443b1838a145c32190cb0756114c9ba952b07ba2d241d8871b0746104a1fdc205000e021c1f8cbeb00590dd61fc83c100a600e41f289b9102641643eb84252e9a3b0a05bc6bf016d00b61dc83cd13b600b482c413b800e021c09d8fec857b0a941ba41e383c60af21ecc4e31c690436ac980190bda45ac2e686330a2e073432189dd2ac604321d8d191169106660cc846908be334a1c4c5f3039a1abc1c4437f9a0a021c54f41b38d5e05240e781b286fb345468f8d2d08ba34fa1b3c6430396176440c42e1825a0bba15ed05b1cb20efc82a428f9a16151a119c03f03d1084e28687150eb107be0aa885c838b0df41bf886083630034177419999aa117467541918e262af20c3c67915b104de8c8933280db086c6e9406b8b9a4b9cb548d9e807300e4035829d20ce00e4035806d050e404483486b90162419c143901120d21ae400380870dc61b9cac48e5d0582209441187c7112606441fc950f07624f4a086d217157101b60358039053a01b4833901120d21ae4058906700da404483486b9021a07f47d48007010e00e437182211cba4504482410d9f52419c036901100d600e414e90690d7204345a08285015e04dc5cf80070a9e40445a085c5053a41a431e86b9010e372c6e782bd223a0914412882316de201c44981770ec65044518858515561fbc1fd8186826f419c80885c5053a41a435c8007010e04da086c10d1f5104de37186e715c21ed482c410d83de4042036c06b050e00e2035d06700723fb403586b3021a04dc80886c50d861ae482f906520d2066410b81e7055239741dc83cd1dde014482c8b3d005a206c3ea806c826f04340358fed20ce00e445b86b30c7e1ad435b906520be17b414789a11c563bbc76183b9079a026482c823f102e2cfa086c06b20ce00e47d4810d202209f43619065043e2d041058136821b0d3c0038087177a0a0c01c88b720ce01ac35b810d20bd01ae01c81c5042a07140fe81b120ce3fb4003808700723ea42e282e12022084c035906884270af44128821100e10cc48f406b83fa01ac4914201904a201caec41c58162071480882131fda001c043906700720d9c100421380723ea40e2901104fa2d040f7c20b041a07ba0e2c34f036300e40d881fd038a084c10b806b1dde0aa400380870dc631820d8cfed000e021c833803903624044119836785523bbcac28b3c860320841604233838a) (ReplayFast.packedGroup 6 0x19b419f85310a7a150c0bd95150f5a20b426b84d118b604cc1e187c50192063c1ff8c5889eb039c9d044ed810e254a275c30b2ea60cdc4e04139919a04e2271cc0f28aa32aa26dc0f72ead135635a902889a705442bc817b25ea069417880e70b4a1bd420544cf8e7249ea09dca2702750d5609e8bf2852b03941aa82b281bb19cc16f848d01960a5406e44cb8c4e5bf2258c47d111912ae16f84930c4e084ca0b86ea86fb4c3462b40d78a9a035a0edc20303b5018610f806085ab00e483240d585aa0352147c28f06f9123e28c8b9c890b0b34255445d8a2e1a821f8c03907e10f6616683d888a714cc32542c381660b0a109c7350425114627884ea88731db437c4437807247aa210c60f0961102e25289ca8807152c20543f1ad76123a1f6cdf91d390f661988ea2874f167c6ac417d8812197a077c20721a10366077814901b103261f58477293247ec0be817b0192008a1a2c45b08c6264c5b142bb89f60cfc66c898b195a336c6108b630ed20aea19ec345067907160e28c5e871327ec0438b1286f72c2c04389f2867b20dc3e490ed2396148428f95bc8577116ca17428baec652e20e2c087147d04d6043813480e70b5403941b98aae4d1a09ac039147d035e91b8c3681ab1a9c1a8896d00e71a9c94b835127ea1dd429783d8807301cc01c9319051501ce14580392baa0a2c19e95e101660ff48e8953101ae0e2498d858f0606116c0588073187a34846a28135174d01ce2c7845b00720a2c181931b071254c419e91d101ae578405983ed07fa06e432c80d5065a01cc56e8b19027a0aea039c65906f601cc09e81c518e101ce6128b4d18561804039437b86f640ea06ad5310072474414580d70cb20ff42c7845b26360e24af0872501660cec34296410d164dcc61280d518550e268e880b10712474414583fd060618dcaf08725109e48bc852438985165784392828b2bc224b405940d798fa578439283fd060618dc2428c7f01ae4292145c7fb05150dd65fe929118c50a2e19e803923a254c419b8be91662021c94e87f90b1e157422d8363051631ec6828c1f19c6100c66c813d06e90a2e14583f086f705e424c870f268e30aa06bcc770e0a035a145c28b16190cf601c833d2baa0dea1bfc59928810dee19e80392a624024af080b307fa4c6c8e8834f147228dc0588a430e165bcc2fe807315150d3e5168a25145e288cb798a2a867b1fec01c833716620cf463d89e4867b2fa4521409f9d6e027c81a40d58706154406a420186ae53220ecc4091ef50716a16897310da148c3c4403980720c141c480392336291c51a9531037a474498d94c728c621cc036833d148a28e451b81c5145603f454741c583b202241a740fd8aae03f204fc409204500e61c495310072027a06ac3a710a9027e3fd8a7d154a155c5168aa7013e0ff4af08a6f01fa2a4204fcaa506fe2a9a01cc03926c600e4af080392a6202cc1fe809f15022aa453996f323a22a8a04fc3fd016610dc53f842123a22a8201cc7fb2a6200e44b7872b06f6080404f8c7b13f5027e0de946300f2035201cd531148e29dc0db94c7258210e42bd8a390072156404f4039836e531c0e2803923a22a3a21cca2f14e22aa453f95cf15250dfe8e8931b0a4e0dfa21bc35f0072296a04fc09714ae298c52d85512856027a06ac08713d6278c28380d4884329c44298a2e880f05e45244403954a021c68343fb9516021c67843f19622021c4fc43b1960256321c4c57b012d0dee2a9930886eb196415d4367ab2a0aca07ec70f01fa46021a7c75d010e0d3c21c813b140a236c15c9278869f021c53a8a030d260ae48c1428b85162c12180c09918c5034639480d100450b160438a3285872c2404389f0857b2c0c04389ea8577155ca16897310da148c46a878685172c0c58796f3161109de0ba8af8844b385c7a6820f1e61085e3b486cc840331ec4f441f3810e28da0f8c087143d01b6043806c83b304340438439147611fc07482cb037a047a0e2c77d010e10e451d41918702215c8dd91e482771964269413781ca5c72086c087147103f65fb89ce81af241c61440d58eba1cbc46840cd810e291a05bc0871429027e52b89bd14a902660438a4280db0d144f2406b810e27f201cc5530e0a140493b402d8056083c1e0959716a9001e01680fd005a035c72e8007010e3bbc066905f007241941e0806b20d210dc35d80b680d70a441458fd51fda082404f4039819a417c777806d20d210dc01c802d0132035c0038087059601ac62d406d805a026401c82cb0bce44cc321868123e6238c03686b0819b1e7c01640b799ae4314676409f8782178c028803903e220341ba88131d86027c3eb8fa9005601ba04cc02d01ae0332016c02d2022035c72e8007010e026405b8fd5055241a406a906504221af45bf40d5813200b405b91b91fa902de06b8007010e00b472e9011040a2df45bf80990e62417c23380e916f10266016901101ae3974003808700723bbc0288099016e41941088b7f0d7a41a4321829d0be604ec2ec865107123b0c358843509a902de0168039013217b48b58dcd1ba2018204cce5d1dde01448088007010e3f541028099021a419204cce5d20223f5410280d7000e021c0168eef124200e42e681910c86179ca809133026e0a841fd83b1103100b6016809920be404405b90650d8e)) (q (ReplayFast.packedGroup 6 0x4da4125407380e6003c57a80d5019201cc0e840d5860a01cc0dd8bc901c60c0c169929e8193314c039c0d500e6003c06494551599032606a8073060a063c076850f001e2b7458f876302ee2d8459b8ac914520b9458c8503019211a4145963d10fe22046d381330df60bf4417918d0caa0c0c2628313282244543fb40d5801e2b8c039c2bb25a20c140c780ed00e651542718c01126e2d8406a80b080e74b44076812312ee25d40398ca88247048c63e42bb81da0aec182818f001e314461b887f1106223c19187070af628a4622925d06062d0a15dc305031e03b428782bb188e2fec61b88812376587c05842bb996e332c0c8c46d0cb25a94440918d23762fd43c186fb02660644262413b88da04ea0e8c2e301d9063e1928c530576063c19280ed0e82539419585052e6222048dd918d10fe05d4076850f0e82158c2a781bb091a0b940e8870724de2fd40c6878318aa04cc0578655060613047e9842a83a30744188432b8576063c19285052e62220c428888f11024634076850f0e820fbc5fa80b1188a04cc2378392831f063c192c0ed05761d0428785050ac6153c0bb832525a65cc416f8881231a06ec195848d05ca32ac8f7818d02663d8c057830309820cec21586751fa50cae2829731110621444478881231a03b428782df0e82153c1f780b118e617f423791ef02664e8a192c00f15ea03b428782bb0a0a0b7a191c1d112720c4606a8c1285c74b4c655897b12f201ca15dc2bb2012314465380ed0a1e1ec439982dfac7a126c14542d7a5a62bca15dc30519520c1415d92d318a108661c6920108ba121c38a832283a356fc5fd40ed816603b4a0181d1015202cc0dd96e9060a302a0e8c0ed0166500c18280b30142220c44781d109fa08646c48c0b2eca0c0ca7d874884330c1405980a11106223c1818219282a5c3210cc303060a06ec0e88c39169a2edc19680e3184a180492a40ed81660c1400780ed027a230c3858af281db003c56640df81da037a0e8c1d10432063a0e8c1d101520b7a0e8c0b305c607445fd90d718a1074616b81d085c70744aea82df81660c141aa94152e8a303216bc7bb06a20742169c399194d0746059830503a20b4c16b90d717f50b5ea018c1085a7063c0e8c305016607440078af701620aec16b800f03760b4c3448acd027a1d2c98742d78576003c2a78ae7187e1c2c56642bb801e2bca10cc311016507469698355181d063e0078ae28293021c1ba40e7827a4c3206fc3b31361003e946800e819311a4a90400f810e5d4c0078c428107146c34c87371dfe10843ac401785be132a007c0c902ee5d4c0a8854f010e06bc10c8505001e005c5e984f50266020c4c980df131e5954440918d1eea063a06fc7411195020e2498b62802f003c287849f04321414064975302a215e404392cb01ce020c00b85a9039a073c4c5898f13260edcb2a84f910fe220c396885f111e24c442388e71242033c34582e30561020e0d780c925960524007850f043214143a0815122ea05dcba9854f0612237c04482e30266050c5c480df0106045c22d80af0afe4dbc44040e7aea6021c4a780e6801f032416b82190e8203241859753010e0aec1ac80e7066a07442d081cb0b6624ec0078727155d0aee4649753010e317406492cb043214143a0830b2ea6153c04384fb05760d146108c59067e58fca508c2284330324ba980870432124c195832502a206bca8b9175010e20ac4a78b588657086416b80c8864b26745b142d797a6124c0078b62843306bc064975304324b2c0a481512a2e143c8ba830b064a0e9c099814302ca008c06f81af019205dcba9854f010e0b5c5b1811708b602bc0c7918d110215fc2818c5684335d4c043821918c6032496581492ea6021c185851b06560e5462e9753010e0df412743a7835e134c4164395835e021c099813d09a62654416432baea60fe41ac82dd066a04f478c800f074d0866ba9832a81cf0e9c064c0b101ce0324282874102ee5d4c0a885790a9e021c0d7917517a6022c27a813302920c241e1836307ce15fc4408883231a223c1f587490bf6063c05782192d6e536210ccbd3028605440d7951709ea0524045917517120e5406f8219022d0ffe19b800687d7022c3969681129e2e221f3c46d08ce264c0618cdc878703240738bd3026605440d784f52ea6021c08c8467261e2ff208cc08718b5039e06485050e825d4c0a8854f0af6021c0d7917507860ffc04480e706c6143ca8b856524fa04642bf88832dda315a08cc45b0cc61c2423783eb131a262c93540e781925d4c282854f010e129c07383e70afd039eba9808708b6198c384846f01ce0fac22a8597131a262c270811887ff1d04ba9830887cf2204306929117f90f0e3a0830b010e0cdc00380890c6e4194b6c971319ad032646480c8872b008c8a48394823305440d791750be2113c0d2817b249220b4a749105151a04621c7c57d08de1804a8440c9aea6021c4a79753010e318c27580870a9e5d4c336817b0a621504263843909da05440d79175249214f4183851b0af2319c0588b530192315c2679207071e316c3a986212bae2b4c1f48c58871f15e490f8c5b2bae0f9c1f48c59090e0f8c9b683df09ce0eb40bd838f26ad0326ba9808718ce1da40d781770a9e15ac281857d08de180443f88811106472c8c6885109f6) (q (ReplayFast.packedGroup 6 0x14dc0394597aa3a01ca1f3c3e700e5165633580728b2319a4039427584ea01ca0eec1dd00e509be137807284cf099c039427984f201ca139c27300e5097612e807284c30984039426984d201ca136c26d00e50996132807284c7098c039425f84be01ca12dc25b00e5094e129807284b30964039425784ae01ca124c24900e5095612a8072848f091c03940c5818a01ca2c7c66500e50b3616680728b0b19d40394285850a01ca13fc27f00e515fe33d80728abf19e403945598cde01ca0f0c1e100e509ee13d80728183030403940c7818e01ca2abc67d00e5154e41980728197032c03945518a8a443c1fb43999baa008a10bcdaf073102f687880bc837705e410b4011802206ea0e0c011038108660088218895b004425644ab802212aa06ec01101b9034600880d081eb004407a45478022216a2a0c0111711149e008868c832700440c94523802220c2290c011168d061e00881868a3f004490b451d80221dd2288c0111285141e00894168a03004495844ff8022489227ac011261513b600889de89d7004460444e380222662270c0111751135e0088ad489ab004428e44d380224992268c0112e49133e00890e089970044b1844c78022584a24ec0111251126e0089382893300448974487802252b2238c01127c11176008926288ab00443b7442b802243da210c0112491104e00891908823004491f43fd8022482a1fac0110ef10fc600888d287df00443bd43eb8022199a1f3c011216d0f0e00885b48047004401143b3a4fa0aea059c01101650e9e0a784f88733564c3714379802205941bc4397855a03c40cd4331866201ca1cac0b12e3e31921b7cb05010e27b2053c36f0822029c04383f487270ee4319437d8cc63354675846519f90dd64fe8039010e0d545be8b7b01ce2dd21b8c18313f90d962ea972286ab00e4043835516f90d6604a8cc286ab021c16e940315610d4601c89e113fe284450791c114110d3e2a291fb0aee1ac21a6ced30c123b1a1a5cfff1e0e12a47f943498536045a1a3c67300e50d1679e8f5505f63dfa19ed3c700e50cd619a8245129d0b1e16380728677244c4884335810e23ba199c41300e509f613e8072865f00440e79400865b4574b4686f70f450b2e165807285030eec731401180220916053807280eb00cc16c4021848a01ca00ec28100e500661ae83b11ecd00460088021003a00644a9808700e90a0e1418072837f0aec08b40ed867a4aba05bc5111e7901ce0398a15010e0c145de407381da285403980b7010e2f240df872506e23dfa039c073178503b650a8087177a575450a809700e728540078ac1178e28540438bbd175603b45e4807324de2f2c8ce8a15178e03b45d58bc90a0a5cc43838cb881db021c5de80ed0a0a5cc4441888f1102463443f91cb21da05d42a7800f065a2eec1a591ef179604cc35584c3067e1bec9a98196865b021c5de80ed0aca1414b988883111e36243b8832f17961cbc28292710e8d085e1a38217267106fe0df8bbc816f02dcaf08bbc85af0adc16b82da8657337c0438a78864b021c53a43239966021c52743119b4637a41078d7286075d5c81b90a30d8e4262172c2e3204a40b435b902e85c70b8c36086bb20650b8e26a902685b73e5435f86c521390b5e35e86c721290b4e1068e2685a30aec15942c98eba240210cc0cb0ac6086215dc0e90939092e2a795a683a302c42378a3683831594b5341bb8a7614d4a1c876e8373143c88a94d52c9a45a209cc47106c9038e360900e81671ddc89783268153152c8e640a786060c1405495e10166029c0dd80e3141a2dc49b181770932070401c82db1e9204e44768b8f174e00e45d186591eba1e2c7ad86c703723d6423f8b94827300e41f8848b224218dc5d18f590d8e3d6a071c1bb0152038c9b189fd07fa578405981c128ba2d5c28088ed02722d3c5a596f31689038e0dd80a92bc202cc05380e311da4d8ca988b6916de2dccb798b6a837702a4af080b30af60b6c07188ed26c654c439281d10376025a0e8c63700720d3c0e88aa5153e29bc387860120c5074601c8e330e16418a0ddc1c100725142054c0a90496025c15d40a984960aec0539753060a02a40dd8b7111f22aea0ddc24b05765d4c18280a9014e2d44556854f118a2d92054c1d10576092c05497530666029c07181bb0c6e0b2462882d719510b268a980b0857728fc12581d1148e5d4c05489e5014e28cc18280e3148614147199388849757540e841b183624eaa0e8c0a704960744039809683a3029c125807316ba092c0e880a700e632720e8c28d014e092c0399009252e313460381d11935092e182824b01c60aec51f8a1f1486291451b87070a9a5c2215dc0a71465092e18189fc844b003c04b41d18e0e20a405840d59e063c341068f26819308940918e1504223ce2053c3490192029c3b880d4814f0d24064832d014d066e0e8819b0c3a0b420ffc99b05660ab42f98daf1572005464c40c986920cb412294bf0fea03220e8c19b1c5e07fc71c419b9c9e18747cd418f8dea42ba064c18f0192025c51f40c9819203b41968349048a0c84a5f82c9060a48d40cd40c9831e0c14522854d1486287c282946d290d002e00e80130016006c064418f865a0d343bb8245283e0c840c095f326b1048e112820d0416387206ac32d048a507c1cb83208193) (ReplayFast.packedGroup 6 0x45c24b81630e9e36e4b4041238246035c13a81f101fe02da091c27502c63cf40b28163007212ac05895cd04ea09e4137852302461382291c02b006237ec70086bd1c0513861fd816502c6091419b830b0772098c27090ad03ae16dc2c985bf0b92148c11e881b0faa0004733956b1cd5148e7f8956b1fed138612283fb066e0c2c06b82631006202421987d709c219fc31d823d1e8d13861dc81f10baa000472982fb1ce912ae1fd952b0baa035c237408d811a369224ec163022d11be13a81f108cb06ac231c16306770d140f841ab86763e840d5904e87f7035c09a8275066a07c4122879506620fec229c3b106ba10f68408fb105f6410a1fdc55f087a061a1bec5e70bda0aba1afd03f05f641e2192c3251f5e0bf47cf432585fe0be482043179e223bf417d8f1e81af04d413a833503e2091406b8d8f2eaa0bbc8f882f1003604bcb2b86f70f320ba41d8835d02d90ba62bb81870d5e15420b6d0811f620bfc79040d78186098c13c826f00720914198831d062a0c7cb2b832502d605b40b1899b05e6005400d83172cce0c241af821f05d202c415980ff01ad0ba6b3686432a560aa42eb8607098a114c2b482e90a890d7e1578dff2a550c961989657063e0c5418e826304f209bc01c8245133642bc1798015025a0c5c92383090112574a18bd66d0a360c1c2f281fb0c8654ac15685d70baa13142b782e98aee5a2a16ec1f1052b48f479e4221acbe02c20ccc2f9208d04d60cc824502690716122833683833eec84d82ff1e4906ae17f8f1283330cd43c8879504f20394291414d848a071209ad28d066d035ebab90988187035c19a8039048a030c09a81ab0332337c2bf859514ba0cdc0a680968333030c09a81ab01ae098c13782450132070209ac0c301ae00e412283f90332021c04c822101621184235813501ca2a14b548a6a826b116c01c81352ca62c5a110c1990132030c06b826304de09141a381c180720cdc14a837a8333030c06b845b04c609e41378039048a07040cc8cd501d211ac08d80b101d20ac422b85f705ba1ba4110973e85bb0cd401c84e105b9070606180d708b600e412281c101621184b298cea8383030c06b845b04de195401c8245068e34040e086e885bb025c52e41c183e200e42fd862719fe1c1c5c040c3838202c423680c2838309bc13180d7048a0ba419b829508b609e40e0845f023203a492983170c0e44c208cc11914b202644f741c18b0a09141b7809918b1053620895ba8187091417480d7064a4b9c01c86b3029a119c1fd8655066a07c40e080c305ba2a0a192c2e90d66091419b80d708b609e4137828f2cda03a408d8317043a3692174c0d708b60cd412283310aae061c172846d08de0a3c15580e9218a299a155c087001e32bc67392d306dd035e06b845b04f209bc0e8c0e9023a05ac08d41ab807209142ab832a81af06ac0e882ab05ca00e412280b10d46071419a824508b619540f882e908be118c1928a5719ce339466886570eba31dc06b84ab19c50c9619a808701322d8c4f642e9848a0fec174832519b90ba61748341810e28ea174c33503e200e4122819914b233cc32b875d19d212ac06b8cee85cb0d1c05842ab848a0aac147c6b308da119c192828e855700e4195809708c22a120e8c58501621614122845b04f209bc0e882ab0236022c01c814c83a3161413181ab0c8609bc1b386b10be2179c122845b01ca074428c808b07c50b1601c8ab701322df20a6c37d010e0b9209ac13508c20532147d3af08ce33720d5c6a70d5e190c22d8039058a15fc0d5808b051d0b1635386af048a0b14058803918be119c62d42c58d5e1a9c19a852700720264058874b15dd074601c837d013202c401c81d1029a119458b41d188de119c58a41ab8afe157c0d5828e829b00e4592809919d504d601c8b1d0132337a076c33f0939026604c8135058a1c74076414b8a961c8209ac14d026a0d0404391d3147902660768135029a0d04185808706be0cd404c96c30a0a5b748e987210df620f42a591f505d20cdc51c8a3d029648040e8463d8d4e0b3415942c5829a0c2c31e414d858a0534076877725ae053416280870c962914076873700720d7c0e280b12d8228ec23396a5111620fc37f830713f9192e19882c4829b0534076c08706be00e40e280ed148d05361628331058a021c1af81f1007207145228a430a0a30dc4418bdd111e053231ec35f066d18e60a180228c6b0224267431785620c5c15a44e18d4a1384a6841f1848a07c45fe442183de1082172c2e5150a119453542e588de119c53442db89ea069216bc2e505ae1b0c16d41c38a3e070a318c00f038903f601c8cdf19ea306c6808d0301fa335230eceb91d0a0bf476946099e1a401c17e90388c0f022408d41c181421c3ca034073838201ca10cc21900e5005e00b80728017002c03944ab895601ca06ec0dd00e504de09b807281a30344039460591c201ca242c48500e5179643580728bc321dc03945cba71a01ca2e3d6f500e50d861b080728327064c03945238a4601ca290c52100e517164348072830f061c03945c1939a01ca2ddc96300e516b62d680728b73520c03945b592be01ca1ecc3d900e516ce59a80728b6323ec03945078a0e01ca2d4c86f00e5169e595807289ab135403945a1ac8601ca2cfd3b500e5131e26380728a6f))))) (q (q (q (ReplayFast.packedGroup 6 0x7c2031c9030a89013e4f0809913fd00f60f88db71b420bec6f8402f807a059403a802f007a1614137804f02c60882027c26f04ea01d405e80c3113e00f40ae8169048a0c24122802f0b0a155c2bf8595009e018c03a841b07f209d419a851f0eb2274c06486b10be2041427c84a71b4619846ef40c98aea591a061c03d02ba05a4027802f0b2a15fc2c28335048a17cc29084a301861ac42bb84111571030e2518575088e13e439a8308817b01d4027803d005e16542bf858504ea09bc19a8237054e17cc29084a302d2057440c8575088e13e437a86ef08dd01d6017804f083600f42ca857f0aae161419a824500c6030c28f87530eae3f8403a810513ba1ac4ab1844724e501d60618307007a059419a826f04ea00bc02782450aae15fc2ca80630186147c064875308363f841fc826304f2066c09180bd1f1a3a6c7df80751f6d02f60cd80bd1ce63904702803105b102f6034812f025a3b1c7688ea703ae02f4401412f9fe63ff47e48f7103ad04b604a840d0fbe1f6c4038433215a164c11f412383e208941aa40c9883615fc2c283f90bda087c290863308a2128c1dc83d707aa36c46b98da31bbe082c49e40c3805e16142ab82450afe165401e8063009e098c13780c3019211bc3818309043e0aba064c9d303a64efc0b1815d1b2a2ba2061c5e702c21ac2031c33509c60cda027c02f0aae0fe4061826304ea09e4122833706163eec7648ff5006202546348888807b00bc2ca857f0aae1614131827504de091401e841f082a013c03180c90b4a128c37b834f01af0c7409782ee819300bc01e841f0836155c2bf824504de09d413185850b2a013c03180c9082a0cd4290920d0be60ab417882f3063a0c7c09689d701ae05ac16e40d781fe05c2064c6f31d21018e20a841f083607c40d58db913a63a443788545019207c40d586ef0b4a36e419a875501ae20642248447055a13e41838450809f00bc01e8415083e106c2bf855704c609d413c826f066a07c41228063035636e44e98e910b4a1bbc378854501921d5406b82af0566017c55c821d009e126419b40d786320cda064d4670e49018e017803d082a107c2ab826304de091403185a509461bdc09a82af05665ca410e80c90a8a0c7419b40c981fe0cea031c02f007a105420f841b0afe155c131826f066a09142908e91241a0bc41be82af063a0c7c2fa81f713ae1d64184403d805e16542bf85570186098c13a826f066a07c47dd8de51e4a0bfc17c909b208e5c8c95e86f32212070c290920d0be217dc157402f818609d419a81f100c61564017803d1d621b4c37981c100c600f436980d6807b00bc03180c304de048c2d2803d23e21c0c2f085e502c60874064823d1e950326137802f0246169401e91f10e06179403185e1043a058c064826f005e048c2d2803d23e21c0c2f280630bc2087c374403d805e018c1a38245007a04d618a8336807b091401e830903fa00bc09186f50de61bdc03186b3026a098c13a827904de07c415782b30f82087c10e816d0dd20ec4185816701fe056a01ec02f02461bcc031803d0db61bd415ec51b0eb100f6031802f02461bdc96b86f30b4a04d4061827504de07c4122803d062a0c1c2f24123805e018c2ac834704c609bc19a82450a0e48341be91a30bee17d40fb899b061242bc179973b0a3604b48bc8529091e2ffc1b28758807b0ec41ae90751e360bfc7d540378f9e3c32017c2bd007a018c0178347048a0cdc36d86d30d66098c13a827904de07c41858493006d03561d896c8806f035401293cf006d03560b3835901aa0afc4128821100e10cc09182f9215a16fc793412382463e3206ac0d505f23ef41088e2e86b33ae47f58e53209a412410895468677137c2788170857b00f413a81f102d602da01ec063005e00f40b2823d868e091419b830b0db6098c13a827904de059e8188f9b1d6e3fa4727835916a9032636986db0d66098c13a827904de03240adcf7d1e8e551c746403d80c615640178493235e08f41a38245066e0c2c36d86b304c609d413c826f007a059c07f815a82cf032415f88251042201c21981d71e8a2224745415b84f209bc24e403d80c61b4c131826f007a015c07d81112eb20ac40ad808902ce3654b4d423d80c604d411e811104ea3cf211ec559092646bc1a38245066e0c2c36d86d30d66098c13a827909263e34091843310420b0404c82bd1f6e3ef41df8e2e8247222411e86411d3100be01780d782c6059413c826f024100be061827504de07c401780d71f2500be13a80c300c60d1c122833706161acc131827902463a4c7c58f01012a22240178199903a10cc3f08821016a021c1604123818607c40cc80c31e49035e80282f91e15018e061827503e2035c1fd80630676048ca26433b80c60fec06b80c304ea09e4137833b1d9240ac8498fbb0baa599c1068b1b0b7e54ac3a0880b213221f4891433ba89a07c2091c7532ccd018e03183fb2cda048cb3783071651048e03185cd07f659b463784ab01ae098c13a827904de0cd41e6812306760ecc158821f08de1d4c3c543b381fe0eca19dc145009d048eb2b81f12c4606ac0b196572c460cea031c3fb01ae09d40f88063060e599c2324063895609bc131812305620fec06b966d2cae09d413c826f03e200e423785d52cce588c33f864703f644c46d2806308b2) (ReplayFast.packedGroup 6 0x1e5c1b08143066a008c0fa816302ba059438f849f02b60edc1e6823704e6133a1e6d6950c5e15e41ae837c876f0cd4011815d27150ed616380bf2baa1e5419a92ed28ca17a439d85cf04560f0c124836b04fd056e05f871b07660c140278579060e45cc0b28753066a11743aa8795044a15c416589fd0336580c14c815b29d209fa1d9c331017d09b605881c3838640d481b86b7205502fe12280be82b7005425281272d3502b67a78f7b1eee3d040568e1e817f02fc3a9874f02b61bec0e28be9076609b4163816502ba058c90881832e5e0c446c992d484db02fc0e283b3005e09b42e343b38bba0e16183969084db02fc0e28be90ea61d3c0ad86fb13b209cc183816502ba058c908818302c2359496a40bf8e4a45bc0b28163017e00bc1d9826d04e61c942538f69070a3cf4b7c8e5527810ece25381c5061600847a38f7b1ed23a344208375902e228a05fc72502860ecc12282cd22de1c940e2816302ca129c017827300420dd405f838487671acc0e28163226e00bc0108e8d1e8e3dec3e18f68870b3cf47b496f91c3e26bc7bb40bf859a1d4c36b872522de129c0b181651ede3cf47bd8f692df202fa1bac2cd06e90dae166879506d60dd637186e70ea603dc8b682b086d71e543c783350d461a7420984d3220a53a40ae816902c604a419883090d4e1a8c5d786a70d5219b423d83b106ba3674593436596fa021c50442718b72155c1384359800a06221a8c2cb037d0cb685f832c869f072c0e7827c866f0d8c51e43299ed23ddc70f89b91e810c961fe89b5063b10443dc4319a0ce417c82c8eef0fb2397218bc3b52c0d0be62548c768137026c5be42099f7a3e241048e2e85ef412c17e8f2885c33fac78382fd1ffd0afe19a851f05790a4e24a86ea83cf144c48a952f057e422c149803903ce0a1413e82e10a5e0a8694082a127090b8628990df0216161a0f3c1e7066a177428e82e105422b3c9c242e18a262454a9782bf21160a4c01c801d03ce0c1cb4f42bf83ce0a5e19a845c8527144c14b82930b0d0a5e08a90df052714bc14441e7934a10dc19a89150e6e144c01c857705260a5c0f3822b0c2e188c280854705ba126c5f484a324120bbc16c8015076e0a8423982be85bb193c321827c857f422c13e41e7852e0a4c4d2828d122a00e494093852266079c150827c852f0a341444293934a0cd42688289122a26943108615066a14042a382a10c5a144c21b90c1211600e413e801d2d3e112c4d240d9858e45ca056c053057d01ee03d849f2702373413985390a5600bc95f40a7858e445203dc1cb05ba029c01f84e709ba51641ed80d904b614f429c84a500f603ec056802281b3029c01f80d9011e59d206cc2dd01b2029c01f81cb094a007403f82470045029e0538dcc82fb281c52d40a789ba139c1f085d307ba293416e82e10772072c24f803903e200bc12d8da905262a5417b833113360a5c17c83170b86102431f80a7012a31dc0be86572a950bde017824503e2128c252833705ee1dfc14b82f9062e18fc0be43179aea35e417e8d7685f336046f582fd1b690a5e6ed8d7f05fa36ca149c6d70c222db206cc4e709ba03641ee8267022a361a06cc03f0a7a094c29c82dd0396129403f8023015a0a5c697853b048a13a414980d909ae1f041d88dba85c314e429582dd086200bc6e642dd84e6373216cc75705c213e2055c0ab296a09f2164d42d2622103a162c54b18690afe103838484f3140c2214275aed209ea02fc1cd00bd020e3b592810d3213ac9c287370eb21b443ce8315010505be297816e84df1454244423f848a0c22110c5570859026e00789fe80bf026c02f80228403126419441c983921e0c36086c50e21072646a88db111e20fc3a286c706d5063662f800f146904ee222864c82731dfc0178245066e063409c8201039104e62a681f1044202c4007865706c608fc6848b0f0eba04ec671850f04de22042c1857d08ce336409c8cee84df1534338423f847e07c20c6c1f1048a063411e823fa4de319a11ec24518c508860f88a6124de29920c6c18d0393091451a822118b50636122854d005e07c43528a3518c608f4457926d0e0e033c44088830a4a11d40e4918d2376316462b818d0f0611a42048bd90bf6165a11ec24503e2003c5728c630a0a22bc383976f2d7e220a110c245044207c40078ae502ea2f5c3bf833718c63174457926f24da1c1c43f888118ce47747d18bdd08be04cc39d94c118b108860f88245001e2b940ba8bd70efe0cdc067802118c63174457926f0e0e22046338fa323760d5c5ee81330f0618f439d94c10729060e0c18350809f146c18386fb066a091419b87130e361c643a9874f047a4a0c1d88221047e013cb01826715a1098e10482071c8908fe017833509aa02c416586cf1bb2375c2f98ab88443091419b8335047a4a0c1d88220847b11741ae422182d6059418383c72eaa07c47a98f3505f23bda027c1f1009e0b140438b6726062dea087c10f020609fa0e9c3312ea9070e0e186bf0d8a429a0e1d0970d7242620d3cfb5077e38b20b3c30902ca08da0b0c165113d056e3aa84b50e4904d65328a6314ae29741648a58825f06ac0f840bd817a35f2096c325062d048e7de8f2705fe4292082d57b2159032695e86f3122e48340d340c39f363c3417f9038817b0be46d6407586ea)) (q (ReplayFast.packedGroup 6 0x2b6019809515b610246344099812a00bc0f890a9211a3cb45d68ada80db005c12d8267060e44640e2830b0a360cd40f886b3200601b42e98efb2eb60fd4170861d0c1200949cd8095078618ec0cc824280db099c01786eb091a005c01783070a36400c359825b222a44640e2830b03e21d0403682e10c3a02640b58f69038e3dea04cc01704ce1d0428d830720060cd427582bd194601b488a84c5005e1b8c34586eb0ffa4e6419a8039095a120404c80fd026a0464127891906e5026601c8099007a06fc8e982c280db058c0b28267223200bc08b97290159005e198806d25060c1c00b91152a52091401c81b1005e099c859808301ba0424068c0d1076104260f8908120860bf479040dd860e146c099816302ba2934882929b2d360ec404e8ad1044a27fa036c331005e020c122806d002e0c1c0d884390a360cd439b93870eb2174c46b406d8cda0d7200bc331002d00f604c806d0711005e01e801703e200bc859810901ba04b40a881ab02420bc42ce85ab057e2f4c8ad412d83e2058c8f8834481bb091410d80dc8243146c2cc85a328720afa084c1f108ca00bc859803d002e0c1c122851b03e200e417886f723e216742d285ab0e6a16b415f82d9157218cc1d583cb0792066c0e08365051e089a06ec35d076207c422991f102d903463188570810714c48484017805e42cc198851b2006005c04184390e6a1db4177879b081614b4b224083866a03740178017059a0cc428d8083060e09140f882f102421bac37184810d16034403b8109220a261c2b287b70a8619b41d8835d04a23e44096835f1f5904b610882d28213034403b8009059a00bc09086e30d161bac2408307048a0af427b833105e20cd406e80170a36020c35981f100724aa42568171073a0ec41ae81091e3a04b40f28161030a08440984185a02e3aac80987c31fc505860c28dfd1c7a1f0c72f40d1859a00bc09086e30d161bac240833105e20cd406e80170a36020c80186b3060e09140f881fb06921e6c2a1866d07620d740b080d1025905860b2825102c2079488c911504c60cf21a4c3070a36400c0fd82cd005e0484371868b0dd6120419882f1066a037400b8083048a07c4298866d07620d741a4812d02c209421a4c331066a146c0418307048a14c4336835d0762400c0fd82cd005e0484371868b0dd6120406e80170d66079488c911501a2059419e825104c7098c73182052029094601c813192c20d92068c331066a146c0418307048a19b41ae82cd005e048415e84f70dc60bc4098869d057e078415d80d082430cc4178802f002e0b3485983350a36020c8018307048a07c43a8842b0c3614ac296852f0a6215941e1866d07620d74128840b14260d244c484c702be0574090812d0dae0794329434983e20024882975b0259094634d8250867b3f147eb8fd90f863a82140c2811cc241b41df907285030a0472f83c120dd0a061de82808653080c7e642e98e2e1c7c1e140e385d21b1407142e9a0b61b0c80642a1a6022052146c02103890a266d785ca850f026404389e713f649444fb427782a203940d791750842045a112c097044a0ec41ba40d98072296c6588cf5044a03620dfc087035e27ca0ddc6e50161061e1438348830b39bc70882fd1ca105de0c2817704ed061620389e8828b051431c415b8ba244d206fc0df2229055e5328a61149206ec4f440df8c5a1fb206cc1f102ee036458480a1219e350a06cc1f128063552055cb0f25a6342204ec08701322792048c09914690176048828d00ba079c3a98be905124a049c2835b054e05941839173113e421202ec30901221c9425d828d093e15dc00c80ab02b6036404e804322de59a419a82c704fa268c115821500b6058c0a181570046037c02e82ad06ae06142a283f707f20ca206cc28301b200720adc0910e4a12ec24f828d0aee0cd40ad835706b60c240b2816302860514267809d11ca008c2a2841901be52d20adc3350baa1472055c0ab066a024414682a12cd2175409bc41103661ee2055c091051a0a8439283350156094c4d1804904ba058c0a181be8157024414682a10e4a12ec00c8021048e0b2c14280cb093e0a342bb8335061205940ae8163028623242a0818501be02ac2a2409181220b1c19a845d0611024619a845d0ed6058c0b492e302ca006404887a1097652540ad81870b9e04da0c3cfd10366489a0adc0190122058c0b492e302ca007413e8043179e04dea32800681231dac977833d003216e419a87930baa061c29388d70d5a12848a290d521b60ba200cc091076609140ad83b502c600640b18165026e024412280bf04c20daa0adc24502b60c22048c24502b60c241d9824502b602fc3ca878f012209841b0833502ca058c0a18145099d0d8613082c702ca058c1b08147079a045c14f82a325e602c41d8907f109a40721e6c4ed03dd0d868828335026600341308193026e0a7c15183610f7a021c1d8809706eb246c5724091848a0b1c0ad80bf0f2a02440b1837500860ede024827e86eb07c401c8147025219b41b0808706c62b9403c940319fd0d864f2809900f22982048c0bf0f2e1e543c784a7093e12f40b1836101223da46ca8f7b1e8e02746cb83751d190d8625a80bf0f2a0b1c3cb836102861c5c38f8335004607d41db88d701c20ac21dbc3b3048a12d405f8795058e) (q (ReplayFast.packedGroup 6 0x1d40b4866d058e020c09480630a2201b204ec017035e3be2048c66d02f6068c4d8819280db01b4a7483b7028d00e64648017802e091401c8091013a27a2048c245012200e61228039010e317c043824515ca021c09c8245016e0cc418740b7816e07c445788810c1a4a44043824518ba071428294af026605d412288af1106223c43f90ed010e0cd426186fb18864b4c633935301da065a05bc087047902b616680b0813f17bcb424099848a005c184809902d6027c528816500da07c40fe82351e8e3ddc77c8f3d016e00d497c9755005e200c1858b331ef5027e0b581f102ca02645288294813302640b58e8c813701b404f409980da02bc017809b04fe08bc04c409f805e09fa04dc16b015a34bca2c803f005e08a488a81e90b6e026c7a78f7b1eee3da431f86c300661024089409b815a00fc11481e90b6e4454b2680af1a5e00bca2c80bd0136027c4e481090222076204dc087012a00bc12281f1007202fc084803301721f7c3f190fb0f9a0e1c1c584a701aa4284300809b06a903560f8863f0d86204485240bf812a00bc057806d206a408c06e863f00660c2c05c81c50fc61dfc4e340bd815e34bca2c8245005e08a488a8087017e04447a780bd1ed102fe375842d1392338205ec087015a08a488a80af005e00cc05e8409139204447bd40bd812a445c05c40ad80da05ac7a340ab845208ca036c26104aa0cd413b80ad017a01b400b828d0662091404b80bf01560c8a05fc0ad017a01b404b854f051a0cc4122817704b607c4a3b88af01b222048c6818b0266130cbaa80d4817b01b400b828d0662091411c8156815b01b400b828d06620a1a03ac017061101b600b8245061201b403a825b04aa022411b406d853a01b203ac06d013201d40d94099802e08fa03ac61f0c4a0a343b580750b5a01b4151826104aa00e4b68860680eb01b4327828d0ed60cd42e7813680db0a343b583310f721cec17887bd002e096c1308255048a0cd40f8830900da08d4124829f0822173c24e81aa80db0a343b58017048a0c2419887b90e760bc43de825b04aa07c414c8167128a02da024c6e30162012485190a10d7240c2027c031020901260da90350d6a1b0c81b403d80922f3a00cc49109160e7a00bc019002e074c00b830700324544006964d2eaa0c54520814f002a0c6c4cd92ef007a1bec28d824503061d4c0278171059600bc2d9806d016209fc16b80f1051101b616686ea809f00bc08783112d360b2c44f403d8032005c0d780c88033005c3a9874f060a1bec183851b066a006401e84ad009e2fa40368335095a07c401782cb0306171c06380c1013201d468b80bd1b31026603b849906f101d644f8d6522622ae427c814f03f101b65f480170ea61d3c18286fb060e146c88c9115286e0f1cb26825b004a060c05683ed013201b403a8e3b1fce47247f240adac9a00242ee802f268a0f1ca1b9115223200e40fd9131042e36bc3d985a501620b5c41a943b0a52158c69895d0813300bc18580170ea60fb404a823b103a1f8405a80dd010e025411d843310420b0407e810880eb081c1028e3e80db38c47e382111f85013e00c81c4807b006405f801680330cc400b83070a360cd400c9173095a00f200cc51b002e0c14027806303e213ec00c80d480c70cd41ae80190959013e14b8016807b013c00bc245007a005c0318462807b005c031812e802f018c00b81c5060e146c18d8315148201b415e8ca10e72063c00a81fb251600bc0f8816d007a2d4c03a810f052901d60f881230412274417f820f1c2501b600b81c5062a266c01783070a360cd403a80b100da42bc2ce85a50b561cd4319816302ba468440c88eb1b2a0f52036c75100da18540f88063002e071418a816d1482266c183928b011600f45a982cb03e20c1c28d80c3033607ec55c958f2bc501b60f88063002e071418a807502da0c6c520899b005e0c1c28d928b007a2d4c165837d013209fc6d2806c81331d44165837d033618ccb948ab90b3615d41b34075859a189c00b81c50636018c017827f00ea032c8d84075802e071418d86270a360c544cd80750f9647dc85785290e6a01840ae84f9055e113c1564075802e071418d8063005e09fc0bf86270a36400c18a8a4101ae0c1c04c81fb2e521d340ff81f10186564403a409983e205b4017827f038a4a2c01e839716a501b607882ac80c7005c0e2806d062a29044cd831f01ae096c1338307222a4464185802f0a3600e494580992c9202b408c82bd19421b8c37584ef031e006c09d80628233071418a8267222a4464bad973b023102b6762907d20e202b47f74119805e071401e8a35049e272436b85a08133005c0e2806d062a2904183911504ce096c058809928b2174cbad800d2e760bcc2d285ab0c6612c4af54099802e07140368315251600bc185830722324454133825b01ba146c15e8ca10212046439c818f06ee005426281fb013205ac09080ad1ef5026601780fd1bf201d2036c01704b6099c183911522320714185802f00da026477d82bd02c6059439c80b1022e5ca406e8109023203f4090cecf0d863b2a08ccffb0d863fe2084d0890d86421a07ec0ad1fbe39c48e490a081bb40d475b9023015a3fa204cc01704b60c1c88a9119038a0c2c01781f105c2187404c80dd15b602b440d8f2305d6411206ec2f703e1) (ReplayFast.packedGroup 6 0x5be2168c58f02d90a0e06581e4807705b42c781e5008609d42d782d103c200ec2638057000d00ee13a85af057607940b6932d036e00ec263811f22ce1244146828300a906c60d880bd02f65334a194301adf20a3217ec5ab0b5e168c02a850722d50b4e4f28087040d0a0614080de851f152498a424da03e0efc81241c587c2019a0e0c28f05a611841268087150906d68608066832f1b0c04e415d838a06d41df815c82c305840cb83bf038104d6a098134834b04bc0d2814684a31dc412842f9a2e60bde10d85d505d50af62f18203292d082615e8208834b0efc0cc403b8182041c01d84f5034a14c42c6403f807e098a179c49300cd0bc60f7839885d7086cb3981e485c30eac033424584c2021c4f74027895e009a0bbc24502ed0176122805c85bb09141b742d9848a0dea147c245051d0aae12282aa85af09141ca42d3848a0caa167c24507fd05261228148858309141c442bf848a0ec215ec24509990ade1228570854f09141a142a1848a308214bc24518cd0a4e122895084fb09144a64261848a2c1a127c24518b509361228cea8487091467d423d848a2652114c24517f9084e122899e841309145864207848a2b920fcc245161107ce1228b1283c309141ae41db848a317a0d6c89f046e0a320c7c58522960f0c45e85850436108c20b81ad0de209cc0c7838d0e4906b637586270e2a10a20c7d2db02dd063613e842504b505be11281f081fb145c77a407b893e01ec3f640ef80461264263824c8117022c033407580ea037e1ef806681ab14b429f818a81a3023c03340858a16021499f40b7868e1a9c913820910c602dc39e852d03f20f0c1248324819309141804079848a01e2061c335045102fe122818c813709146214083848a0322036c2c70519019e0f9824518ad01861228c64808b14242ae9107298e020c08a823c807f1b6c14b4017808a059a001c307051a005c00182cd00da026c06a8061013100961228a34800709140128585060e005c16686b30e82474404e803902f608341b2803f017a000c05f86a90da6018c5bb80870f55009600b87410049011617f8108800716fc8918897113210cc402956f00064be201fc5bf04ca043c58d81db1016026443e829d224602fa012c03902f616fc166809d0d6605b4371829d0546026407780fc802f0c1c1668025002e1b8c359803f003a01140f487410dd644542db801d013a024405e8039036218fc0338099020e0aa405a80fd042247f2033c5e3040e0a8201fc29d0546027401c80992a7a03f200bc03f004a18a406f844b1df61d4c1308016807f009416683350a1a00fc314861b0c1e093c88a8efb0492131438a83c2807f091419a850d007e009416689150dc6084c26a81ad132e24340f085df098a328c272818f23ee050c0b2816306a20aec263950f00ce05bc15380d1018500fe01282cd007e5164149403f860e0094166803f0486093c1494243804a0cd4124851f0c36090a01fc513004a0b3401f825d092a2ee2121c2cd052500fe121824f0eb1009618387412cea00fc012911504be07ac16686b3013a043c05e81b1012a0adc36886db017e018cab7840518d10ade05a803904c6084430542ad85ea089214bc1b1016a0ef4031428d848a0dc2144c24518b101ae14380b1019a0da403542878112001a142c03f000d073e0e581cf01710a0e2cd8b2084ff0dfc18b8144802f04240d8816705f2005c2ad40e3802e038a13ec017069d09ee00b831884ef005c1964271802e09c213ac01705b905be00b816e8403005c1004273802e16e2133c0170b89098e00b856084c3005c2da40b3802e02ca12dc017066501ce00b807284ab005c3f9400b802e002a02ac01700a9094600b89d4849f005c2e04243802e16ea11ec0170aa508ee00b964a8467005c13a422f802e3c5200ec017003908a600b84fe844f005c2d44225802e12fa10dc0170509085e00b93688413005c2654205802e14da0fcc01727fd079600b827a83c7005c87341d9802e0fba0e9c0171d3d071e00b8ebe838b005c6e441c1802e371a0dfc0171f4906ee00b905c836b005c6e141b3802e3aea0d8c01720b1068e00b8dbe8333005c8054197802e37020c9c0170f45062e00b87a0830b005c7754183802e41820bfc0171d8105ee00b8fa882e3005c141416d802e09f20b4c0171e11059e00b8f1882c3005c6b5415d802e35b20abc017064d054600b9000828f005c8074141802e3e3a09dc017201904e600b8ebc826f005c7724135802e3862098c0171d5104be00b8e42825b005c7764123802e39f2090c0170641046600b8e0a8227005c774410f802e3b0a084c01720d5041600b903c81fb005c77740ed85ae06ea06ec01708aa0fac93f40d9829e008a06bc0171eb1035600b8dd081930b3c51940c3802e414a05fc01720d102f600b8fec8173005c2ab80cb050502de3b987a6816b005c72e409d802e404204dc0170282404204cc0171fa9024600b90668107161c085858a80eb005c0f1406d802e3732031c01720bd00e600b9064806f005c3ce402f802e3d8a003c017000d009e04a80270169005e0178017066a099c1398276805f00e4165802f0266005c0d781f1006e03240614039802e0adc04d8335018e00bc0998245013201d40d792a10122121a017c01700720274946801723e207140178245066a)))) (q (q (ReplayFast.packedGroup 6 0x255c0c0808d15722494313809e82f7045c13380b082bf045c01d80f70f0205d4022854f010e057c07b8117031604a405882cd0a9e099c0ce845f2c5205d41f4845f2786033c0bd419d810e0a220c5c117007603dc3c080b1059a05d4022854f010e03a40aa833f02f70084159415f867e0556abb82968253021c127403b822e15ec05f8ac7010e02c400180c9007607c208bc6b30af6001c0b5802e81ef15ec05f40f18a9e15f410c806681df18b403340e38922019a05fc087017e0b4a051c5670aae5d0204dc48300cd00ee01d87710542141445790d71106034c44785650c0a1bec3a1809b067e008412a409b84fa0a4c14b88af10fe0d1c3bf824b0f5e1d9432d809080770094457887f052e56fc04d401b81c60242009d381009a177ca8381b90446023c026807b270244042ef95070026006c01d8535031500ee04781cb009a177c03d93812202541c0098e1b003600ec051823b003a1c5c95480f10c9e533c07740f1811e01342ef807b27024404a8380131c36006c49f804881df2bf417440a39c3624fc0e580730a16042c8a6403b811e013403d93812202177ca838013003606e40e595e324fa008c11180c1003a0cbc08b401b9c361c5c0dc81cb0b222c8c0f5878d07ce11c41d6801b0676578c93e9399022e008c10a80a3089a17e200dce1b0e2e072c1f3850b03720eb412f81eb042a057c01d81af003500ee2bb873d09f1006e285871707ce1644238914d03fa0ee401d962106161e3424c820122a2006c1dc847d01fe52d423c8d731b0635ec6d580290ecd00ee0f082bf1cca41ec7628f3f1fb5004e0b19381028601342ef95070372440428581cb011e03bc009803d042a00ec49280f70286133a077d381009a177ca8381b90396051406081430c69023e02080ef21b2176c97f911f011e4aa411f40ef806e0f140b284c280f30f7c033807901de093472440ef87760f04723407987be01e40334057833a015a03cd0251c960ef481040618006032202bc19f03420fc2022ca45010e018200ac2490029010e1a0824e80770ebcb0340359d2a39dc6878e8e802f005c0bd40198a32019a00ac1e502da166c2d185af0b5609d400a85070a420f9c06380350d2200ec08581070a8e001c06480b1008a518c00c80672cde01e42fe82dd256e0b0a01dc275006a0ac42d185af0b5605b428380b100765624181403b84ea05b400a85af0b56168c1f385210a0e166c0f28547000e01141d182ba806b05b400a864504ea07940788035035a0a943de40358b4616bc0f280e901e603dc0b685ab0a0e02c41f385210252049a00ac2750b5e079400a80352cfa131a01ac2d1016200d400a816d0c8e09d42d585af0b46166c0f2828d0076010c31995f70a42131c0e080571cd240ac1058fba807700ec16880b1006a010e13a830280770b4401a801504ea16ac2d785a30b3607940b6916b0c66144c29084c7018e015c1d791072c0100d613a81e501ee0ac4083810b002a16bc26381f5060100560b685ab0b5e168c0f28015001a12942c780b10086126401a910f0a4215cc2ba81c11bca042c6ca403582da010c00a800d061607942d1858f007609d431d859b01de042c08380f7056207ec0fe8155006a00640d8403583ca05b4213849707723b6c79e8f471c3e3be401a876682ab10d476d8f7d1e8e13cc70f40ef82da191c13a932703ca05b400a8043084e0c2c2d1858f016209d431d80ef056207ec0fe81550aba07940b683a3036105560e0806281df07940b684270c8a010c00a800d0b5e12640ab85a30b560f9c2c780b101e203cc15281ad01de049e0e08f6e81df07940b684270251010e0b681e50b4616bc2d583e70b1e02c4006801b04ea03bc298842703be049c0f082bf056603dc07980e9008615741d1828102534caca31966e824f003400a8155036e001a077c4a502da191432380ef03c215e4a3e40ef82da07942c78275056603dc07980e901ca0afc058858d0506010e0e09076807705b432282750b5616bc2d181e5008600ec00a801b094a04a4095820101de077c093910f0a0e15cc00341df8b5e03c408182b305b60782093c5af0b5605b42d181e50076109c1f380ef0a0e02c400a80430c8a04ac100812704ea0b3c2b481df036f03940db82f083bf078415f82af056641fc69c84da81df16bc01d801503ca010c0b686450256080409484a50266191c13a85ab0b46166c05786550aee151420c850707ce02c417e80ef056643944a080f101ee03cc07281df01920b3c033807905ba0b2416140ef8b4616bc2d5816d03ca00ec09484a50c8a15dc20c850707ce191c2a28015008604ac100835b01de03c407981e7059e15a20f3c1e7019201e416940ef82da079401d81290c8a129432385770a8a168c2d785ab0832141c05883e7002a010c095820104ea0ac40fd80ef020e0c1c06482cf0ad2124403385fd2d6600e2167c55d059d03be2d1801503f604a432284a50c8e15dc2a2801b0b5e03ba17ec4b907450aee05895ad03be5acc18140ef8112051408f81bd0ad100ee2d7827502da19140f2804305760ac401d84c700ae07d4146938505f900ee13a81e5008616bc15d82b10b56168c0b6803b01921cfc28384c70162015c03281f5051a45ac2ff8d651bce4a6201dc27503ca010c2d782bb056205b4323803b01de07d4146805702c6) (ReplayFast.packedGroup 6 0x8c03282ed009901960f083fd0639017e01b8011002a0a340fb806500be099410f80ec80bf01f4159805f01e6048445e823b03e10196008803703ca0a6c10e811a80af00dc03e8011051a015c14c81e502da011c00f81cd006e06bc0324099808e010403f4057843a004401b809903ea015c023807f83da079202bc1cd090e015c03f409981d6091c159407f839a039407a407d8bae17440764037806e01f4071403780fa05ec01b407d802200bc085811503ca00840858115043601f4025800d03e20ab400b407d8bae092203dc0b9040d01c614e81ac80b703dc125404d8932076201bc2f3000d00a60cb8038802737946d886bf1bdd00460148013091a00dc00881f100e201f40224001808a07f4068830701921c1c73a8ed300024dc40514037802600dc2c28029805201fc003403780224454038872500b65964111801300fe158c2ef804d006e01ec04c809b22be0296065811a813714cc065842e8133032c0e5826b014a039a038c307222900a688a8307002609bc0588573002201140f885df009a00dc03d80c90e0e00a40cf85fd0132493490d815900e2429204cc0b1019217f42ef8011277e541416a4071a8725412014c011008a07c40648707002609bc058817501361c940dd80248027445400983070191004e01791150bbe013400f80d12702129c008804503e207f43a08707042a058c0848167016a0264b2c802900a6041403881250fa61fac05340118022004a03fc5df0155019603f80e5018207bc032811e81cf242401140a5803a029408d40dd81c20cba062c111005d009e18180b080130024013404f8012013a061c00902f902fe00481d48177002415b40b980120a9a057c009227d029e004813e8147002405d40a1801228f2012c009004902260048a9c80fb028c06440118022155c06581b1042e003c165801d043601f4026811b054624fc076407d9346086a008c0110112028412e807c8143155c06580a081130224246848b000d00de00c850f033d00462ab803701720044b4f807da22a09c2008c0b90bba004419a8307017d004628780b90aae0044a0e841d014d00462ab8567015e127c05c83350bba1c5cb26871b0186031420e82690982051403e81530aae0cd413980dd0a6a00448bc827f009217bc8af40c38aae0b1c00e40bf86fe115413940b38c02180c030c0610161029e053801c815f5354a58817081430b2c10d409786ae020a004c009011b06f4017408786ae02ca03fc2cb01ca0472032c07f0045002e010808280130024022800b010e08a432b81da8013021c0ed80650012002c05088810c1a5bec0a4406580160284440918d01060904057400f8a5a14fc0c94009812e002c00480a1110218340a440098016021c004813d0451002604b80af005e000c058851b001602840db887f11020e048c68af10106169c042846d01ce022c18380bf067e086400780cf0012033404681c48013086401082cb01860ac40fd806500120604085823281870b2c358859b04ea16440f480c70b61003e007808711d207cc2208260817f008416582050b3e09440ff85a50b5603a435885e4815f021c11440a38e0e0422005c24d010e002c28780d28017021c05f800b010e034c0018335061602c405180450e3a4aa40998af1231a220407882c50555028e058830b0a9e0954051918d1102256c2c182c503820aac35781c8814709543b180b10616153c85a81330146131426086fb0a5a1e1446c91f50b060b1422d81c1055603a499d40a384aa1d8c3bf80b10a9e028c048923b0f0e175c28188d92a5647d42c181c90381028e3bf808705ad002e2a7800f010e032428288af10fe2204417918d01460114005808302ee58f414587632822492c37d8133015e19540618255098a26dc0d180b10412064404241a3866a0b3400e821b047201342ef8313003e0b9cb04802f048e05ac01182f301c2046a061c655015e153c2b583630b120b341fc84090802086c43a93810345002e043800a8147021c05180bf8106002e00580d281470324051800f010e02fc1b181f9047a02dc9698242817f0c2c4578881231a153c0438565045247bc099920309825d54009822481470fe42c480bf0016020c2b388af11024634441854f25a600ec06180a323de02c437d813309820e049d2817484ab002c04182df0a0a140c06481751fc224cc1f9424d810e076a125c08d00cd092620d801e84770a5409583448443179c1c9416d82da10940f24121861a0484041421985c205540c0418b8316023c033421781960882109c0e321dd0726074820a837707240dd420b85c2055422b4201922a02c20f3c2f301bd06c606581b083bf040c06b41cf88ee03a408d41b980ce57fc0c041b789fa0a3a06ec1cf01b902ce10b80b28363155c79941a187720e6a0cfc3b9074106761dc863680cf0f8c033418b87b6019a0c0c3dd00cd05ee1e7806682eb0e34033415f8722019a0aac47d00cd04a61e88066822f18ac033410d8c4e019a07bc61900cd033630a8066813f0f4c033407f80fe019a046c3ad00cd021608682888077033414b400b8a9e127c04381170076011407b81750f0202c40af868b0d521a8c094817b033a0fa422f840312320ea44328583019e019c9aa887f0a16124c109885f0ada0554909875b00420cfc1d28157001604842e58205010a)) (q (ReplayFast.packedGroup 6 0x1b2072c0f1009a01842de83bb01463acc12e8f9708b603942fd838101be0344146829d065103c6132806104b216f41dd813101471014019838721fa028a047c08f0bae0212060c871009d021e043801c815302a401c40298d161abc3ff803a800700a4001400d8006003406040ef801a062a00dc01b000502ee05d8002817302e400140ed801a06e2047c00d011d02de001800d016d02ae001800d0155029e001800d014d03ae001800d038101ae0358002813f027c00140e7858a000a04cc09900050396171800281c70e3c00140e1ad72000a003c00700050206040800281bb26a4001407f801a01fc001407d8006003403e40db92b6000a06cc8530005032e9eb8002817b5bb400140778006003403b405f801a017c00140598006003402c40b5800600346174057801a015c00140b180060034aae40ad8d7a000a054c5ff0005029615c800281371a4c00140898d1e000a043c65900050216006913d000501ee235800280c31b1c001404d8d82000a023c6bb0005009e013800280831b24001403fa276000a00fc00d0511007600680848007000c0174009801a2712001c1af037a000c01f8060800700240b5801f015a002c00180c9003a01140208086803b07c43bf870702120074b3480110bb645bc45e82248083004400e4009837a06bc0b581f10006032401f800b001205ac04d82e5010e042c079801104f5002606480450e0e002408480c702c6173c39186f3127e089201fc1f1066a011c02280a5001a00fc03d8289052e02a40ed403f801a022200fc00d066a06bc0de803f003e01140528003019201042fd804d01134944640808902960b02026c07b052e25540ed4041803e02b402282e5009a012200fc03f009a05ac00081bd035e07c40568047019208040208739016201d40b0815d01fe34c42fb801f0569011ea2a870703b65b0c16c403f809a00040f8800b007e032402380b50089011e02680ad01360b94043810b01da011c22540b58efe1c1c9df8108807f05ac0568041003b02c401f807502160072004c0bd016a002408740c5812e002c159408384ca0db2009c013010501ee185807a81875bec04140c18d66560205dc6b32a0902e6359819c8163079c05840b78d660be2055c6b305ed029e35982ea807f00fc058406b8d6601aa052c0b70161000e00180b0813f1acc19b409b8106121405840998d66030a003c6b3000d021e04183d90161020635988ac80ff1acc894407d8d661e2a03bc6b32cd9017e359965680b31accb3340578d665972026c6a30161011e30980b08083183c05840278d661ac2010c1570105007e18581e080270084043835703510036006848d09160314003400d80260b2c00685850162027401c86c700c5004e00685cd0b0a004c00f916b033a22b42f58001004700640458180803f54c40068585050d004e18380cb0596004c0f2824704b600342e685950a3e161414680270a36007c04580770726088401185eb008e12941d34027851a004c06582cb0102007e03f819a80270034a988585050a003400982cb0196097c11940138596032c12d800d0b9a165428f85850162077411680ef0c2e126c08d81cf0946038406d851b004623cc0a784f92ac6004a006c0cb059600342164017820600ba006c0110435000616580370002009c01b86e90003000400681fd047d00360088001006e01f40068017003e066c01b807d0002003400b8011002a063428f816d048e03f40fe809f2a4e127c02083c30c1e011c67b80d915bd011e00980b0808316940018392803f004400a818d02da091c07e80370bda0a6c1e180a500b2549c01181430e2a481200bc00d006e01f400081fd0022005488f801f093e03340868017039a147c05884510026056a00bd513000200440cd400d800200dc00880410132066a000c03700fa015c4b6851d009a0a34008803700fa015c15785a100be08d400b80a70002086c023819f013500060088265001a447c0cf81f107f2155c000400d801a012c0f882ef0355029e00880150ea6029c055911f033e06d2055c0370022011c10d80ab034204a408b940f05ed029e00880a7008e012c10d80ab034203dc45e816e8157057c2c2855721565412053c19f022e001a00bc28d0022005401b807d00ae25b402f8235002e12cc25b80a7001a441c055801f01ee045c17480b11e2e070a055c18f000d029e026801100ae168400b84bd03e20bd405d96c6802f013402b82af056a029c00b804b01b9005e008801703e1029e0088015006e01f402680570b420a3402f800d014e493400f8129022e480c05895070cfe070a053c12b03e202ec21e405f809a015c157803701da099400881ad006e01f4374805f011e0baa032c6e9004d017e01b80ed0b0a009a02bc04d006e01f402b828d00be01040cf80d080bf00440d6805f01962bfa02fc0370022086c02f81e480af013401b8011051a015c032816d053e0292032c01100ae06b401b807d00ca0a7c02f811b008e007c04dc11704d901960d6807d03ca0ac4023801f022e03cc07480b121de049a02fc265053e046a02bc03700fa010402b801100be086c01b8585016208d4181405f806e017c212823501d9017e020803700fa015e00f80d0809b004401b809900be015c14680370022026414c801503ee07d401b801103ca030403e81cd0786) (q (ReplayFast.packedGroup 6 0x4414680270166038c070801d0d1619541d2800f08b204040cc401183e20c1c01580c88007001c16c80db1106000c161802f00821bec122800501fe0044018828c8023000406d888310a2002401380b301c6038400e868b0caa0e9406a8458800f022c003400b811a00540a680eb004a032402380c9003e221445a888b107e220442b887f10be43b4165800b0d16010c0088013087e033c014401389b210ec011801b0329002e165800900720a3402180110066011426c80cf0046004c00581dd007d009600f887f01d6009401a803d007500d601d809b0085009600f887f10be00049c3868b25060cfc00480430066030c0bc951a802b02340008005006e009402380c92a5205340508015060e0a3200ac001000a055401786fb01b6220c4288009004e02cc07080e3003a195434583a5001e0052012c14d001200140aa8581111620fc43f8025059603a4014c0350189006e0b9801a804b00a4012404780d6009200ec27900390116a3d801c8083037400e403f844e007201ec7ff004900e60658024806b5b740124033a6f60072017c9a7003900aeb1f801c804746dc012401987060072008c3e9003900262a5801c8007000c02285650a1e07c400b80c92a521c6c9548011045e012c0048276802f007403d80bc800b0b2c0018005002e00ac170804503a20064011802f01de174407980810415005e001801d004a001414680a503a2031c022801700f640aa00bc51b05c2022c01180ef01da17440668034800b000c0e8803305c2011406880c70032008c002801700b6174401ac33500e500ce00e807b00c500c6001801d008a058c18384c30192027c06c81f080570a3405c801d004a01ec05280b3204900860d7802e803f039c00e401b86a6002c04b8020802f00640688067006e0712006c00d01ad001600c80ec80071dfc000c001008a021c0484001808a000c00d80010bb2001400f8385002d007e00d804501921c1c0f8401780221f2c050401581d21162002c70f03e100060008015007100060f8801b000202b402f800505960502002c2ff05f6001485782cb02d10016165815080030b2c00a801b008a000c0028265014e16dc2eb81f104ca1954387801708b6000402088b11172217c8fa801f038e051c0df8183014a0a8c015812c803f116c00f80d32b8e076ca9094cb02aa1324909824e802f00040f1816500e900160f280150062001400b803303be01d2019c10b020e005409a4017800a079400a8017021600ba018c1e5002a001422d8017005b01ec00e4017802e037a00ac07f005a015c05a8014805b0b2c03b807f0c9200b403e86430b5e17342a3828d0c76006c0228003014e00f400887cb013a029404c827d05260a5c386870106720d2c1a68089112202542aa402d845608c40f24027814a009200dc003021100162eb80328007001400185cf00364efc05d401b800a006c11a80030e4a001c0de82128037000c00285cf277e00fa002c005000600c402c82c70036041c01b802d004e0122016c26302a9009e0019669277e1c94013805d005900ce00a80848063001400180590e4a4efcb3482c70156268c008801b000e012423f94f900ba009a002c28d000602a406440038596000c2ea8085000a07ac00a400580061d4c2ea80b100ca00dc02f96230156268c002802da9f2001a002c307016d000e3a980030121000601985bf00020834002802b015a0994016817f027200dc0d981d7100643c4687829d03a500ae049804e800b00040568035005603ec0888ed9006a00ac07d8001006608342df8265024600c40278005053a0af409b402b806a00dc0008033041a02b41328047009a00ac02883bf16aa200c878829d07ca3b9a028c035008e0462015c265000202b4019820d006a00dc023804d0b7e0a740158df51c1200c40278005057900ae2df8b55005620243eb80c100de014c73c404d8bf638347788ef31cfe0d6405f4047800200cc106826504be09642fd8054806b00d412c85fb0106019201ac02d009a0612019c649006a023c00080ad04ca097c01680471f723a4c7d9829d1f0a01440198ee080a300b40238035009b03e406b4047806a0004056825f02223cec01a81110c92023c12f8f37053a00d4088800104ca097c0238f2f00663a1a023c25f006a044407d8ed4806b0004056825f04b200d4023803700e2069a023c001015a097c0168046806b0004056825f005a00d4023c0831f7100d600080ad04ca097c12c85fb006e011c026829d1c4600d47038e291bee3884019c03319f202ba01ac5fb00d200d473b8edd23923b7a01ac9db0fa21f4c87887dd015e00d2026c0ad1f6a38b47718e99006608444ed9371015d011e12f825901fe06b41548f3a8003097c12c814104ca000412c802d1d5e011c6fd81111d11011e12c800104ca00b475780371d5a0efc107818900a239ec07f8e88800309642fd8047009a01e40418000809b011c2df825f04b217ec01b804c80ab03fc1468187046d013602a812f034a06641ac804e808f16fc0238093009e02cc045404784b200b408980fb027500b6030806d009a0964324802d011e0662016c04d04ca097c12c8061008e116c0418eb51f32393405f80050059020e12c808280e317ec038404d809a0242036c0f1077616f4023804d0146039412b82531d9a3a5c1488ea50406) (ReplayFast.packedGroup 1 0x2c0468021000e00b4001800d0002001c16c80db1106001401b8009058615942879529002e0322004c001000a00dc06d888310a2002400c802f0df6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35818 : (runProg 6 (evenMask 217) (s35818,get4 s35818 0) p35818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h72 h76 h78 h87 h90 h91 h92 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R Z7634 u30 30),(R u1 Z3 1)⟩,⟨Z992,(R Z5079 u78 78),Z992,Z992⟩,⟨Z1953,(R (R (R Z5590 u27 27) u90 90) u91 91),Z1953,Z1953⟩,⟨Z2647,Z6726,Z2647,Z2647⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3759,(R (R Z7817 u64 64) u128 128),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1145,(R Z5171 u78 78),Z1145,Z1145⟩,⟨(R u72 Z2085 72),(R (R Z5686 u27 27) u91 91),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2782,Z6902,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z389 72),(R Z4176 u78 78),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5267,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2245 43),Z5781,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2952,Z7196,Z2952,Z2952⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4511 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,Z5382,Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),Z6218,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),Z7399,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7668,(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5117 u78 78) u90 90),Z1025,Z1025⟩,⟨Z1985,(R Z5615 u90 90),Z1985,Z1985⟩,⟨Z2668,Z6779,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R (R Z7845 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u87 Z1189 87),(R Z5188 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5702 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,Z6951,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z405 72),Z4274,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1513,Z5290,Z1513,Z1513⟩,⟨(R u45 Z2301 45),Z5814,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,(R (R Z7271 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z753,Z4588,Z753,Z753⟩,⟨Z1781,Z5409,Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3208 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7710,(R u65 Z65 65)⟩,⟨(R Z1067 u22 22),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2020,(R Z5652 u90 90),Z2020,Z2020⟩,⟨(R u49 Z2694 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3859,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2203,Z5740,Z2203,Z2203⟩,⟨Z2852,(R Z7006 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z483 u12 12),(R Z4456 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1575,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z5844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z823 72),Z4656,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1856,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R Z6574 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,(R (R Z7488 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7788 u30 30),(R u65 Z127 65)⟩,⟨Z1129,(R Z5154 u78 78),Z1129,Z1129⟩,⟨Z2052,(R (R Z5668 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2762,Z6857,Z2762,Z2762⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3882,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u72 Z1244 72),(R Z5246 u90 90),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2228 107),Z5764,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2887 u128 128),Z7076,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4490 u27 27) u91 91),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5360 u27 27) u91 91),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u109 Z2358 109),Z5872,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3113 45),(R (R Z7368 u16 16) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z928,(R Z5057 u78 78),Z928,Z928⟩,⟨Z1887,(R Z5480 u22 22),Z1887,Z1887⟩,⟨(R u49 Z2576 49),Z6657,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,(R (R Z7566 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z7652 u30 30),(R u65 Z19 65)⟩,⟨Z999,(R Z5083 u78 78),Z999,Z999⟩,⟨Z1962,(R (R (R Z5594 u27 27) u90 90) u91 91),Z1962,Z1962⟩,⟨Z2652,Z6734,Z2652,Z2652⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3763,(R (R Z7829 u64 64) u128 128),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u87 Z1177 87),(R Z5175 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2089,(R (R Z5690 u27 27) u91 91),Z2089,Z2089⟩,⟨Z2786,(R Z6920 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z393 72),(R Z4204 u90 90),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u92 (R (R Z1461 u90 90) u91 91) 92),Z5271,(R u92 (R (R Z1461 u90 90) u91 91) 92),(R u92 (R (R Z1461 u90 90) u91 91) 92)⟩,⟨(R u107 Z2269 107),Z5787,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2961,(R Z7229 u30 30),Z2961,Z2961⟩⟩,⟨⟨(R Z693 u16 16),Z4536,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z5391,Z1755,Z1755⟩,⟨Z2483,(R Z6262 u16 16),Z2483,Z2483⟩,⟨(R Z3183 u30 30),(R (R Z7410 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,Z7675,(R u1 Z37 1)⟩,⟨(R u92 Z1029 92),(R (R Z5122 u78 78) u90 90),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1990,(R Z5629 u90 90),Z1990,Z1990⟩,⟨Z2672,Z6786,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R (R Z7851 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),(R Z5192 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2175,(R (R Z5706 u27 27) u91 91),Z2175,Z2175⟩,⟨(R u87 Z2823 87),(R Z6973 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1517,Z5296,Z1517,Z1517⟩,⟨(R u109 Z2313 109),Z5820,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2997 u90 90),(R (R Z7289 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z774,Z4604,Z774,Z774⟩,⟨(R u43 Z1801 43),Z5416,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R (R Z7726 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u87 Z1072 87),(R Z5138 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2032,(R (R Z5656 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u113 Z2714 113),Z6823,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3863,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u87 Z1229 87),(R Z5219 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2212 43),Z5745,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2861 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z512,(R (R Z4470 u27 27) u91 91),Z512,Z512⟩,⟨(R u87 Z1600 87),(R Z5347 u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),Z5854,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7334 u16 16) u30 30),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1869,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R Z6584 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R (R Z7500 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R (R (R Z7795 u30 30) u64 64) u128 128),Z141⟩,⟨Z1133,(R Z5158 u78 78),Z1133,Z1133⟩,⟨Z2060,(R (R Z5672 u27 27) u91 91),Z2060,Z2060⟩,⟨Z2769,(R (R Z6873 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z3926 u27 27) u91 91),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R Z1278 u27 27),(R (R Z5250 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2233 107),Z5768,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2891 u128 128),(R Z7109 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4495 u27 27) u91 91),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5364,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2381 u78 78),Z5984,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 Z3121 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5063 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),(R Z5495 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3390,(R (R Z7577 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1008,(R Z5087 u78 78),Z1008,Z1008⟩,⟨Z1967,(R Z5605 u90 90),Z1967,Z1967⟩,⟨Z2660,Z6760,Z2660,Z2660⟩⟩,⟨⟨Z194,Z3769,Z7834,Z194⟩,⟨(R u87 Z1181 87),(R Z5180 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u72 Z2093 72),(R (R Z5694 u27 27) u91 91),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2793,Z6939,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z397 72),Z4220,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1490 u30 30),Z5275,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2273 107),Z5796,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2970,Z7240,Z2970,Z2970⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4560,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1770,Z5397,Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3193,Z7426,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R (R Z7681 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u92 Z1033 92),(R (R Z5126 u78 78) u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1994,(R Z5640 u90 90),Z1994,Z1994⟩,⟨Z2676,Z6793,Z2676,Z2676⟩⟩,⟨⟨Z256,Z3826,Z256,Z256⟩,⟨(R u87 Z1197 87),Z5198,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2180,Z5711,Z2180,Z2180⟩,⟨Z2834,Z6977,Z2834,Z2834⟩⟩,⟨⟨Z455,(R Z4366 u22 22),Z455,Z455⟩,⟨Z1554,Z5302,Z1554,Z1554⟩,⟨(R u109 Z2317 109),Z5832,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3007 43),(R Z7295 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u76 Z809 76),Z4620,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1827 107),(R (R Z5435 u22 22) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,(R (R Z7467 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R Z7771 u30 30),(R u1 Z89 1)⟩,⟨Z1093,(R Z5146 u78 78),Z1093,Z1093⟩,⟨Z2043,(R (R Z5660 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u113 Z2726 113),Z6835,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,⟨(R u87 Z1234 87),(R Z5238 u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2217 43),Z5753,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2867,(R (R Z7035 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4475 u27 27) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u87 Z1607 87),(R (R Z5352 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),Z5858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u92 Z3087 92),(R (R Z7344 u16 16) u30 30),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1877,(R Z5458 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2551 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z7531 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3713,(R (R Z7802 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1137,(R Z5163 u78 78),Z1137,Z1137⟩,⟨Z2076,(R (R Z5677 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2774,(R (R Z6880 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z5254 u27 27) u91 91),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2237 107),Z5772,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),Z7155,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4499 u27 27) u91 91),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u92 Z1662 92),Z5370,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6012,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3141 109),(R Z7388 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z959 u23 23),(R Z5067 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),(R Z5500 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,Z7664,(R u65 Z27 65)⟩,⟨(R u92 Z1020 92),(R (R Z5094 u22 22) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1979,(R Z5611 u90 90),Z1979,Z1979⟩,⟨Z2664,(R (R Z6770 u16 16) u30 30),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R (R Z7841 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),(R Z5184 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5698 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,Z6943,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z401 72),Z4240,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1495,Z5282,Z1495,Z1495⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5803,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2983,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z748 u16 16),Z4574,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1775,Z5404,Z1775,Z1775⟩,⟨(R u113 Z2506 113),Z6302,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3204,Z7431,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z7687 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1042,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1042,Z1042⟩,⟨Z2012,(R Z5647 u90 90),Z2012,Z2012⟩,⟨Z2680,(R (R Z6805 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3831,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1219,Z5204,Z1219,Z1219⟩,⟨Z2199,Z5730,Z2199,Z2199⟩,⟨Z2844,(R (R Z6991 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z476,(R Z4428 u90 90),Z476,Z476⟩,⟨(R Z1569 u78 78),Z5308,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2322 109),Z5840,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3033 107),(R Z7302 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z813,Z4636,Z813,Z813⟩,⟨Z1837,(R (R Z5442 u22 22) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3258 u128 128),Z7476,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1125,(R Z5150 u78 78),Z1125,Z1125⟩,⟨Z2048,(R (R Z5664 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2748,(R Z6850 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z328 72),Z3878,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u72 Z1239 72),(R Z5242 u90 90),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u43 Z2223 43),Z5758,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,(R Z7065 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4479 u27 27) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,(R (R Z5356 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u45 Z2338 45),Z5863,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3099 u128 128),(R (R Z7364 u16 16) u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z907,Z4712,Z907,Z907⟩,⟨Z1883,(R Z5463 u22 22),Z1883,Z1883⟩,⟨(R u113 Z2555 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,Z7542,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3739,Z7810,(R u72 Z173 72)⟩,⟨Z1141,(R Z5167 u78 78),Z1141,Z1141⟩,⟨Z2080,(R (R Z5682 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2778,Z6887,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z384 72),(R Z4166 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨(R u107 Z2241 107),Z5777,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4506 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5375,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6094,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7393 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z981 87),(R Z5071 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1943,(R Z5507 u22 22),Z1943,Z1943⟩,⟨Z2626,Z6717,Z2626,Z2626⟩,⟨Z3458,(R (R Z7626 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7635,(R u1 Z4 1)⟩,⟨Z993,(R Z5080 u78 78),Z993,Z993⟩,⟨Z1955,(R (R (R Z5591 u27 27) u90 90) u91 91),Z1955,Z1955⟩,⟨Z2648,Z6728,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z179 72),Z3760,Z7818,(R u72 Z179 72)⟩,⟨Z1146,(R Z5172 u78 78),Z1146,Z1146⟩,⟨Z2086,(R (R Z5687 u27 27) u91 91),Z2086,Z2086⟩,⟨Z2783,Z6910,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z390 72),(R Z4180 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5268,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u43 Z2247 43),Z5782,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2953,(R (R Z7201 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4512 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,Z5384,Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6232 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7402 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R (R Z7672 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u92 Z1026 92),(R (R Z5118 u78 78) u90 90),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1987,(R Z5616 u90 90),Z1987,Z1987⟩,⟨Z2669,Z6781,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R (R Z7847 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),(R Z5189 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5703 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2820 87),Z6954,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4290,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1514,Z5291,Z1514,Z1514⟩,⟨(R u45 Z2309 45),Z5817,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2994 u90 90),(R (R Z7277 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨Z1782,Z5412,Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,(R Z7453 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R (R Z7711 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5135 u27 27) u78 78) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2021,(R (R Z5653 u27 27) u91 91),Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R Z6820 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3860,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5211 u22 22),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨Z2853,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z489 76),(R Z4460 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1576,(R (R (R Z5340 u27 27) u90 90) u91 91),Z1576,Z1576⟩,⟨(R u109 Z2327 109),Z5847,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),(R (R Z7323 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R Z6576 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,Z7489,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R Z7789 u30 30),(R u65 Z128 65)⟩,⟨Z1130,(R Z5155 u78 78),Z1130,Z1130⟩,⟨Z2054,(R (R Z5669 u27 27) u91 91),Z2054,Z2054⟩,⟨Z2763,Z6858,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z333 72),Z3883,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1246 72),(R (R Z5247 u27 27) u91 91),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2229 107),Z5765,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2888 u128 128),Z7079,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4492 u27 27) u91 91),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5361 u27 27) u91 91),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z5970,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3115 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5060 u78 78) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1888,(R Z5483 u22 22),Z1888,Z1888⟩,⟨(R u49 Z2579 49),(R (R Z6669 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3380,Z7570,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7653 u30 30),(R u65 Z20 65)⟩,⟨Z1001,(R Z5084 u78 78),Z1001,Z1001⟩,⟨Z1964,(R (R (R Z5595 u27 27) u90 90) u91 91),Z1964,Z1964⟩,⟨Z2653,(R Z6739 u30 30),Z2653,Z2653⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3764,(R (R Z7831 u64 64) u128 128),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u87 Z1178 87),(R Z5176 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u72 Z2090 72),(R (R Z5691 u27 27) u91 91),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2787,(R Z6925 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4206 u27 27) u91 91),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1466,Z5272,Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z5789,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2962,Z7232,Z2962,Z2962⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4554,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1756,Z5392,Z1756,Z1756⟩,⟨(R Z2484 u128 128),(R Z6264 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7417,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R (R Z7677 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u92 Z1030 92),(R (R Z5123 u78 78) u90 90),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1991,(R Z5635 u90 90),Z1991,Z1991⟩,⟨Z2673,Z6788,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3818,(R (R Z7852 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),(R Z5195 u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2176,(R (R Z5707 u27 27) u91 91),Z2176,Z2176⟩,⟨(R u87 Z2828 87),Z6974,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,Z5299,Z1518,Z1518⟩,⟨(R u109 Z2314 109),Z5825,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2998 u90 90),(R (R Z7291 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z775,Z4608,Z775,Z775⟩,⟨(R u107 Z1815 107),(R (R (R (R Z5431 u22 22) u27 27) u90 90) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3234 u64 64),Z7462,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R (R Z7729 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1076,(R Z5140 u78 78),Z1076,Z1076⟩,⟨Z2035,(R (R Z5657 u27 27) u91 91),Z2035,Z2035⟩,⟨(R u113 Z2718 113),Z6824,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3866,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z5221 u22 22),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u43 Z2213 43),Z5747,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2864 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4472 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,(R Z5348 u90 90),Z1601,Z1601⟩,⟨(R u45 Z2331 45),Z5855,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7337 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4689,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1873,Z1873⟩,⟨(R u49 Z2532 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z7507,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3708,(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z162 u8 8) u12 12)⟩,⟨Z1134,(R Z5160 u78 78),Z1134,Z1134⟩,⟨Z2061,(R (R Z5674 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2770,Z6876,Z2770,Z2770⟩⟩,⟨⟨(R u87 Z340 87),(R Z4124 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1279,(R (R Z5251 u27 27) u91 91),Z1279,Z1279⟩,⟨(R u107 Z2234 107),Z5769,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2892 u128 128),(R Z7139 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4496 u27 27) u91 91),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5365,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5994 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3134 109),(R Z7383 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z934 u90 90),(R Z5064 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1918 109),(R Z5496 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z6694,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R (R Z7587 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7660,(R u65 Z24 65)⟩,⟨Z1016,(R (R (R Z5089 u22 22) u78 78) u90 90),Z1016,Z1016⟩,⟨Z1969,(R Z5607 u90 90),Z1969,Z1969⟩,⟨Z2661,(R (R Z6763 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R (R Z7836 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u87 Z1182 87),(R Z5181 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u72 Z2094 72),(R (R Z5695 u27 27) u91 91),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2795,Z6940,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z398 72),Z4224,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1491 u30 30),Z5276,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2274 107),Z5797,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2973,(R (R Z7247 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z724,Z4562,Z724,Z724⟩,⟨Z1771,Z5399,Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3201,Z7428,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7682,(R u1 Z42 1)⟩,⟨Z1034,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1034,Z1034⟩,⟨Z1995,(R Z5642 u90 90),Z1995,Z1995⟩,⟨Z2677,Z6794,Z2677,Z2677⟩⟩,⟨⟨Z265,Z3828,Z265,Z265⟩,⟨(R u87 Z1198 87),Z5200,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2195,Z5714,Z2195,Z2195⟩,⟨Z2840,Z6978,Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4368 u22 22),Z459,Z459⟩,⟨Z1560,Z5303,Z1560,Z1560⟩,⟨(R u109 Z2319 109),Z5835,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3016 43),(R (R Z7298 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 Z810 76),Z4624,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1828 107),(R (R Z5437 u22 22) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z6506,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3250,Z7468,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1122,(R Z5147 u78 78),Z1122,Z1122⟩,⟨Z2044,(R (R Z5661 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2731,(R (R Z6838 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z318,Z3875,Z318,Z318⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5239 u90 90),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2218 43),Z5754,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2869,(R (R Z7036 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4476 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1608,(R (R Z5353 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 Z2335 45),Z5860,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u92 Z3093 92),(R Z7345 u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z883,Z4700,Z883,Z883⟩,⟨Z1879,(R Z5459 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2552 113),Z6622,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z7534 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3715,Z7803,(R (R Z166 u8 8) u12 12)⟩,⟨Z1138,(R Z5164 u78 78),Z1138,Z1138⟩,⟨Z2077,(R (R Z5678 u27 27) u91 91),Z2077,Z2077⟩,⟨Z2775,(R (R Z6882 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z381 72),(R Z4156 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5255 u27 27) u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2238 107),Z5773,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),Z7164,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4500 u27 27) u91 91),Z618,Z618⟩,⟨(R u92 Z1668 92),Z5371,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6028 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7389 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z960 u27 27),(R Z5068 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1931 109),(R Z5502 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z7617 u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z7665,(R u65 Z28 65)⟩,⟨Z1022,(R (R Z5097 u22 22) u78 78),Z1022,Z1022⟩,⟨Z1981,(R Z5612 u90 90),Z1981,Z1981⟩,⟨Z2665,(R Z6771 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R (R Z7842 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),(R Z5185 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5699 u27 27) u91 91),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2816,(R (R Z6945 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z402 72),Z4250,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1497,Z5284,Z1497,Z1497⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5804,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2984,Z7266,Z2984,Z2984⟩⟩,⟨⟨(R Z749 u16 16),Z4576,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1778,Z5405,Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6304,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3205 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7703 u30 30),(R u65 Z62 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2015,(R Z5648 u90 90),Z2015,Z2015⟩,⟨Z2681,Z6806,Z2681,Z2681⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3847,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5205,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2200,Z5732,Z2200,Z2200⟩,⟨Z2846,(R Z7002 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z477,(R Z4430 u90 90),Z477,Z477⟩,⟨(R (R Z1570 u78 78) u90 90),Z5310,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u109 Z2323 109),Z5841,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3037 107),(R Z7304 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z4640,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1849,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1849,Z1849⟩,⟨(R u49 Z2524 49),(R Z6570 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R Z7782 u30 30),(R u65 Z118 65)⟩,⟨Z1126,(R Z5151 u78 78),Z1126,Z1126⟩,⟨Z2049,(R (R Z5665 u27 27) u91 91),Z2049,Z2049⟩,⟨(R Z2756 u22 22),(R Z6851 u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3879,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u72 Z1241 72),(R Z5243 u90 90),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u43 Z2224 43),Z5760,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4480 u27 27) u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u87 Z1618 87),(R (R Z5357 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2339 45),Z5866,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R (R Z7365 u16 16) u30 30),Z3105,Z3105⟩⟩,⟨⟨(R Z908 u22 22),Z4716,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1884,(R Z5475 u22 22),Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z6646,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R (R Z7545 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3741,(R (R Z7811 u64 64) u128 128),(R u72 Z174 72)⟩,⟨Z1142,(R Z5168 u78 78),Z1142,Z1142⟩,⟨Z2081,(R (R Z5683 u27 27) u91 91),Z2081,Z2081⟩,⟨Z2779,Z6889,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z386 72),(R Z4168 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨Z2946,(R Z7193 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4508 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5376,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R (R Z6168 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u109 Z3151 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z986 u91 91),(R Z5072 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1946,(R (R (R Z5587 u27 27) u90 90) u91 91),Z1946,Z1946⟩,⟨Z2628,Z6719,Z2628,Z2628⟩,⟨Z3460,(R (R Z7629 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7637,(R u1 Z8 1)⟩,⟨Z995,(R Z5081 u78 78),Z995,Z995⟩,⟨Z1956,(R (R (R Z5592 u27 27) u90 90) u91 91),Z1956,Z1956⟩,⟨Z2650,(R (R Z6730 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u72 Z180 72),Z3761,(R (R Z7822 u64 64) u128 128),(R u72 Z180 72)⟩,⟨Z1147,(R Z5173 u78 78),Z1147,Z1147⟩,⟨Z2087,(R (R Z5688 u27 27) u91 91),Z2087,Z2087⟩,⟨Z2784,(R (R Z6916 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z391 72),(R Z4184 u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5269,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u43 Z2248 43),Z5783,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2958,(R Z7206 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R Z665 u78 78),Z4520,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1743,Z5386,Z1743,Z1743⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6257 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7405,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7673,Z35⟩,⟨Z1027,(R (R Z5119 u78 78) u90 90),Z1027,Z1027⟩,⟨Z1988,(R Z5622 u90 90),Z1988,Z1988⟩,⟨Z2670,(R Z6784 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R Z7848 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),(R Z5190 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5704 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2821,Z6955,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z414 1),Z4292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1515,Z5293,Z1515,Z1515⟩,⟨(R u45 Z2311 45),Z5818,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2995 u90 90),(R (R Z7282 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z772,Z4596,Z772,Z772⟩,⟨Z1784,Z5413,Z1784,Z1784⟩,⟨(R u113 Z2512 113),Z6356,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3210 u128 128),(R Z7456 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R (R Z7717 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2025,(R (R Z5654 u27 27) u91 91),Z2025,Z2025⟩,⟨(R u113 Z2712 113),Z6821,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,Z3861,Z283,Z283⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5216 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2205,Z5742,Z2205,Z2205⟩,⟨Z2856,(R (R Z7015 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z500 76),(R Z4464 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1582,(R Z5343 u90 90),Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z5850,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7325 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1862,Z1862⟩,⟨(R u49 Z2529 49),(R Z6577 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,Z7493,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1131,(R Z5156 u78 78),Z1131,Z1131⟩,⟨Z2055,(R (R Z5670 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2764,(R (R Z6862 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3884,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u72 Z1247 72),(R (R Z5248 u27 27) u91 91),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2230 107),Z5766,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R Z7086 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4493 u27 27) u91 91),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5362 u27 27) u91 91),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z5972,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3117 45),(R Z7375 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1889,(R Z5484 u22 22),Z1889,Z1889⟩,⟨(R u49 Z2588 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3382,Z7571,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7654 u30 30),(R u65 Z21 65)⟩,⟨Z1002,(R Z5085 u78 78),Z1002,Z1002⟩,⟨Z1965,(R (R (R Z5596 u27 27) u90 90) u91 91),Z1965,Z1965⟩,⟨Z2654,Z6745,Z2654,Z2654⟩⟩,⟨⟨(R u72 Z186 72),Z3765,(R (R Z7832 u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u87 Z1179 87),(R Z5178 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u72 Z2091 72),(R (R Z5692 u27 27) u91 91),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2790,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4207 u27 27) u91 91),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1477,Z5273,Z1477,Z1477⟩,⟨(R u107 Z2271 107),Z5791,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2963,(R (R Z7237 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4556,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1768,Z5393,Z1768,Z1768⟩,⟨(R Z2485 u128 128),(R Z6269 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3189,(R (R Z7422 u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,Z7678,(R u1 Z39 1)⟩,⟨Z1031,(R (R Z5124 u78 78) u90 90),Z1031,Z1031⟩,⟨Z1992,(R Z5638 u90 90),Z1992,Z1992⟩,⟨Z2674,Z6790,Z2674,Z2674⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨(R u87 Z1195 87),(R (R Z5196 u27 27) u91 91),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2177,Z5708,Z2177,Z2177⟩,⟨(R u87 Z2831 87),Z6975,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4348 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1547,Z5300,Z1547,Z1547⟩,⟨(R u109 Z2315 109),Z5828,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R (R Z7292 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z776,Z4612,Z776,Z776⟩,⟨(R u107 Z1818 107),(R (R Z5432 u22 22) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6450,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3235 u64 64),Z7463,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R (R Z7731 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u87 Z1082 87),(R Z5141 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2038,(R (R Z5658 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u113 Z2719 113),Z6826,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1231 87),(R (R (R Z5235 u27 27) u90 90) u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2214 43),Z5750,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2865 u64 64),Z7031,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4473 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1602,(R Z5349 u90 90),Z1602,Z1602⟩,⟨(R u45 Z2332 45),Z5856,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3080,(R Z7338 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4691,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R Z5455 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2549 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z7508,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3710,Z7797,(R (R Z163 u8 8) u12 12)⟩,⟨Z1135,(R Z5161 u78 78),Z1135,Z1135⟩,⟨Z2063,(R (R Z5675 u27 27) u91 91),Z2063,Z2063⟩,⟨Z2771,(R (R Z6877 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4132 u22 22) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1299,(R (R Z5252 u27 27) u91 91),Z1299,Z1299⟩,⟨(R u107 Z2235 107),Z5770,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R Z7140 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4497 u27 27) u91 91),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u92 Z1652 92),Z5368,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7384 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5065 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),(R Z5498 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3418,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z7662,(R u65 Z25 65)⟩,⟨(R u92 Z1017 92),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1972,(R Z5608 u90 90),Z1972,Z1972⟩,⟨Z2662,(R Z6764 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z200 1),Z3774,Z7837,(R u1 Z200 1)⟩,⟨(R u87 Z1183 87),(R Z5182 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u72 Z2095 72),(R (R Z5696 u27 27) u91 91),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2809 u23 23),Z6941,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u72 Z399 72),Z4226,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1493,Z5278,Z1493,Z1493⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5798,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2975,(R Z7260 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),Z4566,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,Z5400,Z1772,Z1772⟩,⟨(R u49 Z2495 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3202,Z7429,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z7684 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u92 Z1035 92),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1996,(R Z5645 u90 90),Z1996,Z1996⟩,⟨Z2678,(R Z6797 u30 30),Z2678,Z2678⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3829,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u87 Z1199 87),Z5202,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2197,Z5719,Z2197,Z2197⟩,⟨Z2841,Z6979,Z2841,Z2841⟩⟩,⟨⟨Z466,(R (R (R Z4422 u27 27) u90 90) u91 91),Z466,Z466⟩,⟨(R (R Z1566 u78 78) u90 90),Z5305,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2320 109),Z5838,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),(R Z7299 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z811 72),Z4628,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u107 Z1830 107),(R (R Z5438 u22 22) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z6518,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3252,Z7471,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R Z7776 u30 30),(R u1 Z100 1)⟩,⟨Z1123,(R Z5148 u78 78),Z1123,Z1123⟩,⟨Z2046,(R (R Z5662 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2734,(R Z6848 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3876,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1236 87),(R Z5240 u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2221 43),Z5756,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2870,(R Z7053 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4477 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1612 87),(R (R Z5354 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2336 45),Z5861,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u92 Z3094 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z904 u22 22),Z4704,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1880,(R Z5460 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2553 113),Z6624,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3733,Z7806,(R (R Z167 u8 8) u12 12)⟩,⟨Z1139,(R Z5165 u78 78),Z1139,Z1139⟩,⟨Z2078,(R (R Z5679 u27 27) u91 91),Z2078,Z2078⟩,⟨Z2776,(R (R Z6883 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z382 72),(R Z4158 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1305 u90 90),(R (R Z5256 u27 27) u91 91),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2239 107),Z5774,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4502 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1675 u128 128),Z5373,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6034,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7390 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u87 Z968 87),(R Z5069 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1936 109),(R Z5503 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2616 113),Z6713,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3455,(R (R Z7622 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3524,(R (R Z7666 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u92 Z1023 92),(R (R Z5098 u22 22) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1982,(R Z5613 u90 90),Z1982,Z1982⟩,⟨Z2666,(R Z6774 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3799,Z7843,(R u65 Z225 65)⟩,⟨(R u87 Z1187 87),(R Z5186 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5700 u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2817 87),Z6947,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u72 Z403 72),Z4252,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1498,Z5287,Z1498,Z1498⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2986,Z7267,Z2986,Z2986⟩⟩,⟨⟨Z751,Z4578,Z751,Z751⟩,⟨Z1779,Z5407,Z1779,Z1779⟩,⟨(R u113 Z2508 113),Z6330,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3206 u128 128),(R Z7435 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2017,(R Z5650 u90 90),Z2017,Z2017⟩,⟨(R u49 Z2682 49),Z6810,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3854,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5206,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2201,Z5738,Z2201,Z2201⟩,⟨Z2847,(R Z7003 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z478,(R Z4448 u90 90),Z478,Z478⟩,⟨(R (R Z1571 u78 78) u90 90),Z5311,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2324 109),Z5842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z4644,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1850,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R Z6572 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R Z7785 u30 30),(R u65 Z125 65)⟩,⟨Z1127,(R Z5152 u78 78),Z1127,Z1127⟩,⟨Z2050,(R (R Z5666 u27 27) u91 91),Z2050,Z2050⟩,⟨(R Z2757 u22 22),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u72 Z330 72),Z3880,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1242,(R Z5244 u90 90),Z1242,Z1242⟩,⟨(R u107 Z2226 107),Z5761,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2879,Z7068,Z2879,Z2879⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4484 u27 27) u91 91),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1621 u91 91),(R (R Z5358 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2356 109),Z5868,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),(R (R Z7366 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z921,Z4724,Z921,Z921⟩,⟨Z1885,(R Z5476 u22 22),Z1885,Z1885⟩,⟨(R u113 Z2557 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R Z7560 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3756,(R (R Z7814 u64 64) u128 128),(R u76 Z175 76)⟩,⟨Z1143,(R Z5169 u78 78),Z1143,Z1143⟩,⟨(R u72 Z2082 72),(R (R Z5684 u27 27) u91 91),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2780,(R Z6892 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z387 72),(R Z4170 u78 78),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1317,Z5263,Z1317,Z1317⟩,⟨(R u43 Z2243 43),Z5779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2947,Z7194,Z2947,Z2947⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4509 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),Z6186,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3153,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3153,Z3153⟩⟩,⟨⟨Z989,(R (R (R Z5076 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z1949,(R (R (R Z5588 u27 27) u90 90) u91 91),Z1949,Z1949⟩,⟨Z2645,Z6723,Z2645,Z2645⟩,⟨Z3462,(R (R Z7631 u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R (R Z7642 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z996,(R Z5082 u78 78),Z996,Z996⟩,⟨Z1959,(R (R (R Z5593 u27 27) u90 90) u91 91),Z1959,Z1959⟩,⟨Z2651,Z6733,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z182 76),Z3762,(R (R Z7826 u64 64) u128 128),(R u76 Z182 76)⟩,⟨(R u87 Z1175 87),(R Z5174 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u72 Z2088 72),(R (R Z5689 u27 27) u91 91),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2785,(R Z6917 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z392 72),(R Z4188 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5270,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u43 Z2250 43),Z5786,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2959,(R (R Z7226 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4524,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1754,Z5388,Z1754,Z1754⟩,⟨(R Z2482 u128 128),(R (R Z6258 u16 16) u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7406,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7674,(R u1 Z36 1)⟩,⟨Z1028,(R (R Z5121 u78 78) u90 90),Z1028,Z1028⟩,⟨Z1989,(R Z5625 u90 90),Z1989,Z1989⟩,⟨Z2671,Z6785,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R (R Z7850 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),(R Z5191 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2155,(R (R Z5705 u27 27) u91 91),Z2155,Z2155⟩,⟨(R u87 Z2822 87),(R (R Z6958 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4299,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,Z5295,Z1516,Z1516⟩,⟨(R u45 Z2312 45),Z5819,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2996 u90 90),(R (R Z7286 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z773,Z4600,Z773,Z773⟩,⟨(R u43 Z1789 43),Z5415,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,(R Z7459 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R (R Z7722 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2028,(R (R Z5655 u27 27) u91 91),Z2028,Z2028⟩,⟨(R u113 Z2713 113),Z6822,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3862,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u87 Z1228 87),(R Z5218 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2206,Z5744,Z2206,Z2206⟩,⟨Z2859,(R (R Z7021 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4468 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1588,(R Z5346 u90 90),Z1588,Z1588⟩,⟨Z2329,Z5853,Z2329,Z2329⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4684,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z6582 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,Z7496,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R (R (R Z7793 u30 30) u64 64) u128 128),Z139⟩,⟨Z1132,(R Z5157 u78 78),Z1132,Z1132⟩,⟨Z2057,(R (R Z5671 u27 27) u91 91),Z2057,Z2057⟩,⟨Z2768,Z6864,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z335 72),Z3885,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1254,(R (R Z5249 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u107 Z2232 107),Z5767,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2890 u128 128),Z7088,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4494 u27 27) u91 91),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5363,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z5976,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z932,(R Z5062 u78 78),Z932,Z932⟩,⟨Z1890,(R Z5490 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2602 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3388,Z7573,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z7655 u30 30),(R u65 Z22 65)⟩,⟨Z1005,(R Z5086 u78 78),Z1005,Z1005⟩,⟨Z1966,(R (R (R Z5597 u27 27) u90 90) u91 91),Z1966,Z1966⟩,⟨Z2659,(R Z6755 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R u76 Z187 76),Z3767,Z7833,(R u76 Z187 76)⟩,⟨(R u87 Z1180 87),(R Z5179 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2092,(R (R Z5693 u27 27) u91 91),Z2092,Z2092⟩,⟨Z2792,Z6932,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z396 72),(R (R Z4208 u27 27) u91 91),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R Z1489 u30 30),Z5274,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5792,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2965,(R Z7239 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R Z696 u30 30),Z4558,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1769,Z5394,Z1769,Z1769⟩,⟨(R Z2486 u128 128),(R Z6285 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3191,(R Z7425 u30 30),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7679,(R u1 Z40 1)⟩,⟨(R u92 Z1032 92),(R (R Z5125 u78 78) u90 90),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1993,(R Z5639 u90 90),Z1993,Z1993⟩,⟨Z2675,(R (R Z6792 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R u87 Z1196 87),Z5197,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2178,Z5709,Z2178,Z2178⟩,⟨(R u87 Z2833 87),Z6976,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1549,Z5301,Z1549,Z1549⟩,⟨(R u109 Z2316 109),Z5829,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3005 43),(R Z7293 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z4616,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R u107 Z1819 107),(R (R Z5434 u22 22) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z6476,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3236 u64 64),Z7466,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3653,(R (R Z7732 u64 64) u128 128),Z87⟩,⟨(R u87 Z1083 87),(R Z5145 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2041,(R (R Z5659 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z5236 u90 90),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u43 Z2216 43),Z5751,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2866 u64 64),(R (R Z7033 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4474 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u87 Z1606 87),(R Z5350 u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),Z5857,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u92 Z3082 92),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z5456 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2550 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R (R Z7511 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3712,Z7798,(R Z164 u8 8)⟩,⟨Z1136,(R Z5162 u78 78),Z1136,Z1136⟩,⟨Z2066,(R (R Z5676 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2773,Z6879,Z2773,Z2773⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5253 u27 27) u91 91),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u107 Z2236 107),Z5771,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4498 u27 27) u91 91),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u92 Z1657 92),Z5369,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6010,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5066 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1925 109),(R Z5499 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R (R Z7611 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,Z7663,(R u65 Z26 65)⟩,⟨Z1019,(R (R Z5093 u22 22) u78 78),Z1019,Z1019⟩,⟨Z1976,(R Z5610 u90 90),Z1976,Z1976⟩,⟨Z2663,(R Z6767 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R (R Z7839 u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R u87 Z1184 87),(R Z5183 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2096,(R (R Z5697 u27 27) u91 91),Z2096,Z2096⟩,⟨(R Z2810 u23 23),Z6942,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z400 72),Z4232,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1494,Z5280,Z1494,Z1494⟩,⟨(R u107 Z2276 107),Z5802,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2978,(R Z7263 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,Z5403,Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6296,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3203,Z7430,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7686 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1038,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1038,Z1038⟩,⟨Z2006,(R Z5646 u90 90),Z2006,Z2006⟩,⟨Z2679,Z6801,Z2679,Z2679⟩⟩,⟨⟨(R Z269 u8 8),Z3830,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1201,Z5203,Z1201,Z1201⟩,⟨Z2198,Z5729,Z2198,Z2198⟩,⟨Z2843,(R (R Z6981 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z469,(R (R (R Z4424 u27 27) u90 90) u91 91),Z469,Z469⟩,⟨(R (R Z1568 u78 78) u90 90),Z5307,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u109 Z2321 109),Z5839,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3031 107),(R Z7300 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u72 Z812 72),Z4632,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1833,(R (R Z5440 u22 22) u90 90),Z1833,Z1833⟩,⟨Z2522,(R (R Z6530 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3255,(R (R Z7473 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z7777 u30 30),(R u65 Z115 65)⟩,⟨Z1124,(R Z5149 u78 78),Z1124,Z1124⟩,⟨Z2047,(R (R Z5663 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2746,(R Z6849 u30 30),Z2746,Z2746⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3877,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5241 u90 90),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2222 43),Z5757,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2872,(R (R Z7059 u16 16) u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4478 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1613 87),(R (R Z5355 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2337 45),Z5862,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3098 92),(R (R Z7362 u16 16) u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z906 u22 22),Z4708,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1882,(R Z5461 u22 22),Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,Z7539,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3735,(R (R Z7807 u64 64) u128 128),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1140,(R Z5166 u78 78),Z1140,Z1140⟩,⟨(R u72 Z2079 72),(R (R Z5681 u27 27) u91 91),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2777,Z6886,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z383 72),(R Z4160 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1306 u91 91),(R (R Z5257 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2240 107),Z5776,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),(R Z7180 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4504 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1678,Z5374,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6058,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3147 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z969 87),(R Z5070 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1939,(R Z5505 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z6716,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3456,Z7625,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3525,Z7667,(R u65 Z31 65)⟩,⟨(R u92 Z1024 92),(R (R (R (R Z5115 u27 27) u78 78) u90 90) u91 91),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1983,(R Z5614 u90 90),Z1983,Z1983⟩,⟨Z2667,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z3800,Z7844,(R u65 Z226 65)⟩,⟨(R u87 Z1188 87),(R Z5187 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5701 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,(R Z6950 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z404 72),(R (R Z4266 u27 27) u91 91),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1499,Z5289,Z1499,Z1499⟩,⟨(R u45 Z2300 45),Z5807,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,Z7270,Z2989,Z2989⟩⟩,⟨⟨Z752,Z4586,Z752,Z752⟩,⟨Z1780,Z5408,Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6332,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3207 u128 128),Z7436,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,Z7707,(R u65 Z64 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2018,(R Z5651 u90 90),Z2018,Z2018⟩,⟨(R u49 Z2688 49),Z6813,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3858,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5209 u22 22) u90 90),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2202,Z5739,Z2202,Z2202⟩,⟨Z2850,(R Z7004 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R Z481 u12 12),(R Z4452 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1572,Z5312,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u91 91),(R (R Z7311 u16 16) u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u76 Z822 76),Z4648,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1853,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z6573 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3262 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1128,(R Z5153 u78 78),Z1128,Z1128⟩,⟨Z2051,(R (R Z5667 u27 27) u91 91),Z2051,Z2051⟩,⟨(R Z2759 u22 22),Z6856,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u72 Z331 72),Z3881,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1243 72),(R Z5245 u90 90),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2227 107),Z5763,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2885,Z7075,Z2885,Z2885⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4488 u27 27) u91 91),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1625,(R (R Z5359 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u109 Z2357 109),Z5869,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3111 45),(R (R Z7367 u16 16) u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨Z1886,(R Z5478 u22 22),Z1886,Z1886⟩,⟨(R u113 Z2558 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R (R Z7563 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3758,(R (R Z7816 u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1144,(R Z5170 u78 78),Z1144,Z1144⟩,⟨(R u72 Z2084 72),(R (R Z5685 u27 27) u91 91),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2781,Z6898,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z388 72),(R Z4172 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1327,Z5265,Z1327,Z1327⟩,⟨(R u43 Z2244 43),Z5780,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2950,Z7195,Z2950,Z2950⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4510 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5378,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z6206,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3158,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z990,(R Z5078 u78 78),Z990,Z990⟩,⟨Z1950,(R (R (R Z5589 u27 27) u90 90) u91 91),Z1950,Z1950⟩,⟨Z2646,Z6724,Z2646,Z2646⟩,⟨Z3465,(R (R Z7632 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35818 ok35818)
